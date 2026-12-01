import Mathlib.Tactic.FinCases
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_123604__k11_aux
namespace PrevFour
def word10 : Nat := (0x2bffff <<< 192) ||| (0xaffbffffeefbffff <<< 128) ||| (0xbfffeebfffebffff <<< 64) ||| 0xfffbfefffffebfff
def word11 : Nat := (0x40000 <<< 192) ||| (0x1000000010040000 <<< 128) ||| (0x104000040000 <<< 64) ||| 0x10000004000
def word12 : Nat := (0x100000 <<< 192) ||| (0x4004000001000000 <<< 128) ||| (0x4000010000100000 <<< 64) ||| 0x4000000010000
def word13 : Nat := (0x2bffef <<< 192) ||| (0xabfbffffeafbfffe <<< 128) ||| (0xbfffeabfffabffbf <<< 64) ||| 0xfffbfefffffabfff
def word14 : Nat := (0x40000 <<< 64)
def word15 : Nat := (0x100000 <<< 64)
def word16 : Nat := (0x400000 <<< 64)
def word17 : Nat := (0x4000000000 <<< 64)
def word18 : Nat := (0x10000000000 <<< 64)
def word19 : Nat := (0x40000000000 <<< 64)
def word20 : Nat := (0x100000000000 <<< 64)
def word21 : Nat := (0x4000000000000000 <<< 64)
def word22 : Nat := (0x1 <<< 128)
def word23 : Nat := (0x40000 <<< 128)
def word24 : Nat := (0x1000000 <<< 128)
def word25 : Nat := (0x4000000 <<< 128)
def word26 : Nat := (0x10000000 <<< 128)
def word27 : Nat := (0x4000000000000 <<< 128)
def word28 : Nat := (0x400000000000000 <<< 128)
def word29 : Nat := (0x1000000000000000 <<< 128)
def word30 : Nat := (0x4000000000000000 <<< 128)
def word31 : Nat := (0x10 <<< 192)
def word32 : Nat := (0x40000 <<< 192)
def word33 : Nat := (0x100000 <<< 192)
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
def NN : Nat := 145
def AA : Nat := ((0xff7f <<< 128) ||| (0xbfdfeff7fbfdfeff <<< 64) ||| 0x7fbfdfeff7fbfdfe)
def HX : Nat := 0x1008040201008040200
def HY : Nat := ((0x10080 <<< 128) ||| (0x4020100804020000 <<< 64))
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
def segsX : List (ℕ × ℕ) := [(0, 9), (9, 18), (18, 27), (27, 36), (36, 45), (45, 54), (54, 63), (63, 72)]
def segsY : List (ℕ × ℕ) := [(72, 81), (81, 90), (90, 99), (99, 108), (108, 117), (117, 126), (126, 135), (135, 144)]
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
  have : Std.Symm (fun a c : PrevFour.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
    {go : (PrevFour.X → PrevFour.X → Bool) → List PrevFour.X → Bool}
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
    {go : (PrevFour.X → PrevFour.X → Bool) → List PrevFour.X → Bool}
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
        have : a.s = c.s := congrArg PrevFour.X.s e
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
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (PrevFour.X → PrevFour.X → Bool) → List PrevFour.X → Bool,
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
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PrevFour.X.s e))
end sound
def rawP : List ℕ := [((0x3fc020100 <<< 192) ||| (0x8040201008040703 <<< 128) ||| (0x81c0e070381c0e00 <<< 64) ||| 0x7fbfdfe), ((0xff7f8000c0603 <<< 192) ||| (0x180c0603018180c <<< 128) ||| (0x6030180c0603000 <<< 64) ||| 0x1feff0000000), ((0x3f <<< 256) ||| (0xdfe000000030180c <<< 192) ||| (0x6030180c0606030 <<< 128) ||| (0x180c06030180c000 <<< 64) ||| 0x7fbfc00000000000), ((0x1feff7f80 <<< 256) ||| (0x1c0e070 <<< 192) ||| (0x381c0e0703808040 <<< 128) ||| (0x20100804020100ff <<< 64)), ((0x1fe007f800140a05 <<< 192) ||| (0x28140a050288140 <<< 128) ||| (0xa05028140a0502ff <<< 64) ||| 0x1fe), ((0x7f80 <<< 256) ||| (0x3fc422110 <<< 192) ||| (0x8844221108842814 <<< 128) ||| (0xa05028140a05000 <<< 64) ||| 0x3fc00ff0000000), ((0xff0000 <<< 256) ||| (0xff00000884422 <<< 192) ||| (0x1108844221104221 <<< 128) ||| (0x1088442211088400 <<< 64) ||| 0x7f8000000003fc00), ((0x1fe00003f <<< 256) ||| (0xc000000001209048 <<< 192) ||| (0x241209048240140a <<< 128) ||| (0x5028140a0502800 <<< 64) ||| 0x1fe007f80000)]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 0
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := AA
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
    have : Std.Symm (fun a b : PrevFour.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PrevFour.X.s e)) hpb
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
def inputs : List ℕ := rawP.map (· &&& mz 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_1 : Imp [] 1 7 :=
  imp_okE (e := (1,7)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_2 : Imp [] 2 7 :=
  imp_okE (e := (2,7)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_4 : Imp [] 4 7 :=
  imp_okE (e := (4,7)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_8 : Imp [] 8 7 :=
  imp_okE (e := (8,7)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_16 : Imp [] 16 7 :=
  imp_okE (e := (16,7)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_32 : Imp [] 32 6 :=
  imp_okE (e := (32,6)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_64 : Imp [] 64 8 :=
  imp_okE (e := (64,8)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma proj_128 : Imp [] 128 8 :=
  imp_okE (e := (128,8)) (E := []) (Q := []) (Or.inl rfl) (by decide +kernel) (by simp)
def projections : List (ℕ × ℕ) := [(1, 7), (2, 7), (4, 7), (8, 7), (16, 7), (32, 6), (64, 8), (128, 8)]
lemma projection_bounds : ∀ e ∈ projections, Imp [] e.1 e.2 := by
  intro e he
  simp only [projections, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proj_1
  · exact proj_2
  · exact proj_4
  · exact proj_8
  · exact proj_16
  · exact proj_32
  · exact proj_64
  · exact proj_128
theorem flr_0 : okS projections 0 9 (0, word10, 0) = true := by decide +kernel
theorem flr_1 : okS projections 0 9 (0, word11, 0) = true := by decide +kernel
theorem flr_2 : okS projections 0 9 (0, word12, 1) = true := by decide +kernel
theorem flr_3 : okS projections 0 9 (1, word13, 0) = true := by decide +kernel
theorem flr_4 : okS projections 0 9 (1, 0x4000, 0) = true := by decide +kernel
theorem flr_5 : okS projections 0 9 (1, 0x10000, 0) = true := by decide +kernel
theorem flr_6 : okS projections 0 9 (1, 0x40000, 0) = true := by decide +kernel
theorem flr_7 : okS projections 0 9 (1, 0x10000000000, 0) = true := by decide +kernel
theorem flr_8 : okS projections 0 9 (1, 0x4000000000000, 0) = true := by decide +kernel
theorem flr_9 : okS projections 0 9 (1, 0x400000000000000000, 0) = true := by decide +kernel
theorem flr_10 : okS projections 0 9 (1, word14, 0) = true := by decide +kernel
theorem flr_11 : okS projections 0 9 (1, word15, 0) = true := by decide +kernel
theorem flr_12 : okS projections 0 9 (1, word16, 0) = true := by decide +kernel
theorem flr_13 : okS projections 0 9 (1, word17, 0) = true := by decide +kernel
theorem flr_14 : okS projections 0 9 (1, word18, 0) = true := by decide +kernel
theorem flr_15 : okS projections 0 9 (1, word19, 0) = true := by decide +kernel
theorem flr_16 : okS projections 0 9 (1, word20, 0) = true := by decide +kernel
theorem flr_17 : okS projections 0 9 (1, word21, 0) = true := by decide +kernel
theorem flr_18 : okS projections 0 9 (1, word22, 0) = true := by decide +kernel
theorem flr_19 : okS projections 0 9 (1, word23, 0) = true := by decide +kernel
theorem flr_20 : okS projections 0 9 (1, word24, 0) = true := by decide +kernel
theorem flr_21 : okS projections 0 9 (1, word25, 0) = true := by decide +kernel
theorem flr_22 : okS projections 0 9 (1, word26, 0) = true := by decide +kernel
theorem flr_23 : okS projections 0 9 (1, word27, 0) = true := by decide +kernel
theorem flr_24 : okS projections 0 9 (1, word28, 0) = true := by decide +kernel
theorem flr_25 : okS projections 0 9 (1, word29, 0) = true := by decide +kernel
theorem flr_26 : okS projections 0 9 (1, word30, 0) = true := by decide +kernel
theorem flr_27 : okS projections 0 9 (1, word31, 0) = true := by decide +kernel
theorem flr_28 : okS projections 0 9 (1, word32, 0) = true := by decide +kernel
theorem flr_29 : okS projections 0 9 (1, word33, 1) = true := by decide +kernel
theorem flr_30 : okS projections 0 9 (2, word10, 0) = true := by decide +kernel
theorem flr_31 : okS projections 0 9 (2, word11, 0) = true := by decide +kernel
theorem flr_32 : okS projections 0 9 (2, word12, 1) = true := by decide +kernel
theorem flr_33 : okS projections 0 9 (3, word10, 0) = true := by decide +kernel
theorem flr_34 : okS projections 0 9 (3, word11, 0) = true := by decide +kernel
theorem flr_35 : okS projections 0 9 (3, word12, 1) = true := by decide +kernel
theorem flr_36 : okS projections 0 9 (4, word10, 0) = true := by decide +kernel
theorem flr_37 : okS projections 0 9 (4, word11, 0) = true := by decide +kernel
theorem flr_38 : okS projections 0 9 (4, word12, 1) = true := by decide +kernel
theorem flr_39 : okS projections 0 9 (5, word10, 0) = true := by decide +kernel
theorem flr_40 : okS projections 0 9 (5, word11, 0) = true := by decide +kernel
theorem flr_41 : okS projections 0 9 (5, word12, 1) = true := by decide +kernel
theorem flr_42 : okS projections 0 9 (6, word10, 0) = true := by decide +kernel
theorem flr_43 : okS projections 0 9 (6, word11, 0) = true := by decide +kernel
theorem flr_44 : okS projections 0 9 (6, word12, 1) = true := by decide +kernel
theorem flr_45 : okS projections 0 9 (7, word10, 0) = true := by decide +kernel
theorem flr_46 : okS projections 0 9 (7, word11, 0) = true := by decide +kernel
theorem flr_47 : okS projections 0 9 (7, word12, 1) = true := by decide +kernel
theorem flr_48 : okS projections 0 9 (8, word10, 0) = true := by decide +kernel
theorem flr_49 : okS projections 0 9 (8, word11, 0) = true := by decide +kernel
theorem flr_50 : okS projections 0 9 (8, word12, 1) = true := by decide +kernel
theorem flr_51 : okS projections 0 9 (9, word10, 0) = true := by decide +kernel
theorem flr_52 : okS projections 0 9 (9, word11, 0) = true := by decide +kernel
theorem flr_53 : okS projections 0 9 (9, word12, 1) = true := by decide +kernel
lemma flr_c0 : ([(0, word10, 0), (0, word11, 0), (0, word12, 1), (1, word13, 0), (1, 0x4000, 0), (1, 0x10000, 0), (1, 0x40000, 0), (1, 0x10000000000, 0)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_0, flr_1, flr_2, flr_3, flr_4, flr_5, flr_6, flr_7]
lemma flr_c1 : ([(1, 0x4000000000000, 0), (1, 0x400000000000000000, 0), (1, word14, 0), (1, word15, 0), (1, word16, 0), (1, word17, 0), (1, word18, 0), (1, word19, 0)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_8, flr_9, flr_10, flr_11, flr_12, flr_13, flr_14, flr_15]
lemma flr_c2 : ([(1, word20, 0), (1, word21, 0), (1, word22, 0), (1, word23, 0), (1, word24, 0), (1, word25, 0), (1, word26, 0), (1, word27, 0)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_16, flr_17, flr_18, flr_19, flr_20, flr_21, flr_22, flr_23]
lemma flr_c3 : ([(1, word28, 0), (1, word29, 0), (1, word30, 0), (1, word31, 0), (1, word32, 0), (1, word33, 1), (2, word10, 0), (2, word11, 0)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_24, flr_25, flr_26, flr_27, flr_28, flr_29, flr_30, flr_31]
lemma flr_c4 : ([(2, word12, 1), (3, word10, 0), (3, word11, 0), (3, word12, 1), (4, word10, 0), (4, word11, 0), (4, word12, 1), (5, word10, 0)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_32, flr_33, flr_34, flr_35, flr_36, flr_37, flr_38, flr_39]
lemma flr_c5 : ([(5, word11, 0), (5, word12, 1), (6, word10, 0), (6, word11, 0), (6, word12, 1), (7, word10, 0), (7, word11, 0), (7, word12, 1)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_40, flr_41, flr_42, flr_43, flr_44, flr_45, flr_46, flr_47]
lemma flr_c6 : ([(8, word10, 0), (8, word11, 0), (8, word12, 1), (9, word10, 0), (9, word11, 0), (9, word12, 1)] : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_self, flr_48, flr_49, flr_50, flr_51, flr_52, flr_53]
lemma flr_all : (([(0, word10, 0), (0, word11, 0), (0, word12, 1), (1, word13, 0), (1, 0x4000, 0), (1, 0x10000, 0), (1, 0x40000, 0), (1, 0x10000000000, 0)] ++ ([(1, 0x4000000000000, 0), (1, 0x400000000000000000, 0), (1, word14, 0), (1, word15, 0), (1, word16, 0), (1, word17, 0), (1, word18, 0), (1, word19, 0)] ++ ([(1, word20, 0), (1, word21, 0), (1, word22, 0), (1, word23, 0), (1, word24, 0), (1, word25, 0), (1, word26, 0), (1, word27, 0)] ++ ([(1, word28, 0), (1, word29, 0), (1, word30, 0), (1, word31, 0), (1, word32, 0), (1, word33, 1), (2, word10, 0), (2, word11, 0)] ++ ([(2, word12, 1), (3, word10, 0), (3, word11, 0), (3, word12, 1), (4, word10, 0), (4, word11, 0), (4, word12, 1), (5, word10, 0)] ++ ([(5, word11, 0), (5, word12, 1), (6, word10, 0), (6, word11, 0), (6, word12, 1), (7, word10, 0), (7, word11, 0), (7, word12, 1)] ++ [(8, word10, 0), (8, word11, 0), (8, word12, 1), (9, word10, 0), (9, word11, 0), (9, word12, 1)])))))) : List (ℕ × ℕ × ℕ)).all (okS projections 0 9) = true := (appS flr_c0 (appS flr_c1 (appS flr_c2 (appS flr_c3 (appS flr_c4 (appS flr_c5 flr_c6))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floor : Imp [] 0 10 :=
  imp_run ([(0, word10, 0), (0, word11, 0), (0, word12, 1), (1, word13, 0), (1, 0x4000, 0), (1, 0x10000, 0), (1, 0x40000, 0), (1, 0x10000000000, 0)] ++ ([(1, 0x4000000000000, 0), (1, 0x400000000000000000, 0), (1, word14, 0), (1, word15, 0), (1, word16, 0), (1, word17, 0), (1, word18, 0), (1, word19, 0)] ++ ([(1, word20, 0), (1, word21, 0), (1, word22, 0), (1, word23, 0), (1, word24, 0), (1, word25, 0), (1, word26, 0), (1, word27, 0)] ++ ([(1, word28, 0), (1, word29, 0), (1, word30, 0), (1, word31, 0), (1, word32, 0), (1, word33, 1), (2, word10, 0), (2, word11, 0)] ++ ([(2, word12, 1), (3, word10, 0), (3, word11, 0), (3, word12, 1), (4, word10, 0), (4, word11, 0), (4, word12, 1), (5, word10, 0)] ++ ([(5, word11, 0), (5, word12, 1), (6, word10, 0), (6, word11, 0), (6, word12, 1), (7, word10, 0), (7, word11, 0), (7, word12, 1)] ++ [(8, word10, 0), (8, word11, 0), (8, word12, 1), (9, word10, 0), (9, word11, 0), (9, word12, 1)])))))) projection_bounds (by decide +kernel) flr_all

end PrevFour

namespace Ordered

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def nP : ℕ := 150
def fullM : ℕ := 2 ^ nP - 1
def allM : ℕ := 2 ^ (nP + nP) - 1

def sp0 (x : ℕ) : ℕ := Nat.land (Nat.land x fullM) (Nat.xor (Nat.shiftRight x nP) fullM)
def sp1 (x : ℕ) : ℕ := Nat.xor (Nat.land x fullM) (Nat.shiftRight x nP)
def sp (d : Bool) (x : ℕ) : ℕ := Bool.rec (sp0 x) (sp1 x) d

def negN (x : ℕ) : ℕ := Nat.xor x allM
def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]

def memN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Bool.rec (memN x ys) true (Nat.beq x y)

def cutN (d : Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.lor (sp d w) (cutN d ws)

def cutFull (d : Bool) (ws : List ℕ) : Bool := Nat.beq (cutN d ws) fullM

def isGoal : List ℕ → Bool
  | [x] => Nat.beq x fullM
  | _ => false

def isProper (z : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq z allM)) false (Nat.beq z 0)

def revK {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: l, acc => revK l (a :: acc)

def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

def candPair (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN z fun z =>
    Bool.rec t0
      (Bool.rec
        (Bool.rec t0
          (Bool.rec
            (let sz := sp d z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                let sa := sp d a
                let sb := sp d b
                let t2 := Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 sa) fullM)
                let t3 := Bool.rec t2 ((e1, z :: b :: rest) :: t2) (Nat.beq (Nat.lor c0 sb) fullM)
                Bool.rec
                  (Bool.rec t3 ((Nat.pred e1, z :: a :: b :: rest) :: t3)
                    (Nat.beq (Nat.lor (Nat.lor c0 sa) sb) fullM))
                  t3 (Nat.beq e1 0))
               t1 (Nat.beq e 0))
            t0 (memN z ws))
          (isProper z))
        t0 (Nat.beq z 0))
      (Nat.ble thr z)

def emitPair (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a b : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  candPair d e thr ws a b base rest (Nat.land a b) (candPair d e thr ws a b base rest (Nat.lor a b) tail)

def innerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | b :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d post)
    emitPair d e thr ws a b base rest
      (innerK d e thr ws a post (Nat.lor acc (sp d b)) (b :: pre) tail)

def outerK (d : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    innerK d e thr ws a post acc pre
      (outerK d e thr ws post (Nat.lor acc (sp d a)) (a :: pre) tail)

def emitUn (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) (a : ℕ) (base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  forceN (negN a) fun z =>
    Bool.rec tail
      (Bool.rec
        (Bool.rec tail
          (Bool.rec
            (let sz := sp d' z
             let c0 := Nat.lor sz base
             let t1 := Bool.rec tail ((e, z :: rest) :: tail) (Nat.beq c0 fullM)
             Bool.rec
               (let e1 := Nat.pred e
                Bool.rec t1 ((e1, z :: a :: rest) :: t1) (Nat.beq (Nat.lor c0 (sp d' a)) fullM))
               t1 (Nat.beq e 0))
            tail (memN z ws))
          (isProper z))
        tail (Nat.beq z 0))
      (Nat.ble thr z)

def unaryK (d' : Bool) (e : ℕ) (thr : ℕ) (ws : List ℕ) :
    List ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], _, _, tail => tail
  | a :: post, acc, pre, tail =>
    let rest := revK pre post
    let base := Nat.lor acc (cutN d' post)
    emitUn d' e thr ws a base rest
      (unaryK d' e thr ws post (Nat.lor acc (sp d' a)) (a :: pre) tail)

def kidsBin (d : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    innerK d e 0 (h :: tl) h tl 0 [] (outerK d e h (h :: tl) tl (sp d h) [h] [])

def kidsBinRoot (d : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  outerK d e 0 ws ws 0 [] []

def kidsUn (d' : Bool) (e : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | h :: tl =>
    emitUn d' e 0 (h :: tl) h (cutN d' tl) tl
      (unaryK d' e h (h :: tl) tl (sp d' h) [h] [])

def kidsUnRoot (d' : Bool) (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  unaryK d' e 0 ws ws 0 [] []

def anyK (f : ℕ → List ℕ → Bool) : List (ℕ × List ℕ) → Bool
  | [] => false
  | d :: ds => Bool.rec (anyK f ds) true (f d.1 d.2)

def node : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    Bool.rec
      (let hasNot := Nat.ble 1 t
       let binRes := anyK (node k t) (kidsBin hasNot e ws)
       Bool.rec binRes
         (Bool.rec (anyK (node k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
         hasNot)
      true (isGoal ws)

def root (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (node k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (node k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)

theorem bounded_fullM : Nat.land fullM allM = fullM := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((2 ^ nP - 1) &&& (2 ^ (nP + nP) - 1)).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : i < nP
  · have h2 : i < nP + nP := by omega
    simp [h, h2]
  · simp [h]

def Bounded (x : ℕ) : Prop := Nat.land x allM = x

theorem bounded_testBit_ge {x i : ℕ} (hb : Bounded x) (hi : nP + nP ≤ i) : x.testBit i = false := by
  have h := congrArg (fun n => n.testBit i) hb
  change (x &&& (2 ^ (nP + nP) - 1)).testBit i = x.testBit i at h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
  have hlt : ¬ (i < nP + nP) := by omega
  simp [hlt] at h
  exact h

theorem bounded_zero : Bounded 0 := by simp [Bounded]
theorem bounded_allM : Bounded allM := by simp [Bounded]

theorem bounded_and {a b : ℕ} (ha : Bounded a) : Bounded (Nat.land a b) := by
  unfold Bounded at ha ⊢
  change a &&& allM = a at ha
  change (a &&& b) &&& allM = a &&& b
  rw [Nat.and_comm a b, Nat.and_assoc, ha, Nat.and_comm]

theorem bounded_or {a b : ℕ} (ha : Bounded a) (hb : Bounded b) : Bounded (Nat.lor a b) := by
  unfold Bounded at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  have h2 := congrArg (fun n => n.testBit i) hb
  change ((a ||| b) &&& allM).testBit i = (a ||| b).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  change (b &&& allM).testBit i = b.testBit i at h2
  rw [Nat.testBit_and, Nat.testBit_or]
  rw [Nat.testBit_and] at h1 h2
  cases hA : allM.testBit i <;> rw [hA] at h1 h2 <;> simp_all

theorem bounded_negN {a : ℕ} (ha : Bounded a) : Bounded (negN a) := by
  unfold Bounded at ha ⊢
  unfold negN
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun n => n.testBit i) ha
  change ((a ^^^ allM) &&& allM).testBit i = (a ^^^ allM).testBit i
  change (a &&& allM).testBit i = a.testBit i at h1
  rw [Nat.testBit_and, Nat.testBit_xor]
  rw [Nat.testBit_and] at h1
  cases hA : allM.testBit i <;> rw [hA] at h1 <;> simp_all

theorem allM_and_of {x : ℕ} (hx : Bounded x) : Nat.land allM x = x := by
  change allM &&& x = x; rw [Nat.and_comm]; exact hx

theorem and_allM_of {x : ℕ} (hx : Bounded x) : Nat.land x allM = x := hx

theorem allM_or_of {x : ℕ} (hx : Bounded x) : Nat.lor allM x = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun n => n.testBit i) hx
  change (allM ||| x).testBit i = allM.testBit i
  change (x &&& allM).testBit i = x.testBit i at h
  rw [Nat.testBit_or]; rw [Nat.testBit_and] at h
  cases hA : allM.testBit i <;> rw [hA] at h <;> simp_all

theorem or_allM_of {x : ℕ} (hx : Bounded x) : Nat.lor x allM = allM := by
  change x ||| allM = allM; rw [Nat.or_comm]; exact allM_or_of hx

theorem negN_zero : negN 0 = allM := by simp [negN]
theorem negN_allM : negN allM = 0 := by simp [negN]

theorem isProper_of {z : ℕ} (h0 : z ≠ 0) (h1 : z ≠ allM) : isProper z = true := by
  unfold isProper
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h0
  have b1 : Nat.beq z allM = false := by
    cases h : Nat.beq z allM
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h1
  rw [b0, b1]

theorem bRec_eq {α : Type} (f t : α) (c : Bool) : Bool.rec f t c = if c = true then t else f := by
  cases c <;> rfl

theorem sp0_bit (x i : ℕ) : (sp0 x).testBit i = (decide (i < nP) && x.testBit i && !x.testBit (nP + i)) := by
  change ((x &&& (2 ^ nP - 1)) &&& ((x >>> nP) ^^^ (2 ^ nP - 1))).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  cases decide (i < nP) <;> cases x.testBit i <;> cases x.testBit (nP + i) <;> rfl

theorem sp1_bit {x : ℕ} (hx : Bounded x) (i : ℕ) :
    (sp1 x).testBit i = (decide (i < nP) && (x.testBit i != x.testBit (nP + i))) := by
  change ((x &&& (2 ^ nP - 1)) ^^^ (x >>> nP)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : i < nP
  · simp [hi]
  · have hge : x.testBit (nP + i) = false := bounded_testBit_ge hx (by omega)
    simp [hi, hge]

theorem sp_bit {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : i < nP) :
    (sp d x).testBit i = (if d = true then (x.testBit i != x.testBit (nP + i)) else (x.testBit i && !x.testBit (nP + i))) := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]

theorem sp_bit_ge {x : ℕ} (hx : Bounded x) (d : Bool) (i : ℕ) (hi : ¬ (i < nP)) :
    (sp d x).testBit i = false := by
  cases d
  · simp [sp, sp0_bit, hi]
  · simp [sp, sp1_bit hx, hi]

theorem ops_sep (d : Bool) (i : ℕ) (hi : i < nP) (a b z : ℕ) (ha : Bounded a) (hb : Bounded b)
    (hz : z ∈ opsN a b) (h : (sp d z).testBit i = true) :
    (sp d a).testBit i = true ∨ (sp d b).testBit i = true := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · have hzB : Bounded (Nat.land a b) := bounded_and ha
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a &&& b).testBit i != (a &&& b).testBit (nP + i)
      else (a &&& b).testBit i && !(a &&& b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_and, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_and, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
  · have hzB : Bounded (Nat.lor a b) := bounded_or ha hb
    rw [sp_bit hzB d i hi] at h
    rw [sp_bit ha d i hi, sp_bit hb d i hi]
    change (if d = true then (a ||| b).testBit i != (a ||| b).testBit (nP + i)
      else (a ||| b).testBit i && !(a ||| b).testBit (nP + i)) = true at h
    cases d
    · simp only [Nat.testBit_or, Bool.false_eq_true, ite_false] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
    · simp only [Nat.testBit_or, ite_true] at h ⊢
      cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all

theorem un_sep (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' (negN a)).testBit i = true) : (sp true a).testBit i = true := by
  have hzB : Bounded (negN a) := bounded_negN ha
  rw [sp_bit hzB d' i hi] at h
  rw [sp_bit ha true i hi]
  have hn1 : (negN a).testBit i = !a.testBit i := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : i < nP + nP := by omega
    simp [this]
  have hn2 : (negN a).testBit (nP + i) = !a.testBit (nP + i) := by
    change (a ^^^ (2 ^ (nP + nP) - 1)).testBit (nP + i) = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have : nP + i < nP + nP := by omega
    simp [this]
  rw [hn1, hn2] at h
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all

theorem sp_weaken (d' : Bool) (i : ℕ) (hi : i < nP) (a : ℕ) (ha : Bounded a)
    (h : (sp d' a).testBit i = true) : (sp true a).testBit i = true := by
  rw [sp_bit ha d' i hi] at h
  rw [sp_bit ha true i hi]
  cases d' <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;> simp_all

theorem cutN_bit (d : Bool) (l : List ℕ) (i : ℕ) :
    (cutN d l).testBit i = true ↔ ∃ w ∈ l, (sp d w).testBit i = true := by
  induction l with
  | nil => simp [show cutN d [] = 0 from rfl]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem cutN_ge (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w) (i : ℕ) (hi : ¬ (i < nP)) :
    (cutN d l).testBit i = false := by
  induction l with
  | nil => simp [cutN]
  | cons w ws ih =>
    change (sp d w ||| cutN d ws).testBit i = false
    rw [Nat.testBit_or, sp_bit_ge (hl w (by simp)) d i hi, ih (fun x hx => hl x (by simp [hx]))]; rfl

theorem cutFull_of (d : Bool) (l : List ℕ) (hl : ∀ w ∈ l, Bounded w)
    (h : ∀ i < nP, ∃ w ∈ l, (sp d w).testBit i = true) : cutFull d l = true := by
  unfold cutFull; rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  change (cutN d l).testBit i = (2 ^ nP - 1).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi, (cutN_bit d l i).mpr (h i hi)]
  · simp [hi, cutN_ge d l hl i hi]

theorem memN_false (x : ℕ) : ∀ l : List ℕ, x ∉ l → memN x l = false
  | [], _ => rfl
  | y :: ys, h => by
    change Bool.rec (memN x ys) true (Nat.beq x y) = false
    have hne : Nat.beq x y = false := by
      cases hb : Nat.beq x y
      · rfl
      · exact absurd (List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true hb))) h
    rw [hne]; exact memN_false x ys (fun hm => h (List.mem_cons_of_mem _ hm))

theorem revK_eq {α : Type} : ∀ l acc : List α, revK l acc = l.reverse ++ acc
  | [], acc => rfl
  | a :: l, acc => by change revK l (a :: acc) = _; rw [revK_eq l (a :: acc)]; simp

theorem opsN_comm (a b z : ℕ) (h : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inl (Nat.and_comm a b)
  · exact Or.inr (Nat.or_comm a b)

theorem forceN_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceN x f = f x := by
  cases x <;> rfl

def accOK (d : Bool) (acc : ℕ) (pre : List ℕ) : Prop := acc = cutN d pre

theorem accOK_nil (d : Bool) : accOK d 0 [] := rfl

theorem accOK_cons {d : Bool} {acc : ℕ} {pre : List ℕ} (h : accOK d acc pre) (x : ℕ) :
    accOK d (Nat.lor acc (sp d x)) (x :: pre) := by
  unfold accOK at h ⊢; rw [h]; change cutN d pre ||| sp d x = sp d x ||| cutN d pre
  exact Nat.or_comm _ _

def goodKidBin (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat - ky.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat

def goodKidUn (e z x : ℕ) (ws : List ℕ) (kx : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ,
    c = (e - kx.toNat, z :: kept) ∧
    kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) ∧
    kept.length + 1 = ws.length + kx.toNat

theorem goodKidBin_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKidBin e z y x ws ky kx c) : goodKidBin e z x y ws kx ky c := by
  obtain ⟨kept, hc, hnd, hmem, hlen⟩ := h
  refine ⟨kept, ?_, hnd, fun v => ?_, by omega⟩
  · rw [hc]; congr 1; omega
  · rw [hmem]; tauto

theorem candPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (z : ℕ) (t0 : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (ht : c ∈ t0) :
    c ∈ candPair d e thr ws a b base rest z t0 := by
  unfold candPair; rw [forceN_eq]
  cases Nat.ble thr z; · exact ht
  cases Nat.beq z 0; swap; · exact ht
  cases isProper z; · exact ht
  cases memN z ws; swap; · exact ht
  dsimp only
  set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
  have m1 : c ∈ t1 := by
    dsimp only [t1]
    cases Nat.beq (Nat.lor (sp d z) base) fullM; exact ht; exact List.mem_cons_of_mem _ ht
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
  have m2 : c ∈ t2 := by
    dsimp only [t2]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1
  set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
  have m3 : c ∈ t3 := by
    dsimp only [t3]
    cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact m2; exact List.mem_cons_of_mem _ m2
  cases Nat.beq (Nat.pred e) 0; swap; · exact m3
  cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact m3; exact List.mem_cons_of_mem _ m3

theorem emitPair_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitPair d e thr ws a b base rest tail :=
  candPair_mono _ _ _ _ _ _ _ _ _ _ (candPair_mono _ _ _ _ _ _ _ _ _ _ hc)

theorem emitPair_hit (d : Bool) (e thr : ℕ) (ws : List ℕ) (a b z : ℕ) (rest : List ℕ)
    (ka kb : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN a b) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: b :: rest).Perm ws)
    (hbase : base = cutN d rest) (slack : ka.toNat + kb.toNat ≤ e)
    (cut : ∀ i < nP, (sp d z).testBit i = true ∨ (cutN d rest).testBit i = true ∨
      (ka = true ∧ (sp d a).testBit i = true) ∨ (kb = true ∧ (sp d b).testBit i = true)) :
    ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ emitPair d e thr ws a b base rest tail := by
  have habr : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have hab : a ≠ b := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have haR : a ∉ rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
  have hbR : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
  have hlen : rest.length + 2 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a ∧ v ≠ b := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv), fun e => hbR (e ▸ hv)⟩
    · rintro ⟨hv, h1, h2⟩
      have := hperm.mem_iff.mpr hv; simp [h1, h2] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hbB : Bounded b := hwB b (hperm.subset (by simp))
  have hble : Nat.ble thr z = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq z 0 = false := by
    cases hb : Nat.beq z 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper z = true := isProper_of hprop.1 hprop.2
  have hmemf : memN z ws = false := memN_false z ws hfresh
  have hitCand : ∀ t0 : List (ℕ × List ℕ),
      ∃ c, goodKidBin e z a b ws ka kb c ∧ c ∈ candPair d e thr ws a b base rest z t0 := by
    intro t0
    unfold candPair
    rw [forceN_eq, hble, hz0, hpr, hmemf]
    dsimp only
    have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
        Nat.beq x fullM = true := by
      intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
      change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < nP
      · simp [hi, ht i hi]
      · simp [hi, hf i hi]
    have hspz_ge : ∀ i, ¬ (i < nP) → (sp d z).testBit i = false := fun i hi => sp_bit_ge hzB d i hi
    have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d rest hrB i hi
    have hspa_ge : ∀ i, ¬ (i < nP) → (sp d a).testBit i = false := fun i hi => sp_bit_ge haB d i hi
    have hspb_ge : ∀ i, ¬ (i < nP) → (sp d b).testBit i = false := fun i hi => sp_bit_ge hbB d i hi
    cases ka <;> cases kb
    · have hfull : Nat.beq (Nat.lor (sp d z) base) fullM = true := mkEq _ (fun i hi => by
        change (sp d z ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · cases h
        · cases h) (fun i hi => by
        change (sp d z ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
      refine ⟨(e, z :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
      set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
      have hm1 : (e, z :: rest) ∈ t1 := by dsimp only [t1]; rw [hfull]; exact List.mem_cons_self
      cases Nat.beq e 0; swap; · exact hm1
      dsimp only
      set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
      have hm2 : (e, z :: rest) ∈ t2 := by
        dsimp only [t2]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
      set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
      have hm3 : (e, z :: rest) ∈ t3 := by
        dsimp only [t3]
        cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
      cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
      cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · cases h
        · exact Or.inr h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: b :: rest), ⟨b :: rest, by simp, List.nodup_cons.mpr ⟨hbR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: b :: rest) ∈ t3 := by dsimp only [t3]; rw [hfull]; exact List.mem_cons_self
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM = true := mkEq _ (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · cases h) (fun i hi => by
        change ((sp d z ||| base) ||| sp d a).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
      rw [he0]; dsimp only
      refine ⟨(Nat.pred e, z :: a :: rest), ⟨a :: rest, by simp, List.nodup_cons.mpr ⟨haR, hrnd⟩, fun v => ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, hmemR]; tauto
      · set t1 : List (ℕ × List ℕ) := Bool.rec t0 ((e, z :: rest) :: t0) (Nat.beq (Nat.lor (sp d z) base) fullM)
        set t2 : List (ℕ × List ℕ) := Bool.rec t1 ((Nat.pred e, z :: a :: rest) :: t1) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d a)) fullM)
        have hm2 : (Nat.pred e, z :: a :: rest) ∈ t2 := by dsimp only [t2]; rw [hfull]; exact List.mem_cons_self
        set t3 : List (ℕ × List ℕ) := Bool.rec t2 ((Nat.pred e, z :: b :: rest) :: t2) (Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM)
        have hm3 : (Nat.pred e, z :: a :: rest) ∈ t3 := by
          dsimp only [t3]
          cases Nat.beq (Nat.lor (Nat.lor (sp d z) base) (sp d b)) fullM; exact hm2; exact List.mem_cons_of_mem _ hm2
        cases Nat.beq (Nat.pred e) 0; swap; · exact hm3
        cases Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM; exact hm3; exact List.mem_cons_of_mem _ hm3
    · have he0 : Nat.beq e 0 = false := by
        cases hb : Nat.beq e 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
      have he1 : Nat.beq (Nat.pred e) 0 = false := by
        cases hb : Nat.beq (Nat.pred e) 0
        · rfl
        · have := Nat.eq_of_beq_eq_true hb; simp [Nat.pred_eq_sub_one] at this slack; omega
      have hfull : Nat.beq (Nat.lor (Nat.lor (Nat.lor (sp d z) base) (sp d a)) (sp d b)) fullM = true := mkEq _ (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = true
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, hbase]
        rcases cut i hi with h | h | ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h) (fun i hi => by
        change (((sp d z ||| base) ||| sp d a) ||| sp d b).testBit i = false
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi, hspb_ge i hi]; rfl)
      rw [he0]; dsimp only; rw [he1, hfull]
      refine ⟨(Nat.pred (Nat.pred e), z :: a :: b :: rest), ⟨a :: b :: rest, by simp, habr, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
      simp only [List.mem_cons, hmemR]; tauto
  unfold emitPair
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hitCand _
  · obtain ⟨c, hgood, hmem⟩ := hitCand tail
    exact ⟨c, hgood, candPair_mono _ _ _ _ _ _ _ _ _ _ hmem⟩

theorem innerK_mono (d : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) :
    ∀ (post : List ℕ) (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ},
      c ∈ tail → c ∈ innerK d e thr ws a post acc pre tail
  | [], _, _, _, _, hc => hc
  | b :: post, acc, pre, tail, _, hc =>
    emitPair_mono d e thr ws a b _ _ _ (innerK_mono d e thr ws a post _ _ tail hc)

theorem cutN_revK (d : Bool) (pre post : List ℕ) :
    Nat.lor (cutN d pre) (cutN d post) = cutN d (revK pre post) := by
  rw [revK_eq]; apply Nat.eq_of_testBit_eq; intro i
  change (cutN d pre ||| cutN d post).testBit i = (cutN d (pre.reverse ++ post)).testBit i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, cutN_bit, cutN_bit, cutN_bit]
  simp only [List.mem_append, List.mem_reverse]; constructor
  · rintro (⟨w, hw, hb⟩ | ⟨w, hw, hb⟩)
    · exact ⟨w, Or.inl hw, hb⟩
    · exact ⟨w, Or.inr hw, hb⟩
  · rintro ⟨w, hw | hw, hb⟩
    · exact Or.inl ⟨w, hw, hb⟩
    · exact Or.inr ⟨w, hw, hb⟩

theorem innerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hy : y ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (x :: (pre ++ post)).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws x post acc pre tail := by
  induction post with
  | nil => simp at hy
  | cons b rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧
      c ∈ emitPair d e thr ws x b (Nat.lor acc (cutN d rest)) (revK pre rest)
        (innerK d e thr ws x rest (Nat.lor acc (sp d b)) (b :: pre) tail)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hp : (x :: y :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (y :: (pre ++ rest)).Perm (pre ++ y :: rest) := List.perm_middle.symm
        exact ((p1.cons y).trans p2).cons x |>.trans hperm
      have hbase : Nat.lor acc (cutN d rest) = cutN d (revK pre rest) := by rw [hacc]; exact cutN_revK d pre rest
      have habr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
      have hyR : y ∉ revK pre rest := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv), fun e => hyR (e ▸ hv)⟩
        · rintro ⟨hv, h1, h2⟩; have := hp.mem_iff.mpr hv; simp [h1, h2] at this; exact this
      let kList : List ℕ :=
        (if kx = true then [x] else []) ++ (if ky = true then [y] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> cases ky <;> simp <;> tauto
      refine emitPair_hit d e thr ws x y z (revK pre rest) kx ky _ hwB hzB hz hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx, hny⟩ | ⟨rfl, hkx⟩ | ⟨rfl, hky⟩
        · exact Or.inr (Or.inl ((cutN_bit d _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx, hny⟩, hb⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hkx, hb⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hky, hb⟩))
    · have hp : (x :: ((b :: pre) ++ rest)).Perm ws :=
        (List.perm_middle.symm.cons x).trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hy' (Nat.lor acc (sp d b)) (b :: pre) tail hp (accOK_cons hacc b) slack cut
      exact ⟨c, hgood, emitPair_mono d e thr ws x b _ _ _ hmem⟩

theorem outerK_hit (d : Bool) (e thr x y z : ℕ) (ws : List ℕ) (post : List ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) (hy : y ∈ post) (hne : x ≠ y) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ outerK d e thr ws post acc pre tail := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro h kept hk; exact h kept (fun v => by rw [hk]; tauto)
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ innerK d e thr ws a rest acc pre
      (outerK d e thr ws rest (Nat.lor acc (sp d a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      have hp : (x :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
      exact innerK_hit d e thr x y z ws rest kx ky hwB hzB hz hthr hprop hfresh hnd hy' acc pre _ hp hacc slack cut
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hp : (y :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := innerK_hit d e thr y x z ws rest ky kx hwB hzB (opsN_comm x y z hz)
          hthr hprop hfresh hnd hx' acc pre _ hp hacc (by omega) (cut_swap cut)
        exact ⟨c, goodKidBin_swap hgood, hmem⟩
      · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := ih hx' hy' (Nat.lor acc (sp d a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
        exact ⟨c, hgood, innerK_mono d e thr ws a _ _ _ _ hmem⟩

theorem kidsBin_hit (d : Bool) (e h : ℕ) (tl : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u) (hzB : Bounded z)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl) (hy : y ∈ h :: tl) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hord : x = h ∨ y = h ∨ h ≤ z) (hfresh : z ∉ h :: tl)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y (h :: tl) kx ky c ∧ c ∈ kidsBin d e (h :: tl) := by
  have cut_swap :
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) := by
    intro hc kept hk; exact hc kept (fun v => by rw [hk]; tauto)
  unfold kidsBin
  by_cases exh : x = h
  · subst exh
    have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
    exact innerK_hit d e 0 x y z (x :: tl) tl kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hy' 0 [] _
      (by simp) (accOK_nil d) slack cut
  · by_cases eyh : y = h
    · subst eyh
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
      obtain ⟨c, hgood, hmem⟩ := innerK_hit d e 0 y x z (y :: tl) tl ky kx hwB hzB (opsN_comm x y z hz)
        (Nat.zero_le _) hprop hfresh hnd hx' 0 [] _ (by simp) (accOK_nil d) (by omega) (cut_swap cut)
      exact ⟨c, goodKidBin_swap hgood, hmem⟩
    · have hle : h ≤ z := by rcases hord with r | r | r; exact absurd r exh; exact absurd r eyh; exact r
      have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
      have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left eyh
      have hacc : accOK d (sp d h) [h] := by unfold accOK; change sp d h = sp d h ||| 0; simp
      obtain ⟨c, hgood, hmem⟩ := outerK_hit d e h x y z (h :: tl) tl kx ky hwB hzB hz hle hprop hfresh hnd hx' hy' hne
        (sp d h) [h] [] (by simp) hacc slack cut
      exact ⟨c, hgood, innerK_mono d e 0 (h :: tl) h _ _ _ _ hmem⟩

theorem kidsBinRoot_hit (d : Bool) (e : ℕ) (ws : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hwB : ∀ u ∈ ws, Bounded u) (hzB : Bounded z)
    (hnd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hprop : z ≠ 0 ∧ z ≠ allM) (hfresh : z ∉ ws)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp d w).testBit i = true) :
    ∃ c, goodKidBin e z x y ws kx ky c ∧ c ∈ kidsBinRoot d e ws :=
  outerK_hit d e 0 x y z ws ws kx ky hwB hzB hz (Nat.zero_le _) hprop hfresh hnd hx hy hne
    0 [] [] (by simp) (accOK_nil d) slack cut

theorem emitUn_mono (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a base : ℕ) (rest : List ℕ)
    (tail : List (ℕ × List ℕ)) {c : ℕ × List ℕ} (hc : c ∈ tail) :
    c ∈ emitUn d' e thr ws a base rest tail := by
  unfold emitUn; rw [forceN_eq]
  cases Nat.ble thr (negN a); · exact hc
  cases Nat.beq (negN a) 0; swap; · exact hc
  cases isProper (negN a); · exact hc
  cases memN (negN a) ws; swap; · exact hc
  dsimp only
  have m1 : c ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
    cases Nat.beq (Nat.lor (sp d' (negN a)) base) fullM; exact hc; exact List.mem_cons_of_mem _ hc
  cases Nat.beq e 0; swap; · exact m1
  dsimp only
  cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact m1; exact List.mem_cons_of_mem _ m1

theorem emitUn_hit (d' : Bool) (e thr : ℕ) (ws : List ℕ) (a : ℕ) (rest : List ℕ)
    (ka : Bool) (tail : List (ℕ × List ℕ))
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN a) (hprop : negN a ≠ 0 ∧ negN a ≠ allM) (hfresh : negN a ∉ ws)
    (hnd : ws.Nodup) (hperm : (a :: rest).Perm ws)
    (hbase : base = cutN d' rest) (slack : ka.toNat ≤ e)
    (cut : ∀ i < nP, (sp d' (negN a)).testBit i = true ∨ (cutN d' rest).testBit i = true ∨
      (ka = true ∧ (sp d' a).testBit i = true)) :
    ∃ c, goodKidUn e (negN a) a ws ka c ∧ c ∈ emitUn d' e thr ws a base rest tail := by
  have har : (a :: rest).Nodup := hperm.nodup_iff.mpr hnd
  have haR : a ∉ rest := (List.nodup_cons.mp har).1
  have hrnd : rest.Nodup := (List.nodup_cons.mp har).2
  have hlen : rest.length + 1 = ws.length := by simpa using hperm.length_eq
  have hmemR : ∀ v, v ∈ rest ↔ v ∈ ws ∧ v ≠ a := by
    intro v; constructor
    · intro hv; exact ⟨hperm.subset (by simp [hv]), fun e => haR (e ▸ hv)⟩
    · rintro ⟨hv, h1⟩; have := hperm.mem_iff.mpr hv; simp [h1] at this; exact this
  have hrB : ∀ u ∈ rest, Bounded u := fun u hu => hwB u (hperm.subset (by simp [hu]))
  have haB : Bounded a := hwB a (hperm.subset (by simp))
  have hzB : Bounded (negN a) := bounded_negN haB
  have hble : Nat.ble thr (negN a) = true := Nat.ble_eq_true_of_le hthr
  have hz0 : Nat.beq (negN a) 0 = false := by
    cases hb : Nat.beq (negN a) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hprop.1
  have hpr : isProper (negN a) = true := isProper_of hprop.1 hprop.2
  have hmemf : memN (negN a) ws = false := memN_false (negN a) ws hfresh
  have mkEq : ∀ (x : ℕ), (∀ i < nP, x.testBit i = true) → (∀ i, ¬ (i < nP) → x.testBit i = false) →
      Nat.beq x fullM = true := by
    intro x ht hf; rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
    change x.testBit i = (2 ^ nP - 1).testBit i; rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < nP
    · simp [hi, ht i hi]
    · simp [hi, hf i hi]
  have hspz_ge : ∀ i, ¬ (i < nP) → (sp d' (negN a)).testBit i = false := fun i hi => sp_bit_ge hzB d' i hi
  have hbase_ge : ∀ i, ¬ (i < nP) → base.testBit i = false := fun i hi => hbase ▸ cutN_ge d' rest hrB i hi
  have hspa_ge : ∀ i, ¬ (i < nP) → (sp d' a).testBit i = false := fun i hi => sp_bit_ge haB d' i hi
  unfold emitUn; rw [forceN_eq, hble, hz0, hpr, hmemf]; dsimp only
  cases ka
  · have hfull : Nat.beq (Nat.lor (sp d' (negN a)) base) fullM = true := mkEq _ (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = true; rw [Nat.testBit_or, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · cases h) (fun i hi => by
      change (sp d' (negN a) ||| base).testBit i = false; rw [Nat.testBit_or, hspz_ge i hi, hbase_ge i hi]; rfl)
    refine ⟨(e, negN a :: rest), ⟨rest, by simp, hrnd, fun v => by simp [hmemR], by simp; omega⟩, ?_⟩
    have hm1 : (e, negN a :: rest) ∈ (Bool.rec tail ((e, negN a :: rest) :: tail) (Nat.beq (Nat.lor (sp d' (negN a)) base) fullM) : List (ℕ × List ℕ)) := by
      rw [hfull]; exact List.mem_cons_self
    cases Nat.beq e 0; swap; · exact hm1
    dsimp only
    cases Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM; exact hm1; exact List.mem_cons_of_mem _ hm1
  · have he0 : Nat.beq e 0 = false := by
      cases hb : Nat.beq e 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; simp at slack; omega
    have hfull : Nat.beq (Nat.lor (Nat.lor (sp d' (negN a)) base) (sp d' a)) fullM = true := mkEq _ (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = true
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, hbase]
      rcases cut i hi with h | h | ⟨_, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) (fun i hi => by
      change ((sp d' (negN a) ||| base) ||| sp d' a).testBit i = false
      rw [Nat.testBit_or, Nat.testBit_or, hspz_ge i hi, hbase_ge i hi, hspa_ge i hi]; rfl)
    rw [he0]; dsimp only; rw [hfull]
    refine ⟨(Nat.pred e, negN a :: a :: rest), ⟨a :: rest, by simp, har, fun v => ?_, by simp; omega⟩, List.mem_cons_self⟩
    simp only [List.mem_cons, hmemR]; tauto

theorem unaryK_hit (d' : Bool) (e thr x : ℕ) (ws : List ℕ) (post : List ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hthr : thr ≤ negN x) (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (hnd : ws.Nodup) (hx : x ∈ post) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK d' acc pre → kx.toNat ≤ e →
      (∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
        ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) →
      ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ unaryK d' e thr ws post acc pre tail := by
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKidUn e (negN x) x ws kx c ∧
      c ∈ emitUn d' e thr ws a (Nat.lor acc (cutN d' rest)) (revK pre rest)
        (unaryK d' e thr ws rest (Nat.lor acc (sp d' a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hp : (x :: revK pre rest).Perm ws := by
        rw [revK_eq]
        have p1 : (pre.reverse ++ rest).Perm (pre ++ rest) := (List.reverse_perm pre).append_right rest
        have p2 : (x :: (pre ++ rest)).Perm (pre ++ x :: rest) := List.perm_middle.symm
        exact ((p1.cons x).trans p2).trans hperm
      have hbase : Nat.lor acc (cutN d' rest) = cutN d' (revK pre rest) := by rw [hacc]; exact cutN_revK d' pre rest
      have hxr := hp.nodup_iff.mpr hnd
      have hxR : x ∉ revK pre rest := (List.nodup_cons.mp hxr).1
      have hmemR : ∀ v, v ∈ revK pre rest ↔ v ∈ ws ∧ v ≠ x := by
        intro v; constructor
        · intro hv; exact ⟨hp.subset (by simp [hv]), fun e => hxR (e ▸ hv)⟩
        · rintro ⟨hv, h1⟩; have := hp.mem_iff.mpr hv; simp [h1] at this; exact this
      let kList : List ℕ := (if kx = true then [x] else []) ++ revK pre rest
      have hkMem : ∀ v, v ∈ kList ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
        intro v; simp only [kList, List.mem_append, hmemR]
        cases kx <;> simp <;> tauto
      refine emitUn_hit d' e thr ws x (revK pre rest) kx _ hwB hthr hprop hfresh hnd hp hbase slack ?_
      intro i hi
      obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl hb
      · rw [hkMem] at hw
        rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
        · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
        · exact Or.inr (Or.inr ⟨hkx, hb⟩)
    · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hx' (Nat.lor acc (sp d' a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
      exact ⟨c, hgood, emitUn_mono d' e thr ws a _ _ _ hmem⟩

theorem kidsUn_hit (d' : Bool) (e h : ℕ) (tl : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ h :: tl, Bounded u)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hord : x = h ∨ h ≤ negN x) (hfresh : negN x ∉ h :: tl)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x (h :: tl) kx c ∧ c ∈ kidsUn d' e (h :: tl) := by
  unfold kidsUn
  by_cases exh : x = h
  · subst exh
    have hmemR : ∀ v, v ∈ tl ↔ v ∈ x :: tl ∧ v ≠ x := by
      have hxT : x ∉ tl := (List.nodup_cons.mp hnd).1
      intro v; constructor
      · intro hv; exact ⟨List.mem_cons_of_mem _ hv, fun e => hxT (e ▸ hv)⟩
      · rintro ⟨hv, h1⟩; exact (List.mem_cons.mp hv).resolve_left h1
    let kList : List ℕ := (if kx = true then [x] else []) ++ tl
    have hkMem : ∀ v, v ∈ kList ↔ (v ∈ x :: tl ∧ v ≠ x) ∨ (v = x ∧ kx = true) := by
      intro v; simp only [kList, List.mem_append, hmemR]
      cases kx <;> simp <;> tauto
    refine emitUn_hit d' e 0 (x :: tl) x tl kx _ hwB (Nat.zero_le _) hprop hfresh hnd (.refl _) rfl slack ?_
    intro i hi
    obtain ⟨w, hw, hb⟩ := cut kList hkMem i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hb
    · rw [hkMem] at hw
      rcases hw with ⟨hws, hnx⟩ | ⟨rfl, hkx⟩
      · exact Or.inr (Or.inl ((cutN_bit d' _ i).mpr ⟨w, (hmemR w).mpr ⟨hws, hnx⟩, hb⟩))
      · exact Or.inr (Or.inr ⟨hkx, hb⟩)
  · have hle : h ≤ negN x := hord.resolve_left exh
    have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left exh
    have hacc : accOK d' (sp d' h) [h] := by unfold accOK; change sp d' h = sp d' h ||| 0; simp
    obtain ⟨c, hgood, hmem⟩ := unaryK_hit d' e h x (h :: tl) tl kx hwB hle hprop hfresh hnd hx'
      (sp d' h) [h] [] (by simp) hacc slack cut
    exact ⟨c, hgood, emitUn_mono d' e 0 (h :: tl) h _ _ _ hmem⟩

theorem kidsUnRoot_hit (d' : Bool) (e : ℕ) (ws : List ℕ) (x : ℕ) (kx : Bool)
    (hwB : ∀ u ∈ ws, Bounded u)
    (hnd : ws.Nodup) (hx : x ∈ ws)
    (hprop : negN x ≠ 0 ∧ negN x ≠ allM) (hfresh : negN x ∉ ws)
    (slack : kx.toNat ≤ e)
    (cut : ∀ kept : List ℕ, (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ negN x :: kept, (sp d' w).testBit i = true) :
    ∃ c, goodKidUn e (negN x) x ws kx c ∧ c ∈ kidsUnRoot d' e ws :=
  unaryK_hit d' e 0 x ws ws kx hwB (Nat.zero_le _) hprop hfresh hnd hx
    0 [] [] (by simp) (accOK_nil d') slack cut

inductive Step where
  | un (a z : ℕ) : Step
  | bi (a b z : ℕ) : Step
  deriving DecidableEq

def Step.out : Step → ℕ
  | .un _ z => z
  | .bi _ _ z => z

def Step.uses (g : Step) (v : ℕ) : Prop :=
  match g with
  | .un a _ => v = a
  | .bi a b _ => v = a ∨ v = b

def Step.isNot : Step → ℕ
  | .un _ _ => 1
  | .bi _ _ _ => 0

def Step.ok (av : Finset ℕ) : Step → Prop
  | .un a z => a ∈ av ∧ z = negN a ∧ z ≠ 0 ∧ z ≠ allM
  | .bi a b z => a ∈ av ∧ b ∈ av ∧ a ≠ b ∧ z ∈ opsN a b ∧ z ≠ 0 ∧ z ≠ allM

def notCount : List Step → ℕ
  | [] => 0
  | g :: L => g.isNot + notCount L

def run (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ run t (insert g.out av) L

def used (t : ℕ) : List Step → ℕ → Prop
  | [], v => v = t
  | g :: L, v => g.uses v ∨ used t L v

def tight (t : ℕ) : Finset ℕ → List Step → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.ok av ∧ g.out ∉ av ∧ used t L g.out ∧ tight t (insert g.out av) L

def normal : Finset ℕ → List Step → Prop
  | _, [] => True
  | av, g :: L =>
    (∀ g2 ∈ L.head?, ¬ (g2.ok av ∧ g2.out < g.out)) ∧ normal (insert g.out av) L

theorem run_sub (t : ℕ) : ∀ (L : List Step) (av av' : Finset ℕ),
    av ⊆ av' → run t av L → run t av' L
  | [], _, _, hsub, ht => hsub ht
  | .un a z :: L, _, _, hsub, ⟨⟨ha, hz, h0, h1⟩, hr⟩ =>
    ⟨⟨hsub ha, hz, h0, h1⟩, run_sub t L _ _ (Finset.insert_subset_insert z hsub) hr⟩
  | .bi a b z :: L, _, _, hsub, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ =>
    ⟨⟨hsub ha, hsub hb, hab, hz, h0, h1⟩, run_sub t L _ _ (Finset.insert_subset_insert z hsub) hr⟩

theorem run_bounded (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    (∀ u ∈ av, Bounded u) → run t av L → ∀ g ∈ L, Bounded g.out
  | [], _, _, _, _, hm => by simp at hm
  | .un a z :: L, av, hav, ⟨⟨ha, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := hz ▸ bounded_negN (hav a ha)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'
  | .bi a b z :: L, av, hav, ⟨⟨ha, hb, _, hz, _, _⟩, hr⟩, g, hm => by
    have hzB : Bounded z := by
      simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact bounded_and (hav a ha)
      · exact bounded_or (hav a ha) (hav b hb)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hzB
    · exact run_bounded t L (insert z av) (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hzB
        · exact hav u hu') hr g hm'

theorem run_used_drop (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (w : ℕ),
    ¬ used t L w → run t (insert w av) L → run t av L
  | [], av, w, hu, ht => (Finset.mem_insert.mp ht).resolve_left (fun e => hu e.symm)
  | .un a z :: L, av, w, hu, ⟨⟨ha, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl e.symm)
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr
  | .bi a b z :: L, av, w, hu, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl (Or.inl e.symm))
    have hb' : b ≠ w := fun e => hu (Or.inl (Or.inr e.symm))
    have hu' : ¬ used t L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', (Finset.mem_insert.mp hb).resolve_left hb', hab, hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact run_used_drop t L (insert z av) w hu' hr

theorem run_of_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), tight t av L → run t av L
  | [], _, h => h
  | _ :: L, _, ⟨hok, _, _, ht⟩ => ⟨hok, run_of_tight t L _ ht⟩

theorem tighten (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ), run t av L →
    ∃ L', L'.length ≤ L.length ∧ notCount L' ≤ notCount L ∧ tight t av L' := by
  intro L
  induction L with
  | nil => intro av h; exact ⟨[], Nat.le_refl _, Nat.le_refl _, h⟩
  | cons g L ih =>
    intro av ⟨hok, hr⟩
    obtain ⟨L', hl, hn, ht⟩ := ih (insert g.out av) hr
    by_cases hmem : g.out ∈ av
    · rw [Finset.insert_eq_of_mem hmem] at ht
      exact ⟨L', by simp; omega, by simp [notCount]; omega, ht⟩
    · by_cases hu : used t L' g.out
      · exact ⟨g :: L', by simp; omega, by simp [notCount]; omega, hok, hmem, hu, ht⟩
      · have hr' := run_used_drop t L' av g.out hu (run_of_tight t L' _ ht)
        have aux : ∀ n (M : List Step) (av0 : Finset ℕ), M.length ≤ n → run t av0 M →
            ∃ M', M'.length ≤ M.length ∧ notCount M' ≤ notCount M ∧ tight t av0 M' := by
          intro n; induction n with
          | zero =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons _ _ => simp at hM
          | succ n ihn =>
            intro M av0 hM hr0
            cases M with
            | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
            | cons g0 M0 =>
              obtain ⟨hok0, hr1⟩ := hr0
              obtain ⟨M1, hM1, hn1, ht1⟩ := ihn M0 (insert g0.out av0) (by simp at hM; omega) hr1
              by_cases hm0 : g0.out ∈ av0
              · rw [Finset.insert_eq_of_mem hm0] at ht1
                exact ⟨M1, by simp; omega, by simp [notCount]; omega, ht1⟩
              · by_cases hu0 : used t M1 g0.out
                · exact ⟨g0 :: M1, by simp; omega, by simp [notCount]; omega, hok0, hm0, hu0, ht1⟩
                · obtain ⟨M2, hM2, hn2, ht2⟩ := ihn M1 av0 (by simp at hM; omega)
                    (run_used_drop t M1 av0 g0.out hu0 (run_of_tight t M1 _ ht1))
                  exact ⟨M2, by simp; omega, by simp [notCount]; omega, ht2⟩
        obtain ⟨M', hM', hnM', htM'⟩ := aux L'.length L' av (Nat.le_refl _) hr'
        exact ⟨M', by simp; omega, by simp [notCount]; omega, htM'⟩

def invs : List Step → ℕ
  | [] => 0
  | g :: L => (L.filter (fun g2 => decide (g2.out < g.out))).length + invs L

theorem swap_invs (g1 g2 : Step) (L : List Step) (h : g2.out < g1.out) :
    invs (g2 :: g1 :: L) < invs (g1 :: g2 :: L) := by
  have h1 : decide (g2.out < g1.out) = true := decide_eq_true h
  have h2 : decide (g1.out < g2.out) = false := decide_eq_false (Nat.not_lt_of_gt h)
  simp only [invs, List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
  omega

theorem step_ok_mono {av av' : Finset ℕ} {g : Step} (hsub : av ⊆ av') (h : g.ok av) : g.ok av' := by
  cases g with
  | un a z => exact ⟨hsub h.1, h.2⟩
  | bi a b z => exact ⟨hsub h.1, hsub h.2.1, h.2.2⟩

theorem not_uses_of_ok_fresh {av : Finset ℕ} {g1 g2 : Step} (hfresh : g1.out ∉ av) (hok : g2.ok av) :
    ¬ g2.uses g1.out := by
  cases g2 with
  | un a z => intro h; exact hfresh (h ▸ hok.1)
  | bi a b z => rintro (h | h); exact hfresh (h ▸ hok.1); exact hfresh (h ▸ hok.2.1)

theorem used_iff (t : ℕ) (L : List Step) (v : ℕ) : used t L v ↔ v = t ∨ ∃ g ∈ L, g.uses v := by
  induction L with
  | nil => simp [used]
  | cons g L ih => simp [used, ih]; tauto

theorem used_perm {t : ℕ} {L1 L2 : List Step} (hp : L1.Perm L2) (v : ℕ) : used t L1 v ↔ used t L2 v := by
  simp only [used_iff]
  constructor
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mp hg, hu⟩
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mpr hg, hu⟩

theorem notCount_perm {L1 L2 : List Step} (hp : L1.Perm L2) : notCount L1 = notCount L2 := by
  induction hp with
  | nil => rfl
  | cons g _ ih => simp [notCount, ih]
  | swap g1 g2 _ => simp [notCount]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sort_normal_tight (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ),
    tight t av L → ∃ L', L'.length = L.length ∧ notCount L' = notCount L ∧ tight t av L' ∧ normal av L' := by
  have aux : ∀ (m : ℕ) (L : List Step) (av : Finset ℕ),
      invs L ≤ m → tight t av L →
      ∃ L', L'.Perm L ∧ tight t av L' ∧ normal av L' := by
    intro m; induction m with
    | zero =>
      intro L av hm ht
      refine ⟨L, List.Perm.refl _, ht, ?_⟩
      clear ht
      induction L generalizing av with
      | nil => trivial
      | cons g1 L ih =>
        simp only [invs, Nat.le_zero, Nat.add_eq_zero_iff] at hm
        refine ⟨?_, ih (insert g1.out av) (by omega)⟩
        cases L with
        | nil => simp
        | cons g2 L' =>
          intro g hg hbad
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg
          have hc := hm.1
          simp only [List.filter_cons, decide_eq_true hbad.2, ite_true, List.length_cons] at hc
          omega
    | succ m ih =>
      have step : ∀ (L : List Step) (av : Finset ℕ), tight t av L →
          (∃ L', L'.Perm L ∧ tight t av L' ∧ invs L' < invs L) ∨ normal av L := by
        intro L
        induction L with
        | nil => intro _ _; exact Or.inr trivial
        | cons g1 L ihL =>
          intro av ht
          cases L with
          | nil => exact Or.inr ⟨by simp, trivial⟩
          | cons g2 L' =>
            by_cases hbad : g2.ok av ∧ g2.out < g1.out
            · left
              obtain ⟨hok1, hf1, hu1, hok2, hf2, hu2, ht'⟩ := ht
              have hnu : ¬ g2.uses g1.out := not_uses_of_ok_fresh hf1 hbad.1
              have hu1' : used t L' g1.out := hu1.resolve_left hnu
              have hne : g2.out ≠ g1.out := fun e => hf2 (e ▸ Finset.mem_insert_self _ _)
              have hf2' : g2.out ∉ av := fun hm => hf2 (Finset.mem_insert_of_mem hm)
              have hf1' : g1.out ∉ insert g2.out av := by
                intro hm; rcases Finset.mem_insert.mp hm with e | hm
                · exact hne e.symm
                · exact hf1 hm
              refine ⟨g2 :: g1 :: L', List.Perm.swap g1 g2 L', ?_, swap_invs g1 g2 L' hbad.2⟩
              refine ⟨hbad.1, hf2', Or.inr hu2, step_ok_mono (Finset.subset_insert _ _) hok1, hf1', hu1', ?_⟩
              simpa [Finset.insert_comm] using ht'
            · rcases ihL (insert g1.out av) ht.2.2.2 with ⟨L2, hp2, ht2, hi2⟩ | hno
              · left
                have hfl : (L2.filter (fun g => decide (g.out < g1.out))).length =
                    ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length :=
                  (hp2.filter _).length_eq
                refine ⟨g1 :: L2, hp2.cons g1, ⟨ht.1, ht.2.1, (used_perm hp2 g1.out).mpr ht.2.2.1, ht2⟩, ?_⟩
                show (L2.filter (fun g => decide (g.out < g1.out))).length + invs L2 <
                  ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length + invs (g2 :: L')
                rw [hfl]; omega
              · exact Or.inr ⟨by intro g hg; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg; subst hg; exact hbad, hno⟩
      intro L av hm ht
      rcases step L av ht with ⟨L1, hp1, ht1, hi1⟩ | hno
      · obtain ⟨L2, hp2, ht2, hn2⟩ := ih L1 av (by omega) ht1
        exact ⟨L2, hp2.trans hp1, ht2, hn2⟩
      · exact ⟨L, List.Perm.refl _, ht, hno⟩
  intro L av ht
  obtain ⟨L', hp, ht', hn⟩ := aux (invs L) L av (Nat.le_refl _) ht
  exact ⟨L', hp.length_eq, notCount_perm hp, ht', hn⟩

theorem run_sep_t (i : ℕ) (hi : i < nP) :
    ∀ (L : List Step) (av : Finset ℕ),
      (∀ u ∈ av, Bounded u) → run fullM av L →
      ∃ w ∈ av, used fullM L w ∧ (sp (Nat.ble 1 (notCount L)) w).testBit i = true := by
  intro L
  induction L with
  | nil =>
    intro av _ hr
    have hD : (sp false fullM).testBit i = true := by
      rw [sp_bit bounded_fullM false i hi]
      change (2 ^ nP - 1).testBit i && !(2 ^ nP - 1).testBit (nP + i) = true
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hge : ¬ (nP + i < nP) := by omega
      simp [hi, hge]
    exact ⟨fullM, hr, rfl, hD⟩
  | cons g L ih =>
    intro av hav ⟨hok, hr⟩
    have hzB : Bounded g.out := by
      cases g with
      | un a z => exact hok.2.1 ▸ bounded_negN (hav a hok.1)
      | bi a b z =>
        have hz := hok.2.2.2.1
        simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact bounded_and (hav a hok.1)
        · exact bounded_or (hav a hok.1) (hav b hok.2.1)
    have hav' : ∀ u ∈ insert g.out av, Bounded u := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hzB
      · exact hav u hu'
    obtain ⟨w, hw, hu, hp⟩ := ih (insert g.out av) hav' hr
    cases g with
    | un a z =>
      have hble : Nat.ble 1 (notCount (.un a z :: L)) = true := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨a, hok.1, Or.inl rfl, un_sep _ i hi a (hav a hok.1) (hok.2.1 ▸ hp)⟩
      · exact ⟨w, hw', Or.inr hu, sp_weaken _ i hi w (hav w hw') hp⟩
    | bi a b z =>
      have hble : Nat.ble 1 (notCount (.bi a b z :: L)) = Nat.ble 1 (notCount L) := by
        simp [notCount, Step.isNot]
      rw [hble]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rcases ops_sep _ i hi a b w (hav a hok.1) (hav b hok.2.1) hok.2.2.2.1 hp with h | h
        · exact ⟨a, hok.1, Or.inl (Or.inl rfl), h⟩
        · exact ⟨b, hok.2.1, Or.inl (Or.inr rfl), h⟩
      · exact ⟨w, hw', Or.inr hu, hp⟩

theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | _ :: _ :: _, _, _, c => simp at c

theorem short_of2 {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

theorem short_of1 {a : ℕ} {ws : List ℕ} (ka : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, v = a ∧ ka = false) : ws.length + ka.toNat ≤ 1 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩; simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  cases ka <;> simp at c ⊢ <;> omega

theorem frontier_card (t : ℕ) : ∀ (L : List Step) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length + notCount L ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp [notCount]
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp [notCount]
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.out ∉ ws := fun h => ht.2.1 (hm _ h).1
    have c1 := ih (insert g.out av) (g.out :: ws.filter (fun v => decide (used t L v))) ht.2.2.2
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    cases g with
    | un a z =>
      have c2 := short_of1 (a := a) false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          exact ⟨(hm v hv'.1).2.resolve_right nu, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega
    | bi a b z =>
      have c2 := short_of2 (a := a) (b := b) false false (hn.filter (fun v => !decide (used t L v)))
        (by
          intro v hv
          have hv' := List.mem_filter.mp hv
          have nu : ¬ used t L v := by simpa using hv'.2
          rcases (hm v hv'.1).2.resolve_right nu with e | e
          · exact Or.inl ⟨e, rfl⟩
          · exact Or.inr ⟨e, rfl⟩)
      simp only [List.length_cons, notCount, Step.isNot] at c1 c2 ⊢; omega

theorem step_child_bi (av : Finset ℕ) (a b z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.bi a b z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.bi a b z :: L') v)
    (he : e + ws.length + notCount (.bi a b z :: L') = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ a ∈ ws ∧ b ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a ∧ v ≠ b) ∨ (v = a ∧ ka = true) ∨ (v = b ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl (Or.inl rfl)⟩
  have hb : b ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inl (Or.inr rfl)⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := by
    have hz' := ht.1.2.2.2.1
    simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl
    · exact bounded_and (hav a ht.1.1)
    · exact bounded_or (hav a ht.1.1) (hav b ht.1.2.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), decide (used fullM L' b), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of2 (a := a) (b := b) (decide (used fullM L' a)) (decide (used fullM L' b))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2.resolve_right nu with e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with (e | e) | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = b
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1, e2⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem step_child_un (av : Finset ℕ) (a z : ℕ) (L' : List Step) (ws : List ℕ) (e k : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (ht : tight fullM av (.un a z :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM (.un a z :: L') v)
    (he : e + ws.length + notCount (.un a z :: L') = k + 2) :
    ∃ ka : Bool, ka.toNat ≤ e ∧ a ∈ ws ∧ z ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ a) ∨ (v = a ∧ ka = true)) →
        (∀ i < nP, ∃ w ∈ z :: kept, (sp (Nat.ble 1 (notCount L')) w).testBit i = true) ∧
        (kept.Nodup → (z :: kept).Nodup) ∧
        (∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v) := by
  classical
  have ha : a ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hz : z ∉ ws := fun h => ht.2.1 ((hm _).mp h).1
  have hzB : Bounded z := ht.1.2.1 ▸ bounded_negN (hav a ht.1.1)
  have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hzB
    · exact hav u hu'
  refine ⟨decide (used fullM L' a), ?_, ha, hz, ?_⟩
  · have c1 := frontier_card fullM L' (insert z av) (z :: ws.filter (fun v => decide (used fullM L' v)))
      ht.2.2.2 (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, ht.2.2.1⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of1 (a := a) (decide (used fullM L' a))
      (hn.filter (fun v => !decide (used fullM L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used fullM L' v := by simpa using hv'.2
        have e := ((hm v).mp hv'.1).2.resolve_right nu
        exact ⟨e, by rw [← e]; simpa using nu⟩)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used fullM L' v))
    simp only [List.length_cons, notCount, Step.isNot] at c1 he; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used fullM L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e
          · exact absurd e h2
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = a
        · exact Or.inr ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩
        · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr h2⟩, e1⟩
    have mem : ∀ v, v ∈ z :: kept ↔ v ∈ insert z av ∧ used fullM L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ht.2.2.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => ht.2.1 ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L' (insert z av) hav' (run_of_tight fullM L' _ ht.2.2.2)
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem isGoal_single : isGoal [fullM] = true := by
  change Nat.beq fullM fullM = true; exact Nat.beq_refl _

theorem anyK_of_mem (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (d : ℕ × List ℕ)
    (hm : d ∈ l) (hf : f d.1 d.2 = true) : anyK f l = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    change Bool.rec (anyK f xs) true (f x.1 x.2) = true
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hf]
    · cases f x.1 x.2
      · exact ih hm'
      · rfl

theorem normal_head_ord {av : Finset ℕ} {g : Step} {L' : List Step}
    (hno : ∀ g2 ∈ L'.head?, ¬ (g2.ok av ∧ g2.out < g.out))
    (ht : tight fullM (insert g.out av) L') :
    ∀ g2 ∈ L'.head?, g2.uses g.out ∨ g.out ≤ g2.out := by
  intro g2 hg2
  have nn := hno g2 hg2
  cases L' with
  | nil => simp at hg2
  | cons g2' L'' =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
    subst hg2
    have hok := ht.1
    cases g2' with
    | un a z =>
      by_cases c1 : a = g.out
      · exact Or.inl c1.symm
      · right; apply Nat.le_of_not_lt; intro lt
        exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1, hok.2⟩, lt⟩
    | bi a b z =>
      by_cases c1 : a = g.out
      · exact Or.inl (Or.inl c1.symm)
      · by_cases c2 : b = g.out
        · exact Or.inl (Or.inr c2.symm)
        · right; apply Nat.le_of_not_lt; intro lt
          exact nn ⟨⟨(Finset.mem_insert.mp hok.1).resolve_left c1,
            (Finset.mem_insert.mp hok.2.1).resolve_left c2, hok.2.2⟩, lt⟩

theorem anyK_append_false (f : ℕ → List ℕ → Bool) : ∀ l1 l2 : List (ℕ × List ℕ), anyK f l1 = false →
    anyK f l2 = false → anyK f (l1 ++ l2) = false := by
  intro l1
  induction l1 with
  | nil => intro _ _ h2; exact h2
  | cons d l1 ih =>
    intro l2 h1 h2
    change Bool.rec (anyK f l1) true (f d.1 d.2) = false at h1
    change Bool.rec (anyK f (l1 ++ l2)) true (f d.1 d.2) = false
    cases hd : f d.1 d.2
    · rw [hd] at h1; exact ih l2 h1 h2
    · rw [hd] at h1; exact absurd h1 (by simp)

theorem chainK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (s n s2 : ℕ) (he : s + n = s2)
    (h1 : anyK f ((l.drop s).take n) = false) (h2 : anyK f (l.drop s2) = false) :
    anyK f (l.drop s) = false := by
  have hd : (l.drop s).drop n = l.drop s2 := by rw [List.drop_drop, he]
  rw [← List.take_append_drop n (l.drop s), hd]
  exact anyK_append_false f _ _ h1 h2

def evalGate (w : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => allM
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => Nat.land (w.getD i 0) (w.getD j 0)
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => Nat.lor (w.getD i 0) (w.getD j 0)
  | .not, [] => allM
  | .not, i :: _ => negN (w.getD i 0)
  | _, _ => 0

def evalGates (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun acc g => acc ++ [evalGate acc g]) w

theorem getD_mem_prop {P : ℕ → Prop} {w : List ℕ} (hw : ∀ u ∈ w, P u) (h0 : P 0) (i : ℕ) :
    P (w.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact h0
  | some u => exact hw u (List.mem_of_getElem? h)

theorem evalGate_bounded {w : List ℕ} (hb : ∀ u ∈ w, Bounded u) (g : Gate) :
    Bounded (evalGate w g) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> cases ins with
  | nil => first | exact bounded_zero | exact bounded_allM
  | cons i ins =>
    cases ins with
    | nil =>
      first
      | exact bounded_zero
      | exact getD_mem_prop hb bounded_zero i
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)
    | cons j ins =>
      first
      | exact bounded_zero
      | exact bounded_and (getD_mem_prop hb bounded_zero i)
      | exact bounded_or (getD_mem_prop hb bounded_zero i) (getD_mem_prop hb bounded_zero j)
      | exact bounded_negN (getD_mem_prop hb bounded_zero i)

theorem evalGates_bounded (gs : List Gate) :
    ∀ w : List ℕ, (∀ u ∈ w, Bounded u) → ∀ u ∈ evalGates gs w, Bounded u := by
  induction gs with
  | nil => intro w hb; exact hb
  | cons g gs ih =>
    intro w hb
    apply ih (w ++ [evalGate w g])
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hb u hu
    · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g

theorem getD_map_bit (w : List ℕ) (b i : ℕ) :
    (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? with
  | none => simp
  | some u => rfl

theorem evalGate_bit {b : ℕ} (hb : b < nP + nP) (w : List ℕ) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (evalGate w g).testBit b =
      g.op.eval (g.inputs.map (fun i => (w.map (fun x => x.testBit b)).getD i false)) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have hallB : allM.testBit b = true := by
    change (2 ^ (nP + nP) - 1).testBit b = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
  rcases hop with rfl | rfl | rfl
  · match ins, hlen with
    | [], _ => exact hallB
    | [i], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.all_cons, List.all_nil, id, Bool.and_true]
    | [i, j], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.all_cons, List.all_nil, id, Bool.and_true]; exact Nat.testBit_and _ _ _
  · match ins, hlen with
    | [], _ => simp [evalGate, GateOp.eval]
    | [i], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.any_cons, List.any_nil, id, Bool.or_false]
    | [i, j], _ => dsimp only [evalGate, GateOp.eval]; simp only [List.map_cons, List.map_nil, getD_map_bit, List.any_cons, List.any_nil, id, Bool.or_false]; exact Nat.testBit_or _ _ _
  · match ins, hlen with
    | [], _ =>
      change allM.testBit b = true
      exact hallB
    | [i], _ =>
      simp only [evalGate, GateOp.eval, List.map_cons, List.map_nil, getD_map_bit, negN]
      change (w.getD i 0 ^^^ allM).testBit b = _
      rw [Nat.testBit_xor, hallB]; cases (w.getD i 0).testBit b <;> rfl
    | [i, j], _ =>
      simp only [evalGate, GateOp.eval, List.map_cons, List.map_nil, getD_map_bit, negN]
      change (w.getD i 0 ^^^ allM).testBit b = _
      rw [Nat.testBit_xor, hallB]; cases (w.getD i 0).testBit b <;> rfl

theorem evalGates_bit {b : ℕ} (hb : b < nP + nP) (gs : List Gate) :
    ∀ w : List ℕ, (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
      (evalGates gs w).map (fun x => x.testBit b) =
        gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map (fun i => acc.getD i false))])
          (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    intro w hg
    change (evalGates gs (w ++ [evalGate w g])).map _ = _
    rw [ih (w ++ [evalGate w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, evalGate_bit hb w g (hg g List.mem_cons_self)]

def holds (av : Finset ℕ) (u : ℕ) : Prop := u = 0 ∨ u = allM ∨ u ∈ av

theorem compile_all (hnP : 0 < nP) (allowNot : Bool) (gs : List Gate) (out : ℕ) :
    ∀ (w : List ℕ) (av : Finset ℕ),
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ (allowNot = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2) →
      (∀ u ∈ w, Bounded u) → (∀ u ∈ w, holds av u) →
      (evalGates gs w).getD out 0 = fullM →
      ∃ L : List Step, L.length ≤ gs.length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
  induction gs with
  | nil =>
    intro w av _ _ hw hout
    have hf : holds av fullM := hout ▸ getD_mem_prop hw (.inl rfl) out
    have hne0 : fullM ≠ 0 := by
      intro h; have := congrArg (fun n => n.testBit 0) h
      change (2 ^ nP - 1).testBit 0 = false at this
      rw [Nat.testBit_two_pow_sub_one] at this; simp [hnP] at this
    have hneA : fullM ≠ allM := by
      intro h; have := congrArg (fun n => n.testBit nP) h
      change (2 ^ nP - 1).testBit nP = (2 ^ (nP + nP) - 1).testBit nP at this
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at this
      have h2 : nP < nP + nP := by omega
      simp [h2] at this
    rcases hf with h | h | h
    · exact absurd h hne0
    · exact absurd h hneA
    · exact ⟨[], Nat.le_refl _, fun _ => rfl, h⟩
  | cons g gs ih =>
    intro w av hg hb hw hout
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have hbw : ∀ u ∈ w ++ [evalGate w g], Bounded u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu
      · exact hb u hu
      · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g
    have stay : holds av (evalGate w g) →
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      intro hz
      obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) av hgs hbw (fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hz) hout
      exact ⟨L, by simp; omega, hn, hr⟩
    have stepBi (a b z : ℕ) (ha : a ∈ av) (hb' : b ∈ av) (hab : a ≠ b) (hz : z ∈ opsN a b)
        (heq : evalGate w g = z) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : z = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : z = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, hn, hr⟩ := ih (w ++ [evalGate w g]) (insert z av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.bi a b z :: L, by simp; omega, fun hno => by simp [notCount, Step.isNot, hn hno],
            ⟨ha, hb', hab, hz, hz0, hz1⟩, hr⟩
    have stepUn (hallow : allowNot = true) (a : ℕ) (ha : a ∈ av) (heq : evalGate w g = negN a) :
        ∃ L : List Step, L.length ≤ (g :: gs).length ∧ (allowNot = false → notCount L = 0) ∧ run fullM av L := by
      by_cases hz0 : negN a = 0
      · exact stay (.inl (heq.trans hz0))
      · by_cases hz1 : negN a = allM
        · exact stay (.inr (.inl (heq.trans hz1)))
        · obtain ⟨L, hl, _, hr⟩ := ih (w ++ [evalGate w g]) (insert (negN a) av) hgs hbw (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases hw u hu with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (Finset.mem_insert_of_mem h))
            · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
          exact ⟨.un a (negN a) :: L, by simp; omega, (fun hno => by rw [hallow] at hno; cases hno),
            ⟨ha, rfl, hz0, hz1⟩, hr⟩
    obtain ⟨op, ins⟩ := g
    obtain ⟨hop, hlen⟩ := hg ⟨op, ins⟩ List.mem_cons_self
    have rdh := getD_mem_prop hw (.inl rfl)
    have rdb := getD_mem_prop hb bounded_zero
    rcases hop with rfl | rfl | ⟨hallow, rfl⟩
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; left; dsimp only [evalGate]; rw [ha0]; exact Nat.zero_and _
        · apply stay
          rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha1]; exact allM_and_of (rdb j)]
          exact rdh j
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay; left; dsimp only [evalGate]; rw [hb0]; exact Nat.and_zero _
          · apply stay
            rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb1]; exact and_allM_of (rdb i)]
            exact .inr (.inr haM)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.and_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.land (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inl rfl)
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay
          rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha0]; exact Nat.zero_or _]
          exact rdh j
        · apply stay; right; left; dsimp only [evalGate]; rw [ha1]; exact allM_or_of (rdb j)
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay
            rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb0]; exact Nat.or_zero _]
            exact .inr (.inr haM)
          · apply stay; right; left; dsimp only [evalGate]; rw [hb1]; exact or_allM_of (rdb i)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.or_self _]
              exact .inr (.inr hbM)
            · exact stepBi (w.getD i 0) (w.getD j 0) (Nat.lor (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; right; left; dsimp only [evalGate]; rw [ha0]; exact negN_zero
        · apply stay; left; dsimp only [evalGate]; rw [ha1]; exact negN_allM
        · exact stepUn hallow (w.getD i 0) haM rfl

end Ordered

namespace ColourReflection
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section RunInd
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end RunInd

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

structure CutSpec where
  domain : Nat
  roots : List Nat
  bound : Nat

def CutSpec.Valid (whole target : Nat) (q : CutSpec) : Prop :=
  q.domain &&& mask256 = q.domain ∧ q.domain &&& whole = q.domain ∧
  isConstB q.domain target = false ∧ Lower q.domain q.roots target q.bound

end ColourReflection

namespace Dec01PromiseGrid
open ColourReflection PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Represents

def row (r : Nat) : Fin 5 := ⟨(r/5)%5, Nat.mod_lt _ (by decide)⟩
def col (r : Nat) : Fin 5 := ⟨r%5, Nat.mod_lt _ (by decide)⟩

def xs : List Nat := [((((507904 * 576460752303423488 + 8725724538077191) * 576460752303423488 + 432345697371557760) * 576460752303423488 + 68169722953728) * 576460752303423488 + 34902898152308767), ((((524288 * 576460752303423488 + 279223185218470136) * 576460752303423488 + 4260607684608) * 576460752303423488 + 2181431134519297) * 576460752303423488 + 540431988570457056), ((((15 * 576460752303423488 + 288230642439692032) * 576460752303423488 + 136339445907456) * 576460752303423488 + 69805796304617534) * 576460752303423488 + 1065151921152), ((((496 * 576460752303423488 + 8521215369216) * 576460752303423488 + 4362862269038595) * 576460752303423488 + 504403224837490624) * 576460752303423488 + 34084861476864), ((((15872 * 576460752303423488 + 272678891814912) * 576460752303423488 + 139611592609235068) * 576460752303423488 + 2130303842304) * 576460752303423488 + 1090715567259648), ((((541200 * 576460752303423488 + 297528130221121800) * 576460752303423488 + 148764065110560900) * 576460752303423488 + 74382032555280450) * 576460752303423488 + 37191016277640225), ((((33825 * 576460752303423488 + 18595508138820112) * 576460752303423488 + 297528130221121800) * 576460752303423488 + 148764065110560900) * 576460752303423488 + 74382032555280450), ((((67650 * 576460752303423488 + 37191016277640225) * 576460752303423488 + 18595508138820112) * 576460752303423488 + 297528130221121800) * 576460752303423488 + 148764065110560900), ((((135300 * 576460752303423488 + 74382032555280450) * 576460752303423488 + 37191016277640225) * 576460752303423488 + 18595508138820112) * 576460752303423488 + 297528130221121800), ((((270600 * 576460752303423488 + 148764065110560900) * 576460752303423488 + 74382032555280450) * 576460752303423488 + 37191016277640225) * 576460752303423488 + 18595508138820112)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootBits : ∀ r : Fin 256, xs.map (·.testBit r.val) = oneEach (row r.val) (col r.val) := by decide +kernel

theorem lowerRep (A : Fin 5 → Fin 5 → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = A (row r.val) (col r.val))
    (hlow : Lower mask256 xs T lb) (C : Circuit) (hfan : FanInTwo C) (hev : Represents A C) :
    lb ≤ C.size := by
  have hsup0 : ∀ v ∈ xs, Avail mask256 xs v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs hfan 0 xs xs rfl hsup0
  have hout : (execN C.gates xs).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [rootBits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (oneEach (row r) (col r))).getD C.output false = A (row r) (col r) := hev (row r) (col r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  change lb ≤ C.gates.length
  omega
end Dec01PromiseGrid

namespace Dec01GridFirst
open ColourReflection

def rejects (cuts : List CutSpec) (s : Nat) (ws : List Nat) : Bool :=
  cuts.any fun q => decide (s < q.bound + ws.countP (isConstB q.domain)) && ws.all (availB q.domain q.roots)

def first (pairs : List (Nat × Nat)) (cuts : List CutSpec) (cap : Nat) (ws : List Nat) : Bool :=
  decide (cap+1 < ws.length) || !coversP pairs cap ws || rejects cuts cap ws

theorem rejected {d T : Nat} {cuts : List CutSpec}
    (valid : ∀ q ∈ cuts, q.Valid d T) {s cap : Nat} {ws : List Nat}
    (hs : s ≤ cap) (hr : RunD d (T &&& d) s ws) : rejects cuts cap ws = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨q,hq,ev⟩ := List.any_eq_true.mp yes
  change (decide (cap < q.bound + ws.countP (isConstB q.domain)) && ws.all (availB q.domain q.roots)) = true at ev
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ev
  obtain ⟨hd,sub,nc,low⟩ := valid q hq
  have checked : checkCutEntry q.domain q.roots q.bound s ws 0 = true := by
    change (decide (s < q.bound + ws.countP (isConstB q.domain)) && ws.all (availB q.domain q.roots)) = true
    simp [Nat.lt_of_le_of_lt hs ev.1, ev.2]
  exact checkCutEntry_sound hd sub rfl nc low 0 checked hr

theorem fromFirst (d t : Nat) (xs : List Nat) (pairs : List (Nat × Nat)) (cuts : List CutSpec) (cap : Nat)
    (hd : d &&& mask256 = d)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(t &&& d).testBit p.1 && (t &&& d).testBit p.2) = true)
    (nc : isConstB d t = false) (nd : (xs.map (· &&& d)).Nodup)
    (valid : ∀ q ∈ cuts, q.Valid d t)
    (covered : ∀ ys ∈ (xs.map (· &&& d)).sublists, first pairs cuts cap ys = true) :
    Lower d xs t (cap+1) := by
  intro p bank reach output
  by_contra! small
  have nonC : ¬ IsConst d t := fun h => by rw [(isConstB_iff _ _).2 h] at nc; contradiction
  obtain ⟨s,ws,hsp,unique,hw,run⟩ := reach_to_run hd nonC reach output
  let ins := xs.map (· &&& d)
  let ys := ins.filter (fun w => decide (w ∈ ws))
  have perm : ws.Perm ys := by
    apply (List.perm_ext_iff_of_nodup unique (List.Nodup.filter _ nd)).2
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨hw x h,h⟩,fun h => h.2⟩
  have hr := Run.perm perm run
  have sle : s ≤ cap := by omega
  have nle := run_len hr
  have good : coversP pairs cap ys = true := by
    by_cases eq : ys.length = cap+1
    · have e : cap = s := by omega
      simpa [e] using coversP_ok (T := t) hd pairs hp hr
    · simpa [coversP,eq,unorientedCov] using (unorientedCov_ok (T := t) hd pairs hp hr)
  have no := rejected valid sle hr
  have h := covered ys (List.mem_sublists.mpr (show ys.Sublist ins from List.filter_sublist))
  simp [first,show ¬cap+1 < ys.length by omega,good,no] at h
end Dec01GridFirst

namespace Dec01GridOrdered
open ColourReflection PEqualNP.CircuitLowerBounds Ordered

structure Samples (d : Nat) (rows : List Nat) : Prop where
  len : rows.length = nP + nP
  valid : ∀ r ∈ rows, d.testBit r = true

theorem proj_mask {d rs} (s : Samples d rs) (w : Nat) : projBit rs (w &&& d) = projBit rs w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi,Nat.testBit_and,s.valid rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem project_zero (rs : List Nat) : projBit rs 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [projBit_testBit]

theorem project_ones {d rs} (s : Samples d rs) : projBit rs d = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, allM, Nat.testBit_two_pow_sub_one, ← s.len]
  by_cases hi : i < rs.length
  · simp [hi,s.valid rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem proj_avail {d rs} (s : Samples d rs) {bank words : List Nat}
    (h0 : 0 ∈ words) (h1 : allM ∈ words) (hb : ∀ x ∈ bank, projBit rs x ∈ words) {a : Nat}
    (ha : Avail d bank a) : projBit rs a ∈ words := by
  rcases ha with (hz | ho) | ⟨v,hv,he⟩
  · rwa [← proj_mask s a,hz,project_zero]
  · rwa [← proj_mask s a,ho,project_ones s]
  · rw [← proj_mask s a,← he,proj_mask s v]
    exact hb v hv

theorem address {w : Nat} {ws : List Nat} (h : w ∈ ws) : ∃ i, ws.getD i 0 = w := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using eq⟩

def Allowed (g : Gate) := (g.op = .and ∨ g.op = .or ∨ (true = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2

theorem realise {d : Nat} {rs roots : List Nat} (s : Samples d rs) (hd : d &&& mask256 = d) {p bank}
    (h : NatReach d roots p bank) :
    ∃ gs : List Gate, gs.length = p ∧ (∀ g ∈ gs, Allowed g) ∧
      ∀ a, Avail d bank a → projBit rs a ∈ evalGates gs (roots.map (projBit rs) ++ [0,allM]) := by
  let raw := roots.map (projBit rs) ++ [0,allM]
  induction p generalizing bank with
  | zero =>
    subst bank
    refine ⟨[], rfl, by simp, fun a ha => proj_avail s (by simp [evalGates]) (by simp [evalGates]) ?_ ha⟩
    intro x hx
    simp [evalGates, List.mem_map_of_mem hx]
  | succ p ih =>
    have extend (b : List Nat) (a : Nat) (gs : List Gate) (g : Gate)
        (hlen : gs.length = p) (old : ∀ z ∈ gs, Allowed z) (new : Allowed g)
        (sup : ∀ x, Avail d b x → projBit rs x ∈ evalGates gs raw)
        (val : evalGate (evalGates gs raw) g = projBit rs a) :
        ∃ gs' : List Gate, gs'.length = p+1 ∧ (∀ z ∈ gs', Allowed z) ∧
          ∀ x, Avail d (a::b) x → projBit rs x ∈ evalGates gs' raw := by
      let oldWords := evalGates gs raw
      have newWords : evalGates (gs ++ [g]) raw = oldWords ++ [projBit rs a] := by
        simpa only [evalGates,List.foldl_append,List.foldl_cons,List.foldl_nil,oldWords] using
          congrArg (fun v => evalGates gs raw ++ [v]) val
      have hz : (0:Nat) ∈ oldWords := by
        have := sup 0 (.inl (.inl (Nat.zero_and _)))
        simpa [project_zero] using this
      have ho : allM ∈ oldWords := by
        have := sup d (.inl (.inr (Nat.and_self _)))
        simpa [project_ones s] using this
      refine ⟨gs ++ [g], by simp [hlen], ?_, ?_⟩
      · intro z hz; rcases List.mem_append.mp hz with hh | hh
        · exact old z hh
        · simpa [List.mem_singleton.mp hh] using new
      · intro x hx; rw [newWords]
        apply proj_avail s (List.mem_append_left _ hz) (List.mem_append_left _ ho) _ hx
        intro u hu; rcases List.mem_cons.mp hu with rfl | hm
        · exact List.mem_append_right _ (by simp)
        · exact List.mem_append_left _ (sup u (.inr ⟨u,hm,rfl⟩))
    rcases h with ⟨b,a,rfl,hp,ha⟩ | ⟨b,a,c,op,rfl,hp,ha,hc⟩
    · obtain ⟨gs,hl,ok,sup⟩ := ih hp
      obtain ⟨i,hi⟩ := address (sup a ha)
      apply extend b (negD d a) gs ⟨.not,[i]⟩ hl ok (by simp [Allowed]) sup
      change negN ((evalGates gs raw).getD i 0) = projBit rs (negD d a)
      rw [hi,projBit_negD hd s.valid,negN,maskP,s.len,allM]
      rfl
    · obtain ⟨gs,hl,ok,sup⟩ := ih hp
      obtain ⟨i,hi⟩ := address (sup a ha)
      obtain ⟨j,hj⟩ := address (sup c hc)
      cases op
      · apply extend b _ gs ⟨.and,[i,j]⟩ hl ok (by simp [Allowed]) sup
        change ((evalGates gs raw).getD i 0 &&& (evalGates gs raw).getD j 0) = projBit rs (andD d a c)
        rw [hi,hj,projBit_andD s.valid]
      · apply extend b _ gs ⟨.or,[i,j]⟩ hl ok (by simp [Allowed]) sup
        change ((evalGates gs raw).getD i 0 ||| (evalGates gs raw).getD j 0) = projBit rs (orD d a c)
        rw [hi,hj,projBit_orD s.valid]

theorem notLength (L : List Step) : notCount L ≤ L.length := by
  induction L with
  | nil => simp [notCount]
  | cons g L ih => cases g <;> simp [notCount,Step.isNot] <;> omega

end Dec01GridOrdered

namespace Dec01GridPrior
open ColourReflection PrevFour

def stock (f : Nat → Nat) (m : Nat) (ws : List Nat) : Set Nat :=
  {x | x = 0 ∨ x = m ∨ ∃ u ∈ ws, x = f u}

theorem stock_cons (f : Nat → Nat) (m a : Nat) (b : List Nat) :
    stock f m (a::b) = insert (f a) (stock f m b) := by
  ext v
  simp only [stock,Set.mem_ofPred_eq,Set.mem_insert_iff,List.mem_cons]
  constructor
  · rintro (h | h | ⟨u,hu,h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases hu with rfl | hu
      · exact .inl h
      · exact .inr (.inr (.inr ⟨u,hu,h⟩))
  · rintro (h | h | h | ⟨u,hu,h⟩)
    · exact .inr (.inr ⟨a,.inl rfl,h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨u,.inr hu,h⟩)

structure WordMap (d m : Nat) (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  domain : f d = m
  mask : ∀ w, f (w &&& d) = f w
  neg : ∀ w, f (negD d w) = f w ^^^ m
  bin : ∀ c a b, f (binD d c a b) = op c (f a) (f b)

theorem projected {d m f} (h : WordMap d m f) {b w} (hw : Avail d b w) : f w ∈ stock f m b := by
  rcases hw with (hz|ho) | ⟨v,hv,he⟩
  · exact .inl (by rw [← h.mask w,hz,h.zero])
  · exact .inr (.inl (by rw [← h.mask w,ho,h.domain]))
  · exact .inr (.inr ⟨v,hv,by rw [← h.mask w,← he,h.mask v]⟩)

theorem previousRun {d m f} (h : WordMap d m f) {roots p bank T} (r : NatReach d roots p bank) :
    ∀ q, Sol Z0 m T q (stock f m bank) → Sol Z0 m T (p+q) (stock f m roots) := by
  induction p generalizing bank with
  | zero => subst bank; simpa
  | succ p ih =>
    intro q next
    rw [show p+1+q = p+(q+1) by omega]
    rcases r with ⟨b,a,rfl,chain,ha⟩ | ⟨b,a,c,z,rfl,chain,ha,hc⟩
    · apply ih chain (q+1)
      apply Sol.un (projected h ha)
      rwa [stock_cons,h.neg] at next
    · apply ih chain (q+1)
      apply Sol.bi (projected h ha) (projected h hc) (al0 z _ _)
      rwa [stock_cons,h.bin] at next

def encode (rs : List Nat) (m x : Nat) := projBit rs x &&& m

theorem encodeOK {d m} {rs : List Nat} (hd : d &&& mask256 = d) (hrs : ∀ r ∈ rs, d.testBit r = true)
    (inside : maskP rs.length &&& m = m) : WordMap d m (encode rs m) := by
  have flat (x : Nat) : projBit rs (x &&& d) = projBit rs x := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [projBit_testBit]
    by_cases hi : i < rs.length
    · simp [hi,Nat.testBit_and,hrs rs[i] (List.getElem_mem hi)]
    · simp [hi]
  have ones : projBit rs d = maskP rs.length := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [projBit_testBit,maskP,Nat.testBit_two_pow_sub_one]
    by_cases hi : i < rs.length
    · simp [hi,hrs rs[i] (List.getElem_mem hi)]
    · simp [hi]
  refine ⟨by simp [encode, Dec01GridOrdered.project_zero],by simpa [encode,ones] using inside,
    fun x => by simp [encode,flat x],?_,?_⟩
  · intro w
    simp only [encode,projBit_negD hd hrs]
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) inside
    simp only [Nat.testBit_xor,Nat.testBit_and] at h ⊢
    cases hw : (projBit rs w).testBit i <;> cases hp : (maskP rs.length).testBit i <;> cases hm : m.testBit i <;> simp_all
  · intro c a b
    cases c <;> simp only [binD,Bool.false_eq_true,ite_false,ite_true,encode,op,
      projBit_andD hrs,projBit_orD hrs,Bool.cond_false,Bool.cond_true]
    all_goals apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and,Nat.testBit_or]
    all_goals cases (projBit rs a).testBit i <;> cases (projBit rs b).testBit i <;> cases m.testBit i <;> rfl

theorem priorLower (d T : Nat) (roots rs : List Nat) (hd : d &&& mask256 = d)
    (hrs : ∀ r ∈ rs, d.testBit r = true) (inside : maskP rs.length &&& mz 0 = mz 0)
    (goal : encode rs (mz 0) T = tz 0)
    (hbase : roots.all (fun w => inputs.contains (encode rs (mz 0) w)) = true) : Lower d roots T 10 := by
  let f := encode rs (mz 0)
  have hom := encodeOK hd hrs inside
  intro p bank hr hv
  by_contra! small
  have stop : Sol Z0 (mz 0) (tz 0) 0 (stock f (mz 0) bank) := by
    apply Sol.done; rw [← goal]; exact projected hom hv
  have reached := previousRun hom hr 0 stop
  apply floor p small
  apply reached.mono (by omega)
  intro x hx
  rcases hx with h | h | ⟨v,hv,h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · have member : f v ∈ inputs := List.contains_iff_mem.mp (List.all_eq_true.mp hbase v hv)
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp member
    exact .inl ⟨u,by simpa [rawL] using hu,h.trans eq.symm⟩

end Dec01GridPrior

namespace Grid123604Minors
open ColourReflection
def target : Nat := 9639011
def m123604 : CutSpec := ⟨0x1ffffff, [0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108], 11⟩
end Grid123604Minors

namespace Grid123604Gates
open ColourReflection Dec01GridFirst PEqualNP.CircuitLowerBounds
def goalMask : Nat := (0x8d2628c693146349 <<< 192) ||| (0x8a31a4c518d2628c <<< 128) ||| (0x6931463498a31a4c <<< 64) ||| 0x518d2628c6931463
def targetFn (i j : Fin 5) : Bool := Nat.testBit 9639011 (5 * i.val + j.val)
def core0 : CutSpec := ⟨16236000, [0x1e0, 0x3c00, 0x78000, 0xf00000, 0x108420, 0x210840, 0x421080, 0x842100], 10⟩
def cells0 : List Nat := [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 10, 10, 10, 10, 10, 10, 10, 10, 20, 5, 5, 5, 5, 5, 5, 5, 5, 20, 16, 16, 16, 16, 16, 16, 16, 16, 20, 6, 6, 6, 6, 6, 6, 6, 6, 20, 17, 17, 17, 17, 17, 17, 17, 17, 20, 12, 12, 12, 12, 12, 12, 12, 12, 20, 23, 23, 23, 23, 23, 23, 23, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 10, 5, 16, 6, 17, 12, 23, 20, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 21, 11, 22, 7, 18, 13, 8, 20, 15, 15, 15, 15, 15, 15, 15, 15, 20, 21, 21, 21, 21, 21, 21, 21, 21, 20, 11, 11, 11, 11, 11, 11, 11, 11, 20, 22, 22, 22, 22, 22, 22, 22, 22, 20, 7, 7, 7, 7, 7, 7, 7, 7, 20, 18, 18, 18, 18, 18, 18, 18, 18, 20, 13, 13, 13, 13, 13, 13, 13, 13, 20, 8, 8, 8, 8, 8, 8, 8, 8, 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core0Lower : Lower core0.domain core0.roots goalMask core0.bound :=
  Dec01GridPrior.priorLower _ _ _ cells0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def core1 : CutSpec := ⟨16235535, [0xf, 0x3c00, 0x78000, 0xf00000, 0x108401, 0x210802, 0x421004, 0x842008], 10⟩
def cells1 : List Nat := [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 10, 10, 10, 10, 10, 10, 10, 10, 20, 0, 0, 0, 0, 0, 0, 0, 0, 20, 16, 16, 16, 16, 16, 16, 16, 16, 20, 1, 1, 1, 1, 1, 1, 1, 1, 20, 17, 17, 17, 17, 17, 17, 17, 17, 20, 12, 12, 12, 12, 12, 12, 12, 12, 20, 23, 23, 23, 23, 23, 23, 23, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 10, 0, 16, 1, 17, 12, 23, 20, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 21, 11, 22, 2, 18, 13, 3, 20, 15, 15, 15, 15, 15, 15, 15, 15, 20, 21, 21, 21, 21, 21, 21, 21, 21, 20, 11, 11, 11, 11, 11, 11, 11, 11, 20, 22, 22, 22, 22, 22, 22, 22, 22, 20, 2, 2, 2, 2, 2, 2, 2, 2, 20, 18, 18, 18, 18, 18, 18, 18, 18, 20, 13, 13, 13, 13, 13, 13, 13, 13, 20, 3, 3, 3, 3, 3, 3, 3, 3, 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core1Lower : Lower core1.domain core1.roots goalMask core1.bound :=
  Dec01GridPrior.priorLower _ _ _ cells1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cuts : List CutSpec := [core0, core1, Grid123604Minors.m123604]
def pairs : List (Nat × Nat) := [(2, 0), (2, 1), (2, 12), (2, 17), (3, 0), (3, 1), (3, 23), (4, 0), (4, 1), (7, 5), (7, 6), (7, 12), (7, 17), (8, 5), (8, 6), (8, 23), (9, 5), (9, 6), (11, 1), (11, 6), (11, 10), (11, 12), (11, 16), (13, 10), (13, 12), (13, 23), (14, 10), (14, 12), (15, 0), (15, 5), (15, 10), (15, 16), (15, 17), (15, 20), (18, 16), (18, 17), (18, 23), (19, 16), (19, 17), (21, 1), (21, 6), (21, 16), (21, 20), (21, 23), (22, 12), (22, 17), (22, 20), (22, 23), (24, 20), (24, 23), (2, 5), (2, 6), (2, 10), (2, 16), (2, 20), (2, 23), (3, 5), (3, 6), (3, 10), (3, 12), (3, 16), (3, 17), (3, 20), (4, 5), (4, 6), (4, 10), (4, 12), (4, 16), (4, 17), (4, 20), (4, 23), (7, 0), (7, 1), (7, 10), (7, 16), (7, 20), (7, 23), (8, 0), (8, 1), (8, 10), (8, 12), (8, 16), (8, 17), (8, 20), (9, 0), (9, 1), (9, 10), (9, 12), (9, 16), (9, 17), (9, 20), (9, 23), (11, 0), (11, 5), (11, 17), (11, 20), (11, 23), (13, 0), (13, 1), (13, 5), (13, 6), (13, 16), (13, 17), (13, 20), (14, 0), (14, 1), (14, 5), (14, 6), (14, 16), (14, 17), (14, 20), (14, 23), (15, 1), (15, 6), (15, 12), (15, 23), (18, 0), (18, 1), (18, 5), (18, 6), (18, 10), (18, 12), (18, 20), (19, 0), (19, 1), (19, 5), (19, 6), (19, 10), (19, 12), (19, 20), (19, 23), (21, 0), (21, 5), (21, 10), (21, 12), (21, 17), (22, 0), (22, 1), (22, 5), (22, 6), (22, 10), (22, 16), (24, 0), (24, 1), (24, 5), (24, 6), (24, 10), (24, 12), (24, 16), (24, 17)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covered : ∀ ws ∈ (Dec01PromiseGrid.xs.map (· &&& mask256)).sublists, first pairs cuts 10 ws = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerFromStock (stockLower : Lower Grid123604Minors.m123604.domain Grid123604Minors.m123604.roots Grid123604Minors.target Grid123604Minors.m123604.bound) : Lower mask256 Dec01PromiseGrid.xs goalMask 11 := by
  apply fromFirst mask256 goalMask Dec01PromiseGrid.xs pairs cuts 10 (by decide) (by decide +kernel) (by decide) (by decide) _ covered
  intro q h
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, core0Lower⟩
  · exact ⟨by decide, by decide, by decide, core1Lower⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro n bank hr avail
    exact stockLower n bank hr (avail_of_eq (show goalMask &&& Grid123604Minors.m123604.domain = Grid123604Minors.target &&& Grid123604Minors.m123604.domain by decide) avail)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sizeFromStock (stockLower : Lower Grid123604Minors.m123604.domain Grid123604Minors.m123604.roots Grid123604Minors.target Grid123604Minors.m123604.bound) : ∀ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents targetFn C → 11 ≤ C.size :=
  Dec01PromiseGrid.lowerRep targetFn goalMask 11 (by decide +kernel) (lowerFromStock stockLower)
end Grid123604Gates

namespace Dec01Guarded
open Ordered PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def directed (s : Bool) (w i : ℕ) : Prop :=
  w.testBit i = !s ∧ w.testBit (nP + i) = s

def orientedCover (ws : List ℕ) : Prop :=
  ∃ sign : ℕ → Bool, ∀ i < nP, ∃ w ∈ ws, directed (sign w) w i

theorem binary_directed {s : Bool} {a b z i : ℕ} (hop : z ∈ opsN a b)
    (h : directed s z i) : directed s a i ∨ directed s b i := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · change (a &&& b).testBit i = !s ∧ (a &&& b).testBit (nP+i) = s at h
    simp only [Nat.testBit_and] at h
    unfold directed
    cases s <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP+i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP+i) <;> simp_all
  · change (a ||| b).testBit i = !s ∧ (a ||| b).testBit (nP+i) = s at h
    simp only [Nat.testBit_or] at h
    unfold directed
    cases s <;> cases h1 : a.testBit i <;> cases h2 : a.testBit (nP+i) <;>
      cases h3 : b.testBit i <;> cases h4 : b.testBit (nP+i) <;> simp_all

theorem unary_directed {s : Bool} {a i : ℕ} (hi : i < nP)
    (h : directed s (negN a) i) : directed (!s) a i := by
  have h1 : i < nP + nP := by omega
  have h2 : nP + i < nP + nP := by omega
  cases s <;> cases h3 : a.testBit i <;> cases h4 : a.testBit (nP+i) <;>
    simp_all [directed, negN, allM, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

theorem oriented_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) : orientedCover ws := by
  induction L generalizing av ws k with
  | nil =>
    refine ⟨fun _ => false, fun i hi => ⟨fullM, (hm _).mpr ⟨ht, rfl⟩, ?_⟩⟩
    have h2 : ¬ nP + i < nP := by omega
    simp [directed, fullM, Nat.testBit_two_pow_sub_one, hi, h2]
  | cons g L ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hl' : L.length ≤ k := by simpa using hl
      have bound : Bounded g.out :=
        run_bounded fullM (g :: L) av hav (run_of_tight fullM _ _ ht) g (by simp)
      have hav' : ∀ u ∈ insert g.out av, Bounded u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact bound
        · exact hav _ h
      cases g with
      | bi a b z =>
        obtain ⟨ka,kb,slack,ha,hb,_,next⟩ := step_child_bi av a b z L ws 0 k hav ht hl' hn hm (by omega)
        have hf : ka = false ∧ kb = false := by cases ka <;> cases kb <;> simp at slack ⊢
        rcases hf with ⟨rfl,rfl⟩
        let rest := (ws.erase a).erase b
        have hd := hn.erase a
        have hrest : ∀ w, w ∈ rest ↔ w ∈ ws ∧ w ≠ a ∧ w ≠ b := by
          intro w
          rw [show rest = (ws.erase a).erase b from rfl, hd.mem_erase_iff, hn.mem_erase_iff]
          tauto
        obtain ⟨_,hd',hm'⟩ := next rest (by simpa using hrest)
        have hb' : b ∈ ws.erase a := hn.mem_erase_iff.mpr ⟨Ne.symm ht.1.2.2.1, hb⟩
        have hlen : (z :: rest).length + notCount L = k + 1 := by
          have hp := List.length_pos_of_mem hb'
          have hq := List.length_pos_of_mem ha
          simp only [rest, List.length_cons, List.length_erase_of_mem hb', List.length_erase_of_mem ha] at hp ⊢
          simp only [notCount, Step.isNot] at he
          omega
        obtain ⟨s,hs⟩ := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hd.erase b)) hm' hlen
        refine ⟨fun w => if w = a ∨ w = b then s z else s w, ?_⟩
        intro i hi
        obtain ⟨w,hw,h⟩ := hs i hi
        rcases List.mem_cons.mp hw with rfl | hwr
        · rcases binary_directed ht.1.2.2.2.1 h with h | h
          · exact ⟨a,ha,by simpa using h⟩
          · exact ⟨b,hb,by simpa using h⟩
        · obtain ⟨hw,ha,hb⟩ := (hrest w).mp hwr
          exact ⟨w,hw,by simpa [ha,hb] using h⟩
      | un a z =>
        obtain ⟨ka,slack,ha,_,next⟩ := step_child_un av a z L ws 0 k hav ht hl' hn hm (by omega)
        have hf : ka = false := by cases ka <;> simp at slack ⊢
        subst ka
        have hrest : ∀ w, w ∈ ws.erase a ↔ w ∈ ws ∧ w ≠ a := by
          intro w
          rw [hn.mem_erase_iff, and_comm]
        obtain ⟨_,hd',hm'⟩ := next (ws.erase a) (by simpa using hrest)
        have hlen : (z :: ws.erase a).length + notCount L = k + 1 := by
          have hp := List.length_pos_of_mem ha
          simp only [List.length_cons, List.length_erase_of_mem ha]
          simp only [notCount, Step.isNot] at he
          omega
        obtain ⟨s,hs⟩ := ih _ _ _ hav' ht.2.2.2 hl' (hd' (hn.erase a)) hm' hlen
        refine ⟨fun w => if w = a then !(s z) else s w, ?_⟩
        intro i hi
        obtain ⟨w,hw,h⟩ := hs i hi
        rcases List.mem_cons.mp hw with rfl | hwr
        · have hz : w = negN a := ht.1.2.1
          exact ⟨a,ha,by simpa using unary_directed hi (hz ▸ h : directed (s w) (negN a) i)⟩
        · obtain ⟨hw,ha⟩ := (hrest w).mp hwr
          exact ⟨w,hw,by simpa [ha] using h⟩

def signMask (s : Bool) (w : ℕ) : ℕ := if s then sp0 (negN w) else sp0 w

theorem signMask_bit {s : Bool} {w i : ℕ} (hi : i < nP) (h : directed s w i) :
    (signMask s w).testBit i = true := by
  have h1 : i < nP+nP := by omega
  have h2 : nP+i < nP+nP := by omega
  cases s <;> simp_all [directed, signMask, sp0_bit, negN, allM, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

theorem sign_unsigned {s : Bool} {w i : ℕ} (hi : i < nP) (hb : Bounded w)
    (h : directed s w i) : (sp true w).testBit i = true := by
  rw [sp_bit hb true i hi]
  obtain ⟨h1,h2⟩ := h
  cases s <;> simp_all

def covers (x : ℕ) : Bool := Nat.beq (Nat.land fullM x) fullM

theorem covers_of {x : ℕ} (h : ∀ i < nP, x.testBit i = true) : covers x = true := by
  unfold covers
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  change ((2^nP-1) &&& x).testBit i = (2^nP-1).testBit i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < nP
  · simp [hi,h i hi]
  · simp [hi]

def signSearch : List ℕ → ℕ → Bool
  | [], acc => covers acc
  | w :: ws, acc =>
    if covers (acc ||| cutN true (w :: ws)) then
      signSearch ws (acc ||| signMask false w) || signSearch ws (acc ||| signMask true w)
    else false

theorem signSearch_of (ws : List ℕ) (acc : ℕ) (s : ℕ → Bool) (hb : ∀ w ∈ ws, Bounded w)
    (h : ∀ i < nP, acc.testBit i = true ∨ ∃ w ∈ ws, directed (s w) w i) :
    signSearch ws acc = true := by
  induction ws generalizing acc with
  | nil => exact covers_of (by simpa using h)
  | cons w ws ih =>
    have hcut : covers (acc ||| cutN true (w :: ws)) = true := by
      apply covers_of
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h i hi with ha | ⟨v,hv,hd⟩
      · exact Or.inl ha
      · exact Or.inr ((cutN_bit _ _ _).mpr ⟨v,hv,sign_unsigned hi (hb _ hv) hd⟩)
    have hnext : signSearch ws (acc ||| signMask (s w) w) = true := by
      apply ih _ (fun v hv => hb v (List.mem_cons_of_mem _ hv))
      intro i hi
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases h i hi with ha | ⟨v,hv,hd⟩
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (Or.inr (signMask_bit hi hd))
        · exact Or.inr ⟨v,hv,hd⟩
    cases hw : s w <;> simp [signSearch,hcut,hw] at hnext ⊢ <;> simp [hnext]

theorem signSearch_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : ws.length + notCount L = k + 1) : signSearch ws 0 = true := by
  obtain ⟨s,hs⟩ := oriented_of_tight L av ws k hav ht hl hn hm he
  exact signSearch_of ws 0 s (fun w hw => hav w ((hm w).mp hw).1) (fun i hi => Or.inr (hs i hi))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def eligible (e t : ℕ) (ws : List ℕ) : Bool :=
  if e = 0 ∧ t ≠ 0 then signSearch ws 0 else true

theorem eligible_of_tight (L : List Step) (av : Finset ℕ) (ws : List ℕ) (k e : ℕ)
    (hav : ∀ u ∈ av, Bounded u) (ht : tight fullM av L) (hl : L.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 1) : eligible e (notCount L) ws = true := by
  unfold eligible
  split
  · rename_i h
    exact signSearch_tight L av ws k hav ht hl hn hm (by omega)
  · rfl

def guarded_node : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ws => isGoal ws
  | k + 1, t, e, ws =>
    if eligible e t ws then
      Bool.rec
        (let hasNot := Nat.ble 1 t
         let binRes := anyK (guarded_node k t) (kidsBin hasNot e ws)
         Bool.rec binRes
           (Bool.rec (anyK (guarded_node k (Nat.pred t)) (kidsUn (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
           hasNot)
        true (isGoal ws)
    else false

def guarded_root (k t e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec
    (let hasNot := Nat.ble 1 t
     let binRes := anyK (guarded_node k t) (kidsBinRoot hasNot e ws)
     Bool.rec binRes
       (Bool.rec (anyK (guarded_node k (Nat.pred t)) (kidsUnRoot (Nat.ble 1 (Nat.pred t)) e ws)) true binRes)
       hasNot)
    true (isGoal ws)

theorem guarded_node_complete (k : ℕ) :
    ∀ (L : List Step) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      (∀ u ∈ av, Bounded u) →
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) →
      e + (h :: tl).length + notCount L = k + 1 →
      (∀ g ∈ L.head?, g.uses h ∨ h ≤ g.out) →
      guarded_node k (notCount L) e (h :: tl) = true := by
  induction k with
  | zero =>
    intro L av h tl e _ hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]; exact isGoal_single
  | succ k ih =>
    intro L av h tl e hav hti hno hl hn hm he ho
    have hwB : ∀ u ∈ h :: tl, Bounded u := fun u hu => hav u ((hm u).mp hu).1
    rw [guarded_node, if_pos (eligible_of_tight L av (h :: tl) (k+1) e hav hti hl hn hm he)]
    change Bool.rec _ true (isGoal (h :: tl)) = true
    cases hg : isGoal (h :: tl)
    · dsimp only
      cases L with
      | nil =>
        have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
      | cons g L' =>
        cases g with
        | bi a b z =>
          have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
          have hzB : Bounded z := by
            have hz' := hti.1.2.2.2.1
            simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
            rcases hz' with rfl | rfl
            · exact bounded_and (hav a hti.1.1)
            · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ b = h ∨ h ≤ z := by
            rcases ho (.bi a b z) (by simp) with (r1 | r2) | r3
            · exact Or.inl r1.symm
            · exact Or.inr (Or.inl r2.symm)
            · exact Or.inr (Or.inr r3)
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBin_hit (Nat.ble 1 (notCount L')) e h tl a b z ka kb
            hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hbin : anyK (guarded_node k (notCount L')) (kidsBin (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hnt]
          cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
        | un a z =>
          have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
          have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
            rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
          have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
          have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
          have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hzB
            · exact hav u hu'
          obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' (h :: tl) e k hav hti
            (by simpa using hl) hn hm (by simp only [List.length_cons] at he ⊢; omega)
          have hord : a = h ∨ h ≤ negN a := by
            rcases ho (.un a z) (by simp) with r1 | r2
            · exact Or.inl r1.symm
            · exact Or.inr (hti.1.2.1 ▸ r2)
          have hzEq : z = negN a := hti.1.2.1
          subst hzEq
          obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUn_hit (Nat.ble 1 (notCount L')) e h tl a ka
            hwB hn ha hti.1.2.2 hord hz slack (fun kept hk => (hkept kept hk).1)
          obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
          have hun : anyK (guarded_node k (notCount L')) (kidsUn (Nat.ble 1 (notCount L')) e (h :: tl)) = true := by
            apply anyK_of_mem _ _ _ hc
            exact ih L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
              (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
              (normal_head_ord hno.1 hti.2.2.2)
          rw [hble1, hpred]
          cases anyK (guarded_node k (notCount (.un a (negN a) :: L'))) (kidsBin true e (h :: tl))
          · exact hun
          · rfl
    · rfl

theorem guardedRoot_complete (k : ℕ) (L : List Step) (av : Finset ℕ) (ws : List ℕ) (e : ℕ)
    (hav : ∀ u ∈ av, Bounded u)
    (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup)
    (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length + notCount L = k + 2) : guarded_root k (notCount L) e ws = true := by
  have hwB : ∀ u ∈ ws, Bounded u := fun u hu => hav u ((hm u).mp hu).1
  change Bool.rec _ true (isGoal ws) = true
  cases hg : isGoal ws
  · dsimp only
    cases L with
    | nil =>
      have e1 := single_of hn ((hm fullM).mpr ⟨hti, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
    | cons g L' =>
      cases g with
      | bi a b z =>
        have hnt : notCount (.bi a b z :: L') = notCount L' := by simp [notCount, Step.isNot]
        have hzB : Bounded z := by
          have hz' := hti.1.2.2.2.1
          simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · exact bounded_and (hav a hti.1.1)
          · exact bounded_or (hav a hti.1.1) (hav b hti.1.2.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child_bi av a b z L' ws e k hav hti
          (by simpa using hl) hn hm he
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsBinRoot_hit (Nat.ble 1 (notCount L')) e ws a b z ka kb
          hwB hzB hn ha hb hti.1.2.2.1 hti.1.2.2.2.1 hti.1.2.2.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hbin : anyK (guarded_node k (notCount L')) (kidsBinRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guarded_node_complete k L' (insert z av) z kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hnt]
        cases hb : Nat.ble 1 (notCount L') <;> rw [hb] at hbin <;> simp [hbin]
      | un a z =>
        have hnt : notCount (.un a z :: L') = notCount L' + 1 := by simp [notCount, Step.isNot]; omega
        have hble1 : Nat.ble 1 (notCount (.un a z :: L')) = true := by
          rw [hnt]; exact Nat.ble_eq_true_of_le (by omega)
        have hpred : Nat.pred (notCount (.un a z :: L')) = notCount L' := by rw [hnt]; rfl
        have hzB : Bounded z := hti.1.2.1 ▸ bounded_negN (hav a hti.1.1)
        have hav' : ∀ u ∈ insert z av, Bounded u := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hzB
          · exact hav u hu'
        obtain ⟨ka, slack, ha, hz, hkept⟩ := step_child_un av a z L' ws e k hav hti
          (by simpa using hl) hn hm he
        have hzEq : z = negN a := hti.1.2.1
        subst hzEq
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsUnRoot_hit (Nat.ble 1 (notCount L')) e ws a ka
          hwB hn ha hti.1.2.2 hz slack (fun kept hk => (hkept kept hk).1)
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        have hun : anyK (guarded_node k (notCount L')) (kidsUnRoot (Nat.ble 1 (notCount L')) e ws) = true := by
          apply anyK_of_mem _ _ _ hc
          exact guarded_node_complete k L' (insert (negN a) av) (negN a) kept _ hav' hti.2.2.2 hno.2 (by simpa using hl) (hnd hkn) hmem
            (by simp only [List.length_cons, notCount, Step.isNot] at hkl he ⊢; omega)
            (normal_head_ord hno.1 hti.2.2.2)
        rw [hble1, hpred]
        cases anyK (guarded_node k (notCount (.un a (negN a) :: L'))) (kidsBinRoot true e ws)
        · exact hun
        · rfl
  · rfl

theorem extract_guarded (k : ℕ) (inp : List ℕ) (hnd : inp.Nodup) (hinpB : ∀ u ∈ inp, Bounded u)
    (L : List Step) (hrun : run fullM inp.toFinset L) (hlen : L.length ≤ k + 1) :
    ∃ (ws : List ℕ) (t : ℕ),
      ws.Sublist inp ∧ ws.length + t ≤ k + 2 ∧ t ≤ notCount L ∧
      cutFull (Nat.ble 1 t) ws = true ∧
      guarded_root k t (k + 2 - ws.length - t) ws = true := by
  classical
  obtain ⟨L1, hl1, hn1, ht1⟩ := tighten fullM L inp.toFinset hrun
  obtain ⟨L2, hl2, hn2, ht2, hno2⟩ := sort_normal_tight fullM L1 inp.toFinset ht1
  have havB : ∀ u ∈ inp.toFinset, Bounded u := fun u hu => hinpB u (List.mem_toFinset.mp hu)
  let ws := inp.filter (fun v => decide (used fullM L2 v))
  have hsub : ws.Sublist inp := List.filter_sublist
  have hwsnd : ws.Nodup := hnd.filter _
  have hwsmem : ∀ v, v ∈ ws ↔ v ∈ inp.toFinset ∧ used fullM L2 v := by
    intro v; simp [ws]
  have hwsB : ∀ u ∈ ws, Bounded u := fun u hu => hinpB u (hsub.subset hu)
  have hcard : ws.length + notCount L2 ≤ L2.length + 1 :=
    frontier_card fullM L2 inp.toFinset ws ht2 hwsnd (fun v hv => (hwsmem v).mp hv)
  have hcut : cutFull (Nat.ble 1 (notCount L2)) ws = true := by
    apply cutFull_of _ ws hwsB
    intro i hi
    obtain ⟨w, hw, hu, hb⟩ := run_sep_t i hi L2 inp.toFinset havB (run_of_tight fullM L2 _ ht2)
    exact ⟨w, (hwsmem w).mpr ⟨hw, hu⟩, hb⟩
  refine ⟨ws, notCount L2, hsub, by omega, by omega, hcut, ?_⟩
  exact guardedRoot_complete k L2 inp.toFinset ws (k + 2 - ws.length - notCount L2) havB ht2 hno2
    (by omega) hwsnd hwsmem (by omega)

theorem cons_false_guard (f : ℕ → List ℕ → Bool) (e : ℕ) (w : List ℕ) (l : List (ℕ × List ℕ))
    (head : f e w = false) (tail : anyK f l = false) : anyK f ((e,w) :: l) = false := by
  change Bool.rec _ true (f e w) = false
  rw [head]
  exact tail

theorem replace_false_guard (f : ℕ → List ℕ → Bool) {xs ys : List (ℕ × List ℕ)}
    (hxy : xs = ys) (hy : anyK f ys = false) : anyK f xs = false := hxy ▸ hy

theorem guardedRoot_split_zero (k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (guarded_node k 0) (kidsBinRoot false e ws) = false) : guarded_root k 0 e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb0 : Nat.ble 1 0 = false := rfl
  rw [hb0]; exact hbin

theorem guardedRoot_split_pos (k t e : ℕ) (ws : List ℕ) (hg : isGoal ws = false)
    (hbin : anyK (guarded_node k (t + 1)) (kidsBinRoot true e ws) = false)
    (hun : anyK (guarded_node k t) (kidsUnRoot (Nat.ble 1 t) e ws) = false) : guarded_root k (t + 1) e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hb1 : Nat.ble 1 (t + 1) = true := Nat.ble_eq_true_of_le (by omega)
  rw [hb1, hbin]; exact hun

end Dec01Guarded

namespace Dec01Guarded
open Ordered Dec01GridOrdered ColourReflection PEqualNP.CircuitLowerBounds
theorem guardedLower {d T k : Nat} {rs roots inp : List Nat} (s : Samples d rs) (hd : d &&& mask256 = d)
    (hR : roots.map (projBit rs) = inp) (hT : projBit rs T = fullM)
    (nd : inp.Nodup) (bounded : ∀ x ∈ inp, Bounded x)
    (checks : ∀ ws ∈ inp.sublists, ∀ t ∈ List.range (k+2),
      (decide (ws.length + t ≤ k+2) && cutFull (Nat.ble 1 t) ws) = true → guarded_root k t (k+2-ws.length-t) ws = false) : Lower d roots T (k+2) := by
  intro p bank hr ha
  by_contra! small
  obtain ⟨gs,hl,hop,sup⟩ := realise s hd hr
  obtain ⟨i,hi⟩ := address (sup T ha)
  rw [hR,hT] at hi
  have boundRaw : ∀ x ∈ inp ++ [0,allM], Bounded x := by
    intro x h; rcases List.mem_append.mp h with hx | hx
    · exact bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact bounded_zero
      · exact bounded_allM
  have held : ∀ x ∈ inp ++ [0,allM], holds inp.toFinset x := by
    intro x h; rcases List.mem_append.mp h with h | h
    · exact .inr (.inr (List.mem_toFinset.mpr h))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.imp_right Or.inl
  obtain ⟨L,hlen,_,run⟩ := compile_all (by decide) true gs i _ _ hop boundRaw held hi
  obtain ⟨ws,t,hsub,hcard,ht,hcut,hit⟩ := extract_guarded k inp nd bounded L run (by omega)
  have n := notLength L
  have tt : t ∈ List.range (k+2) := List.mem_range.mpr (by omega)
  have no := checks ws (List.mem_sublists.mpr hsub) t tt (by simp [hcard,hcut])
  rw [no] at hit; contradiction

end Dec01Guarded

namespace Grid123672Minors
open ColourReflection
def target : Nat := (0x8d493146a498a352 <<< 192) ||| (0x4c51a92628d49314 <<< 128) ||| (0x6a498a3524c51a92 <<< 64) ||| 0x628d493146a498a3
def m4 : CutSpec := ⟨0x1fffc1f, [0x7c00, 0xf8000, 0x1f00000, 0x108401, 0x210802, 0x421004, 0x842008], 11⟩
end Grid123672Minors

namespace OrderedMinor4
open Ordered ColourReflection Grid123672Minors
def posRows : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23]
def negRows : List Nat := [2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24, 2, 3, 4, 10, 13, 14, 16, 17, 19, 20, 22, 24]
def samples : List Nat := (List.range 150).map (fun i => posRows.getD (i % 96) 0) ++ (List.range 150).map (fun i => negRows.getD (i % 96) 0)
def x0 : Nat := (0xe00e00e00e0 <<< 256) ||| (0xe00e00e00e00e00 <<< 192) ||| (0xe00e00e00e00ffff <<< 128) ||| (0xff00000000000000 <<< 64) ||| 0xffffff000000
def x1 : Nat := (0x700700700 <<< 256) ||| (0x7007007007007007 <<< 192) ||| (0x700700703f0000 <<< 128) ||| (0xff <<< 64) ||| 0xffff000000000000
def x2 : Nat := (0x3803803803 <<< 256) ||| (0x8038038038038038 <<< 192) ||| (0x380380380000000 <<< 128) ||| (0xffffff00 <<< 64)
def x3 : Nat := (0x20820820820 <<< 256) ||| (0x8208208208208208 <<< 192) ||| (0x20820820823f0000 <<< 128) ||| (0xfff00000000 <<< 64) ||| 0xfff000000000fff
def x4 : Nat := (0x100100100 <<< 256) ||| (0x1001001001001001 <<< 192) ||| (0x1001001000000f <<< 128) ||| (0xfffff000000fff00 <<< 64) ||| 0xffffff000
def x5 : Nat := (0x5205205205 <<< 256) ||| (0x2052052052052052 <<< 192) ||| (0x52052052040fff0 <<< 128) ||| 0xfff000000000
def x6 : Nat := (0x48048048048 <<< 256) ||| (0x480480480480480 <<< 192) ||| (0x4804804804800000 <<< 128) ||| (0xfff000ff <<< 64) ||| 0xf000000000000000
def inputs : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws0 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws1 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws2 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def ws3 : List Nat := [x0, x1, x2, x3, x4, x5, x6]
def legalRoots : List (List Nat × Nat) := [(ws0, 1), (ws1, 2), (ws2, 3), (ws3, 4)]
end OrderedMinor4

namespace OrderedMinor4
open Ordered ColourReflection Grid123672Minors
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classified : ∀ ws ∈ inputs.sublists, ∀ t ∈ List.range 11, (decide (ws.length + t ≤ 11) && cutFull (Nat.ble 1 t) ws) = true → (ws,t) ∈ legalRoots := by decide +kernel
end OrderedMinor4

namespace Dec01OrderedSplit
open Ordered

theorem nodeZero (k e : Nat) (ws : List Nat) (hg : isGoal ws = false)
    (h : anyK (node k 0) (kidsBin false e ws) = false) : node (k+1) 0 e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  exact h

theorem nodePos (k t e : Nat) (ws : List Nat) (hg : isGoal ws = false)
    (h : anyK (node k (t+1)) (kidsBin true e ws) = false)
    (u : anyK (node k t) (kidsUn (Nat.ble 1 t) e ws) = false) : node (k+1) (t+1) e ws = false := by
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hpos : Nat.ble 1 (t+1) = true := Nat.ble_eq_true_of_le (by omega)
  rw [hpos,h]; exact u

theorem blockOne {f : Nat → List Nat → Bool} {xs : List (Nat × List Nat)} {i e : Nat} {ws : List Nat}
    (lookup : (xs.drop i).head? = some (e,ws)) (closed : f e ws = false) :
    anyK f ((xs.drop i).take 1) = false := by
  cases hl : xs.drop i with
  | nil => simp [hl] at lookup
  | cons p ps =>
    simp only [hl,List.head?_cons,Option.some.injEq] at lookup
    subst p
    simpa [anyK,closed]

end Dec01OrderedSplit

namespace Dec01Guarded
open Ordered
theorem nodeZero (k e : Nat) (ws : List Nat) (hg : isGoal ws = false)
    (h : anyK (guarded_node k 0) (kidsBin false e ws) = false) : guarded_node (k+1) 0 e ws = false := by
  simp only [guarded_node]
  split <;> try rfl
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  exact h

theorem nodePos (k t e : Nat) (ws : List Nat) (hg : isGoal ws = false)
    (h : anyK (guarded_node k (t+1)) (kidsBin true e ws) = false)
    (u : anyK (guarded_node k t) (kidsUn (Nat.ble 1 t) e ws) = false) : guarded_node (k+1) (t+1) e ws = false := by
  simp only [guarded_node]
  split <;> try rfl
  change Bool.rec _ true (isGoal ws) = false
  rw [hg]; dsimp only
  have hpos : Nat.ble 1 (t+1) = true := Nat.ble_eq_true_of_le (by omega)
  rw [hpos,h]; exact u

end Dec01Guarded

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
def o4_0_v7 : Nat := x0 ||| x1
def o4_0_v8 : Nat := x0 ||| x2
def o4_0_v9 : Nat := x0 &&& x3
def o4_0_v10 : Nat := x0 ||| x3
def o4_0_v11 : Nat := x0 &&& x4
def o4_0_v12 : Nat := x0 ||| x4
def o4_0_v13 : Nat := x0 &&& x5
def o4_0_v14 : Nat := x0 ||| x5
def o4_0_v15 : Nat := x0 &&& x6
def o4_0_v16 : Nat := x0 ||| x6
def o4_0_v17 : Nat := x1 ||| x2
def o4_0_v18 : Nat := x1 &&& x3
def o4_0_v19 : Nat := x1 ||| x3
def o4_0_v20 : Nat := x1 &&& x4
def o4_0_v21 : Nat := x1 ||| x4
def o4_0_v22 : Nat := x1 &&& x5
def o4_0_v23 : Nat := x1 ||| x5
def o4_0_v24 : Nat := x1 &&& x6
def o4_0_v25 : Nat := x1 ||| x6
def o4_0_v26 : Nat := x2 &&& x3
def o4_0_v27 : Nat := x2 ||| x3
def o4_0_v28 : Nat := x2 &&& x4
def o4_0_v29 : Nat := x2 ||| x4
def o4_0_v30 : Nat := x2 &&& x5
def o4_0_v31 : Nat := x2 ||| x5
def o4_0_v32 : Nat := x2 &&& x6
def o4_0_v33 : Nat := x2 ||| x6
def o4_0_v34 : Nat := x3 ||| x4
def o4_0_v35 : Nat := x3 ||| x5
def o4_0_v36 : Nat := x3 ||| x6
def o4_0_v37 : Nat := x4 ||| x5
def o4_0_v38 : Nat := x4 ||| x6
def o4_0_v39 : Nat := x5 ||| x6
def o4_0_v40 : Nat := o4_0_v13 ||| x1
def o4_0_v41 : Nat := o4_0_v13 ||| x2
def o4_0_v42 : Nat := o4_0_v13 ||| x3
def o4_0_v43 : Nat := o4_0_v13 ||| x4
def o4_0_v44 : Nat := o4_0_v13 ||| x6
def o4_0_v45 : Nat := o4_0_v16 ||| x1
def o4_0_v46 : Nat := o4_0_v16 ||| x2
def o4_0_v47 : Nat := o4_0_v16 ||| x3
def o4_0_v48 : Nat := o4_0_v16 ||| x4
def o4_0_v49 : Nat := o4_0_v16 ||| x5
def o4_0_v50 : Nat := o4_0_v17 ||| x0
def o4_0_v51 : Nat := o4_0_v17 &&& x3
def o4_0_v52 : Nat := o4_0_v17 ||| x3
def o4_0_v53 : Nat := o4_0_v17 &&& x4
def o4_0_v54 : Nat := o4_0_v17 ||| x4
def o4_0_v55 : Nat := o4_0_v17 &&& x5
def o4_0_v56 : Nat := o4_0_v17 ||| x5
def o4_0_v57 : Nat := o4_0_v17 &&& x6
def o4_0_v58 : Nat := o4_0_v17 ||| x6
def o4_0_v59 : Nat := o4_0_v19 ||| x0
def o4_0_v60 : Nat := o4_0_v19 ||| x4
def o4_0_v61 : Nat := o4_0_v19 ||| x5
def o4_0_v62 : Nat := o4_0_v19 ||| x6
def o4_0_v63 : Nat := o4_0_v21 ||| x0
def o4_0_v64 : Nat := o4_0_v21 ||| x5
def o4_0_v65 : Nat := o4_0_v21 ||| x6
def o4_0_v66 : Nat := o4_0_v23 ||| x0
def o4_0_v67 : Nat := o4_0_v23 ||| x6
def o4_0_v68 : Nat := o4_0_v27 ||| x0
def o4_0_v69 : Nat := o4_0_v27 ||| x4
def o4_0_v70 : Nat := o4_0_v27 ||| x5
def o4_0_v71 : Nat := o4_0_v27 ||| x6
def o4_0_v72 : Nat := o4_0_v29 ||| x0
def o4_0_v73 : Nat := o4_0_v29 ||| x5
def o4_0_v74 : Nat := o4_0_v29 ||| x6
def o4_0_v75 : Nat := o4_0_v31 ||| x0
def o4_0_v76 : Nat := o4_0_v31 ||| x6
def o4_0_v77 : Nat := o4_0_v34 &&& x0
def o4_0_v78 : Nat := o4_0_v34 ||| x0
def o4_0_v79 : Nat := o4_0_v34 &&& x1
def o4_0_v80 : Nat := o4_0_v34 &&& x2
def o4_0_v81 : Nat := o4_0_v34 ||| x5
def o4_0_v82 : Nat := o4_0_v34 ||| x6
def o4_0_v83 : Nat := o4_0_v35 &&& x0
def o4_0_v84 : Nat := o4_0_v35 ||| x0
def o4_0_v85 : Nat := o4_0_v35 &&& x1
def o4_0_v86 : Nat := o4_0_v35 &&& x2
def o4_0_v87 : Nat := o4_0_v35 ||| x6
def o4_0_v88 : Nat := o4_0_v37 &&& x0
def o4_0_v89 : Nat := o4_0_v37 ||| x0
def o4_0_v90 : Nat := o4_0_v37 &&& x1
def o4_0_v91 : Nat := o4_0_v37 &&& x2
def o4_0_v92 : Nat := o4_0_v37 ||| x6
def o4_0_v93 : Nat := o4_0_v38 &&& x0
def o4_0_v94 : Nat := o4_0_v38 &&& x1
def o4_0_v95 : Nat := o4_0_v38 &&& x2
def y4_0_0B := kidsBinRoot true 3 ws0
def y4_0_1W : List Nat := [o4_0_v13, x0, x1, x2, x3, x4, x6]
def y4_0_1B := kidsBin true 2 y4_0_1W
def y4_0_1U := kidsUn false 2 y4_0_1W
def y4_0_2W : List Nat := [o4_0_v16, x1, x2, x3, x4, x5]
def y4_0_2B := kidsBin true 3 y4_0_2W
def y4_0_3W : List Nat := [o4_0_v13, o4_0_v16, x1, x2, x3, x4]
def y4_0_3B := kidsBin true 2 y4_0_3W
def y4_0_3U := kidsUn false 2 y4_0_3W
def y4_0_2U := kidsUn false 3 y4_0_2W
def y4_0_4W : List Nat := [o4_0_v17, x2, x0, x3, x4, x5, x6]
def y4_0_4B := kidsBin true 2 y4_0_4W
def y4_0_4U := kidsUn false 2 y4_0_4W
def y4_0_5W : List Nat := [o4_0_v17, x1, x0, x3, x4, x5, x6]
def y4_0_5B := kidsBin true 2 y4_0_5W
def y4_0_5U := kidsUn false 2 y4_0_5W
def y4_0_6W : List Nat := [o4_0_v19, x3, x0, x2, x4, x5, x6]
def y4_0_6B := kidsBin true 2 y4_0_6W
def y4_0_6U := kidsUn false 2 y4_0_6W
def y4_0_7W : List Nat := [o4_0_v21, x1, x0, x2, x3, x5, x6]
def y4_0_7B := kidsBin true 2 y4_0_7W
def y4_0_7U := kidsUn false 2 y4_0_7W
def y4_0_8W : List Nat := [o4_0_v23, x5, x0, x2, x3, x4, x6]
def y4_0_8B := kidsBin true 2 y4_0_8W
def y4_0_8U := kidsUn false 2 y4_0_8W
def y4_0_9W : List Nat := [o4_0_v23, x1, x0, x2, x3, x4, x6]
def y4_0_9B := kidsBin true 2 y4_0_9W
def y4_0_9U := kidsUn false 2 y4_0_9W
def y4_0_10W : List Nat := [o4_0_v23, x0, x2, x3, x4, x6]
def y4_0_10B := kidsBin true 3 y4_0_10W
def y4_0_10U := kidsUn false 3 y4_0_10W
def y4_0_11W : List Nat := [o4_0_v27, x2, x0, x1, x4, x5, x6]
def y4_0_11B := kidsBin true 2 y4_0_11W
def y4_0_11U := kidsUn false 2 y4_0_11W
def y4_0_12W : List Nat := [o4_0_v29, x2, x4, x0, x1, x3, x5, x6]
def y4_0_12B := kidsBin true 1 y4_0_12W
def y4_0_12U := kidsUn false 1 y4_0_12W
def y4_0_13W : List Nat := [o4_0_v29, x4, x0, x1, x3, x5, x6]
def y4_0_13B := kidsBin true 2 y4_0_13W
def y4_0_13U := kidsUn false 2 y4_0_13W
def y4_0_14W : List Nat := [o4_0_v31, x5, x0, x1, x3, x4, x6]
def y4_0_14B := kidsBin true 2 y4_0_14W
def y4_0_14U := kidsUn false 2 y4_0_14W
def y4_0_15W : List Nat := [o4_0_v31, x2, x0, x1, x3, x4, x6]
def y4_0_15B := kidsBin true 2 y4_0_15W
def y4_0_15U := kidsUn false 2 y4_0_15W
def y4_0_16W : List Nat := [o4_0_v31, x0, x1, x3, x4, x6]
def y4_0_16B := kidsBin true 3 y4_0_16W
def y4_0_16U := kidsUn false 3 y4_0_16W
def y4_0_17W : List Nat := [o4_0_v34, x3, x0, x1, x2, x5, x6]
def y4_0_17B := kidsBin true 2 y4_0_17W
def y4_0_17U := kidsUn false 2 y4_0_17W
def y4_0_18W : List Nat := [o4_0_v35, x3, x0, x1, x2, x4, x6]
def y4_0_18B := kidsBin true 2 y4_0_18W
def y4_0_18U := kidsUn false 2 y4_0_18W
def y4_0_19W : List Nat := [o4_0_v37, x4, x5, x0, x1, x2, x3, x6]
def y4_0_19B := kidsBin true 1 y4_0_19W
def y4_0_19U := kidsUn false 1 y4_0_19W
def y4_0_20W : List Nat := [o4_0_v37, x5, x0, x1, x2, x3, x6]
def y4_0_20B := kidsBin true 2 y4_0_20W
def y4_0_20U := kidsUn false 2 y4_0_20W
def y4_0_21W : List Nat := [o4_0_v37, x4, x0, x1, x2, x3, x6]
def y4_0_21B := kidsBin true 2 y4_0_21W
def y4_0_21U := kidsUn false 2 y4_0_21W
def y4_0_22W : List Nat := [o4_0_v38, x6, x0, x1, x2, x3, x5]
def y4_0_22B := kidsBin true 2 y4_0_22W
def y4_0_22U := kidsUn false 2 y4_0_22W
def y4_0_0U := kidsUnRoot false 3 ws0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp0 : anyK (guarded_node 8 1) ((y4_0_1B.drop 0).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp5 : anyK (guarded_node 8 1) ((y4_0_1B.drop 5).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp10 : anyK (guarded_node 8 1) ((y4_0_1B.drop 10).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp14 : anyK (guarded_node 8 1) ((y4_0_1B.drop 14).take 11) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp25 : anyK (guarded_node 8 1) ((y4_0_1B.drop 25).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp41 : anyK (guarded_node 8 1) ((y4_0_1B.drop 41).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1Bp57 : anyK (guarded_node 8 1) ((y4_0_1B.drop 57).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1BEnd : anyK (guarded_node 8 1) (y4_0_1B.drop 60) = false := by decide +kernel
theorem y4_0_1Bj57 : anyK (guarded_node 8 1) (y4_0_1B.drop 57) = false := chainK _ _ 57 3 60 rfl y4_0_1Bp57 y4_0_1BEnd
theorem y4_0_1Bj41 : anyK (guarded_node 8 1) (y4_0_1B.drop 41) = false := chainK _ _ 41 16 57 rfl y4_0_1Bp41 y4_0_1Bj57
theorem y4_0_1Bj25 : anyK (guarded_node 8 1) (y4_0_1B.drop 25) = false := chainK _ _ 25 16 41 rfl y4_0_1Bp25 y4_0_1Bj41
theorem y4_0_1Bj14 : anyK (guarded_node 8 1) (y4_0_1B.drop 14) = false := chainK _ _ 14 11 25 rfl y4_0_1Bp14 y4_0_1Bj25
theorem y4_0_1Bj10 : anyK (guarded_node 8 1) (y4_0_1B.drop 10) = false := chainK _ _ 10 4 14 rfl y4_0_1Bp10 y4_0_1Bj14
theorem y4_0_1Bj5 : anyK (guarded_node 8 1) (y4_0_1B.drop 5) = false := chainK _ _ 5 5 10 rfl y4_0_1Bp5 y4_0_1Bj10
theorem y4_0_1Bj0 : anyK (guarded_node 8 1) (y4_0_1B.drop 0) = false := chainK _ _ 0 5 5 rfl y4_0_1Bp0 y4_0_1Bj5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_1UEnd : anyK (guarded_node 8 0) (y4_0_1U.drop 0) = false := by decide +kernel
theorem y4_0_1 : guarded_node 9 1 2 y4_0_1W = false := Dec01Guarded.nodePos 8 0 2 y4_0_1W (by decide) y4_0_1Bj0 y4_0_1UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_3Bp0 : anyK (guarded_node 7 1) ((y4_0_3B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_3Bp16 : anyK (guarded_node 7 1) ((y4_0_3B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_3Bp32 : anyK (guarded_node 7 1) ((y4_0_3B.drop 32).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_3BEnd : anyK (guarded_node 7 1) (y4_0_3B.drop 39) = false := by decide +kernel
theorem y4_0_3Bj32 : anyK (guarded_node 7 1) (y4_0_3B.drop 32) = false := chainK _ _ 32 7 39 rfl y4_0_3Bp32 y4_0_3BEnd
theorem y4_0_3Bj16 : anyK (guarded_node 7 1) (y4_0_3B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_3Bp16 y4_0_3Bj32
theorem y4_0_3Bj0 : anyK (guarded_node 7 1) (y4_0_3B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_3Bp0 y4_0_3Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_3UEnd : anyK (guarded_node 7 0) (y4_0_3U.drop 0) = false := by decide +kernel
theorem y4_0_3 : guarded_node 8 1 2 y4_0_3W = false := Dec01Guarded.nodePos 7 0 2 y4_0_3W (by decide) y4_0_3Bj0 y4_0_3UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2Bp0 : anyK (guarded_node 8 1) ((y4_0_2B.drop 0).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2Bp4 : anyK (guarded_node 8 1) ((y4_0_2B.drop 4).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2Bp8 : anyK (guarded_node 8 1) ((y4_0_2B.drop 8).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2Bp11 : anyK (guarded_node 8 1) ((y4_0_2B.drop 11).take 1) = false := blockOne (f := (guarded_node 8 1)) (xs := y4_0_2B) (i := 11) (e := 2) (ws := y4_0_3W) (by decide +kernel) y4_0_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2Bp12 : anyK (guarded_node 8 1) ((y4_0_2B.drop 12).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2BEnd : anyK (guarded_node 8 1) (y4_0_2B.drop 13) = false := by decide +kernel
theorem y4_0_2Bj12 : anyK (guarded_node 8 1) (y4_0_2B.drop 12) = false := chainK _ _ 12 1 13 rfl y4_0_2Bp12 y4_0_2BEnd
theorem y4_0_2Bj11 : anyK (guarded_node 8 1) (y4_0_2B.drop 11) = false := chainK _ _ 11 1 12 rfl y4_0_2Bp11 y4_0_2Bj12
theorem y4_0_2Bj8 : anyK (guarded_node 8 1) (y4_0_2B.drop 8) = false := chainK _ _ 8 3 11 rfl y4_0_2Bp8 y4_0_2Bj11
theorem y4_0_2Bj4 : anyK (guarded_node 8 1) (y4_0_2B.drop 4) = false := chainK _ _ 4 4 8 rfl y4_0_2Bp4 y4_0_2Bj8
theorem y4_0_2Bj0 : anyK (guarded_node 8 1) (y4_0_2B.drop 0) = false := chainK _ _ 0 4 4 rfl y4_0_2Bp0 y4_0_2Bj4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_2UEnd : anyK (guarded_node 8 0) (y4_0_2U.drop 0) = false := by decide +kernel
theorem y4_0_2 : guarded_node 9 1 3 y4_0_2W = false := Dec01Guarded.nodePos 8 0 3 y4_0_2W (by decide) y4_0_2Bj0 y4_0_2UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_4Bp0 : anyK (guarded_node 8 1) ((y4_0_4B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_4Bp16 : anyK (guarded_node 8 1) ((y4_0_4B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_4Bp32 : anyK (guarded_node 8 1) ((y4_0_4B.drop 32).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_4Bp48 : anyK (guarded_node 8 1) ((y4_0_4B.drop 48).take 9) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_4BEnd : anyK (guarded_node 8 1) (y4_0_4B.drop 57) = false := by decide +kernel
theorem y4_0_4Bj48 : anyK (guarded_node 8 1) (y4_0_4B.drop 48) = false := chainK _ _ 48 9 57 rfl y4_0_4Bp48 y4_0_4BEnd
theorem y4_0_4Bj32 : anyK (guarded_node 8 1) (y4_0_4B.drop 32) = false := chainK _ _ 32 16 48 rfl y4_0_4Bp32 y4_0_4Bj48
theorem y4_0_4Bj16 : anyK (guarded_node 8 1) (y4_0_4B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_4Bp16 y4_0_4Bj32
theorem y4_0_4Bj0 : anyK (guarded_node 8 1) (y4_0_4B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_4Bp0 y4_0_4Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_4UEnd : anyK (guarded_node 8 0) (y4_0_4U.drop 0) = false := by decide +kernel
theorem y4_0_4 : guarded_node 9 1 2 y4_0_4W = false := Dec01Guarded.nodePos 8 0 2 y4_0_4W (by decide) y4_0_4Bj0 y4_0_4UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_5Bp0 : anyK (guarded_node 8 1) ((y4_0_5B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_5Bp16 : anyK (guarded_node 8 1) ((y4_0_5B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_5Bp32 : anyK (guarded_node 8 1) ((y4_0_5B.drop 32).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_5Bp48 : anyK (guarded_node 8 1) ((y4_0_5B.drop 48).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_5BEnd : anyK (guarded_node 8 1) (y4_0_5B.drop 56) = false := by decide +kernel
theorem y4_0_5Bj48 : anyK (guarded_node 8 1) (y4_0_5B.drop 48) = false := chainK _ _ 48 8 56 rfl y4_0_5Bp48 y4_0_5BEnd
theorem y4_0_5Bj32 : anyK (guarded_node 8 1) (y4_0_5B.drop 32) = false := chainK _ _ 32 16 48 rfl y4_0_5Bp32 y4_0_5Bj48
theorem y4_0_5Bj16 : anyK (guarded_node 8 1) (y4_0_5B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_5Bp16 y4_0_5Bj32
theorem y4_0_5Bj0 : anyK (guarded_node 8 1) (y4_0_5B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_5Bp0 y4_0_5Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_5UEnd : anyK (guarded_node 8 0) (y4_0_5U.drop 0) = false := by decide +kernel
theorem y4_0_5 : guarded_node 9 1 2 y4_0_5W = false := Dec01Guarded.nodePos 8 0 2 y4_0_5W (by decide) y4_0_5Bj0 y4_0_5UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_6Bp0 : anyK (guarded_node 8 1) ((y4_0_6B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_6Bp16 : anyK (guarded_node 8 1) ((y4_0_6B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_6Bp32 : anyK (guarded_node 8 1) ((y4_0_6B.drop 32).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_6BEnd : anyK (guarded_node 8 1) (y4_0_6B.drop 45) = false := by decide +kernel
theorem y4_0_6Bj32 : anyK (guarded_node 8 1) (y4_0_6B.drop 32) = false := chainK _ _ 32 13 45 rfl y4_0_6Bp32 y4_0_6BEnd
theorem y4_0_6Bj16 : anyK (guarded_node 8 1) (y4_0_6B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_6Bp16 y4_0_6Bj32
theorem y4_0_6Bj0 : anyK (guarded_node 8 1) (y4_0_6B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_6Bp0 y4_0_6Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_6UEnd : anyK (guarded_node 8 0) (y4_0_6U.drop 0) = false := by decide +kernel
theorem y4_0_6 : guarded_node 9 1 2 y4_0_6W = false := Dec01Guarded.nodePos 8 0 2 y4_0_6W (by decide) y4_0_6Bj0 y4_0_6UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7Bp0 : anyK (guarded_node 8 1) ((y4_0_7B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7Bp16 : anyK (guarded_node 8 1) ((y4_0_7B.drop 16).take 11) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7Bp27 : anyK (guarded_node 8 1) ((y4_0_7B.drop 27).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7Bp43 : anyK (guarded_node 8 1) ((y4_0_7B.drop 43).take 15) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7Bp58 : anyK (guarded_node 8 1) ((y4_0_7B.drop 58).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7BEnd : anyK (guarded_node 8 1) (y4_0_7B.drop 60) = false := by decide +kernel
theorem y4_0_7Bj58 : anyK (guarded_node 8 1) (y4_0_7B.drop 58) = false := chainK _ _ 58 2 60 rfl y4_0_7Bp58 y4_0_7BEnd
theorem y4_0_7Bj43 : anyK (guarded_node 8 1) (y4_0_7B.drop 43) = false := chainK _ _ 43 15 58 rfl y4_0_7Bp43 y4_0_7Bj58
theorem y4_0_7Bj27 : anyK (guarded_node 8 1) (y4_0_7B.drop 27) = false := chainK _ _ 27 16 43 rfl y4_0_7Bp27 y4_0_7Bj43
theorem y4_0_7Bj16 : anyK (guarded_node 8 1) (y4_0_7B.drop 16) = false := chainK _ _ 16 11 27 rfl y4_0_7Bp16 y4_0_7Bj27
theorem y4_0_7Bj0 : anyK (guarded_node 8 1) (y4_0_7B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_7Bp0 y4_0_7Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_7UEnd : anyK (guarded_node 8 0) (y4_0_7U.drop 0) = false := by decide +kernel
theorem y4_0_7 : guarded_node 9 1 2 y4_0_7W = false := Dec01Guarded.nodePos 8 0 2 y4_0_7W (by decide) y4_0_7Bj0 y4_0_7UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_8Bp0 : anyK (guarded_node 8 1) ((y4_0_8B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_8Bp16 : anyK (guarded_node 8 1) ((y4_0_8B.drop 16).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_8Bp23 : anyK (guarded_node 8 1) ((y4_0_8B.drop 23).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_8Bp39 : anyK (guarded_node 8 1) ((y4_0_8B.drop 39).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_8BEnd : anyK (guarded_node 8 1) (y4_0_8B.drop 52) = false := by decide +kernel
theorem y4_0_8Bj39 : anyK (guarded_node 8 1) (y4_0_8B.drop 39) = false := chainK _ _ 39 13 52 rfl y4_0_8Bp39 y4_0_8BEnd
theorem y4_0_8Bj23 : anyK (guarded_node 8 1) (y4_0_8B.drop 23) = false := chainK _ _ 23 16 39 rfl y4_0_8Bp23 y4_0_8Bj39
theorem y4_0_8Bj16 : anyK (guarded_node 8 1) (y4_0_8B.drop 16) = false := chainK _ _ 16 7 23 rfl y4_0_8Bp16 y4_0_8Bj23
theorem y4_0_8Bj0 : anyK (guarded_node 8 1) (y4_0_8B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_8Bp0 y4_0_8Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_8UEnd : anyK (guarded_node 8 0) (y4_0_8U.drop 0) = false := by decide +kernel
theorem y4_0_8 : guarded_node 9 1 2 y4_0_8W = false := Dec01Guarded.nodePos 8 0 2 y4_0_8W (by decide) y4_0_8Bj0 y4_0_8UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_9Bp0 : anyK (guarded_node 8 1) ((y4_0_9B.drop 0).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_9Bp14 : anyK (guarded_node 8 1) ((y4_0_9B.drop 14).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_9Bp30 : anyK (guarded_node 8 1) ((y4_0_9B.drop 30).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_9Bp46 : anyK (guarded_node 8 1) ((y4_0_9B.drop 46).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_9BEnd : anyK (guarded_node 8 1) (y4_0_9B.drop 50) = false := by decide +kernel
theorem y4_0_9Bj46 : anyK (guarded_node 8 1) (y4_0_9B.drop 46) = false := chainK _ _ 46 4 50 rfl y4_0_9Bp46 y4_0_9BEnd
theorem y4_0_9Bj30 : anyK (guarded_node 8 1) (y4_0_9B.drop 30) = false := chainK _ _ 30 16 46 rfl y4_0_9Bp30 y4_0_9Bj46
theorem y4_0_9Bj14 : anyK (guarded_node 8 1) (y4_0_9B.drop 14) = false := chainK _ _ 14 16 30 rfl y4_0_9Bp14 y4_0_9Bj30
theorem y4_0_9Bj0 : anyK (guarded_node 8 1) (y4_0_9B.drop 0) = false := chainK _ _ 0 14 14 rfl y4_0_9Bp0 y4_0_9Bj14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_9UEnd : anyK (guarded_node 8 0) (y4_0_9U.drop 0) = false := by decide +kernel
theorem y4_0_9 : guarded_node 9 1 2 y4_0_9W = false := Dec01Guarded.nodePos 8 0 2 y4_0_9W (by decide) y4_0_9Bj0 y4_0_9UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp0 : anyK (guarded_node 8 1) ((y4_0_10B.drop 0).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp5 : anyK (guarded_node 8 1) ((y4_0_10B.drop 5).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp8 : anyK (guarded_node 8 1) ((y4_0_10B.drop 8).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp11 : anyK (guarded_node 8 1) ((y4_0_10B.drop 11).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp17 : anyK (guarded_node 8 1) ((y4_0_10B.drop 17).take 9) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp26 : anyK (guarded_node 8 1) ((y4_0_10B.drop 26).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp28 : anyK (guarded_node 8 1) ((y4_0_10B.drop 28).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp32 : anyK (guarded_node 8 1) ((y4_0_10B.drop 32).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10Bp37 : anyK (guarded_node 8 1) ((y4_0_10B.drop 37).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10BEnd : anyK (guarded_node 8 1) (y4_0_10B.drop 39) = false := by decide +kernel
theorem y4_0_10Bj37 : anyK (guarded_node 8 1) (y4_0_10B.drop 37) = false := chainK _ _ 37 2 39 rfl y4_0_10Bp37 y4_0_10BEnd
theorem y4_0_10Bj32 : anyK (guarded_node 8 1) (y4_0_10B.drop 32) = false := chainK _ _ 32 5 37 rfl y4_0_10Bp32 y4_0_10Bj37
theorem y4_0_10Bj28 : anyK (guarded_node 8 1) (y4_0_10B.drop 28) = false := chainK _ _ 28 4 32 rfl y4_0_10Bp28 y4_0_10Bj32
theorem y4_0_10Bj26 : anyK (guarded_node 8 1) (y4_0_10B.drop 26) = false := chainK _ _ 26 2 28 rfl y4_0_10Bp26 y4_0_10Bj28
theorem y4_0_10Bj17 : anyK (guarded_node 8 1) (y4_0_10B.drop 17) = false := chainK _ _ 17 9 26 rfl y4_0_10Bp17 y4_0_10Bj26
theorem y4_0_10Bj11 : anyK (guarded_node 8 1) (y4_0_10B.drop 11) = false := chainK _ _ 11 6 17 rfl y4_0_10Bp11 y4_0_10Bj17
theorem y4_0_10Bj8 : anyK (guarded_node 8 1) (y4_0_10B.drop 8) = false := chainK _ _ 8 3 11 rfl y4_0_10Bp8 y4_0_10Bj11
theorem y4_0_10Bj5 : anyK (guarded_node 8 1) (y4_0_10B.drop 5) = false := chainK _ _ 5 3 8 rfl y4_0_10Bp5 y4_0_10Bj8
theorem y4_0_10Bj0 : anyK (guarded_node 8 1) (y4_0_10B.drop 0) = false := chainK _ _ 0 5 5 rfl y4_0_10Bp0 y4_0_10Bj5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_10UEnd : anyK (guarded_node 8 0) (y4_0_10U.drop 0) = false := by decide +kernel
theorem y4_0_10 : guarded_node 9 1 3 y4_0_10W = false := Dec01Guarded.nodePos 8 0 3 y4_0_10W (by decide) y4_0_10Bj0 y4_0_10UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_11Bp0 : anyK (guarded_node 8 1) ((y4_0_11B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_11Bp16 : anyK (guarded_node 8 1) ((y4_0_11B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_11Bp32 : anyK (guarded_node 8 1) ((y4_0_11B.drop 32).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_11BEnd : anyK (guarded_node 8 1) (y4_0_11B.drop 40) = false := by decide +kernel
theorem y4_0_11Bj32 : anyK (guarded_node 8 1) (y4_0_11B.drop 32) = false := chainK _ _ 32 8 40 rfl y4_0_11Bp32 y4_0_11BEnd
theorem y4_0_11Bj16 : anyK (guarded_node 8 1) (y4_0_11B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_11Bp16 y4_0_11Bj32
theorem y4_0_11Bj0 : anyK (guarded_node 8 1) (y4_0_11B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_11Bp0 y4_0_11Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_11UEnd : anyK (guarded_node 8 0) (y4_0_11U.drop 0) = false := by decide +kernel
theorem y4_0_11 : guarded_node 9 1 2 y4_0_11W = false := Dec01Guarded.nodePos 8 0 2 y4_0_11W (by decide) y4_0_11Bj0 y4_0_11UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_12Bp0 : anyK (guarded_node 8 1) ((y4_0_12B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_12Bp16 : anyK (guarded_node 8 1) ((y4_0_12B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_12Bp32 : anyK (guarded_node 8 1) ((y4_0_12B.drop 32).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_12Bp48 : anyK (guarded_node 8 1) ((y4_0_12B.drop 48).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_12BEnd : anyK (guarded_node 8 1) (y4_0_12B.drop 54) = false := by decide +kernel
theorem y4_0_12Bj48 : anyK (guarded_node 8 1) (y4_0_12B.drop 48) = false := chainK _ _ 48 6 54 rfl y4_0_12Bp48 y4_0_12BEnd
theorem y4_0_12Bj32 : anyK (guarded_node 8 1) (y4_0_12B.drop 32) = false := chainK _ _ 32 16 48 rfl y4_0_12Bp32 y4_0_12Bj48
theorem y4_0_12Bj16 : anyK (guarded_node 8 1) (y4_0_12B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_12Bp16 y4_0_12Bj32
theorem y4_0_12Bj0 : anyK (guarded_node 8 1) (y4_0_12B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_12Bp0 y4_0_12Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_12UEnd : anyK (guarded_node 8 0) (y4_0_12U.drop 0) = false := by decide +kernel
theorem y4_0_12 : guarded_node 9 1 1 y4_0_12W = false := Dec01Guarded.nodePos 8 0 1 y4_0_12W (by decide) y4_0_12Bj0 y4_0_12UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp0 : anyK (guarded_node 8 1) ((y4_0_13B.drop 0).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp14 : anyK (guarded_node 8 1) ((y4_0_13B.drop 14).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp16 : anyK (guarded_node 8 1) ((y4_0_13B.drop 16).take 12) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp28 : anyK (guarded_node 8 1) ((y4_0_13B.drop 28).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp44 : anyK (guarded_node 8 1) ((y4_0_13B.drop 44).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp48 : anyK (guarded_node 8 1) ((y4_0_13B.drop 48).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13Bp51 : anyK (guarded_node 8 1) ((y4_0_13B.drop 51).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13BEnd : anyK (guarded_node 8 1) (y4_0_13B.drop 59) = false := by decide +kernel
theorem y4_0_13Bj51 : anyK (guarded_node 8 1) (y4_0_13B.drop 51) = false := chainK _ _ 51 8 59 rfl y4_0_13Bp51 y4_0_13BEnd
theorem y4_0_13Bj48 : anyK (guarded_node 8 1) (y4_0_13B.drop 48) = false := chainK _ _ 48 3 51 rfl y4_0_13Bp48 y4_0_13Bj51
theorem y4_0_13Bj44 : anyK (guarded_node 8 1) (y4_0_13B.drop 44) = false := chainK _ _ 44 4 48 rfl y4_0_13Bp44 y4_0_13Bj48
theorem y4_0_13Bj28 : anyK (guarded_node 8 1) (y4_0_13B.drop 28) = false := chainK _ _ 28 16 44 rfl y4_0_13Bp28 y4_0_13Bj44
theorem y4_0_13Bj16 : anyK (guarded_node 8 1) (y4_0_13B.drop 16) = false := chainK _ _ 16 12 28 rfl y4_0_13Bp16 y4_0_13Bj28
theorem y4_0_13Bj14 : anyK (guarded_node 8 1) (y4_0_13B.drop 14) = false := chainK _ _ 14 2 16 rfl y4_0_13Bp14 y4_0_13Bj16
theorem y4_0_13Bj0 : anyK (guarded_node 8 1) (y4_0_13B.drop 0) = false := chainK _ _ 0 14 14 rfl y4_0_13Bp0 y4_0_13Bj14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_13UEnd : anyK (guarded_node 8 0) (y4_0_13U.drop 0) = false := by decide +kernel
theorem y4_0_13 : guarded_node 9 1 2 y4_0_13W = false := Dec01Guarded.nodePos 8 0 2 y4_0_13W (by decide) y4_0_13Bj0 y4_0_13UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_14Bp0 : anyK (guarded_node 8 1) ((y4_0_14B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_14Bp16 : anyK (guarded_node 8 1) ((y4_0_14B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_14Bp32 : anyK (guarded_node 8 1) ((y4_0_14B.drop 32).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_14Bp48 : anyK (guarded_node 8 1) ((y4_0_14B.drop 48).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_14BEnd : anyK (guarded_node 8 1) (y4_0_14B.drop 49) = false := by decide +kernel
theorem y4_0_14Bj48 : anyK (guarded_node 8 1) (y4_0_14B.drop 48) = false := chainK _ _ 48 1 49 rfl y4_0_14Bp48 y4_0_14BEnd
theorem y4_0_14Bj32 : anyK (guarded_node 8 1) (y4_0_14B.drop 32) = false := chainK _ _ 32 16 48 rfl y4_0_14Bp32 y4_0_14Bj48
theorem y4_0_14Bj16 : anyK (guarded_node 8 1) (y4_0_14B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_14Bp16 y4_0_14Bj32
theorem y4_0_14Bj0 : anyK (guarded_node 8 1) (y4_0_14B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_14Bp0 y4_0_14Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_14UEnd : anyK (guarded_node 8 0) (y4_0_14U.drop 0) = false := by decide +kernel
theorem y4_0_14 : guarded_node 9 1 2 y4_0_14W = false := Dec01Guarded.nodePos 8 0 2 y4_0_14W (by decide) y4_0_14Bj0 y4_0_14UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_15Bp0 : anyK (guarded_node 8 1) ((y4_0_15B.drop 0).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_15Bp14 : anyK (guarded_node 8 1) ((y4_0_15B.drop 14).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_15Bp30 : anyK (guarded_node 8 1) ((y4_0_15B.drop 30).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_15Bp46 : anyK (guarded_node 8 1) ((y4_0_15B.drop 46).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_15BEnd : anyK (guarded_node 8 1) (y4_0_15B.drop 52) = false := by decide +kernel
theorem y4_0_15Bj46 : anyK (guarded_node 8 1) (y4_0_15B.drop 46) = false := chainK _ _ 46 6 52 rfl y4_0_15Bp46 y4_0_15BEnd
theorem y4_0_15Bj30 : anyK (guarded_node 8 1) (y4_0_15B.drop 30) = false := chainK _ _ 30 16 46 rfl y4_0_15Bp30 y4_0_15Bj46
theorem y4_0_15Bj14 : anyK (guarded_node 8 1) (y4_0_15B.drop 14) = false := chainK _ _ 14 16 30 rfl y4_0_15Bp14 y4_0_15Bj30
theorem y4_0_15Bj0 : anyK (guarded_node 8 1) (y4_0_15B.drop 0) = false := chainK _ _ 0 14 14 rfl y4_0_15Bp0 y4_0_15Bj14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_15UEnd : anyK (guarded_node 8 0) (y4_0_15U.drop 0) = false := by decide +kernel
theorem y4_0_15 : guarded_node 9 1 2 y4_0_15W = false := Dec01Guarded.nodePos 8 0 2 y4_0_15W (by decide) y4_0_15Bj0 y4_0_15UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp0 : anyK (guarded_node 8 1) ((y4_0_16B.drop 0).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp5 : anyK (guarded_node 8 1) ((y4_0_16B.drop 5).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp8 : anyK (guarded_node 8 1) ((y4_0_16B.drop 8).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp11 : anyK (guarded_node 8 1) ((y4_0_16B.drop 11).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp12 : anyK (guarded_node 8 1) ((y4_0_16B.drop 12).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp22 : anyK (guarded_node 8 1) ((y4_0_16B.drop 22).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp28 : anyK (guarded_node 8 1) ((y4_0_16B.drop 28).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp32 : anyK (guarded_node 8 1) ((y4_0_16B.drop 32).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16Bp38 : anyK (guarded_node 8 1) ((y4_0_16B.drop 38).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16BEnd : anyK (guarded_node 8 1) (y4_0_16B.drop 39) = false := by decide +kernel
theorem y4_0_16Bj38 : anyK (guarded_node 8 1) (y4_0_16B.drop 38) = false := chainK _ _ 38 1 39 rfl y4_0_16Bp38 y4_0_16BEnd
theorem y4_0_16Bj32 : anyK (guarded_node 8 1) (y4_0_16B.drop 32) = false := chainK _ _ 32 6 38 rfl y4_0_16Bp32 y4_0_16Bj38
theorem y4_0_16Bj28 : anyK (guarded_node 8 1) (y4_0_16B.drop 28) = false := chainK _ _ 28 4 32 rfl y4_0_16Bp28 y4_0_16Bj32
theorem y4_0_16Bj22 : anyK (guarded_node 8 1) (y4_0_16B.drop 22) = false := chainK _ _ 22 6 28 rfl y4_0_16Bp22 y4_0_16Bj28
theorem y4_0_16Bj12 : anyK (guarded_node 8 1) (y4_0_16B.drop 12) = false := chainK _ _ 12 10 22 rfl y4_0_16Bp12 y4_0_16Bj22
theorem y4_0_16Bj11 : anyK (guarded_node 8 1) (y4_0_16B.drop 11) = false := chainK _ _ 11 1 12 rfl y4_0_16Bp11 y4_0_16Bj12
theorem y4_0_16Bj8 : anyK (guarded_node 8 1) (y4_0_16B.drop 8) = false := chainK _ _ 8 3 11 rfl y4_0_16Bp8 y4_0_16Bj11
theorem y4_0_16Bj5 : anyK (guarded_node 8 1) (y4_0_16B.drop 5) = false := chainK _ _ 5 3 8 rfl y4_0_16Bp5 y4_0_16Bj8
theorem y4_0_16Bj0 : anyK (guarded_node 8 1) (y4_0_16B.drop 0) = false := chainK _ _ 0 5 5 rfl y4_0_16Bp0 y4_0_16Bj5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_16UEnd : anyK (guarded_node 8 0) (y4_0_16U.drop 0) = false := by decide +kernel
theorem y4_0_16 : guarded_node 9 1 3 y4_0_16W = false := Dec01Guarded.nodePos 8 0 3 y4_0_16W (by decide) y4_0_16Bj0 y4_0_16UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_17Bp0 : anyK (guarded_node 8 1) ((y4_0_17B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_17Bp16 : anyK (guarded_node 8 1) ((y4_0_17B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_17Bp32 : anyK (guarded_node 8 1) ((y4_0_17B.drop 32).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_17BEnd : anyK (guarded_node 8 1) (y4_0_17B.drop 42) = false := by decide +kernel
theorem y4_0_17Bj32 : anyK (guarded_node 8 1) (y4_0_17B.drop 32) = false := chainK _ _ 32 10 42 rfl y4_0_17Bp32 y4_0_17BEnd
theorem y4_0_17Bj16 : anyK (guarded_node 8 1) (y4_0_17B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_17Bp16 y4_0_17Bj32
theorem y4_0_17Bj0 : anyK (guarded_node 8 1) (y4_0_17B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_17Bp0 y4_0_17Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_17UEnd : anyK (guarded_node 8 0) (y4_0_17U.drop 0) = false := by decide +kernel
theorem y4_0_17 : guarded_node 9 1 2 y4_0_17W = false := Dec01Guarded.nodePos 8 0 2 y4_0_17W (by decide) y4_0_17Bj0 y4_0_17UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_18Bp0 : anyK (guarded_node 8 1) ((y4_0_18B.drop 0).take 9) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_18Bp9 : anyK (guarded_node 8 1) ((y4_0_18B.drop 9).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_18Bp23 : anyK (guarded_node 8 1) ((y4_0_18B.drop 23).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_18Bp39 : anyK (guarded_node 8 1) ((y4_0_18B.drop 39).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_18BEnd : anyK (guarded_node 8 1) (y4_0_18B.drop 42) = false := by decide +kernel
theorem y4_0_18Bj39 : anyK (guarded_node 8 1) (y4_0_18B.drop 39) = false := chainK _ _ 39 3 42 rfl y4_0_18Bp39 y4_0_18BEnd
theorem y4_0_18Bj23 : anyK (guarded_node 8 1) (y4_0_18B.drop 23) = false := chainK _ _ 23 16 39 rfl y4_0_18Bp23 y4_0_18Bj39
theorem y4_0_18Bj9 : anyK (guarded_node 8 1) (y4_0_18B.drop 9) = false := chainK _ _ 9 14 23 rfl y4_0_18Bp9 y4_0_18Bj23
theorem y4_0_18Bj0 : anyK (guarded_node 8 1) (y4_0_18B.drop 0) = false := chainK _ _ 0 9 9 rfl y4_0_18Bp0 y4_0_18Bj9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_18UEnd : anyK (guarded_node 8 0) (y4_0_18U.drop 0) = false := by decide +kernel
theorem y4_0_18 : guarded_node 9 1 2 y4_0_18W = false := Dec01Guarded.nodePos 8 0 2 y4_0_18W (by decide) y4_0_18Bj0 y4_0_18UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_19Bp0 : anyK (guarded_node 8 1) ((y4_0_19B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_19Bp16 : anyK (guarded_node 8 1) ((y4_0_19B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_19Bp32 : anyK (guarded_node 8 1) ((y4_0_19B.drop 32).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_19BEnd : anyK (guarded_node 8 1) (y4_0_19B.drop 48) = false := by decide +kernel
theorem y4_0_19Bj32 : anyK (guarded_node 8 1) (y4_0_19B.drop 32) = false := chainK _ _ 32 16 48 rfl y4_0_19Bp32 y4_0_19BEnd
theorem y4_0_19Bj16 : anyK (guarded_node 8 1) (y4_0_19B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_19Bp16 y4_0_19Bj32
theorem y4_0_19Bj0 : anyK (guarded_node 8 1) (y4_0_19B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_19Bp0 y4_0_19Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_19UEnd : anyK (guarded_node 8 0) (y4_0_19U.drop 0) = false := by decide +kernel
theorem y4_0_19 : guarded_node 9 1 1 y4_0_19W = false := Dec01Guarded.nodePos 8 0 1 y4_0_19W (by decide) y4_0_19Bj0 y4_0_19UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_20Bp0 : anyK (guarded_node 8 1) ((y4_0_20B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_20Bp16 : anyK (guarded_node 8 1) ((y4_0_20B.drop 16).take 9) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_20Bp25 : anyK (guarded_node 8 1) ((y4_0_20B.drop 25).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_20Bp41 : anyK (guarded_node 8 1) ((y4_0_20B.drop 41).take 12) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_20BEnd : anyK (guarded_node 8 1) (y4_0_20B.drop 53) = false := by decide +kernel
theorem y4_0_20Bj41 : anyK (guarded_node 8 1) (y4_0_20B.drop 41) = false := chainK _ _ 41 12 53 rfl y4_0_20Bp41 y4_0_20BEnd
theorem y4_0_20Bj25 : anyK (guarded_node 8 1) (y4_0_20B.drop 25) = false := chainK _ _ 25 16 41 rfl y4_0_20Bp25 y4_0_20Bj41
theorem y4_0_20Bj16 : anyK (guarded_node 8 1) (y4_0_20B.drop 16) = false := chainK _ _ 16 9 25 rfl y4_0_20Bp16 y4_0_20Bj25
theorem y4_0_20Bj0 : anyK (guarded_node 8 1) (y4_0_20B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_20Bp0 y4_0_20Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_20UEnd : anyK (guarded_node 8 0) (y4_0_20U.drop 0) = false := by decide +kernel
theorem y4_0_20 : guarded_node 9 1 2 y4_0_20W = false := Dec01Guarded.nodePos 8 0 2 y4_0_20W (by decide) y4_0_20Bj0 y4_0_20UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21Bp0 : anyK (guarded_node 8 1) ((y4_0_21B.drop 0).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21Bp10 : anyK (guarded_node 8 1) ((y4_0_21B.drop 10).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21Bp12 : anyK (guarded_node 8 1) ((y4_0_21B.drop 12).take 12) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21Bp24 : anyK (guarded_node 8 1) ((y4_0_21B.drop 24).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21Bp40 : anyK (guarded_node 8 1) ((y4_0_21B.drop 40).take 12) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21BEnd : anyK (guarded_node 8 1) (y4_0_21B.drop 52) = false := by decide +kernel
theorem y4_0_21Bj40 : anyK (guarded_node 8 1) (y4_0_21B.drop 40) = false := chainK _ _ 40 12 52 rfl y4_0_21Bp40 y4_0_21BEnd
theorem y4_0_21Bj24 : anyK (guarded_node 8 1) (y4_0_21B.drop 24) = false := chainK _ _ 24 16 40 rfl y4_0_21Bp24 y4_0_21Bj40
theorem y4_0_21Bj12 : anyK (guarded_node 8 1) (y4_0_21B.drop 12) = false := chainK _ _ 12 12 24 rfl y4_0_21Bp12 y4_0_21Bj24
theorem y4_0_21Bj10 : anyK (guarded_node 8 1) (y4_0_21B.drop 10) = false := chainK _ _ 10 2 12 rfl y4_0_21Bp10 y4_0_21Bj12
theorem y4_0_21Bj0 : anyK (guarded_node 8 1) (y4_0_21B.drop 0) = false := chainK _ _ 0 10 10 rfl y4_0_21Bp0 y4_0_21Bj10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_21UEnd : anyK (guarded_node 8 0) (y4_0_21U.drop 0) = false := by decide +kernel
theorem y4_0_21 : guarded_node 9 1 2 y4_0_21W = false := Dec01Guarded.nodePos 8 0 2 y4_0_21W (by decide) y4_0_21Bj0 y4_0_21UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_22Bp0 : anyK (guarded_node 8 1) ((y4_0_22B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_22Bp16 : anyK (guarded_node 8 1) ((y4_0_22B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_22Bp32 : anyK (guarded_node 8 1) ((y4_0_22B.drop 32).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_22BEnd : anyK (guarded_node 8 1) (y4_0_22B.drop 37) = false := by decide +kernel
theorem y4_0_22Bj32 : anyK (guarded_node 8 1) (y4_0_22B.drop 32) = false := chainK _ _ 32 5 37 rfl y4_0_22Bp32 y4_0_22BEnd
theorem y4_0_22Bj16 : anyK (guarded_node 8 1) (y4_0_22B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_0_22Bp16 y4_0_22Bj32
theorem y4_0_22Bj0 : anyK (guarded_node 8 1) (y4_0_22B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_0_22Bp0 y4_0_22Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_22UEnd : anyK (guarded_node 8 0) (y4_0_22U.drop 0) = false := by decide +kernel
theorem y4_0_22 : guarded_node 9 1 2 y4_0_22W = false := Dec01Guarded.nodePos 8 0 2 y4_0_22W (by decide) y4_0_22Bj0 y4_0_22UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp0 : anyK (guarded_node 9 1) ((y4_0_0B.drop 0).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp3 : anyK (guarded_node 9 1) ((y4_0_0B.drop 3).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp6 : anyK (guarded_node 9 1) ((y4_0_0B.drop 6).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp8 : anyK (guarded_node 9 1) ((y4_0_0B.drop 8).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp9 : anyK (guarded_node 9 1) ((y4_0_0B.drop 9).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp10 : anyK (guarded_node 9 1) ((y4_0_0B.drop 10).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp11 : anyK (guarded_node 9 1) ((y4_0_0B.drop 11).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp12 : anyK (guarded_node 9 1) ((y4_0_0B.drop 12).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp13 : anyK (guarded_node 9 1) ((y4_0_0B.drop 13).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 13) (e := 2) (ws := y4_0_1W) (by decide +kernel) y4_0_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp14 : anyK (guarded_node 9 1) ((y4_0_0B.drop 14).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp18 : anyK (guarded_node 9 1) ((y4_0_0B.drop 18).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp19 : anyK (guarded_node 9 1) ((y4_0_0B.drop 19).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 19) (e := 3) (ws := y4_0_2W) (by decide +kernel) y4_0_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp20 : anyK (guarded_node 9 1) ((y4_0_0B.drop 20).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp21 : anyK (guarded_node 9 1) ((y4_0_0B.drop 21).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 21) (e := 2) (ws := y4_0_4W) (by decide +kernel) y4_0_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp22 : anyK (guarded_node 9 1) ((y4_0_0B.drop 22).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 22) (e := 2) (ws := y4_0_5W) (by decide +kernel) y4_0_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp23 : anyK (guarded_node 9 1) ((y4_0_0B.drop 23).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp25 : anyK (guarded_node 9 1) ((y4_0_0B.drop 25).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 25) (e := 2) (ws := y4_0_6W) (by decide +kernel) y4_0_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp26 : anyK (guarded_node 9 1) ((y4_0_0B.drop 26).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp27 : anyK (guarded_node 9 1) ((y4_0_0B.drop 27).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp28 : anyK (guarded_node 9 1) ((y4_0_0B.drop 28).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 28) (e := 2) (ws := y4_0_7W) (by decide +kernel) y4_0_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp29 : anyK (guarded_node 9 1) ((y4_0_0B.drop 29).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp31 : anyK (guarded_node 9 1) ((y4_0_0B.drop 31).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 31) (e := 2) (ws := y4_0_8W) (by decide +kernel) y4_0_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp32 : anyK (guarded_node 9 1) ((y4_0_0B.drop 32).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 32) (e := 2) (ws := y4_0_9W) (by decide +kernel) y4_0_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp33 : anyK (guarded_node 9 1) ((y4_0_0B.drop 33).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 33) (e := 3) (ws := y4_0_10W) (by decide +kernel) y4_0_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp34 : anyK (guarded_node 9 1) ((y4_0_0B.drop 34).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp35 : anyK (guarded_node 9 1) ((y4_0_0B.drop 35).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp37 : anyK (guarded_node 9 1) ((y4_0_0B.drop 37).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp38 : anyK (guarded_node 9 1) ((y4_0_0B.drop 38).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 38) (e := 2) (ws := y4_0_11W) (by decide +kernel) y4_0_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp39 : anyK (guarded_node 9 1) ((y4_0_0B.drop 39).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp40 : anyK (guarded_node 9 1) ((y4_0_0B.drop 40).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 40) (e := 1) (ws := y4_0_12W) (by decide +kernel) y4_0_12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp41 : anyK (guarded_node 9 1) ((y4_0_0B.drop 41).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 41) (e := 2) (ws := y4_0_13W) (by decide +kernel) y4_0_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp42 : anyK (guarded_node 9 1) ((y4_0_0B.drop 42).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp44 : anyK (guarded_node 9 1) ((y4_0_0B.drop 44).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 44) (e := 2) (ws := y4_0_14W) (by decide +kernel) y4_0_14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp45 : anyK (guarded_node 9 1) ((y4_0_0B.drop 45).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 45) (e := 2) (ws := y4_0_15W) (by decide +kernel) y4_0_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp46 : anyK (guarded_node 9 1) ((y4_0_0B.drop 46).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 46) (e := 3) (ws := y4_0_16W) (by decide +kernel) y4_0_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp47 : anyK (guarded_node 9 1) ((y4_0_0B.drop 47).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp49 : anyK (guarded_node 9 1) ((y4_0_0B.drop 49).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp50 : anyK (guarded_node 9 1) ((y4_0_0B.drop 50).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp51 : anyK (guarded_node 9 1) ((y4_0_0B.drop 51).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 51) (e := 2) (ws := y4_0_17W) (by decide +kernel) y4_0_17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp52 : anyK (guarded_node 9 1) ((y4_0_0B.drop 52).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp53 : anyK (guarded_node 9 1) ((y4_0_0B.drop 53).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp54 : anyK (guarded_node 9 1) ((y4_0_0B.drop 54).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 54) (e := 2) (ws := y4_0_18W) (by decide +kernel) y4_0_18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp55 : anyK (guarded_node 9 1) ((y4_0_0B.drop 55).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp56 : anyK (guarded_node 9 1) ((y4_0_0B.drop 56).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp57 : anyK (guarded_node 9 1) ((y4_0_0B.drop 57).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp58 : anyK (guarded_node 9 1) ((y4_0_0B.drop 58).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 58) (e := 1) (ws := y4_0_19W) (by decide +kernel) y4_0_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp59 : anyK (guarded_node 9 1) ((y4_0_0B.drop 59).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 59) (e := 2) (ws := y4_0_20W) (by decide +kernel) y4_0_20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp60 : anyK (guarded_node 9 1) ((y4_0_0B.drop 60).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 60) (e := 2) (ws := y4_0_21W) (by decide +kernel) y4_0_21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp61 : anyK (guarded_node 9 1) ((y4_0_0B.drop 61).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp62 : anyK (guarded_node 9 1) ((y4_0_0B.drop 62).take 1) = false := blockOne (f := (guarded_node 9 1)) (xs := y4_0_0B) (i := 62) (e := 2) (ws := y4_0_22W) (by decide +kernel) y4_0_22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp63 : anyK (guarded_node 9 1) ((y4_0_0B.drop 63).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp64 : anyK (guarded_node 9 1) ((y4_0_0B.drop 64).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0Bp66 : anyK (guarded_node 9 1) ((y4_0_0B.drop 66).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0BEnd : anyK (guarded_node 9 1) (y4_0_0B.drop 67) = false := by decide +kernel
theorem y4_0_0Bj66 : anyK (guarded_node 9 1) (y4_0_0B.drop 66) = false := chainK _ _ 66 1 67 rfl y4_0_0Bp66 y4_0_0BEnd
theorem y4_0_0Bj64 : anyK (guarded_node 9 1) (y4_0_0B.drop 64) = false := chainK _ _ 64 2 66 rfl y4_0_0Bp64 y4_0_0Bj66
theorem y4_0_0Bj63 : anyK (guarded_node 9 1) (y4_0_0B.drop 63) = false := chainK _ _ 63 1 64 rfl y4_0_0Bp63 y4_0_0Bj64
theorem y4_0_0Bj62 : anyK (guarded_node 9 1) (y4_0_0B.drop 62) = false := chainK _ _ 62 1 63 rfl y4_0_0Bp62 y4_0_0Bj63
theorem y4_0_0Bj61 : anyK (guarded_node 9 1) (y4_0_0B.drop 61) = false := chainK _ _ 61 1 62 rfl y4_0_0Bp61 y4_0_0Bj62
theorem y4_0_0Bj60 : anyK (guarded_node 9 1) (y4_0_0B.drop 60) = false := chainK _ _ 60 1 61 rfl y4_0_0Bp60 y4_0_0Bj61
theorem y4_0_0Bj59 : anyK (guarded_node 9 1) (y4_0_0B.drop 59) = false := chainK _ _ 59 1 60 rfl y4_0_0Bp59 y4_0_0Bj60
theorem y4_0_0Bj58 : anyK (guarded_node 9 1) (y4_0_0B.drop 58) = false := chainK _ _ 58 1 59 rfl y4_0_0Bp58 y4_0_0Bj59
theorem y4_0_0Bj57 : anyK (guarded_node 9 1) (y4_0_0B.drop 57) = false := chainK _ _ 57 1 58 rfl y4_0_0Bp57 y4_0_0Bj58
theorem y4_0_0Bj56 : anyK (guarded_node 9 1) (y4_0_0B.drop 56) = false := chainK _ _ 56 1 57 rfl y4_0_0Bp56 y4_0_0Bj57
theorem y4_0_0Bj55 : anyK (guarded_node 9 1) (y4_0_0B.drop 55) = false := chainK _ _ 55 1 56 rfl y4_0_0Bp55 y4_0_0Bj56
theorem y4_0_0Bj54 : anyK (guarded_node 9 1) (y4_0_0B.drop 54) = false := chainK _ _ 54 1 55 rfl y4_0_0Bp54 y4_0_0Bj55
theorem y4_0_0Bj53 : anyK (guarded_node 9 1) (y4_0_0B.drop 53) = false := chainK _ _ 53 1 54 rfl y4_0_0Bp53 y4_0_0Bj54
theorem y4_0_0Bj52 : anyK (guarded_node 9 1) (y4_0_0B.drop 52) = false := chainK _ _ 52 1 53 rfl y4_0_0Bp52 y4_0_0Bj53
theorem y4_0_0Bj51 : anyK (guarded_node 9 1) (y4_0_0B.drop 51) = false := chainK _ _ 51 1 52 rfl y4_0_0Bp51 y4_0_0Bj52
theorem y4_0_0Bj50 : anyK (guarded_node 9 1) (y4_0_0B.drop 50) = false := chainK _ _ 50 1 51 rfl y4_0_0Bp50 y4_0_0Bj51
theorem y4_0_0Bj49 : anyK (guarded_node 9 1) (y4_0_0B.drop 49) = false := chainK _ _ 49 1 50 rfl y4_0_0Bp49 y4_0_0Bj50
theorem y4_0_0Bj47 : anyK (guarded_node 9 1) (y4_0_0B.drop 47) = false := chainK _ _ 47 2 49 rfl y4_0_0Bp47 y4_0_0Bj49
theorem y4_0_0Bj46 : anyK (guarded_node 9 1) (y4_0_0B.drop 46) = false := chainK _ _ 46 1 47 rfl y4_0_0Bp46 y4_0_0Bj47
theorem y4_0_0Bj45 : anyK (guarded_node 9 1) (y4_0_0B.drop 45) = false := chainK _ _ 45 1 46 rfl y4_0_0Bp45 y4_0_0Bj46
theorem y4_0_0Bj44 : anyK (guarded_node 9 1) (y4_0_0B.drop 44) = false := chainK _ _ 44 1 45 rfl y4_0_0Bp44 y4_0_0Bj45
theorem y4_0_0Bj42 : anyK (guarded_node 9 1) (y4_0_0B.drop 42) = false := chainK _ _ 42 2 44 rfl y4_0_0Bp42 y4_0_0Bj44
theorem y4_0_0Bj41 : anyK (guarded_node 9 1) (y4_0_0B.drop 41) = false := chainK _ _ 41 1 42 rfl y4_0_0Bp41 y4_0_0Bj42
theorem y4_0_0Bj40 : anyK (guarded_node 9 1) (y4_0_0B.drop 40) = false := chainK _ _ 40 1 41 rfl y4_0_0Bp40 y4_0_0Bj41
theorem y4_0_0Bj39 : anyK (guarded_node 9 1) (y4_0_0B.drop 39) = false := chainK _ _ 39 1 40 rfl y4_0_0Bp39 y4_0_0Bj40
theorem y4_0_0Bj38 : anyK (guarded_node 9 1) (y4_0_0B.drop 38) = false := chainK _ _ 38 1 39 rfl y4_0_0Bp38 y4_0_0Bj39
theorem y4_0_0Bj37 : anyK (guarded_node 9 1) (y4_0_0B.drop 37) = false := chainK _ _ 37 1 38 rfl y4_0_0Bp37 y4_0_0Bj38
theorem y4_0_0Bj35 : anyK (guarded_node 9 1) (y4_0_0B.drop 35) = false := chainK _ _ 35 2 37 rfl y4_0_0Bp35 y4_0_0Bj37
theorem y4_0_0Bj34 : anyK (guarded_node 9 1) (y4_0_0B.drop 34) = false := chainK _ _ 34 1 35 rfl y4_0_0Bp34 y4_0_0Bj35
theorem y4_0_0Bj33 : anyK (guarded_node 9 1) (y4_0_0B.drop 33) = false := chainK _ _ 33 1 34 rfl y4_0_0Bp33 y4_0_0Bj34
theorem y4_0_0Bj32 : anyK (guarded_node 9 1) (y4_0_0B.drop 32) = false := chainK _ _ 32 1 33 rfl y4_0_0Bp32 y4_0_0Bj33
theorem y4_0_0Bj31 : anyK (guarded_node 9 1) (y4_0_0B.drop 31) = false := chainK _ _ 31 1 32 rfl y4_0_0Bp31 y4_0_0Bj32
theorem y4_0_0Bj29 : anyK (guarded_node 9 1) (y4_0_0B.drop 29) = false := chainK _ _ 29 2 31 rfl y4_0_0Bp29 y4_0_0Bj31
theorem y4_0_0Bj28 : anyK (guarded_node 9 1) (y4_0_0B.drop 28) = false := chainK _ _ 28 1 29 rfl y4_0_0Bp28 y4_0_0Bj29
theorem y4_0_0Bj27 : anyK (guarded_node 9 1) (y4_0_0B.drop 27) = false := chainK _ _ 27 1 28 rfl y4_0_0Bp27 y4_0_0Bj28
theorem y4_0_0Bj26 : anyK (guarded_node 9 1) (y4_0_0B.drop 26) = false := chainK _ _ 26 1 27 rfl y4_0_0Bp26 y4_0_0Bj27
theorem y4_0_0Bj25 : anyK (guarded_node 9 1) (y4_0_0B.drop 25) = false := chainK _ _ 25 1 26 rfl y4_0_0Bp25 y4_0_0Bj26
theorem y4_0_0Bj23 : anyK (guarded_node 9 1) (y4_0_0B.drop 23) = false := chainK _ _ 23 2 25 rfl y4_0_0Bp23 y4_0_0Bj25
theorem y4_0_0Bj22 : anyK (guarded_node 9 1) (y4_0_0B.drop 22) = false := chainK _ _ 22 1 23 rfl y4_0_0Bp22 y4_0_0Bj23
theorem y4_0_0Bj21 : anyK (guarded_node 9 1) (y4_0_0B.drop 21) = false := chainK _ _ 21 1 22 rfl y4_0_0Bp21 y4_0_0Bj22
theorem y4_0_0Bj20 : anyK (guarded_node 9 1) (y4_0_0B.drop 20) = false := chainK _ _ 20 1 21 rfl y4_0_0Bp20 y4_0_0Bj21
theorem y4_0_0Bj19 : anyK (guarded_node 9 1) (y4_0_0B.drop 19) = false := chainK _ _ 19 1 20 rfl y4_0_0Bp19 y4_0_0Bj20
theorem y4_0_0Bj18 : anyK (guarded_node 9 1) (y4_0_0B.drop 18) = false := chainK _ _ 18 1 19 rfl y4_0_0Bp18 y4_0_0Bj19
theorem y4_0_0Bj14 : anyK (guarded_node 9 1) (y4_0_0B.drop 14) = false := chainK _ _ 14 4 18 rfl y4_0_0Bp14 y4_0_0Bj18
theorem y4_0_0Bj13 : anyK (guarded_node 9 1) (y4_0_0B.drop 13) = false := chainK _ _ 13 1 14 rfl y4_0_0Bp13 y4_0_0Bj14
theorem y4_0_0Bj12 : anyK (guarded_node 9 1) (y4_0_0B.drop 12) = false := chainK _ _ 12 1 13 rfl y4_0_0Bp12 y4_0_0Bj13
theorem y4_0_0Bj11 : anyK (guarded_node 9 1) (y4_0_0B.drop 11) = false := chainK _ _ 11 1 12 rfl y4_0_0Bp11 y4_0_0Bj12
theorem y4_0_0Bj10 : anyK (guarded_node 9 1) (y4_0_0B.drop 10) = false := chainK _ _ 10 1 11 rfl y4_0_0Bp10 y4_0_0Bj11
theorem y4_0_0Bj9 : anyK (guarded_node 9 1) (y4_0_0B.drop 9) = false := chainK _ _ 9 1 10 rfl y4_0_0Bp9 y4_0_0Bj10
theorem y4_0_0Bj8 : anyK (guarded_node 9 1) (y4_0_0B.drop 8) = false := chainK _ _ 8 1 9 rfl y4_0_0Bp8 y4_0_0Bj9
theorem y4_0_0Bj6 : anyK (guarded_node 9 1) (y4_0_0B.drop 6) = false := chainK _ _ 6 2 8 rfl y4_0_0Bp6 y4_0_0Bj8
theorem y4_0_0Bj3 : anyK (guarded_node 9 1) (y4_0_0B.drop 3) = false := chainK _ _ 3 3 6 rfl y4_0_0Bp3 y4_0_0Bj6
theorem y4_0_0Bj0 : anyK (guarded_node 9 1) (y4_0_0B.drop 0) = false := chainK _ _ 0 3 3 rfl y4_0_0Bp0 y4_0_0Bj3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_0_0UEnd : anyK (guarded_node 9 0) (y4_0_0U.drop 0) = false := by decide +kernel
theorem y4_0_0 : guarded_root 9 1 3 ws0 = false := guardedRoot_split_pos 9 0 3 ws0 (by decide) y4_0_0Bj0 y4_0_0UEnd
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
theorem no0 : guarded_root 9 1 3 ws0 = false := y4_0_0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
def o4_1_v7 : Nat := x0 ||| x1
def o4_1_v8 : Nat := x0 ||| x2
def o4_1_v9 : Nat := x0 &&& x3
def o4_1_v10 : Nat := x0 ||| x3
def o4_1_v11 : Nat := x0 &&& x4
def o4_1_v12 : Nat := x0 ||| x4
def o4_1_v13 : Nat := x0 &&& x5
def o4_1_v14 : Nat := x0 ||| x5
def o4_1_v15 : Nat := x0 &&& x6
def o4_1_v16 : Nat := x0 ||| x6
def o4_1_v17 : Nat := x1 ||| x2
def o4_1_v18 : Nat := x1 &&& x3
def o4_1_v19 : Nat := x1 ||| x3
def o4_1_v20 : Nat := x1 &&& x4
def o4_1_v21 : Nat := x1 ||| x4
def o4_1_v22 : Nat := x1 &&& x5
def o4_1_v23 : Nat := x1 ||| x5
def o4_1_v24 : Nat := x1 &&& x6
def o4_1_v25 : Nat := x1 ||| x6
def o4_1_v26 : Nat := x2 &&& x3
def o4_1_v27 : Nat := x2 ||| x3
def o4_1_v28 : Nat := x2 &&& x4
def o4_1_v29 : Nat := x2 ||| x4
def o4_1_v30 : Nat := x2 &&& x5
def o4_1_v31 : Nat := x2 ||| x5
def o4_1_v32 : Nat := x2 &&& x6
def o4_1_v33 : Nat := x2 ||| x6
def o4_1_v34 : Nat := x3 ||| x4
def o4_1_v35 : Nat := x3 ||| x5
def o4_1_v36 : Nat := x3 ||| x6
def o4_1_v37 : Nat := x4 ||| x5
def o4_1_v38 : Nat := x4 ||| x6
def o4_1_v39 : Nat := x5 ||| x6
def o4_1_v40 : Nat := o4_1_v16 ||| x1
def o4_1_v41 : Nat := o4_1_v16 ||| x2
def o4_1_v42 : Nat := o4_1_v16 ||| x3
def o4_1_v43 : Nat := o4_1_v16 ||| x4
def o4_1_v44 : Nat := o4_1_v16 ||| x5
def o4_1_v45 : Nat := negN o4_1_v16
def o4_1_v46 : Nat := negN x1
def o4_1_v47 : Nat := negN x2
def o4_1_v48 : Nat := negN x4
def o4_1_v49 : Nat := negN x5
def o4_1_v50 : Nat := o4_1_v23 ||| x0
def o4_1_v51 : Nat := o4_1_v23 ||| x2
def o4_1_v52 : Nat := o4_1_v23 ||| x3
def o4_1_v53 : Nat := o4_1_v23 ||| x4
def o4_1_v54 : Nat := o4_1_v23 ||| x6
def o4_1_v55 : Nat := negN o4_1_v23
def o4_1_v56 : Nat := negN x0
def o4_1_v57 : Nat := negN x3
def o4_1_v58 : Nat := negN x6
def o4_1_v59 : Nat := o4_1_v29 ||| x0
def o4_1_v60 : Nat := o4_1_v29 ||| x1
def o4_1_v61 : Nat := o4_1_v29 ||| x3
def o4_1_v62 : Nat := o4_1_v29 ||| x5
def o4_1_v63 : Nat := negN o4_1_v29
def o4_1_v64 : Nat := o4_1_v31 ||| x0
def o4_1_v65 : Nat := o4_1_v31 ||| x3
def o4_1_v66 : Nat := o4_1_v31 ||| x6
def o4_1_v67 : Nat := negN o4_1_v31
def o4_1_v68 : Nat := o4_1_v37 &&& x0
def o4_1_v69 : Nat := o4_1_v37 ||| x3
def o4_1_v70 : Nat := o4_1_v37 ||| x6
def o4_1_v71 : Nat := negN o4_1_v37
def y4_1_0B := kidsBinRoot true 2 ws1
def y4_1_1W : List Nat := [o4_1_v16, x1, x2, x3, x4, x5]
def y4_1_1B := kidsBin true 2 y4_1_1W
def y4_1_1U := kidsUn true 2 y4_1_1W
def y4_1_2W : List Nat := [o4_1_v23, x0, x2, x3, x4, x6]
def y4_1_2B := kidsBin true 2 y4_1_2W
def y4_1_2U := kidsUn true 2 y4_1_2W
def y4_1_3W : List Nat := [o4_1_v29, x4, x0, x1, x3, x5, x6]
def y4_1_3B := kidsBin true 1 y4_1_3W
def y4_1_3U := kidsUn true 1 y4_1_3W
def y4_1_4W : List Nat := [o4_1_v31, x0, x1, x3, x4, x6]
def y4_1_4B := kidsBin true 2 y4_1_4W
def y4_1_4U := kidsUn true 2 y4_1_4W
def y4_1_5W : List Nat := [o4_1_v37, x4, x0, x1, x2, x3, x6]
def y4_1_5B := kidsBin true 1 y4_1_5W
def y4_1_5U := kidsUn true 1 y4_1_5W
def y4_1_0U := kidsUnRoot true 2 ws1
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_1Bp0 : anyK (guarded_node 8 2) ((y4_1_1B.drop 0).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_1BEnd : anyK (guarded_node 8 2) (y4_1_1B.drop 13) = false := by decide +kernel
theorem y4_1_1Bj0 : anyK (guarded_node 8 2) (y4_1_1B.drop 0) = false := chainK _ _ 0 13 13 rfl y4_1_1Bp0 y4_1_1BEnd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_1Up0 : anyK (guarded_node 8 1) ((y4_1_1U.drop 0).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_1Up8 : anyK (guarded_node 8 1) ((y4_1_1U.drop 8).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_1UEnd : anyK (guarded_node 8 1) (y4_1_1U.drop 10) = false := by decide +kernel
theorem y4_1_1Uj8 : anyK (guarded_node 8 1) (y4_1_1U.drop 8) = false := chainK _ _ 8 2 10 rfl y4_1_1Up8 y4_1_1UEnd
theorem y4_1_1Uj0 : anyK (guarded_node 8 1) (y4_1_1U.drop 0) = false := chainK _ _ 0 8 8 rfl y4_1_1Up0 y4_1_1Uj8
theorem y4_1_1 : guarded_node 9 2 2 y4_1_1W = false := Dec01Guarded.nodePos 8 1 2 y4_1_1W (by decide) y4_1_1Bj0 y4_1_1Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2Bp0 : anyK (guarded_node 8 2) ((y4_1_2B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2Bp16 : anyK (guarded_node 8 2) ((y4_1_2B.drop 16).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2Bp26 : anyK (guarded_node 8 2) ((y4_1_2B.drop 26).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2Bp32 : anyK (guarded_node 8 2) ((y4_1_2B.drop 32).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2BEnd : anyK (guarded_node 8 2) (y4_1_2B.drop 39) = false := by decide +kernel
theorem y4_1_2Bj32 : anyK (guarded_node 8 2) (y4_1_2B.drop 32) = false := chainK _ _ 32 7 39 rfl y4_1_2Bp32 y4_1_2BEnd
theorem y4_1_2Bj26 : anyK (guarded_node 8 2) (y4_1_2B.drop 26) = false := chainK _ _ 26 6 32 rfl y4_1_2Bp26 y4_1_2Bj32
theorem y4_1_2Bj16 : anyK (guarded_node 8 2) (y4_1_2B.drop 16) = false := chainK _ _ 16 10 26 rfl y4_1_2Bp16 y4_1_2Bj26
theorem y4_1_2Bj0 : anyK (guarded_node 8 2) (y4_1_2B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_1_2Bp0 y4_1_2Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2Up0 : anyK (guarded_node 8 1) ((y4_1_2U.drop 0).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2Up8 : anyK (guarded_node 8 1) ((y4_1_2U.drop 8).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_2UEnd : anyK (guarded_node 8 1) (y4_1_2U.drop 12) = false := by decide +kernel
theorem y4_1_2Uj8 : anyK (guarded_node 8 1) (y4_1_2U.drop 8) = false := chainK _ _ 8 4 12 rfl y4_1_2Up8 y4_1_2UEnd
theorem y4_1_2Uj0 : anyK (guarded_node 8 1) (y4_1_2U.drop 0) = false := chainK _ _ 0 8 8 rfl y4_1_2Up0 y4_1_2Uj8
theorem y4_1_2 : guarded_node 9 2 2 y4_1_2W = false := Dec01Guarded.nodePos 8 1 2 y4_1_2W (by decide) y4_1_2Bj0 y4_1_2Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_3Bp0 : anyK (guarded_node 8 2) ((y4_1_3B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_3Bp16 : anyK (guarded_node 8 2) ((y4_1_3B.drop 16).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_3Bp32 : anyK (guarded_node 8 2) ((y4_1_3B.drop 32).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_3BEnd : anyK (guarded_node 8 2) (y4_1_3B.drop 33) = false := by decide +kernel
theorem y4_1_3Bj32 : anyK (guarded_node 8 2) (y4_1_3B.drop 32) = false := chainK _ _ 32 1 33 rfl y4_1_3Bp32 y4_1_3BEnd
theorem y4_1_3Bj16 : anyK (guarded_node 8 2) (y4_1_3B.drop 16) = false := chainK _ _ 16 16 32 rfl y4_1_3Bp16 y4_1_3Bj32
theorem y4_1_3Bj0 : anyK (guarded_node 8 2) (y4_1_3B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_1_3Bp0 y4_1_3Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_3Up0 : anyK (guarded_node 8 1) ((y4_1_3U.drop 0).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_3UEnd : anyK (guarded_node 8 1) (y4_1_3U.drop 14) = false := by decide +kernel
theorem y4_1_3Uj0 : anyK (guarded_node 8 1) (y4_1_3U.drop 0) = false := chainK _ _ 0 14 14 rfl y4_1_3Up0 y4_1_3UEnd
theorem y4_1_3 : guarded_node 9 2 1 y4_1_3W = false := Dec01Guarded.nodePos 8 1 1 y4_1_3W (by decide) y4_1_3Bj0 y4_1_3Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4Bp0 : anyK (guarded_node 8 2) ((y4_1_4B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4Bp16 : anyK (guarded_node 8 2) ((y4_1_4B.drop 16).take 10) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4Bp26 : anyK (guarded_node 8 2) ((y4_1_4B.drop 26).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4Bp32 : anyK (guarded_node 8 2) ((y4_1_4B.drop 32).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4BEnd : anyK (guarded_node 8 2) (y4_1_4B.drop 39) = false := by decide +kernel
theorem y4_1_4Bj32 : anyK (guarded_node 8 2) (y4_1_4B.drop 32) = false := chainK _ _ 32 7 39 rfl y4_1_4Bp32 y4_1_4BEnd
theorem y4_1_4Bj26 : anyK (guarded_node 8 2) (y4_1_4B.drop 26) = false := chainK _ _ 26 6 32 rfl y4_1_4Bp26 y4_1_4Bj32
theorem y4_1_4Bj16 : anyK (guarded_node 8 2) (y4_1_4B.drop 16) = false := chainK _ _ 16 10 26 rfl y4_1_4Bp16 y4_1_4Bj26
theorem y4_1_4Bj0 : anyK (guarded_node 8 2) (y4_1_4B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_1_4Bp0 y4_1_4Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4Up0 : anyK (guarded_node 8 1) ((y4_1_4U.drop 0).take 8) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4Up8 : anyK (guarded_node 8 1) ((y4_1_4U.drop 8).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_4UEnd : anyK (guarded_node 8 1) (y4_1_4U.drop 12) = false := by decide +kernel
theorem y4_1_4Uj8 : anyK (guarded_node 8 1) (y4_1_4U.drop 8) = false := chainK _ _ 8 4 12 rfl y4_1_4Up8 y4_1_4UEnd
theorem y4_1_4Uj0 : anyK (guarded_node 8 1) (y4_1_4U.drop 0) = false := chainK _ _ 0 8 8 rfl y4_1_4Up0 y4_1_4Uj8
theorem y4_1_4 : guarded_node 9 2 2 y4_1_4W = false := Dec01Guarded.nodePos 8 1 2 y4_1_4W (by decide) y4_1_4Bj0 y4_1_4Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_5Bp0 : anyK (guarded_node 8 2) ((y4_1_5B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_5Bp16 : anyK (guarded_node 8 2) ((y4_1_5B.drop 16).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_5BEnd : anyK (guarded_node 8 2) (y4_1_5B.drop 30) = false := by decide +kernel
theorem y4_1_5Bj16 : anyK (guarded_node 8 2) (y4_1_5B.drop 16) = false := chainK _ _ 16 14 30 rfl y4_1_5Bp16 y4_1_5BEnd
theorem y4_1_5Bj0 : anyK (guarded_node 8 2) (y4_1_5B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_1_5Bp0 y4_1_5Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_5Up0 : anyK (guarded_node 8 1) ((y4_1_5U.drop 0).take 14) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_5UEnd : anyK (guarded_node 8 1) (y4_1_5U.drop 14) = false := by decide +kernel
theorem y4_1_5Uj0 : anyK (guarded_node 8 1) (y4_1_5U.drop 0) = false := chainK _ _ 0 14 14 rfl y4_1_5Up0 y4_1_5UEnd
theorem y4_1_5 : guarded_node 9 2 1 y4_1_5W = false := Dec01Guarded.nodePos 8 1 1 y4_1_5W (by decide) y4_1_5Bj0 y4_1_5Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp0 : anyK (guarded_node 9 2) ((y4_1_0B.drop 0).take 11) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp11 : anyK (guarded_node 9 2) ((y4_1_0B.drop 11).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp17 : anyK (guarded_node 9 2) ((y4_1_0B.drop 17).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp19 : anyK (guarded_node 9 2) ((y4_1_0B.drop 19).take 1) = false := blockOne (f := (guarded_node 9 2)) (xs := y4_1_0B) (i := 19) (e := 2) (ws := y4_1_1W) (by decide +kernel) y4_1_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp20 : anyK (guarded_node 9 2) ((y4_1_0B.drop 20).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp22 : anyK (guarded_node 9 2) ((y4_1_0B.drop 22).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp25 : anyK (guarded_node 9 2) ((y4_1_0B.drop 25).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp28 : anyK (guarded_node 9 2) ((y4_1_0B.drop 28).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp31 : anyK (guarded_node 9 2) ((y4_1_0B.drop 31).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp33 : anyK (guarded_node 9 2) ((y4_1_0B.drop 33).take 1) = false := blockOne (f := (guarded_node 9 2)) (xs := y4_1_0B) (i := 33) (e := 2) (ws := y4_1_2W) (by decide +kernel) y4_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp34 : anyK (guarded_node 9 2) ((y4_1_0B.drop 34).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp41 : anyK (guarded_node 9 2) ((y4_1_0B.drop 41).take 1) = false := blockOne (f := (guarded_node 9 2)) (xs := y4_1_0B) (i := 41) (e := 1) (ws := y4_1_3W) (by decide +kernel) y4_1_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp42 : anyK (guarded_node 9 2) ((y4_1_0B.drop 42).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp45 : anyK (guarded_node 9 2) ((y4_1_0B.drop 45).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp46 : anyK (guarded_node 9 2) ((y4_1_0B.drop 46).take 1) = false := blockOne (f := (guarded_node 9 2)) (xs := y4_1_0B) (i := 46) (e := 2) (ws := y4_1_4W) (by decide +kernel) y4_1_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp47 : anyK (guarded_node 9 2) ((y4_1_0B.drop 47).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp54 : anyK (guarded_node 9 2) ((y4_1_0B.drop 54).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp59 : anyK (guarded_node 9 2) ((y4_1_0B.drop 59).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp60 : anyK (guarded_node 9 2) ((y4_1_0B.drop 60).take 1) = false := blockOne (f := (guarded_node 9 2)) (xs := y4_1_0B) (i := 60) (e := 1) (ws := y4_1_5W) (by decide +kernel) y4_1_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Bp61 : anyK (guarded_node 9 2) ((y4_1_0B.drop 61).take 6) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0BEnd : anyK (guarded_node 9 2) (y4_1_0B.drop 67) = false := by decide +kernel
theorem y4_1_0Bj61 : anyK (guarded_node 9 2) (y4_1_0B.drop 61) = false := chainK _ _ 61 6 67 rfl y4_1_0Bp61 y4_1_0BEnd
theorem y4_1_0Bj60 : anyK (guarded_node 9 2) (y4_1_0B.drop 60) = false := chainK _ _ 60 1 61 rfl y4_1_0Bp60 y4_1_0Bj61
theorem y4_1_0Bj59 : anyK (guarded_node 9 2) (y4_1_0B.drop 59) = false := chainK _ _ 59 1 60 rfl y4_1_0Bp59 y4_1_0Bj60
theorem y4_1_0Bj54 : anyK (guarded_node 9 2) (y4_1_0B.drop 54) = false := chainK _ _ 54 5 59 rfl y4_1_0Bp54 y4_1_0Bj59
theorem y4_1_0Bj47 : anyK (guarded_node 9 2) (y4_1_0B.drop 47) = false := chainK _ _ 47 7 54 rfl y4_1_0Bp47 y4_1_0Bj54
theorem y4_1_0Bj46 : anyK (guarded_node 9 2) (y4_1_0B.drop 46) = false := chainK _ _ 46 1 47 rfl y4_1_0Bp46 y4_1_0Bj47
theorem y4_1_0Bj45 : anyK (guarded_node 9 2) (y4_1_0B.drop 45) = false := chainK _ _ 45 1 46 rfl y4_1_0Bp45 y4_1_0Bj46
theorem y4_1_0Bj42 : anyK (guarded_node 9 2) (y4_1_0B.drop 42) = false := chainK _ _ 42 3 45 rfl y4_1_0Bp42 y4_1_0Bj45
theorem y4_1_0Bj41 : anyK (guarded_node 9 2) (y4_1_0B.drop 41) = false := chainK _ _ 41 1 42 rfl y4_1_0Bp41 y4_1_0Bj42
theorem y4_1_0Bj34 : anyK (guarded_node 9 2) (y4_1_0B.drop 34) = false := chainK _ _ 34 7 41 rfl y4_1_0Bp34 y4_1_0Bj41
theorem y4_1_0Bj33 : anyK (guarded_node 9 2) (y4_1_0B.drop 33) = false := chainK _ _ 33 1 34 rfl y4_1_0Bp33 y4_1_0Bj34
theorem y4_1_0Bj31 : anyK (guarded_node 9 2) (y4_1_0B.drop 31) = false := chainK _ _ 31 2 33 rfl y4_1_0Bp31 y4_1_0Bj33
theorem y4_1_0Bj28 : anyK (guarded_node 9 2) (y4_1_0B.drop 28) = false := chainK _ _ 28 3 31 rfl y4_1_0Bp28 y4_1_0Bj31
theorem y4_1_0Bj25 : anyK (guarded_node 9 2) (y4_1_0B.drop 25) = false := chainK _ _ 25 3 28 rfl y4_1_0Bp25 y4_1_0Bj28
theorem y4_1_0Bj22 : anyK (guarded_node 9 2) (y4_1_0B.drop 22) = false := chainK _ _ 22 3 25 rfl y4_1_0Bp22 y4_1_0Bj25
theorem y4_1_0Bj20 : anyK (guarded_node 9 2) (y4_1_0B.drop 20) = false := chainK _ _ 20 2 22 rfl y4_1_0Bp20 y4_1_0Bj22
theorem y4_1_0Bj19 : anyK (guarded_node 9 2) (y4_1_0B.drop 19) = false := chainK _ _ 19 1 20 rfl y4_1_0Bp19 y4_1_0Bj20
theorem y4_1_0Bj17 : anyK (guarded_node 9 2) (y4_1_0B.drop 17) = false := chainK _ _ 17 2 19 rfl y4_1_0Bp17 y4_1_0Bj19
theorem y4_1_0Bj11 : anyK (guarded_node 9 2) (y4_1_0B.drop 11) = false := chainK _ _ 11 6 17 rfl y4_1_0Bp11 y4_1_0Bj17
theorem y4_1_0Bj0 : anyK (guarded_node 9 2) (y4_1_0B.drop 0) = false := chainK _ _ 0 11 11 rfl y4_1_0Bp0 y4_1_0Bj11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Up0 : anyK (guarded_node 9 1) ((y4_1_0U.drop 0).take 2) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Up2 : anyK (guarded_node 9 1) ((y4_1_0U.drop 2).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Up7 : anyK (guarded_node 9 1) ((y4_1_0U.drop 7).take 4) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0Up11 : anyK (guarded_node 9 1) ((y4_1_0U.drop 11).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_1_0UEnd : anyK (guarded_node 9 1) (y4_1_0U.drop 14) = false := by decide +kernel
theorem y4_1_0Uj11 : anyK (guarded_node 9 1) (y4_1_0U.drop 11) = false := chainK _ _ 11 3 14 rfl y4_1_0Up11 y4_1_0UEnd
theorem y4_1_0Uj7 : anyK (guarded_node 9 1) (y4_1_0U.drop 7) = false := chainK _ _ 7 4 11 rfl y4_1_0Up7 y4_1_0Uj11
theorem y4_1_0Uj2 : anyK (guarded_node 9 1) (y4_1_0U.drop 2) = false := chainK _ _ 2 5 7 rfl y4_1_0Up2 y4_1_0Uj7
theorem y4_1_0Uj0 : anyK (guarded_node 9 1) (y4_1_0U.drop 0) = false := chainK _ _ 0 2 2 rfl y4_1_0Up0 y4_1_0Uj2
theorem y4_1_0 : guarded_root 9 2 2 ws1 = false := guardedRoot_split_pos 9 1 2 ws1 (by decide) y4_1_0Bj0 y4_1_0Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
theorem no1 : guarded_root 9 2 2 ws1 = false := y4_1_0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
def o4_2_v7 : Nat := x0 ||| x1
def o4_2_v8 : Nat := x0 ||| x2
def o4_2_v9 : Nat := x0 ||| x3
def o4_2_v10 : Nat := x0 ||| x4
def o4_2_v11 : Nat := x0 &&& x5
def o4_2_v12 : Nat := x0 ||| x6
def o4_2_v13 : Nat := x1 ||| x2
def o4_2_v14 : Nat := x1 ||| x3
def o4_2_v15 : Nat := x1 ||| x4
def o4_2_v16 : Nat := x1 ||| x5
def o4_2_v17 : Nat := x2 ||| x3
def o4_2_v18 : Nat := x2 ||| x4
def o4_2_v19 : Nat := x2 ||| x5
def o4_2_v20 : Nat := x3 ||| x4
def o4_2_v21 : Nat := x3 ||| x5
def o4_2_v22 : Nat := x3 ||| x6
def o4_2_v23 : Nat := x4 ||| x5
def o4_2_v24 : Nat := x4 ||| x6
def o4_2_v25 : Nat := x5 ||| x6
def o4_2_v26 : Nat := negN x0
def o4_2_v27 : Nat := negN x1
def o4_2_v28 : Nat := negN x2
def o4_2_v29 : Nat := negN x3
def o4_2_v30 : Nat := negN x4
def o4_2_v31 : Nat := negN x5
def o4_2_v32 : Nat := negN x6
def y4_2_0B := kidsBinRoot true 1 ws2
def y4_2_0U := kidsUnRoot true 1 ws2
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0Bp0 : anyK (guarded_node 9 3) ((y4_2_0B.drop 0).take 16) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0Bp16 : anyK (guarded_node 9 3) ((y4_2_0B.drop 16).take 5) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0Bp21 : anyK (guarded_node 9 3) ((y4_2_0B.drop 21).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0BEnd : anyK (guarded_node 9 3) (y4_2_0B.drop 34) = false := by decide +kernel
theorem y4_2_0Bj21 : anyK (guarded_node 9 3) (y4_2_0B.drop 21) = false := chainK _ _ 21 13 34 rfl y4_2_0Bp21 y4_2_0BEnd
theorem y4_2_0Bj16 : anyK (guarded_node 9 3) (y4_2_0B.drop 16) = false := chainK _ _ 16 5 21 rfl y4_2_0Bp16 y4_2_0Bj21
theorem y4_2_0Bj0 : anyK (guarded_node 9 3) (y4_2_0B.drop 0) = false := chainK _ _ 0 16 16 rfl y4_2_0Bp0 y4_2_0Bj16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0Up0 : anyK (guarded_node 9 2) ((y4_2_0U.drop 0).take 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0Up13 : anyK (guarded_node 9 2) ((y4_2_0U.drop 13).take 1) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_2_0UEnd : anyK (guarded_node 9 2) (y4_2_0U.drop 14) = false := by decide +kernel
theorem y4_2_0Uj13 : anyK (guarded_node 9 2) (y4_2_0U.drop 13) = false := chainK _ _ 13 1 14 rfl y4_2_0Up13 y4_2_0UEnd
theorem y4_2_0Uj0 : anyK (guarded_node 9 2) (y4_2_0U.drop 0) = false := chainK _ _ 0 13 13 rfl y4_2_0Up0 y4_2_0Uj13
theorem y4_2_0 : guarded_root 9 3 1 ws2 = false := guardedRoot_split_pos 9 2 1 ws2 (by decide) y4_2_0Bj0 y4_2_0Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
theorem no2 : guarded_root 9 3 1 ws2 = false := y4_2_0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
def o4_3_v7 : Nat := x0 ||| x6
def o4_3_v8 : Nat := x1 ||| x5
def o4_3_v9 : Nat := x2 ||| x5
def o4_3_v10 : Nat := negN x0
def o4_3_v11 : Nat := negN x1
def o4_3_v12 : Nat := negN x2
def o4_3_v13 : Nat := negN x3
def o4_3_v14 : Nat := negN x4
def o4_3_v15 : Nat := negN x5
def o4_3_v16 : Nat := negN x6
def y4_3_0B := kidsBinRoot true 0 ws3
def y4_3_0U := kidsUnRoot true 0 ws3
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_3_0Bp0 : anyK (guarded_node 9 4) ((y4_3_0B.drop 0).take 3) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_3_0BEnd : anyK (guarded_node 9 4) (y4_3_0B.drop 3) = false := by decide +kernel
theorem y4_3_0Bj0 : anyK (guarded_node 9 4) (y4_3_0B.drop 0) = false := chainK _ _ 0 3 3 rfl y4_3_0Bp0 y4_3_0BEnd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_3_0Up0 : anyK (guarded_node 9 3) ((y4_3_0U.drop 0).take 7) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_3_0UEnd : anyK (guarded_node 9 3) (y4_3_0U.drop 7) = false := by decide +kernel
theorem y4_3_0Uj0 : anyK (guarded_node 9 3) (y4_3_0U.drop 0) = false := chainK _ _ 0 7 7 rfl y4_3_0Up0 y4_3_0UEnd
theorem y4_3_0 : guarded_root 9 4 0 ws3 = false := guardedRoot_split_pos 9 3 0 ws3 (by decide) y4_3_0Bj0 y4_3_0Uj0
end GuardedM4

namespace GuardedM4
open Ordered Dec01OrderedSplit Dec01Guarded OrderedMinor4
theorem no3 : guarded_root 9 4 0 ws3 = false := y4_3_0
end GuardedM4

namespace GuardedM4
open Ordered Dec01Guarded OrderedMinor4 ColourReflection Grid123672Minors
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSmall : ∀ ws ∈ inputs.sublists, ∀ t ∈ List.range 11, (decide (ws.length + t ≤ 11) && cutFull (Nat.ble 1 t) ws) = true → guarded_root 9 t (11-ws.length-t) ws = false := by
  intro ws hw t ht sep
  have listed := classified ws hw t ht sep
  simp only [legalRoots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact GuardedM4.no0
  · exact GuardedM4.no1
  · exact GuardedM4.no2
  · exact GuardedM4.no3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : Lower m4.domain m4.roots target m4.bound := by
  apply Dec01Guarded.guardedLower (rs := samples) (inp := inputs) (k := 9)
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    have h : inputs.all (fun u => Nat.beq (Nat.land u allM) u) = true := by decide +kernel
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)
  · exact noSmall
end GuardedM4

namespace ColourReflection

theorem reindexHom (rs : List Nat) (hlen : rs.length = 256) (hin : ∀ r ∈ rs, r < 256) :
    (∀ a b, projBit rs (a &&& b) = projBit rs a &&& projBit rs b) ∧
    (∀ a b, projBit rs (a ||| b) = projBit rs a ||| projBit rs b) ∧
    (∀ a b, projBit rs (a ^^^ b) = projBit rs a ^^^ projBit rs b) ∧
    projBit rs 0 = 0 ∧ projBit rs mask256 = mask256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < rs.length <;> simp [Nat.testBit_and, projBit_testBit, h]
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < rs.length <;> simp [Nat.testBit_or, projBit_testBit, h]
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < rs.length <;> simp [Nat.testBit_xor, projBit_testBit, h]
  · apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < rs.length <;> simp [projBit_testBit, h]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [projBit_testBit, mask256_bit]
    by_cases h : i < rs.length
    · have hi : i < 256 := by simpa [hlen] using h
      simp [h, mask256_bit, hi, hin _ (List.getElem_mem h)]
    · have hi : ¬ i < 256 := by simpa [hlen] using h
      simp [h, hi]

theorem reach_map_rows (ms : List Nat) (hlen : ms.length = 256) (hok : ∀ r ∈ ms, r < 256)
    {d1 d2 : Nat} (hd : projBit ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (projBit ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (projBit ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := reindexHom ms hlen hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (projBit ms v)) →
      Avail d2 b w → Avail d1 b' (projBit ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : projBit ms v &&& d1 = projBit ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (projBit ms a) :: b', Or.inl ⟨b', projBit ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (projBit ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (projBit ms a) (projBit ms c) :: b',
        Or.inr ⟨b', projBit ms a, projBit ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (projBit ms a) (projBit ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_by_rows {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List Nat) (hlen : ms.length = 256) (hok : ∀ r ∈ ms, r < 256)
    (hd : projBit ms d2 = d1) (hT : projBit ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (projBit ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := reindexHom ms hlen hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (projBit ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_rows ms hlen hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : projBit ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

end ColourReflection

namespace Dec01Transfer604
open ColourReflection
abbrev a := Grid123672Minors.m4
abbrev b := Grid123604Minors.m123604
def cells : List Nat := [1, 0, 3, 2, 4, 25, 25, 25, 25, 25, 21, 20, 23, 22, 24, 16, 15, 18, 17, 19, 11, 10, 13, 12, 14] ++ List.replicate 231 25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem changeStock (h : Lower a.domain a.roots Grid123672Minors.target a.bound) :
    Lower b.domain b.roots Grid123604Minors.target b.bound := by
  apply lower_by_rows (d1:=a.domain) (roots1:=a.roots) (T1:=Grid123672Minors.target &&& a.domain)
    cells (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p bank hr ha
  exact h p bank hr (avail_of_eq (by simp only [Nat.and_assoc,Nat.and_self]) ha)
end Dec01Transfer604

namespace OrderedMinor123604
theorem lower : ColourReflection.Lower Grid123604Minors.m123604.domain Grid123604Minors.m123604.roots Grid123604Minors.target Grid123604Minors.m123604.bound := Dec01Transfer604.changeStock GuardedM4.lower
end OrderedMinor123604

namespace UpperTable123604
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639011 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 16]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
end UpperTable123604

end PEqualNP.Outside.V_meta_123604__k11_aux

theorem PEqualNP.Outside.V_meta_123604__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639011 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639011 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨PEqualNP.Outside.V_meta_123604__k11_aux.UpperTable123604.upper, ?_⟩
  intro C fan _ rep
  exact PEqualNP.Outside.V_meta_123604__k11_aux.Grid123604Gates.sizeFromStock PEqualNP.Outside.V_meta_123604__k11_aux.OrderedMinor123604.lower C fan rep
