import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124306__k14_aux


def NR : ℕ := 6
def NC : ℕ := 6
def NCELLS : ℕ := 36
def FULL : ℕ := 0xfffffffff
def T : ℕ := 8539834856

def rawInputs : List (ℕ × ℕ) :=
  [(1, 0x3f), (2, 0xfc0), (3, 0x3f000), (4, 0xfc0000), (5, 0x3f000000), (6, 0xfc0000000),
   (7, 0x41041041), (8, 0x82082082), (9, 0x104104104), (10, 0x208208208), (11, 0x410410410), (12, 0x820820820)]

def rawP : List ℕ := rawInputs.map Prod.snd

def MAXR : ℕ := 12
def FF : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

section CoreTheory

variable {R : ℕ → ℕ}

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]

lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by
  cases d <;> simp [op]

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

lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool}
    (ha : ra ≤ 15) (hb : rb ≤ 15) (ha' : ra' ≤ 15) (hb' : rb' ≤ 15)
    (he : gkey ra rb d = gkey ra' rb' d') :
    d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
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

inductive Sol (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : tg ∈ S → Sol R m tg q S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m tg q (insert (op d a b) S) → Sol R m tg (q + 1) S

lemma Sol.mono {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m tg q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))

lemma Sol.rel {R' : ℕ → ℕ} {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S)
    (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m tg q S := by
  induction h with
  | done h => exact .done h
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih

lemma Sol.to0 {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) : Sol Z0 m tg q S :=
  h.rel fun d a b _ => al0 d a b

inductive Live (R : ℕ → ℕ) (m tg : ℕ) : ℕ → Finset ℕ → Prop
  | stop : Live R m tg 0 {tg}
  | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b →
      Live R m tg k (insert (op d a b) U) → Live R m tg (k + 1) (insert a (insert b U))

inductive LiveL (R : ℕ → ℕ) (lb m tg : ℕ) : ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m tg 0 {tg}
  | bi {k : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b →
      (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m tg k (insert (op d a b) U) → LiveL R lb m tg (k + 1) (insert a (insert b U))

lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m tg k : ℕ} {S : Finset ℕ}
    (h : LiveL R lb m tg k S) (hle : lb' ≤ lb) : LiveL R lb' m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih

lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m tg k : ℕ} {S : Finset ℕ}
    (h : LiveL R lb m tg k S) : Live Z0 m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih

lemma LiveL.ofZ0 {R : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ}
    (h : Live Z0 m tg k S) : LiveL R 0 m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih

lemma LiveL.ofR {R : ℕ → ℕ} {lb m tg k : ℕ} {S : Finset ℕ}
    (h : Live R m tg k S) : LiveL R lb m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih

lemma Live.toZ0 {R : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ}
    (h : Live R m tg k S) : Live Z0 m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih

lemma Live.sol {m tg k : ℕ} {S : Finset ℕ} (h : Live R m tg k S) : Sol Z0 m tg k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @bi k d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto

lemma Sol.live {m tg q : ℕ} {S : Set ℕ} (h : Sol R m tg q S) :
    ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m tg k S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, {tg}, by simpa using h, .stop⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩

def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left

def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b

lemma Bi.live {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m tg k S') :
    Live R m tg (k + 1) S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl

lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩

lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]

def Min (R : ℕ → ℕ) (m tg k : ℕ) (S : Finset ℕ) : Prop :=
  Live R m tg k S ∧ ∀ q < k, ¬ Sol Z0 m tg q (C m S)

lemma Bi.sol {m tg a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Sol Z0 m tg q (C m S')) : Sol Z0 m tg (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)

lemma Bi.min {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S)) : Min R m tg k S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩

lemma Bi.fresh {m tg a b k : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'

lemma Min.size {m tg : ℕ} : ∀ {k : ℕ} {S : Finset ℕ}, Min R m tg k S → S.card ≤ k + 1 := by
  intro k S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @bi k d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega

inductive Canon (m tg : ℕ) (R : ℕ → ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop {ls k : ℕ} {S : Finset ℕ} : S.card ≤ 1 → Live Z0 m tg k S → Canon m tg R ls k S
  | bi {ls k : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ} :
      Bi R d a b S S1 → (ls = 0 ∨ a = ls ∨ b = ls ∨ ls < op d a b) →
      Canon m tg R (op d a b) k S1 → Canon m tg R ls (k + 1) S

lemma Canon.live {m tg : ℕ} {R : ℕ → ℕ} {ls k : ℕ} {S : Finset ℕ}
    (hc : Canon m tg R ls k S) : Live Z0 m tg k S := by
  induction hc with
  | stop _ hl => exact hl
  | bi hb _ _ ih =>
    obtain ⟨hab, U, rfl, rfl, _⟩ := hb
    exact .bi hab (al0 _ _ _) ih

lemma live_swap {R : ℕ → ℕ} {m tg k : ℕ} {d1 d2 : Bool} {a b c e : ℕ} {S S1 S2 : Finset ℕ}
    (hb1 : Bi R d1 a b S S1) (hb2 : Bi R d2 c e S1 S2) (hl : Live R m tg k S2)
    (hm : ∀ q < k + 2, ¬ Sol Z0 m tg q (C m S))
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

def OK_ls (R : ℕ → ℕ) (m tg ls k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ k0 d a b S1, k = k0 + 1 → Bi R d a b S S1 → Live R m tg k0 S1 → (ls = 0 ∨ a = ls ∨ b = ls ∨ ls < op d a b)

lemma ok_ls0 (R : ℕ → ℕ) (m tg k : ℕ) (S : Finset ℕ) : OK_ls R m tg 0 k S :=
  fun _ _ _ _ _ _ _ _ => Or.inl rfl

lemma min_to_canon {m tg : ℕ} :
    ∀ (k : ℕ) (R : ℕ → ℕ) (ls : ℕ) (S : Finset ℕ),
    Min R m tg k S → OK_ls R m tg ls k S → Canon m tg R ls k S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R ls S hm hok
    by_cases hcard : 2 ≤ S.card
    · classical
      have hEx : ∃ o, ∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m tg k0 S1 ∧ op d a b = o := by
        cases hhl : hm.1 with
        | stop => simp at hcard
        | @bi k0 d a b U hab hal hl1 =>
          exact ⟨op d a b, k0, d, a, b, insert (op d a b) U, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl1, rfl⟩
      obtain ⟨k0, d, a, b, S1, rfl, hb, hl1, ho0⟩ := Nat.find_spec hEx
      have hpor := hok k0 d a b S1 rfl hb hl1
      have hok1 : OK_ls R m tg (op d a b) k0 S1 := by
        intro k1 d2 c e S2 hk0 hb2 hl2
        by_cases hc : c = op d a b
        · exact Or.inr (Or.inl hc)
        · by_cases he : e = op d a b
          · exact Or.inr (Or.inr (Or.inl he))
          · subst hk0
            obtain ⟨S1', hb2', hb1'⟩ := live_swap hb hb2 hl2 hm.2 hc he
            have hle : op d a b ≤ op d2 c e := by
              rw [ho0]
              exact Nat.find_min' hEx ⟨k1 + 1, d2, c, e, S1', rfl, hb2', hb1'.live hl2, rfl⟩
            have hne : op d2 c e ≠ op d a b := by
              intro heq
              have hmem : op d a b ∈ S1 := by obtain ⟨_, U, _, rfl, _⟩ := hb; simp
              exact hb2.fresh hl2 (hb.min (hb2.live hl2) hm.2).2 (heq ▸ sub_C _ _ hmem)
            exact Or.inr (Or.inr (Or.inr (by omega)))
      exact .bi hb hpor (ih k0 (by omega) R (op d a b) S1 (hb.min hl1 hm.2) hok1)
    · exact .stop (by omega) hm.1.toZ0

lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m tg lb k : ℕ} {S : Finset ℕ} (hl : LiveL R lb m tg k S)
    (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m tg k S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m tg k0 S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @bi k d0 a b U hab hal0 hl ih =>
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
    have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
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
            LiveL R (gkey (R a1) (R b1) d1 + 1) m tg k1 S1' := by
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
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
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
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr (Nat.succ_le_of_lt hgt))))
      · have har : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))

lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind

abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩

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

lemma Bi.im {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl

lemma Bi.kill {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hc : Cst n a ∨ Cst n b) (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.const {m tg n : ℕ} (hT0 : tg &&& n ≠ 0) (hT1 : tg &&& n ≠ n)
    {k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @bi k d a b U hab hal hl ih =>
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

lemma Min.proper {m tg k : ℕ} (hT : tg &&& m = tg) (hT0 : tg ≠ 0) (hT1 : tg ≠ m)
    {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (h : Min R m tg k S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simp only; rw [hS y hy]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩

def Sep (w t f : ℕ) : Prop := w.testBit t = true ∧ w.testBit f = false

lemma op_sep {d : Bool} {a b t f : ℕ} (h : Sep (op d a b) t f) : Sep a t f ∨ Sep b t f := by
  unfold Sep at h ⊢
  rw [op_bit, op_bit] at h
  cases d <;> cases ha : a.testBit t <;> cases hb : b.testBit t <;> cases ha' : a.testBit f <;> cases hb' : b.testBit f <;> simp_all

lemma Live.cov {m tg k : ℕ} {S : Finset ℕ} (hl : Live R m tg k S)
    {t f : ℕ} (ht : tg.testBit t = true) (hf : tg.testBit f = false) :
    ∃ w ∈ S, Sep w t f := by
  induction hl with
  | stop => exact ⟨tg, by simp, ht, hf⟩
  | @bi k d a b U _ _ _ ih =>
    obtain ⟨w, hw, hsep⟩ := ih
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · rcases op_sep hsep with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
    · exact ⟨w, by simp [hw], hsep⟩

def Uq (S : Finset ℕ) (w t f : ℕ) : Prop :=
  Sep w t f ∧ ∀ x ∈ S, x ≠ w → ¬ Sep x t f

def TF (tm fm t f : ℕ) : Prop := tm.testBit t = true ∧ fm.testBit f = true

def Ht (tm fm : ℕ) (S : Finset ℕ) (a b : ℕ) : Prop :=
  (∃ t f1 f2, TF tm fm t f1 ∧ TF tm fm t f2 ∧ Uq S a t f1 ∧ Uq S b t f2) ∧
  (∃ f t1 t2, TF tm fm t1 f ∧ TF tm fm t2 f ∧ Uq S a t1 f ∧ Uq S b t2 f)

lemma Ht.symm {tm fm : ℕ} {S : Finset ℕ} {a b : ℕ} (h : Ht tm fm S a b) : Ht tm fm S b a := by
  obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f, t1, t2, tf3, tf4, u3, u4⟩⟩ := h
  exact ⟨⟨t, f2, f1, tf2, tf1, u2, u1⟩, ⟨f, t2, t1, tf4, tf3, u4, u3⟩⟩

lemma bi_uq {m tg k a b c t f : ℕ} {d : Bool} {U : Finset ℕ}
    (ht : tg.testBit t = true) (hf : tg.testBit f = false)
    (hl : Live R m tg k (insert (op d a b) U))
    (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (hu : Uq (insert a (insert b U)) c t f) :
    Uq (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) t f := by
  obtain ⟨w, hw, hs⟩ := hl.cov ht hf
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, ¬ Sep x t f := fun x hx => hu.2 x (by simp [hx]) (fun e => hcU (e ▸ hx))
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp only [Finset.mem_insert] at hx
      exact hU x (hx.resolve_left hne)
    · exact absurd hs (hU w hw)
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨hu.1, fun x hx hne => ?_⟩
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · intro hsep
      rcases op_sep hsep with h | h
      · exact hu.2 a (by simp) (Ne.symm hcc.1) h
      · exact hu.2 b (by simp) (Ne.symm hcc.2) h
    · exact hu.2 x (by simp [hx]) hne

lemma bi_no_ht {m tg tm fm k a b : ℕ} {d : Bool} {U : Finset ℕ}
    (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
    (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
    (hab : a ≠ b) (ha : a ∉ U)
    (hl : Live R m tg k (insert (op d a b) U))
    (hh : Ht tm fm (insert a (insert b U)) a b) : False := by
  cases d
  · obtain ⟨_, f, t1, t2, tf1, tf2, u1, u2⟩ := hh
    obtain ⟨w, hw, hs⟩ := hl.cov (htm t1 tf1.1) (hfm f tf1.2)
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · have hnb : ¬ Sep b t1 f := u1.2 b (by simp) hab.symm
      have hbf : b.testBit f = false := u2.1.2
      have hbt : b.testBit t1 = false := by
        cases h : b.testBit t1
        · rfl
        · exact absurd ⟨h, hbf⟩ hnb
      have := hs.1; simp [op, hbt] at this
    · exact u1.2 w (by simp [hw]) (fun e => ha (e ▸ hw)) hs
  · obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, _⟩ := hh
    obtain ⟨w, hw, hs⟩ := hl.cov (htm t tf1.1) (hfm f1 tf1.2)
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · have hnb : ¬ Sep b t f1 := u1.2 b (by simp) hab.symm
      have hbt : b.testBit t = true := u2.1.1
      have hbf : b.testBit f1 = true := by
        cases h : b.testBit f1
        · exact absurd ⟨hbt, h⟩ hnb
        · rfl
      have := hs.2; simp [op, hbf] at this
    · exact u1.2 w (by simp [hw]) (fun e => ha (e ▸ hw)) hs

lemma chrom {m tg tm fm k : ℕ} {S : Finset ℕ}
    (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
    (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
    (hl : Live R m tg k S) (hm : ∀ q < k, ¬ Sol Z0 m tg q (C m (S : Set ℕ))) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht tm fm S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @bi k d a b U hab hal hl ih =>
    have hb_bi : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hf : op d a b ∉ U := fun h => hb_bi.fresh hl hm (sub_C _ _ (by simp [h]))
    obtain ⟨x, f, hx, hfx, hc⟩ := ih (hb_bi.min hl hm).2
    rw [Finset.card_insert_of_notMem hf] at hx
    have hfa : op d a b ≠ a := fun e => hb_bi.fresh hl hm (sub_C _ _ (by rw [e]; simp))
    have hfb : op d a b ≠ b := fun e => hb_bi.fresh hl hm (sub_C _ _ (by rw [e]; simp))
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · have eS : insert a (insert b U) = U := by
          rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
        refine ⟨x + 2, fun c => if c = a then x + 1 else if c = b then x + 2 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          dsimp only; split_ifs <;> first | omega | (have := hfx c (by simp [hcS]); omega)
        · intro c1 h1 c2 h2 h12 hh
          rw [eS] at h1 h2
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            dsimp only; simp only [q1, q2, ↓reduceIte]
            by_cases r2 : c2 = b
            · simp only [r2, ↓reduceIte]; omega
            · simp only [r2, ↓reduceIte]; have := hfx c2 (by simp [h2]); omega
          · by_cases q2 : c2 = a
            · dsimp only; simp only [q1, q2, ↓reduceIte]
              by_cases r1 : c1 = b
              · simp only [r1, ↓reduceIte]; omega
              · simp only [r1, ↓reduceIte]; have := hfx c1 (by simp [h1]); omega
            · by_cases r1 : c1 = b
              · have r2 : c2 ≠ b := fun e => h12 (r1.trans e.symm)
                dsimp only; simp only [q1, q2, ↓reduceIte]; simp only [r1, r2, ↓reduceIte]; have := hfx c2 (by simp [h2]); omega
              · by_cases r2 : c2 = b
                · dsimp only; simp only [q1, q2, ↓reduceIte]; simp only [r1, r2, ↓reduceIte]; have := hfx c1 (by simp [h1]); omega
                · dsimp only; simp only [q1, q2, r1, r2, ↓reduceIte]
                  have hht' : Ht tm fm (insert (op d a b) U) c1 c2 := by
                    have mapU : ∀ {u t0 f0}, u ≠ a → u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 → Uq (insert (op d a b) U) u t0 f0 := by
                      intro u t0 f0 hua hub htf hu
                      have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hua) (fun e => absurd e hub) hu
                      rwa [ite_eq_right (by rintro (rfl | rfl); exacts [hua rfl, hub rfl])] at hres
                    obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                    exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 r1 tf1 u1, mapU q2 r2 tf2 u2⟩,
                           ⟨f0, t1, t2, tf3, tf4, mapU q1 r1 tf3 u3, mapU q2 r2 tf4 u4⟩⟩
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 hht'
      · have eS : insert a (insert b U) = insert b U := by
          rw [Finset.insert_comm, Finset.insert_eq_of_mem haU]
        refine ⟨x + 1, fun c => if c = a then x + 1 else if c = b then f (op d a b) else f c, by rw [eS, Finset.card_insert_of_notMem hbU]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          dsimp only
          by_cases qa : c = a
          · simp [qa]
          · by_cases qb : c = b
            · simp only [qa, ↓reduceIte]; simp only [qb, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [qa, qb, ↓reduceIte]
              have hcU : c ∈ U := (Finset.mem_insert.1 hcS).resolve_left qb
              have := hfx c (by simp [hcU]); omega
        · intro c1 h1 c2 h2 h12 hh
          rw [eS] at h1 h2
          dsimp only
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ↓reduceIte]
            by_cases r2 : c2 = b
            · simp only [r2, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [r2, ↓reduceIte]
              have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
              have := hfx c2 (by simp [h2U]); omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ↓reduceIte]
              by_cases r1 : c1 = b
              · simp only [r1, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
              · simp only [r1, ↓reduceIte]
                have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                have := hfx c1 (by simp [h1U]); omega
            · simp only [q1, q2, ↓reduceIte]
              have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
                  Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
                intro u t0 f0 hua htf hu
                have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hua) (fun _ => hbU) hu
                have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
                  by_cases hub : u = b <;> simp [hua, hub]
                rwa [eif] at hres
              have hht' : Ht tm fm (insert (op d a b) U) (if c1 = b then op d a b else c1) (if c2 = b then op d a b else c2) := by
                obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 tf1 u1, mapU q2 tf2 u2⟩,
                       ⟨f0, t1, t2, tf3, tf4, mapU q1 tf3 u3, mapU q2 tf4 u4⟩⟩
              by_cases r1 : c1 = b
              · have r2 : c2 ≠ b := fun e => h12 (r1.trans e.symm)
                simp only [r1, r2, ↓reduceIte] at hht' ⊢
                have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
              · by_cases r2 : c2 = b
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                  exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
    · by_cases hbU : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hbU]
        refine ⟨x + 1, fun c => if c = b then x + 1 else if c = a then f (op d a b) else f c, by rw [eS, Finset.card_insert_of_notMem haU]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          dsimp only
          by_cases qb : c = b
          · simp [qb]
          · by_cases qa : c = a
            · simp only [qb, ↓reduceIte]; simp only [qa, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [qb, qa, ↓reduceIte]
              have hcU : c ∈ U := (Finset.mem_insert.1 hcS).resolve_left qa
              have := hfx c (by simp [hcU]); omega
        · intro c1 h1 c2 h2 h12 hh
          rw [eS] at h1 h2
          dsimp only
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ↓reduceIte]
            by_cases r2 : c2 = a
            · simp only [r2, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
            · simp only [r2, ↓reduceIte]
              have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
              have := hfx c2 (by simp [h2U]); omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, ↓reduceIte]
              by_cases r1 : c1 = a
              · simp only [r1, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
              · simp only [r1, ↓reduceIte]
                have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                have := hfx c1 (by simp [h1U]); omega
            · simp only [q1, q2, ↓reduceIte]
              have mapU : ∀ {u t0 f0}, u ≠ b → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
                  Uq (insert (op d a b) U) (if u = a then op d a b else u) t0 f0 := by
                intro u t0 f0 hub htf hu
                have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun _ => haU) (fun e => absurd e hub) hu
                have eif : (if u = a ∨ u = b then op d a b else u) = (if u = a then op d a b else u) := by
                  by_cases hua : u = a <;> simp [hua, hub]
                rwa [eif] at hres
              have hht' : Ht tm fm (insert (op d a b) U) (if c1 = a then op d a b else c1) (if c2 = a then op d a b else c2) := by
                obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
                exact ⟨⟨t, f1, f2, tf1, tf2, mapU q1 tf1 u1, mapU q2 tf2 u2⟩,
                       ⟨f0, t1, t2, tf3, tf4, mapU q1 tf3 u3, mapU q2 tf4 u4⟩⟩
              by_cases r1 : c1 = a
              · have r2 : c2 ≠ a := fun e => h12 (r1.trans e.symm)
                simp only [r1, r2, ↓reduceIte] at hht' ⊢
                have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
              · by_cases r2 : c2 = a
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
                · simp only [r1, r2, ↓reduceIte] at hht' ⊢
                  have h1U : c1 ∈ U := (Finset.mem_insert.1 h1).resolve_left r1
                  have h2U : c2 ∈ U := (Finset.mem_insert.1 h2).resolve_left r2
                  exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'
      · have ha' : a ∉ insert b U := by simp [hab, haU]
        refine ⟨x, fun c => if c = a ∨ c = b then f (op d a b) else f c, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hbU]; omega
        · intro c hcS
          dsimp only
          by_cases hcab : c = a ∨ c = b
          · simp only [hcab, ↓reduceIte]; exact hfx (op d a b) (by simp)
          · simp only [hcab, ↓reduceIte]
            simp only [Finset.mem_insert] at hcS
            have hcU : c ∈ U := by rcases hcS with rfl | rfl | h; exacts [absurd (Or.inl rfl) hcab, absurd (Or.inr rfl) hcab, h]
            exact hfx c (by simp [hcU])
        · intro c1 h1 c2 h2 h12 hh
          dsimp only
          have mapU : ∀ {u t0 f0}, TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
              Uq (insert (op d a b) U) (if u = a ∨ u = b then op d a b else u) t0 f0 :=
            fun htf hu => bi_uq (htm _ htf.1) (hfm _ htf.2) hl (fun _ => haU) (fun _ => hbU) hu
          have hht' : Ht tm fm (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
            obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
            exact ⟨⟨t, f1, f2, tf1, tf2, mapU tf1 u1, mapU tf2 u2⟩,
                   ⟨f0, t1, t2, tf3, tf4, mapU tf3 u3, mapU tf4 u4⟩⟩
          by_cases q1 : c1 = a ∨ c1 = b
          · by_cases q2 : c2 = a ∨ c2 = b
            · exfalso
              rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl
              · exact h12 rfl
              · exact bi_no_ht htm hfm hab haU hl hh
              · exact bi_no_ht htm hfm hab.symm hbU (by rw [op_comm]; exact hl) (by rw [Finset.insert_comm]; exact hh)
              · exact h12 rfl
            · simp only [q1, q2, ↓reduceIte] at hht' ⊢
              simp only [Finset.mem_insert] at h2
              have h2U : c2 ∈ U := by rcases h2 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q2, absurd (Or.inr rfl) q2, h]
              exact hc (op d a b) (by simp) c2 (by simp [h2U]) (fun e => hf (e ▸ h2U)) hht'
          · by_cases q2 : c2 = a ∨ c2 = b
            · simp only [q1, q2, ↓reduceIte] at hht' ⊢
              simp only [Finset.mem_insert] at h1
              have h1U : c1 ∈ U := by rcases h1 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q1, absurd (Or.inr rfl) q1, h]
              exact hc c1 (by simp [h1U]) (op d a b) (by simp) (fun e => hf (e.symm ▸ h1U)) hht'
            · simp only [q1, q2, ↓reduceIte] at hht' ⊢
              simp only [Finset.mem_insert] at h1 h2
              have h1U : c1 ∈ U := by rcases h1 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q1, absurd (Or.inr rfl) q1, h]
              have h2U : c2 ∈ U := by rcases h2 with rfl | rfl | h; exacts [absurd (Or.inl rfl) q2, absurd (Or.inr rfl) q2, h]
              exact hc c1 (by simp [h1U]) c2 (by simp [h2U]) h12 hht'

end CoreTheory

section Packed

def pk : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => (pk n (fun j => f (j + 1))) * 64 + f 0

lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pk, h 0 (Nat.zero_lt_succ n)]
    congr 2; exact ih fun j hj => h (j + 1) (Nat.succ_lt_succ hj)

lemma pk_add {n : ℕ} {f g : ℕ → ℕ} : pk n f + pk n g = pk n (fun j => f j + g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pk]
    rw [← ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1))]
    omega

lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) :
    pk n f - pk n g = pk n (fun j => f j - g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    have h1 := ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    have hle : pk n (fun j => g (j + 1)) ≤ pk n (fun j => f (j + 1)) := by
      have := pk_add (n := n) (f := fun j => g (j + 1)) (g := fun j => f (j + 1) - g (j + 1))
      have heq : pk n (fun j => g (j + 1) + (f (j + 1) - g (j + 1))) = pk n (fun j => f (j + 1)) :=
        pk_congr fun j hj => by have := h (j + 1) (Nat.succ_lt_succ hj); omega
      omega
    simp only [pk]; omega

lemma testBit_add64 (q r i : ℕ) (hr : r < 64) :
    (q * 64 + r).testBit i = if i < 6 then r.testBit i else q.testBit (i - 6) := by
  by_cases hi : i < 6
  · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2 ^ i * (2 * 2 ^ (5 - i)) = 64 := by
      have : i + (5 - i) = 5 := by omega
      calc 2 ^ i * (2 * 2 ^ (5 - i)) = 2 * (2 ^ i * 2 ^ (5 - i)) := by ring
      _ = 2 * 2 ^ (i + (5 - i)) := by rw [← Nat.pow_add]
      _ = 2 * 2 ^ 5 := by rw [this]
      _ = 64 := by decide
    have hdiv : (q * 64 + r) / 2 ^ i = 2 * (q * 2 ^ (5 - i)) + r / 2 ^ i := by
      rw [show q * 64 = 2 ^ i * (2 * (q * 2 ^ (5 - i))) by rw [← h1]; ring]
      exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
    rw [hdiv, Nat.mul_add_mod]
  · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 64 * 2 ^ (i - 6) := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (q * 64 + r) / 64 = q := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hdiv]

lemma pk_testBit {n : ℕ} {f : ℕ → ℕ} (hb : ∀ j < n, f j < 64) (i : ℕ) :
    (pk n f).testBit i = if i / 6 < n then (f (i / 6)).testBit (i % 6) else false := by
  induction n generalizing f i with
  | zero => simp [pk]
  | succ n ih =>
    have h0 := hb 0 (Nat.zero_lt_succ n)
    simp only [pk]
    rw [testBit_add64 _ _ _ h0]
    by_cases hi : i < 6
    · have hd0 : i / 6 = 0 := Nat.div_eq_of_lt hi
      have hm0 : i % 6 = i := Nat.mod_eq_of_lt hi
      simp [hi, hd0, hm0]
    · rw [ite_eq_right hi, ih (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) (i - 6)]
      have hd1 : i / 6 = (i - 6) / 6 + 1 := by omega
      have hm1 : i % 6 = (i - 6) % 6 := by omega
      rw [hd1, hm1]
      by_cases hlt : (i - 6) / 6 < n <;> simp [hlt]

lemma pk_and_bit {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 64) (hg : ∀ j < n, g j < 64) :
    pk n f &&& pk n g = pk n (fun j => f j &&& g j) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, pk_testBit hf, pk_testBit hg, pk_testBit (fun j hj => lt_of_le_of_lt Nat.and_le_left (hf j hj))]
  split_ifs <;> simp

lemma pk_or_bit {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 64) (hg : ∀ j < n, g j < 64) :
    pk n f ||| pk n g = pk n (fun j => f j ||| g j) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, pk_testBit hf, pk_testBit hg, pk_testBit (fun j hj =>
    Nat.or_lt_two_pow (n := 6) (hf j hj) (hg j hj))]
  split_ifs <;> simp

lemma testBit_32_eq {k : ℕ} (hk : k < 6) (h : (32 : ℕ).testBit k = true) : k = 5 := by
  have : ∀ j : Fin 6, (32 : ℕ).testBit j.val = true → j.val = 5 := by decide
  exact this ⟨k, hk⟩ h

lemma pk_guard_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 64) :
    (pk n f &&& pk n (fun _ => 32) = pk n (fun _ => 32)) ↔ ∀ j < n, 32 ≤ f j := by
  rw [pk_and_bit hf (fun _ _ => by omega)]
  constructor
  · intro h j hj
    have hb := congrArg (fun x => x.testBit (6 * j + 5)) h
    rw [pk_testBit (fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)),
        pk_testBit (fun _ _ => by omega)] at hb
    have hd : (6 * j + 5) / 6 = j := by omega
    have hm : (6 * j + 5) % 6 = 5 := by omega
    rw [hd, hm, ite_eq_left hj, ite_eq_left hj] at hb
    simp only [Nat.testBit_and] at hb
    have h32 : (32 : ℕ).testBit 5 = true := by decide
    rw [h32, Bool.and_true] at hb
    have hlt := hf j hj
    have hdiv : (f j) / 32 % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb
      simpa using hb
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [pk_testBit (fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)),
        pk_testBit (fun _ _ => by omega)]
    split_ifs with hi
    · rw [Nat.testBit_and]
      have hge := h (i / 6) hi
      have hlt := hf (i / 6) hi
      cases hm : (32 : ℕ).testBit (i % 6)
      · simp
      · have h5 : i % 6 = 5 := testBit_32_eq (Nat.mod_lt _ (by omega)) hm
        rw [h5, Bool.and_true]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [decide_eq_true_eq]
        omega
    · rfl

end Packed

structure W where
  tt : ℕ
  aux : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ

structure UF where
  tb : ℕ
  uf : ℕ

structure X where
  w : W
  x : ℕ
  y : ℕ

structure Cm where
  a : List X
  b : List X

noncomputable section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def gkeyF (ra rb : ℕ) (d : Bool) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Nat.add (Nat.add (Nat.mul rb 32) (Nat.mul ra 2)) (Bool.rec (motive := fun _ => ℕ) 0 1 d))
    (Nat.add (Nat.add (Nat.mul ra 32) (Nat.mul rb 2)) (Bool.rec (motive := fun _ => ℕ) 0 1 d))
    (Nat.ble ra rb)

def hb (H k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H k) 1) 1

def scanT (tb : ℕ) (v : List W) (z1 z2 : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun w _ ih z1 z2 =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
          st (Nat.lor z1 w.aux) fun z1' =>
          ih z1' z2')
        (ih z1 z2)
        (Nat.beq (Nat.land w.tt tb) 0))
    v z1 z2

def buildUfsT (fm : ℕ) (tBits : List ℕ) (v : List W) (acc : List UF) (k : List UF → Bool) : Bool :=
  List.rec (motive := fun _ => List UF → Bool) k
    (fun tb _ ih acc =>
      scanT tb v 0 0 fun z1 z2 =>
        Bool.rec (motive := fun _ => Bool)
          false
          (st (Nat.xor fm z2) fun uf =>
            Bool.rec (motive := fun _ => Bool)
              (ih (⟨tb, uf⟩ :: acc))
              (ih acc)
              (Nat.beq uf 0))
          (Nat.beq z1 fm))
    tBits acc

def wireXYT (tt aux : ℕ) (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun u _ ih x y =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.land u.uf aux) fun uniq =>
          Bool.rec (motive := fun _ => Bool)
            (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => ih x' y')
            (ih x y)
            (Nat.beq uniq 0))
        (ih x y)
        (Nat.beq (Nat.land tt u.tb) 0))
    ufs x y

def mkXsT (ufs : List UF) (v : List W) (k : List X → Bool) : Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool)
    (fun k => k [])
    (fun w _ ih k =>
      wireXYT w.tt w.aux ufs 0 0 fun x y =>
        ih fun rest => k (⟨w, x, y⟩ :: rest))
    v k

def scanF (fb : ℕ) (v : List W) (o1 o2 : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun w _ ih o1 o2 =>
      Bool.rec (motive := fun _ => Bool)
        (ih o1 o2)
        (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
          st (Nat.lor o1 w.aux) fun o1' =>
          ih o1' o2')
        (Nat.beq (Nat.land w.tt fb) 0))
    v o1 o2

def buildUfsF (tm : ℕ) (fBits : List ℕ) (v : List W) (acc : List UF) (k : List UF → Bool) : Bool :=
  List.rec (motive := fun _ => List UF → Bool) k
    (fun fb _ ih acc =>
      scanF fb v 0 0 fun o1 o2 =>
        Bool.rec (motive := fun _ => Bool)
          false
          (st (Nat.xor tm o2) fun ut =>
            Bool.rec (motive := fun _ => Bool)
              (ih (⟨fb, ut⟩ :: acc))
              (ih acc)
              (Nat.beq ut 0))
          (Nat.beq o1 tm))
    fBits acc

def wireXYF (tt aux : ℕ) (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun u _ ih x y =>
      Bool.rec (motive := fun _ => Bool)
        (ih x y)
        (st (Nat.land u.uf aux) fun uniq =>
          Bool.rec (motive := fun _ => Bool)
            (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => ih x' y')
            (ih x y)
            (Nat.beq uniq 0))
        (Nat.beq (Nat.land tt u.tb) 0))
    ufs x y

def mkXsF (ufs : List UF) (v : List W) (k : List X → Bool) : Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool)
    (fun k => k [])
    (fun w _ ih k =>
      wireXYF w.tt w.aux ufs 0 0 fun x y =>
        ih fun rest => k (⟨w, x, y⟩ :: rest))
    v k

def withXs (mode : Bool) (dom : ℕ) (bits : List ℕ) (v : List W) (k : List X → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (buildUfsT dom bits v [] (fun ufs => mkXsT ufs v k))
    (buildUfsF dom bits v [] (fun ufs => mkXsF ufs v k))
    mode

def hit (a b : X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land a.y b.y) 0))
    false
    (Nat.beq (Nat.land a.x b.x) 0)

def hits (f : X) (m : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (hit f e)) m

def rect (xs : List X) : List X → Bool :=
  List.rec (motive := fun _ => List X → Bool) (fun _ => false)
    (fun f _ ih m =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hits f m))
        (ih m)
        (Nat.beq f.x 0))
    xs

def appX (x y : List X) : List X :=
  List.rec (motive := fun _ => List X) y (fun e _ ih => e :: ih) x

def joinP (k : List Cm → Bool) (f : X) (cs : List Cm) : List X → List X → List Cm → Bool :=
  List.rec (motive := fun _ => List X → List X → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (appX c.a S) (appX c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (appX c.b S) (appX c.a O) R) false (hits f c.b)) (hits f c.a)) cs

def le1 (xs : List X) : Bool :=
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

def bipStar (xs : List X) (F : ℕ → Bool) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool)
    (fun cs => Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false))
    (fun f _ ih cs =>
      Bool.rec (motive := fun _ => Bool)
        (joinP ih f cs [f] [] [])
        (ih cs)
        (Nat.beq f.x 0))
    xs

def anyE (m : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) t) m

def fltHitK (f : X) (m : List X) : (List X → Bool) → Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
    (fun e _ ih k => Bool.rec (motive := fun _ => Bool) (ih k) (ih (fun r => k (e :: r))) (hit f e)) m

def hasK3 (m : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih =>
    List.rec (motive := fun _ => Bool) false (fun _ t1 _ =>
      List.rec (motive := fun _ => Bool) false (fun _ _ _ => Bool.rec (motive := fun _ => Bool) ih true (fltHitK f t anyE)) t1) t) m

def hasK4Inc (xs : List X) : List X → Bool :=
  List.rec (motive := fun _ => List X → Bool) (fun _ => false)
    (fun f _ ih acc =>
      Bool.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t1 _ =>
          List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ t2 _ =>
            List.rec (motive := fun _ => Bool) (ih (f :: acc)) (fun _ _ _ =>
              Bool.rec (motive := fun _ => Bool) (ih (f :: acc)) true (fltHitK f acc hasK3)) t2) t1) acc)
        (ih acc)
        (Nat.beq f.x 0))
    xs

def tst (e n : ℕ) (xs : List X) (F : ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (F 0)
        (Bool.rec (motive := fun _ => Bool) (F 0) false (hasK4Inc xs []))
        (Nat.beq (Nat.succ (Nat.succ n)) e))
      (bipStar xs F [])
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect xs []))
    (Nat.beq n e)

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def rm (x y : ℕ) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
    (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v

def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o])
    (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v

def child (f : ℕ → List W → Bool) (g : ℕ) (mk : (List W → Bool) → Bool) (z : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)

def auxOf (mode : Bool) (dom tt : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.xor dom (Nat.land tt dom)) (Nat.land tt dom) mode

def put (mode : Bool) (dom mz tt x y : ℕ) (v : List W) (h : List W → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (st (auxOf mode dom tt) fun aux => st x fun x1 => st y fun y1 => st (Nat.lor x1 y1) fun w => ins ⟨tt, aux, x1, y1, w, 0⟩ v h)
      false (Nat.beq tt mz))
    false (Nat.beq tt 0)

def kids (c : ((List W → Bool) → Bool) → ℕ → Bool) (e n z x y a c' : ℕ) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ n) e))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) oa)
          true
          (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) oc))
        (Nat.ble n e)))
    true
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a c' r h)) z) oc) oa)

def mid (mode : Bool) (dom : ℕ) (f : ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  st tt fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z' =>
        kids (child f g) e n z' a.c c.c a.tt c.tt oa oc (put mode dom mz tt x y v))
      (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def midP (mode : Bool) (dom ls : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  st tt fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z' =>
          kids (child (f tt) g) e n z' a.c c.c a.tt c.tt oa oc (put mode dom mz tt x y v))
        (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
      (porOk ls a.tt c.tt tt)

def f0 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (h a c true true tt x y) oc) oa

def f1 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (h a c false true tt x y) oc) (h a c true oc tt x y) oa

def f2 (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (a c : W) (oa oc : Bool) (tt x y : ℕ) : Bool :=
  h a c oa oc tt x y

def pair (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
    Bool.rec (motive := fun _ => Bool)
      (h a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
      true
      (h a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))) cx) ax

def pairO (lb : ℕ) (h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
    Bool.rec (motive := fun _ => Bool)
      (st (gkeyF a.r c.r true) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.ble lb gk))
      true
      (st (gkeyF a.r c.r false) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.ble lb gk))) cx) ax

def pairOC (lb H : ℕ) (h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya => X.rec (motive := fun _ => Bool) (fun c xc yc =>
    Bool.rec (motive := fun _ => Bool)
      (st (gkeyF a.r c.r true) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
            (hb H gk))
          (Nat.ble lb gk))
      true
      (st (gkeyF a.r c.r false) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
            (hb H gk))
          (Nat.ble lb gk))) cx) ax

def scan (p : X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c _ jh => Bool.rec (motive := fun _ => Bool) jh true (p c)) xs

def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true (scan (h a) r)) xs

def fr (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs

def fs (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs

def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  (fun r => Bool.rec (motive := fun _ => Bool) ((fun s => scan (fun a => scan (h a) s) r) (fs xs)) true (pairs h r)) (fr xs)

def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)

def nodeP (mode : Bool) (dom ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) : Bool :=
  (fun h => Bool.rec (motive := fun _ => Bool) (pairsN (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsN (pair (f1 h)) xs) (pairsN (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (midP mode dom ls0 f mz g e n z v)

def nodeO (mode : Bool) (dom lb : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) : Bool :=
  (fun h => Bool.rec (motive := fun _ => Bool) (pairsS (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsS (pairO lb (fun nl => f1 (h nl))) xs) (pairsS (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (fun nl => mid mode dom (f nl) mz g e n z v)

def nodeOC (mode : Bool) (dom lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) : Bool :=
  (fun h => Bool.rec (motive := fun _ => Bool) (pairsS (pairOC lb H (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (pairsS (pairOC lb H (fun nl => f1 (h nl))) xs) (pairsS (pairOC lb H (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (fun nl => mid mode dom (f nl) mz g e n z v)

def lenW (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) v

def look (mode : Bool) (dom mz g : ℕ) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k ls0 z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun y =>
              st (Nat.sub k 1) fun k1 =>
              st (Nat.sub k y) fun e =>
                nodeP mode dom ls0 (ih k1) mz g e n z v xs)
          true (Nat.ble n 1))
    fuel

def look1 (mode : Bool) (dom mz g K : ℕ) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k lb z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun y =>
              st (Nat.sub k 1) fun k1 =>
              st (Nat.sub k y) fun e =>
                Bool.rec (motive := fun _ => Bool)
                  (nodeP mode dom 0 (look mode dom mz g bits K k1) mz g e n z v xs)
                  true
                  (nodeO mode dom lb (ih k1) mz g e n z v xs))
          true (Nat.ble n 1))
    fuel

def topC2 (mode : Bool) (dom mz g K H2 ph2 : ℕ) (bits : List ℕ) (k lb z : ℕ) (v : List W) : Bool :=
  st (lenW v) fun n =>
    Bool.rec (motive := fun _ => Bool)
      (withXs mode dom bits v fun xs =>
        tst (Nat.succ k) n xs fun y =>
          st (Nat.sub k 1) fun k1 =>
          st (Nat.sub k y) fun e =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false
                (nodeP mode dom 0 (look mode dom mz g bits K k1) mz g e n z v xs)
                (Nat.beq ph2 1))
              true
              (nodeOC mode dom lb H2 (look1 mode dom mz g K bits K k1) mz g e n z v xs))
      true (Nat.ble n 1)

def topC (mode : Bool) (dom mz g K H1 H2 ph2 : ℕ) (bits : List ℕ) (z : ℕ) (v : List W) : Bool :=
  st (lenW v) fun n =>
    Bool.rec (motive := fun _ => Bool)
      (withXs mode dom bits v fun xs =>
        tst (Nat.succ K) n xs fun y =>
          st (Nat.sub K 1) fun k1 =>
          st (Nat.sub K y) fun e =>
            nodeOC mode dom 0 H1 (topC2 mode dom mz g K H2 ph2 bits k1) mz g e n z v xs)
      true (Nat.ble n 1)

def pL (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 6) d) L

def bit01 (b : Bool) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 1 b

def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)

def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1

def mkW (mode : Bool) (dom : ℕ) (P : List ℕ) (mz tt : ℕ) : W :=
  let a := pL (P.map fun n => bit01 (Nat.beq (Nat.land tt n) 0))
  let b := pL (P.map fun n => bit01 (Nat.beq (Nat.land tt n) n))
  ⟨tt, auxOf mode dom tt, a, b, Nat.lor a b, rIdx mz tt⟩

def addS (o : W) (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [o]
    (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih)
      (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt))
      (Nat.ble w.tt o.tt)) v

def avl (mode : Bool) (dom : ℕ) (P : List ℕ) (mz : ℕ) (L : List ℕ) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih =>
      Bool.rec (motive := fun _ => List W)
        (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom P mz (Nat.land w mz)) ih) ih (Nat.beq (Nat.land w mz) mz))
        ih (Nat.beq (Nat.land w mz) 0)) L

def frcL (L : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => st x fun x => ih fun r => k (x :: r)) L k

def frcW (v : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w.tt fun tt => st w.aux fun aux => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => ih fun rs => k (⟨tt, aux, a, b, c, r⟩ :: rs)) v k

def mkBits (m : ℕ) : List ℕ :=
  (List.range NCELLS).foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) []

def anySub (g K : ℕ) (v : List W) (n z : ℕ) (h : ℕ → List W → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → List W → Bool) → Bool)
    (fun n z h => Bool.rec (motive := fun _ => Bool) false (h z []) (Nat.ble 2 n))
    (fun w _ ih n z h =>
      Bool.rec (motive := fun _ => Bool)
        (ih n z h)
        (st (Nat.sub z w.c) fun z' =>
          Bool.rec (motive := fun _ => Bool)
            (ih n z h)
            (Bool.rec (motive := fun _ => Bool) (ih n z h) true (ih (Nat.succ n) z' (fun z0 r => h z0 (w :: r))))
            (Nat.beq (Nat.land z' g) g))
        (Nat.ble (Nat.succ n) (Nat.succ K)))
    v n z h

def anyHit (L : List ℕ) (mz tm : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land w mz) tm)) L

def chk (Q : List (ℕ × ℕ)) (mz K H1 H2 ph2 : ℕ) : Bool :=
  let tm := Nat.land T mz
  let fm := Nat.xor mz tm
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (let tBits := mkBits tm
         let fBits := mkBits fm
         let mode := Nat.blt fBits.length tBits.length
         let dom := bif mode then tm else fm
         let bits := bif mode then fBits else tBits
         let P := Q.map Prod.fst
         let g := pL (Q.map fun _ => 32)
         let B := pL (Q.map fun e => 32 + (K - e.2))
         let v := avl mode dom P mz rawP
         frcW v fun v => frcL bits fun bits => st dom fun dom => st mz fun mz => st g fun g => st B fun B =>
           anySub g K v 0 B (fun z acc => topC mode dom mz g K H1 H2 ph2 bits z acc))
        true (anyHit rawP mz tm))
      true (Nat.beq tm mz))
    true (Nat.beq tm 0)

end FastEval

def allKeys : List ℕ :=
  ((List.range MAXR).flatMap fun i =>
    (List.range MAXR).flatMap fun j =>
      if i < j then [gkey (i + 1) (j + 1) false, gkey (i + 1) (j + 1) true] else [])

def mFull (M : List (ℕ × ℕ × ℕ)) : Bool :=
  allKeys.all fun k1 =>
    M.any (fun p => hb p.1 k1 && Nat.beq p.2.1 FF && Nat.beq p.2.2 1) ||
    (M.any (fun p => hb p.1 k1 && Nat.beq p.2.2 1) &&
     allKeys.all fun k2 => Nat.ble k2 k1 || M.any (fun p => hb p.1 k1 && hb p.2.1 k2))




section Soundness

lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by
  cases c <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by
  cases n <;> rfl

lemma gkeyF_eq (ra rb : ℕ) (d : Bool) : gkeyF ra rb d = gkey ra rb d := by
  cases d <;> unfold gkeyF gkey <;> cases Nat.ble ra rb <;> rfl

lemma lenW_eq (v : List W) : lenW v = v.length := by
  induction v with
  | nil => rfl
  | cons _ _ ih => change Nat.succ (lenW _) = _; rw [ih]; rfl

lemma frcL_eq (L : List ℕ) : ∀ k : List ℕ → Bool, frcL L k = k L := by
  induction L with
  | nil => intro k; rfl
  | cons x xs ih => intro k; change st x (fun x => frcL xs (fun r => k (x :: r))) = _; rw [st_eq, ih]

lemma frcW_eq (v : List W) : ∀ k : List W → Bool, frcW v k = k v := by
  induction v with
  | nil => intro k; rfl
  | cons w ws ih =>
    intro k
    change st w.tt (fun tt => st w.aux (fun aux => st w.a (fun a => st w.b (fun b => st w.c (fun c => st w.r (fun r => frcW ws (fun rs => k (⟨tt, aux, a, b, c, r⟩ :: rs)))))))) = _
    simp only [st_eq, ih]

lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => rfl
  | cons d ds ih =>
    change (pL ds <<< 6) + d = pk ds.length (fun j => ds.getD j 0) * 64 + d
    rw [ih, Nat.shiftLeft_eq]

lemma auxOf_false_bit (fm tt f : ℕ) : (auxOf false fm tt).testBit f = (fm.testBit f && !tt.testBit f) := by
  change (fm ^^^ (tt &&& fm)).testBit f = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases fm.testBit f <;> cases tt.testBit f <;> rfl

lemma auxOf_true_bit (tm tt t : ℕ) : (auxOf true tm tt).testBit t = (tt.testBit t && tm.testBit t) := by
  change (tt &&& tm).testBit t = _
  simp only [Nat.testBit_and]

lemma testBit_one_shl (i j : ℕ) : (1 <<< i).testBit j = decide (j = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ j
  · simp only [h, decide_true, Bool.true_and]
    cases hj : j - i with
    | zero =>
      have : j = i := by omega
      subst this; simp
    | succ k =>
      have : j ≠ i := by omega
      have h1 : (1 : ℕ).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega)
      simp [this, h1]
  · have : j ≠ i := by omega
    simp [h, this]

lemma nat_beq_land_shl_zero (x i : ℕ) : Nat.beq (Nat.land x (1 <<< i)) 0 = !x.testBit i := by
  rw [nl]
  cases h : x.testBit i
  · simp only [Bool.not_false]
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_one_shl, Nat.zero_testBit]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  · simp only [Bool.not_true]
    rw [Bool.eq_false_iff]
    intro he
    have he' := Nat.eq_of_beq_eq_true he
    have := congrArg (fun n => n.testBit i) he'
    rw [Nat.testBit_and, testBit_one_shl, Nat.zero_testBit] at this
    simp [h] at this

lemma mkBits_spec (m : ℕ) (b : ℕ) :
    b ∈ mkBits m ↔ ∃ i < NCELLS, m.testBit i = true ∧ b = 1 <<< i := by
  have aux : ∀ (L : List ℕ) (x : ℕ), x ∈ L.foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) [] ↔
      ∃ i ∈ L, m.testBit i = true ∧ x = 1 <<< i := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      intro x; simp only [List.foldr_cons]
      split_ifs with h
      · simp only [List.mem_cons, ih, exists_eq_or_imp]
        constructor
        · rintro (rfl | ⟨i, hi, hm', rfl⟩)
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr ⟨i, hi, hm', rfl⟩
        · rintro (⟨_, rfl⟩ | ⟨i, hi, hm', rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi, hm', rfl⟩
      · simp only [ih, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ⟨i, hi, hm', rfl⟩; exact Or.inr ⟨i, hi, hm', rfl⟩
        · rintro (⟨hm', _⟩ | ⟨i, hi, hm', rfl⟩)
          · exact absurd hm' h
          · exact ⟨i, hi, hm', rfl⟩
  rw [mkBits, aux]
  simp only [List.mem_range]

lemma testBit_lt_of_lt {m i : ℕ} (hm : m < 2 ^ NCELLS) (h : m.testBit i = true) : i < NCELLS := by
  by_contra hc
  have hge : NCELLS ≤ i := by omega
  have : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge))
  rw [this] at h; simp at h

def Rep (v : List W) (S : Finset ℕ) : Prop :=
  (v.map W.tt).Nodup ∧ (v.map W.tt).toFinset = S

lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.tt = x := by
  rw [← h.2, List.mem_toFinset, List.mem_map]

lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]


def XOk (tm fm : ℕ) (S : Finset ℕ) (a : X) : Prop :=
  (∀ t, a.x.testBit t = true ↔ ∃ f, TF tm fm t f ∧ Uq S a.w.tt t f) ∧
  (∀ f, a.y.testBit f = true ↔ ∃ t, TF tm fm t f ∧ Uq S a.w.tt t f)

lemma scanT_spec (fm t : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux = auxOf false fm w.tt)
    (hnd : (v.map W.tt).Nodup) :
    ∀ (z1 z2 : ℕ) (k : ℕ → ℕ → Bool),
    ∃ z1' z2', scanT (1 <<< t) v z1 z2 k = k z1' z2' ∧
      (∀ f, z1'.testBit f = true ↔ z1.testBit f = true ∨ (fm.testBit f = true ∧ ∃ w ∈ v, Sep w.tt t f)) ∧
      (∀ f, z2'.testBit f = true ↔ z2.testBit f = true ∨
        (z1.testBit f = true ∧ fm.testBit f = true ∧ ∃ w ∈ v, Sep w.tt t f) ∨
        (fm.testBit f = true ∧ ∃ w1 ∈ v, ∃ w2 ∈ v, w1.tt ≠ w2.tt ∧ Sep w1.tt t f ∧ Sep w2.tt t f)) := by
  induction v with
  | nil =>
    intro z1 z2 k
    exact ⟨z1, z2, rfl, fun f => by simp, fun f => by simp⟩
  | cons w ws ih =>
    intro z1 z2 k
    rw [List.map_cons, List.nodup_cons] at hnd
    have haux_w : w.aux = auxOf false fm w.tt := haux w (by simp)
    have haux_ws : ∀ u ∈ ws, u.aux = auxOf false fm u.tt := fun u hu => haux u (by simp [hu])
    have hstep : scanT (1 <<< t) (w :: ws) z1 z2 k =
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
          st (Nat.lor z1 w.aux) fun z1' => scanT (1 <<< t) ws z1' z2' k)
        (scanT (1 <<< t) ws z1 z2 k)
        (Nat.beq (Nat.land w.tt (1 <<< t)) 0) := rfl
    simp only [hstep, bR, nat_beq_land_shl_zero]
    cases hwt : w.tt.testBit t with
    | false =>
      simp only [Bool.not_false, Bool.cond_true]
      obtain ⟨z1', z2', heq, hz1, hz2⟩ := ih haux_ws hnd.2 z1 z2 k
      refine ⟨z1', z2', heq, fun f => ?_, fun f => ?_⟩
      · rw [hz1]; constructor
        · rintro (h | ⟨hf, u, hu, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hf, u, by simp [hu], hs⟩
        · rintro (h | ⟨hf, u, hu, hs⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.1 (by simp [hwt])
            · exact Or.inr ⟨hf, u, hu, hs⟩
      · rw [hz2]; constructor
        · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, hf, u, by simp [hu], hs⟩)
          · exact Or.inr (Or.inr ⟨hf, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.1 (by simp [hwt])
            · exact Or.inr (Or.inl ⟨h1, hf, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with rfl | hu1
            · exact absurd hs1.1 (by simp [hwt])
            · rcases List.mem_cons.1 hu2 with rfl | hu2
              · exact absurd hs2.1 (by simp [hwt])
              · exact Or.inr (Or.inr ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
    | true =>
      simp only [Bool.not_true, Bool.cond_false, st_eq]
      obtain ⟨z1', z2', heq, hz1, hz2⟩ := ih haux_ws hnd.2 (Nat.lor z1 w.aux) (Nat.lor z2 (Nat.land z1 w.aux)) k
      have hwaux : ∀ f, w.aux.testBit f = true ↔ fm.testBit f = true ∧ Sep w.tt t f := by
        intro f; rw [haux_w, auxOf_false_bit]; simp [Sep, hwt]
      refine ⟨z1', z2', heq, fun f => ?_, fun f => ?_⟩
      · rw [hz1]; change (z1 ||| w.aux).testBit f = true ∨ _ ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨hf, hs⟩) | ⟨hf, u, hu, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hf, w, by simp, hs⟩
          · exact Or.inr ⟨hf, u, by simp [hu], hs⟩
        · rintro (h | ⟨hf, u, hu, hs⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨hf, hs⟩)
            · exact Or.inr ⟨hf, u, hu, hs⟩
      · rw [hz2]
        change (z2 ||| (z1 &&& w.aux)).testBit f = true ∨ ((z1 ||| w.aux).testBit f = true ∧ _) ∨ _ ↔ _
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨h1, hf, hs⟩) | ⟨(h1 | ⟨hf, hsw⟩), hf', u, hu, hsu⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, hf, w, by simp, hs⟩)
          · exact Or.inr (Or.inl ⟨h1, hf', u, by simp [hu], hsu⟩)
          · have hne : w.tt ≠ u.tt := fun e => hnd.1 (List.mem_map.2 ⟨u, hu, e.symm⟩)
            exact Or.inr (Or.inr ⟨hf, w, by simp, u, by simp [hu], hne, hsw, hsu⟩)
          · exact Or.inr (Or.inr ⟨hf, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, hf, u, hu, hs⟩ | ⟨hf, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨h1, hf, hs⟩)
            · exact Or.inr (Or.inl ⟨Or.inl h1, hf, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with e1 | hu1'
            · subst e1
              rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact absurd rfl hne
              · exact Or.inr (Or.inl ⟨Or.inr ⟨hf, hs1⟩, hf, u2, hu2', hs2⟩)
            · rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact Or.inr (Or.inl ⟨Or.inr ⟨hf, hs2⟩, hf, u1, hu1', hs1⟩)
              · exact Or.inr (Or.inr ⟨hf, u1, hu1', u2, hu2', hne, hs1, hs2⟩)

def UfsOkT (tm fm : ℕ) (S : Finset ℕ) (Tset : Set ℕ) (ufs : List UF) : Prop :=
  (∀ u ∈ ufs, ∃ t, t ∈ Tset ∧ tm.testBit t = true ∧ u.tb = 1 <<< t ∧
    ∀ f, u.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ w ∈ S, Uq S w t f) ∧
  (∀ t ∈ Tset, ∀ w ∈ S, ∀ f, fm.testBit f = true → Uq S w t f →
    ∃ u ∈ ufs, u.tb = 1 <<< t ∧ u.uf.testBit f = true)

lemma buildUfsT_spec {tm fm : ℕ} {v : List W} {S : Finset ℕ}
    (hrep : Rep v S) (haux : ∀ w ∈ v, w.aux = auxOf false fm w.tt)
    (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) :
    ∀ (tBits : List ℕ) (T0 : Set ℕ) (acc : List UF) (k : List UF → Bool),
    (∀ b ∈ tBits, ∃ t, tm.testBit t = true ∧ b = 1 <<< t) →
    UfsOkT tm fm S T0 acc →
    ∃ ufs, buildUfsT fm tBits v acc k = k ufs ∧
      UfsOkT tm fm S (T0 ∪ {t | (1 <<< t) ∈ tBits}) ufs := by
  intro tBits
  induction tBits with
  | nil =>
    intro T0 acc k _ hacc
    exact ⟨acc, rfl, by simpa using hacc⟩
  | cons tb rest ih =>
    intro T0 acc k hbits hacc
    obtain ⟨t, ht, rfl⟩ := hbits tb (by simp)
    have hstep : buildUfsT fm ((1 <<< t) :: rest) v acc k = scanT (1 <<< t) v 0 0 (fun z1 z2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor fm z2) fun uf =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsT fm rest v (⟨1 <<< t, uf⟩ :: acc) k)
            (buildUfsT fm rest v acc k)
            (Nat.beq uf 0))
        (Nat.beq z1 fm)) := rfl
    obtain ⟨z1', z2', hsc, hz1, hz2⟩ := scanT_spec fm t v haux hrep.1 0 0 (fun z1 z2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor fm z2) fun uf =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsT fm rest v (⟨1 <<< t, uf⟩ :: acc) k)
            (buildUfsT fm rest v acc k)
            (Nat.beq uf 0))
        (Nat.beq z1 fm))
    simp only [hstep, hsc]
    have hz1_eq : z1' = fm := by
      apply Nat.eq_of_testBit_eq; intro f
      cases hf : fm.testBit f
      · cases h : z1'.testBit f
        · rfl
        · have := (hz1 f).1 h; simp [hf] at this
      · apply (hz1 f).2; right; refine ⟨hf, ?_⟩
        obtain ⟨x, hxS, hsep⟩ := hcov t f ⟨ht, hf⟩
        obtain ⟨w, hw, rfl⟩ := hrep.mem.1 hxS
        exact ⟨w, hw, hsep⟩
    have hbeq : Nat.beq z1' fm = true := hz1_eq ▸ Nat.beq_refl fm
    rw [bR, hbeq, Bool.cond_true, st_eq, bR]
    set uf := Nat.xor fm z2' with huf
    have huf_bit : ∀ f, uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ w ∈ S, Uq S w t f := by
      intro f
      have hz2' : z2'.testBit f = true ↔ fm.testBit f = true ∧ ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ Sep w1 t f ∧ Sep w2 t f := by
        rw [hz2]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_and, false_or]
        constructor
        · rintro ⟨hf, w1, hw1, w2, hw2, hne, hs1, hs2⟩
          exact ⟨hf, w1.tt, hrep.mem.2 ⟨w1, hw1, rfl⟩, w2.tt, hrep.mem.2 ⟨w2, hw2, rfl⟩, hne, hs1, hs2⟩
        · rintro ⟨hf, x1, hx1, x2, hx2, hne, hs1, hs2⟩
          obtain ⟨w1, hw1, rfl⟩ := hrep.mem.1 hx1
          obtain ⟨w2, hw2, rfl⟩ := hrep.mem.1 hx2
          exact ⟨hf, w1, hw1, w2, hw2, hne, hs1, hs2⟩
      change (fm ^^^ z2').testBit f = true ↔ _
      rw [Nat.testBit_xor]
      cases hf : fm.testBit f
      · simp only [Bool.false_xor]
        constructor
        · intro h; exact absurd ((hz2'.1 h).1) (by simp [hf])
        · rintro ⟨h, _⟩; exact absurd h (by simp)
      · simp only [Bool.true_xor, Bool.not_eq_true']
        constructor
        · intro h
          refine ⟨trivial, ?_⟩
          obtain ⟨w, hwS, hsw⟩ := hcov t f ⟨ht, hf⟩
          refine ⟨w, hwS, hsw, fun x hxS hne hsx => ?_⟩
          have : z2'.testBit f = true := hz2'.2 ⟨hf, x, hxS, w, hwS, hne, hsx, hsw⟩
          rw [this] at h; simp at h
        · rintro ⟨_, w, hwS, huq⟩
          cases h : z2'.testBit f
          · rfl
          · obtain ⟨_, x1, hx1, x2, hx2, hne, hs1, hs2⟩ := hz2'.1 h
            by_cases e1 : x1 = w
            · subst e1; exact absurd hs2 (huq.2 x2 hx2 hne.symm)
            · exact absurd hs1 (huq.2 x1 hx1 e1)
    have hrest_bits : ∀ b ∈ rest, ∃ t, tm.testBit t = true ∧ b = 1 <<< t := fun b hb => hbits b (by simp [hb])
    have hunion : (T0 ∪ {t}) ∪ {t' | (1 <<< t') ∈ rest} = T0 ∪ {t' | (1 <<< t') ∈ (1 <<< t) :: rest} := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
        constructor
        · intro he
          have := congrArg (fun n => n.testBit a) he
          rw [testBit_one_shl, testBit_one_shl] at this
          simpa using this
        · rintro rfl; rfl
      rw [inj_shl]; tauto
    cases h0 : Nat.beq uf 0 with
    | true =>
      have huf0 : uf = 0 := Nat.eq_of_beq_eq_true h0
      simp only [Bool.cond_true]
      have hacc' : UfsOkT tm fm S (T0 ∪ {t}) acc := by
        refine ⟨fun u hu => ?_, fun t' ht' w hw f hf huq => ?_⟩
        · obtain ⟨t', ht0, htm', htb, hspec⟩ := hacc.1 u hu
          exact ⟨t', Or.inl ht0, htm', htb, hspec⟩
        · rcases ht' with ht0 | rfl
          · exact hacc.2 t' ht0 w hw f hf huq
          · have := (huf_bit f).2 ⟨hf, w, hw, huq⟩
            rw [huf0, Nat.zero_testBit] at this; simp at this
      obtain ⟨ufs, heq, hok⟩ := ih (T0 ∪ {t}) acc k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩
    | false =>
      simp only [Bool.cond_false]
      have hacc' : UfsOkT tm fm S (T0 ∪ {t}) (⟨1 <<< t, uf⟩ :: acc) := by
        refine ⟨fun u hu => ?_, fun t' ht' w hw f hf huq => ?_⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨t, Or.inr rfl, ht, rfl, huf_bit⟩
          · obtain ⟨t', ht0, htm', htb, hspec⟩ := hacc.1 u hu
            exact ⟨t', Or.inl ht0, htm', htb, hspec⟩
        · rcases ht' with ht0 | rfl
          · obtain ⟨u, hu, htb, hbit⟩ := hacc.2 t' ht0 w hw f hf huq
            exact ⟨u, by simp [hu], htb, hbit⟩
          · exact ⟨⟨1 <<< t', uf⟩, List.mem_cons_self, rfl, (huf_bit f).2 ⟨hf, w, hw, huq⟩⟩
      obtain ⟨ufs, heq, hok⟩ := ih (T0 ∪ {t}) (⟨1 <<< t, uf⟩ :: acc) k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩

lemma wireXYT_spec {tm fm : ℕ} {S : Finset ℕ} {w : W} (_hwS : w.tt ∈ S)
    (haux : w.aux = auxOf false fm w.tt) :
    ∀ (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool),
    (∀ u ∈ ufs, ∃ t, tm.testBit t = true ∧ u.tb = 1 <<< t ∧
      ∀ f, u.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ z ∈ S, Uq S z t f) →
    ∃ x' y', wireXYT w.tt w.aux ufs x y k = k x' y' ∧
      (∀ t, x'.testBit t = true ↔ x.testBit t = true ∨ ∃ u ∈ ufs, u.tb = 1 <<< t ∧ ∃ f, u.uf.testBit f = true ∧ Sep w.tt t f) ∧
      (∀ f, y'.testBit f = true ↔ y.testBit f = true ∨ ∃ u ∈ ufs, ∃ t, u.tb = 1 <<< t ∧ u.uf.testBit f = true ∧ Sep w.tt t f) := by
  intro ufs
  induction ufs with
  | nil =>
    intro x y k _; exact ⟨x, y, rfl, fun t => by simp, fun f => by simp⟩
  | cons u us ih =>
    intro x y k hufs
    obtain ⟨tu, htu, hutb, huspec⟩ := hufs u (by simp)
    have hstep : wireXYT w.tt w.aux (u :: us) x y k = Bool.rec (motive := fun _ => Bool)
      (st (Nat.land u.uf w.aux) fun uniq =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor x u.tb) fun x' => st (Nat.lor y uniq) fun y' => wireXYT w.tt w.aux us x' y' k)
          (wireXYT w.tt w.aux us x y k)
          (Nat.beq uniq 0))
      (wireXYT w.tt w.aux us x y k)
      (Nat.beq (Nat.land w.tt u.tb) 0) := rfl
    simp only [hstep, bR, hutb, nat_beq_land_shl_zero]
    have hrest : ∀ u' ∈ us, ∃ t, tm.testBit t = true ∧ u'.tb = 1 <<< t ∧
        ∀ f, u'.uf.testBit f = true ↔ fm.testBit f = true ∧ ∃ z ∈ S, Uq S z t f := fun u' hu' => hufs u' (by simp [hu'])
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    cases hwt : w.tt.testBit tu with
    | false =>
      simp only [Bool.not_false, Bool.cond_true]
      obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
      refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
      · rw [hx]; constructor
        · rintro (h | ⟨u', hu', htb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], htb', hsep⟩]
        · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hutb, inj_shl] at htb'; subst htb'; exact absurd hsep.1 (by simp [hwt])
            · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
      · rw [hy]; constructor
        · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩]
        · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hutb, inj_shl] at htb'; subst htb'; exact absurd hsep.1 (by simp [hwt])
            · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
    | true =>
      simp only [Bool.not_true, Bool.cond_false, st_eq]
      set uniq := Nat.land u.uf w.aux
      have huniq_bit : ∀ f, uniq.testBit f = true ↔ u.uf.testBit f = true ∧ Sep w.tt tu f := by
        intro f; change (u.uf &&& w.aux).testBit f = true ↔ _
        rw [Nat.testBit_and, haux, auxOf_false_bit]
        simp only [Bool.and_eq_true, Bool.not_eq_true', Sep, hwt, true_and]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, (huspec f).1 h1 |>.1, h3⟩
      cases h0 : Nat.beq uniq 0 with
      | true =>
        have hu0 : uniq = 0 := Nat.eq_of_beq_eq_true h0
        simp only [Bool.cond_true]
        obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; constructor
          · rintro (h | ⟨u', hu', htb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], htb', hsep⟩]
          · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; subst htb'
                have := (huniq_bit f).2 ⟨huf, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
        · rw [hy]; constructor
          · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩]
          · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; subst htb'
                have := (huniq_bit f).2 ⟨huf, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩
      | false =>
        have hne0 : uniq ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
        have hexF : ∃ f, uniq.testBit f = true := by
          by_contra hc; push Not at hc
          apply hne0; apply Nat.eq_of_testBit_eq; intro f
          rw [Nat.zero_testBit]; cases h : uniq.testBit f
          · rfl
          · exact absurd h (hc f)
        simp only [Bool.cond_false]
        obtain ⟨x', y', heq, hx, hy⟩ := ih (Nat.lor x (1 <<< tu)) (Nat.lor y uniq) k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; change (x ||| (1 <<< tu)).testBit t = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl, decide_eq_true_eq]
          constructor
          · rintro ((h | rfl) | ⟨u', hu', htb', hsep⟩)
            · exact Or.inl h
            · obtain ⟨f, hf⟩ := hexF
              exact Or.inr ⟨u, by simp, hutb, f, (huniq_bit f).1 hf⟩
            · exact Or.inr ⟨u', by simp [hu'], htb', hsep⟩
          · rintro (h | ⟨u', hu', htb', f, huf, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; exact Or.inl (Or.inr htb'.symm)
              · exact Or.inr ⟨u', hu', htb', f, huf, hsep⟩
        · rw [hy]; change (y ||| uniq).testBit f = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, huniq_bit]
          constructor
          · rintro ((h | ⟨huf, hsep⟩) | ⟨u', hu', t', htb', huf, hsep⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, by simp, tu, hutb, huf, hsep⟩
            · exact Or.inr ⟨u', by simp [hu'], t', htb', huf, hsep⟩
          · rintro (h | ⟨u', hu', t', htb', huf, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hutb, inj_shl] at htb'; subst htb'; exact Or.inl (Or.inr ⟨huf, hsep⟩)
              · exact Or.inr ⟨u', hu', t', htb', huf, hsep⟩

lemma scanF_spec (tm f : ℕ) (v : List W) (haux : ∀ w ∈ v, w.aux = auxOf true tm w.tt)
    (hnd : (v.map W.tt).Nodup) :
    ∀ (o1 o2 : ℕ) (k : ℕ → ℕ → Bool),
    ∃ o1' o2', scanF (1 <<< f) v o1 o2 k = k o1' o2' ∧
      (∀ t, o1'.testBit t = true ↔ o1.testBit t = true ∨ (tm.testBit t = true ∧ ∃ w ∈ v, Sep w.tt t f)) ∧
      (∀ t, o2'.testBit t = true ↔ o2.testBit t = true ∨
        (o1.testBit t = true ∧ tm.testBit t = true ∧ ∃ w ∈ v, Sep w.tt t f) ∨
        (tm.testBit t = true ∧ ∃ w1 ∈ v, ∃ w2 ∈ v, w1.tt ≠ w2.tt ∧ Sep w1.tt t f ∧ Sep w2.tt t f)) := by
  induction v with
  | nil => intro o1 o2 k; exact ⟨o1, o2, rfl, fun t => by simp, fun t => by simp⟩
  | cons w ws ih =>
    intro o1 o2 k
    rw [List.map_cons, List.nodup_cons] at hnd
    have haux_w : w.aux = auxOf true tm w.tt := haux w (by simp)
    have haux_ws : ∀ u ∈ ws, u.aux = auxOf true tm u.tt := fun u hu => haux u (by simp [hu])
    have hstep : scanF (1 <<< f) (w :: ws) o1 o2 k = Bool.rec (motive := fun _ => Bool)
      (scanF (1 <<< f) ws o1 o2 k)
      (st (Nat.lor o2 (Nat.land o1 w.aux)) fun o2' =>
        st (Nat.lor o1 w.aux) fun o1' => scanF (1 <<< f) ws o1' o2' k)
      (Nat.beq (Nat.land w.tt (1 <<< f)) 0) := rfl
    simp only [hstep, bR, nat_beq_land_shl_zero]
    cases hwf : w.tt.testBit f with
    | true =>
      simp only [Bool.not_true, Bool.cond_false]
      obtain ⟨o1', o2', heq, ho1, ho2⟩ := ih haux_ws hnd.2 o1 o2 k
      refine ⟨o1', o2', heq, fun t => ?_, fun t => ?_⟩
      · rw [ho1]; constructor
        · rintro (h | ⟨ht, u, hu, hs⟩); exacts [Or.inl h, Or.inr ⟨ht, u, by simp [hu], hs⟩]
        · rintro (h | ⟨ht, u, hu, hs⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.2 (by simp [hwf])
            · exact Or.inr ⟨ht, u, hu, hs⟩
      · rw [ho2]; constructor
        · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, ht, u, by simp [hu], hs⟩)
          · exact Or.inr (Or.inr ⟨ht, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact absurd hs.2 (by simp [hwf])
            · exact Or.inr (Or.inl ⟨h1, ht, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with rfl | hu1
            · exact absurd hs1.2 (by simp [hwf])
            · rcases List.mem_cons.1 hu2 with rfl | hu2
              · exact absurd hs2.2 (by simp [hwf])
              · exact Or.inr (Or.inr ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
    | false =>
      simp only [Bool.not_false, Bool.cond_true, st_eq]
      obtain ⟨o1', o2', heq, ho1, ho2⟩ := ih haux_ws hnd.2 (Nat.lor o1 w.aux) (Nat.lor o2 (Nat.land o1 w.aux)) k
      have hwaux : ∀ t, w.aux.testBit t = true ↔ tm.testBit t = true ∧ Sep w.tt t f := by
        intro t; rw [haux_w, auxOf_true_bit]; simp [Sep, hwf, and_comm]
      refine ⟨o1', o2', heq, fun t => ?_, fun t => ?_⟩
      · rw [ho1]; change (o1 ||| w.aux).testBit t = true ∨ _ ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨ht, hs⟩) | ⟨ht, u, hu, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨ht, w, by simp, hs⟩
          · exact Or.inr ⟨ht, u, by simp [hu], hs⟩
        · rintro (h | ⟨ht, u, hu, hs⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨ht, hs⟩)
            · exact Or.inr ⟨ht, u, hu, hs⟩
      · rw [ho2]
        change (o2 ||| (o1 &&& w.aux)).testBit t = true ∨ ((o1 ||| w.aux).testBit t = true ∧ _) ∨ _ ↔ _
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, hwaux]
        constructor
        · rintro ((h | ⟨h1, ht, hs⟩) | ⟨(h1 | ⟨ht, hsw⟩), ht', u, hu, hsu⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, ht, w, by simp, hs⟩)
          · exact Or.inr (Or.inl ⟨h1, ht', u, by simp [hu], hsu⟩)
          · have hne : w.tt ≠ u.tt := fun e => hnd.1 (List.mem_map.2 ⟨u, hu, e.symm⟩)
            exact Or.inr (Or.inr ⟨ht, w, by simp, u, by simp [hu], hne, hsw, hsu⟩)
          · exact Or.inr (Or.inr ⟨ht, u1, by simp [hu1], u2, by simp [hu2], hne, hs1, hs2⟩)
        · rintro (h | ⟨h1, ht, u, hu, hs⟩ | ⟨ht, u1, hu1, u2, hu2, hne, hs1, hs2⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 hu with rfl | hu
            · exact Or.inl (Or.inr ⟨h1, ht, hs⟩)
            · exact Or.inr (Or.inl ⟨Or.inl h1, ht, u, hu, hs⟩)
          · rcases List.mem_cons.1 hu1 with e1 | hu1'
            · subst e1
              rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact absurd rfl hne
              · exact Or.inr (Or.inl ⟨Or.inr ⟨ht, hs1⟩, ht, u2, hu2', hs2⟩)
            · rcases List.mem_cons.1 hu2 with e2 | hu2'
              · subst e2; exact Or.inr (Or.inl ⟨Or.inr ⟨ht, hs2⟩, ht, u1, hu1', hs1⟩)
              · exact Or.inr (Or.inr ⟨ht, u1, hu1', u2, hu2', hne, hs1, hs2⟩)

def UfsOkF (tm fm : ℕ) (S : Finset ℕ) (Fset : Set ℕ) (ufs : List UF) : Prop :=
  (∀ u ∈ ufs, ∃ f, f ∈ Fset ∧ fm.testBit f = true ∧ u.tb = 1 <<< f ∧
    ∀ t, u.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ w ∈ S, Uq S w t f) ∧
  (∀ f ∈ Fset, ∀ w ∈ S, ∀ t, tm.testBit t = true → Uq S w t f →
    ∃ u ∈ ufs, u.tb = 1 <<< f ∧ u.uf.testBit t = true)

lemma buildUfsF_spec {tm fm : ℕ} {v : List W} {S : Finset ℕ}
    (hrep : Rep v S) (haux : ∀ w ∈ v, w.aux = auxOf true tm w.tt)
    (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) :
    ∀ (fBits : List ℕ) (F0 : Set ℕ) (acc : List UF) (k : List UF → Bool),
    (∀ b ∈ fBits, ∃ f, fm.testBit f = true ∧ b = 1 <<< f) →
    UfsOkF tm fm S F0 acc →
    ∃ ufs, buildUfsF tm fBits v acc k = k ufs ∧
      UfsOkF tm fm S (F0 ∪ {f | (1 <<< f) ∈ fBits}) ufs := by
  intro fBits
  induction fBits with
  | nil => intro F0 acc k _ hacc; exact ⟨acc, rfl, by simpa using hacc⟩
  | cons fb rest ih =>
    intro F0 acc k hbits hacc
    obtain ⟨f, hf, rfl⟩ := hbits fb (by simp)
    have hstep : buildUfsF tm ((1 <<< f) :: rest) v acc k = scanF (1 <<< f) v 0 0 (fun o1 o2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor tm o2) fun ut =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsF tm rest v (⟨1 <<< f, ut⟩ :: acc) k)
            (buildUfsF tm rest v acc k)
            (Nat.beq ut 0))
        (Nat.beq o1 tm)) := rfl
    obtain ⟨o1', o2', hsc, ho1, ho2⟩ := scanF_spec tm f v haux hrep.1 0 0 (fun o1 o2 =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.xor tm o2) fun ut =>
          Bool.rec (motive := fun _ => Bool)
            (buildUfsF tm rest v (⟨1 <<< f, ut⟩ :: acc) k)
            (buildUfsF tm rest v acc k)
            (Nat.beq ut 0))
        (Nat.beq o1 tm))
    simp only [hstep, hsc]
    have ho1_eq : o1' = tm := by
      apply Nat.eq_of_testBit_eq; intro t
      cases ht : tm.testBit t
      · cases h : o1'.testBit t
        · rfl
        · have := (ho1 t).1 h; simp [ht] at this
      · apply (ho1 t).2; right; refine ⟨ht, ?_⟩
        obtain ⟨x, hxS, hsep⟩ := hcov t f ⟨ht, hf⟩
        obtain ⟨w, hw, rfl⟩ := hrep.mem.1 hxS
        exact ⟨w, hw, hsep⟩
    have hbeq : Nat.beq o1' tm = true := ho1_eq ▸ Nat.beq_refl tm
    rw [bR, hbeq, Bool.cond_true, st_eq, bR]
    set ut := Nat.xor tm o2' with hut
    have hut_bit : ∀ t, ut.testBit t = true ↔ tm.testBit t = true ∧ ∃ w ∈ S, Uq S w t f := by
      intro t
      have ho2' : o2'.testBit t = true ↔ tm.testBit t = true ∧ ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ Sep w1 t f ∧ Sep w2 t f := by
        rw [ho2]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_and, false_or]
        constructor
        · rintro ⟨ht, w1, hw1, w2, hw2, hne, hs1, hs2⟩
          exact ⟨ht, w1.tt, hrep.mem.2 ⟨w1, hw1, rfl⟩, w2.tt, hrep.mem.2 ⟨w2, hw2, rfl⟩, hne, hs1, hs2⟩
        · rintro ⟨ht, x1, hx1, x2, hx2, hne, hs1, hs2⟩
          obtain ⟨w1, hw1, rfl⟩ := hrep.mem.1 hx1
          obtain ⟨w2, hw2, rfl⟩ := hrep.mem.1 hx2
          exact ⟨ht, w1, hw1, w2, hw2, hne, hs1, hs2⟩
      change (tm ^^^ o2').testBit t = true ↔ _
      rw [Nat.testBit_xor]
      cases ht : tm.testBit t
      · simp only [Bool.false_xor]
        constructor
        · intro h; exact absurd ((ho2'.1 h).1) (by simp [ht])
        · rintro ⟨h, _⟩; exact absurd h (by simp)
      · simp only [Bool.true_xor, Bool.not_eq_true']
        constructor
        · intro h
          refine ⟨trivial, ?_⟩
          obtain ⟨w, hwS, hsw⟩ := hcov t f ⟨ht, hf⟩
          refine ⟨w, hwS, hsw, fun x hxS hne hsx => ?_⟩
          have : o2'.testBit t = true := ho2'.2 ⟨ht, x, hxS, w, hwS, hne, hsx, hsw⟩
          rw [this] at h; simp at h
        · rintro ⟨_, w, hwS, huq⟩
          cases h : o2'.testBit t
          · rfl
          · obtain ⟨_, x1, hx1, x2, hx2, hne, hs1, hs2⟩ := ho2'.1 h
            by_cases e1 : x1 = w
            · subst e1; exact absurd hs2 (huq.2 x2 hx2 hne.symm)
            · exact absurd hs1 (huq.2 x1 hx1 e1)
    have hrest_bits : ∀ b ∈ rest, ∃ f, fm.testBit f = true ∧ b = 1 <<< f := fun b hb => hbits b (by simp [hb])
    have hunion : (F0 ∪ {f}) ∪ {f' | (1 <<< f') ∈ rest} = F0 ∪ {f' | (1 <<< f') ∈ (1 <<< f) :: rest} := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
        constructor
        · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
        · rintro rfl; rfl
      rw [inj_shl]; tauto
    cases h0 : Nat.beq ut 0 with
    | true =>
      have hut0 : ut = 0 := Nat.eq_of_beq_eq_true h0
      simp only [Bool.cond_true]
      have hacc' : UfsOkF tm fm S (F0 ∪ {f}) acc := by
        refine ⟨fun u hu => ?_, fun f' hf' w hw t ht huq => ?_⟩
        · obtain ⟨f', hf0, hfm', htb, hspec⟩ := hacc.1 u hu
          exact ⟨f', Or.inl hf0, hfm', htb, hspec⟩
        · rcases hf' with hf0 | rfl
          · exact hacc.2 f' hf0 w hw t ht huq
          · have := (hut_bit t).2 ⟨ht, w, hw, huq⟩
            rw [hut0, Nat.zero_testBit] at this; simp at this
      obtain ⟨ufs, heq, hok⟩ := ih (F0 ∪ {f}) acc k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩
    | false =>
      simp only [Bool.cond_false]
      have hacc' : UfsOkF tm fm S (F0 ∪ {f}) (⟨1 <<< f, ut⟩ :: acc) := by
        refine ⟨fun u hu => ?_, fun f' hf' w hw t ht huq => ?_⟩
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨f, Or.inr rfl, hf, rfl, hut_bit⟩
          · obtain ⟨f', hf0, hfm', htb, hspec⟩ := hacc.1 u hu
            exact ⟨f', Or.inl hf0, hfm', htb, hspec⟩
        · rcases hf' with hf0 | rfl
          · obtain ⟨u, hu, htb, hbit⟩ := hacc.2 f' hf0 w hw t ht huq
            exact ⟨u, by simp [hu], htb, hbit⟩
          · exact ⟨⟨1 <<< f', ut⟩, List.mem_cons_self, rfl, (hut_bit t).2 ⟨ht, w, hw, huq⟩⟩
      obtain ⟨ufs, heq, hok⟩ := ih (F0 ∪ {f}) (⟨1 <<< f, ut⟩ :: acc) k hrest_bits hacc'
      exact ⟨ufs, heq, hunion ▸ hok⟩

lemma wireXYF_spec {tm fm : ℕ} {S : Finset ℕ} {w : W} (_hwS : w.tt ∈ S)
    (haux : w.aux = auxOf true tm w.tt) :
    ∀ (ufs : List UF) (x y : ℕ) (k : ℕ → ℕ → Bool),
    (∀ u ∈ ufs, ∃ f, fm.testBit f = true ∧ u.tb = 1 <<< f ∧
      ∀ t, u.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ z ∈ S, Uq S z t f) →
    ∃ x' y', wireXYF w.tt w.aux ufs x y k = k x' y' ∧
      (∀ t, x'.testBit t = true ↔ x.testBit t = true ∨ ∃ u ∈ ufs, ∃ f, u.tb = 1 <<< f ∧ u.uf.testBit t = true ∧ Sep w.tt t f) ∧
      (∀ f, y'.testBit f = true ↔ y.testBit f = true ∨ ∃ u ∈ ufs, u.tb = 1 <<< f ∧ ∃ t, u.uf.testBit t = true ∧ Sep w.tt t f) := by
  intro ufs
  induction ufs with
  | nil => intro x y k _; exact ⟨x, y, rfl, fun t => by simp, fun f => by simp⟩
  | cons u us ih =>
    intro x y k hufs
    obtain ⟨fu, hfu, hufb, huspec⟩ := hufs u (by simp)
    have hstep : wireXYF w.tt w.aux (u :: us) x y k = Bool.rec (motive := fun _ => Bool)
      (wireXYF w.tt w.aux us x y k)
      (st (Nat.land u.uf w.aux) fun uniq =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor x uniq) fun x' => st (Nat.lor y u.tb) fun y' => wireXYF w.tt w.aux us x' y' k)
          (wireXYF w.tt w.aux us x y k)
          (Nat.beq uniq 0))
      (Nat.beq (Nat.land w.tt u.tb) 0) := rfl
    simp only [hstep, bR, hufb, nat_beq_land_shl_zero]
    have hrest : ∀ u' ∈ us, ∃ f, fm.testBit f = true ∧ u'.tb = 1 <<< f ∧
        ∀ t, u'.uf.testBit t = true ↔ tm.testBit t = true ∧ ∃ z ∈ S, Uq S z t f := fun u' hu' => hufs u' (by simp [hu'])
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    cases hwf : w.tt.testBit fu with
    | true =>
      simp only [Bool.not_true, Bool.cond_false]
      obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
      refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
      · rw [hx]; constructor
        · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩]
        · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hufb, inj_shl] at hfb'; subst hfb'; exact absurd hsep.2 (by simp [hwf])
            · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
      · rw [hy]; constructor
        · rintro (h | ⟨u', hu', hfb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], hfb', hsep⟩]
        · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
          · exact Or.inl h
          · rcases List.mem_cons.1 hu' with rfl | hu'
            · rw [hufb, inj_shl] at hfb'; subst hfb'; exact absurd hsep.2 (by simp [hwf])
            · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
    | false =>
      simp only [Bool.not_false, Bool.cond_true, st_eq]
      set uniq := Nat.land u.uf w.aux
      have huniq_bit : ∀ t, uniq.testBit t = true ↔ u.uf.testBit t = true ∧ Sep w.tt t fu := by
        intro t; change (u.uf &&& w.aux).testBit t = true ↔ _
        rw [Nat.testBit_and, haux, auxOf_true_bit]
        simp only [Bool.and_eq_true, Sep, hwf, and_true]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (huspec t).1 h1 |>.1⟩
      cases h0 : Nat.beq uniq 0 with
      | true =>
        have hu0 : uniq = 0 := Nat.eq_of_beq_eq_true h0
        simp only [Bool.cond_true]
        obtain ⟨x', y', heq, hx, hy⟩ := ih x y k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; constructor
          · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩]
          · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; subst hfb'
                have := (huniq_bit t).2 ⟨hut, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
        · rw [hy]; constructor
          · rintro (h | ⟨u', hu', hfb', hsep⟩); exacts [Or.inl h, Or.inr ⟨u', by simp [hu'], hfb', hsep⟩]
          · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
            · exact Or.inl h
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; subst hfb'
                have := (huniq_bit t).2 ⟨hut, hsep⟩; rw [hu0, Nat.zero_testBit] at this; simp at this
              · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩
      | false =>
        have hne0 : uniq ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
        have hexT : ∃ t, uniq.testBit t = true := by
          by_contra hc; push Not at hc
          apply hne0; apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.zero_testBit]; cases h : uniq.testBit t
          · rfl
          · exact absurd h (hc t)
        simp only [Bool.cond_false]
        obtain ⟨x', y', heq, hx, hy⟩ := ih (Nat.lor x uniq) (Nat.lor y (1 <<< fu)) k hrest
        refine ⟨x', y', heq, fun t => ?_, fun f => ?_⟩
        · rw [hx]; change (x ||| uniq).testBit t = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, huniq_bit]
          constructor
          · rintro ((h | ⟨hut, hsep⟩) | ⟨u', hu', f', hfb', hut, hsep⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, by simp, fu, hufb, hut, hsep⟩
            · exact Or.inr ⟨u', by simp [hu'], f', hfb', hut, hsep⟩
          · rintro (h | ⟨u', hu', f', hfb', hut, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; subst hfb'; exact Or.inl (Or.inr ⟨hut, hsep⟩)
              · exact Or.inr ⟨u', hu', f', hfb', hut, hsep⟩
        · rw [hy]; change (y ||| (1 <<< fu)).testBit f = true ∨ _ ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl, decide_eq_true_eq]
          constructor
          · rintro ((h | rfl) | ⟨u', hu', hfb', hsep⟩)
            · exact Or.inl h
            · obtain ⟨t, ht⟩ := hexT
              exact Or.inr ⟨u, by simp, hufb, t, (huniq_bit t).1 ht⟩
            · exact Or.inr ⟨u', by simp [hu'], hfb', hsep⟩
          · rintro (h | ⟨u', hu', hfb', t, hut, hsep⟩)
            · exact Or.inl (Or.inl h)
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · rw [hufb, inj_shl] at hfb'; exact Or.inl (Or.inr hfb'.symm)
              · exact Or.inr ⟨u', hu', hfb', t, hut, hsep⟩

lemma mkXsT_spec {tm fm : ℕ} {S : Finset ℕ} {ufs : List UF}
    (hufs : UfsOkT tm fm S {t | tm.testBit t = true} ufs) :
    ∀ (v : List W) (k : List X → Bool),
    (∀ w ∈ v, w.tt ∈ S ∧ w.aux = auxOf false fm w.tt) →
    ∃ xs, mkXsT ufs v k = k xs ∧ xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
  intro v
  induction v with
  | nil => intro k _; exact ⟨[], rfl, rfl, by simp⟩
  | cons w ws ih =>
    intro k hw
    have hw0 := hw w (by simp)
    have hstep : mkXsT ufs (w :: ws) k = wireXYT w.tt w.aux ufs 0 0 (fun x y => mkXsT ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) := rfl
    obtain ⟨x, y, hxy, hx, hy⟩ := wireXYT_spec hw0.1 hw0.2 ufs 0 0 (fun x y => mkXsT ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) (fun u hu => by
      obtain ⟨t, _, htm, htb, hsp⟩ := hufs.1 u hu; exact ⟨t, htm, htb, hsp⟩)
    simp only [hstep, hxy]
    obtain ⟨rest, hrest, hmap, hok⟩ := ih (fun rest => k (⟨w, x, y⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
      rintro t f ⟨z, _, huz⟩ hsw
      by_cases e : w.tt = z
      · exact e ▸ huz
      · exact absurd hsw (huz.2 w.tt hw0.1 e)
    refine ⟨⟨w, x, y⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · constructor
      · intro t; rw [hx]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, htb, f, huf, hsep⟩
          obtain ⟨t', _, htm', htb', hsp⟩ := hufs.1 u hu
          rw [htb', inj_shl] at htb; subst htb
          obtain ⟨hf, hz⟩ := (hsp f).1 huf
          exact ⟨f, ⟨htm', hf⟩, huniq_w hz hsep⟩
        · rintro ⟨f, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, htb, huf⟩ := hufs.2 t ht w.tt hw0.1 f hf huq
          exact ⟨u, hu, htb, f, huf, huq.1⟩
      · intro f; rw [hy]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, t, htb, huf, hsep⟩
          obtain ⟨t', _, htm', htb', hsp⟩ := hufs.1 u hu
          rw [htb', inj_shl] at htb; subst htb
          obtain ⟨hf, hz⟩ := (hsp f).1 huf
          exact ⟨t', ⟨htm', hf⟩, huniq_w hz hsep⟩
        · rintro ⟨t, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, htb, huf⟩ := hufs.2 t ht w.tt hw0.1 f hf huq
          exact ⟨u, hu, t, htb, huf, huq.1⟩
    · exact hok a ha

lemma mkXsF_spec {tm fm : ℕ} {S : Finset ℕ} {ufs : List UF}
    (hufs : UfsOkF tm fm S {f | fm.testBit f = true} ufs) :
    ∀ (v : List W) (k : List X → Bool),
    (∀ w ∈ v, w.tt ∈ S ∧ w.aux = auxOf true tm w.tt) →
    ∃ xs, mkXsF ufs v k = k xs ∧ xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
  intro v
  induction v with
  | nil => intro k _; exact ⟨[], rfl, rfl, by simp⟩
  | cons w ws ih =>
    intro k hw
    have hw0 := hw w (by simp)
    have hstep : mkXsF ufs (w :: ws) k = wireXYF w.tt w.aux ufs 0 0 (fun x y => mkXsF ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) := rfl
    obtain ⟨x, y, hxy, hx, hy⟩ := wireXYF_spec hw0.1 hw0.2 ufs 0 0 (fun x y => mkXsF ufs ws (fun rest => k (⟨w, x, y⟩ :: rest))) (fun u hu => by
      obtain ⟨f, _, hfm, hfb, hsp⟩ := hufs.1 u hu; exact ⟨f, hfm, hfb, hsp⟩)
    simp only [hstep, hxy]
    obtain ⟨rest, hrest, hmap, hok⟩ := ih (fun rest => k (⟨w, x, y⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
      rintro t f ⟨z, _, huz⟩ hsw
      by_cases e : w.tt = z
      · exact e ▸ huz
      · exact absurd hsw (huz.2 w.tt hw0.1 e)
    refine ⟨⟨w, x, y⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · constructor
      · intro t; rw [hx]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, f, hfb, hut, hsep⟩
          obtain ⟨f', _, hfm', hfb', hsp⟩ := hufs.1 u hu
          rw [hfb', inj_shl] at hfb; subst hfb
          obtain ⟨ht, hz⟩ := (hsp t).1 hut
          exact ⟨f', ⟨ht, hfm'⟩, huniq_w hz hsep⟩
        · rintro ⟨f, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, hfb, hut⟩ := hufs.2 f hf w.tt hw0.1 t ht huq
          exact ⟨u, hu, f, hfb, hut, huq.1⟩
      · intro f; rw [hy]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨u, hu, hfb, t, hut, hsep⟩
          obtain ⟨f', _, hfm', hfb', hsp⟩ := hufs.1 u hu
          rw [hfb', inj_shl] at hfb; subst hfb
          obtain ⟨ht, hz⟩ := (hsp t).1 hut
          exact ⟨t, ⟨ht, hfm'⟩, huniq_w hz hsep⟩
        · rintro ⟨t, ⟨ht, hf⟩, huq⟩
          obtain ⟨u, hu, hfb, hut⟩ := hufs.2 f hf w.tt hw0.1 t ht huq
          exact ⟨u, hu, hfb, t, hut, huq.1⟩
    · exact hok a ha

lemma withXs_spec {mz tm fm : ℕ} (hmz : mz < 2 ^ NCELLS) (htm_eq : tm = Nat.land T mz)
    (hfm_eq : fm = Nat.xor mz tm) (mode : Bool)
    {v : List W} {S : Finset ℕ} (hrep : Rep v S)
    (haux : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt)
    (hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f) (k : List X → Bool) :
    ∃ xs, withXs mode (bif mode then tm else fm) (bif mode then mkBits fm else mkBits tm) v k = k xs ∧
      xs.map X.w = v ∧ ∀ a ∈ xs, XOk tm fm S a := by
  have htm_lt : tm < 2 ^ NCELLS := by rw [htm_eq]; exact lt_of_le_of_lt Nat.and_le_right hmz
  have hfm_lt : fm < 2 ^ NCELLS := by
    rw [hfm_eq]; exact Nat.xor_lt_two_pow hmz htm_lt
  cases mode with
  | false =>
    simp only [withXs, Bool.cond_false]
    have hbits : ∀ b ∈ mkBits tm, ∃ t, tm.testBit t = true ∧ b = 1 <<< t := fun b hb => by
      obtain ⟨t, _, ht, rfl⟩ := (mkBits_spec tm b).1 hb; exact ⟨t, ht, rfl⟩
    have hset : ∅ ∪ {t | (1 <<< t) ∈ mkBits tm} = {t | tm.testBit t = true} := by
      ext t; simp only [Set.empty_union, Set.mem_ofPred_eq, mkBits_spec tm]
      constructor
      · rintro ⟨i, _, hi, he⟩
        have : t = i := by
          have := congrArg (fun n => n.testBit t) he
          rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
        exact this ▸ hi
      · intro ht; exact ⟨t, testBit_lt_of_lt htm_lt ht, ht, rfl⟩
    have haux' : ∀ w ∈ v, w.aux = auxOf false fm w.tt := haux
    obtain ⟨ufs, hbu, hok⟩ := buildUfsT_spec hrep haux' hcov (mkBits tm) ∅ [] (fun ufs => mkXsT ufs v k) hbits ⟨by simp, by simp⟩
    simp only [hbu]; rw [hset] at hok
    exact mkXsT_spec hok v k fun w hw => ⟨hrep.mem.2 ⟨w, hw, rfl⟩, haux w hw⟩
  | true =>
    simp only [withXs, Bool.cond_true]
    have hbits : ∀ b ∈ mkBits fm, ∃ f, fm.testBit f = true ∧ b = 1 <<< f := fun b hb => by
      obtain ⟨f, _, hf, rfl⟩ := (mkBits_spec fm b).1 hb; exact ⟨f, hf, rfl⟩
    have hset : ∅ ∪ {f | (1 <<< f) ∈ mkBits fm} = {f | fm.testBit f = true} := by
      ext f; simp only [Set.empty_union, Set.mem_ofPred_eq, mkBits_spec fm]
      constructor
      · rintro ⟨i, _, hi, he⟩
        have : f = i := by
          have := congrArg (fun n => n.testBit f) he
          rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
        exact this ▸ hi
      · intro hf; exact ⟨f, testBit_lt_of_lt hfm_lt hf, hf, rfl⟩
    have haux' : ∀ w ∈ v, w.aux = auxOf true tm w.tt := haux
    obtain ⟨ufs, hbu, hok⟩ := buildUfsF_spec hrep haux' hcov (mkBits fm) ∅ [] (fun ufs => mkXsF ufs v k) hbits ⟨by simp, by simp⟩
    simp only [hbu]; rw [hset] at hok
    exact mkXsF_spec hok v k fun w hw => ⟨hrep.mem.2 ⟨w, hw, rfl⟩, haux w hw⟩

lemma hit_ht {tm fm : ℕ} {S : Finset ℕ} {a b : X}
    (ha : XOk tm fm S a) (hb : XOk tm fm S b) (h : hit a b = true) : Ht tm fm S a.w.tt b.w.tt := by
  unfold hit at h; rw [bR, bR] at h
  cases hx : Nat.beq (Nat.land a.x b.x) 0
  · rw [hx, Bool.cond_false] at h
    cases hy : Nat.beq (Nat.land a.y b.y) 0
    · have hnx : a.x &&& b.x ≠ 0 := fun e => by rw [nl, e, Nat.beq_refl] at hx; simp at hx
      have hny : a.y &&& b.y ≠ 0 := fun e => by rw [nl, e, Nat.beq_refl] at hy; simp at hy
      have hexX : ∃ t, (a.x &&& b.x).testBit t = true := by
        by_contra hc; push Not at hc; apply hnx; apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.zero_testBit]; cases h' : (a.x &&& b.x).testBit t
        · rfl
        · exact absurd h' (hc t)
      have hexY : ∃ f, (a.y &&& b.y).testBit f = true := by
        by_contra hc; push Not at hc; apply hny; apply Nat.eq_of_testBit_eq; intro f
        rw [Nat.zero_testBit]; cases h' : (a.y &&& b.y).testBit f
        · rfl
        · exact absurd h' (hc f)
      obtain ⟨t, ht⟩ := hexX; rw [Nat.testBit_and, Bool.and_eq_true] at ht
      obtain ⟨f1, tf1, u1⟩ := (ha.1 t).1 ht.1
      obtain ⟨f2, tf2, u2⟩ := (hb.1 t).1 ht.2
      obtain ⟨f, hf⟩ := hexY; rw [Nat.testBit_and, Bool.and_eq_true] at hf
      obtain ⟨t1, tf3, u3⟩ := (ha.2 f).1 hf.1
      obtain ⟨t2, tf4, u4⟩ := (hb.2 f).1 hf.2
      exact ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f, t1, t2, tf3, tf4, u3, u4⟩⟩
    · rw [hy] at h; simp at h
  · rw [hx] at h; simp at h

lemma hit_comm (a b : X) : hit a b = hit b a := by
  unfold hit; simp only [nl, Nat.and_comm]

lemma hit_refl {tm fm : ℕ} {S : Finset ℕ} {a : X} (ha : XOk tm fm S a) (hne : a.x ≠ 0) : hit a a = true := by
  have hexX : ∃ t, a.x.testBit t = true := by
    by_contra hc; push Not at hc; apply hne; apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.zero_testBit]; cases h : a.x.testBit t
    · rfl
    · exact absurd h (hc t)
  obtain ⟨t, ht⟩ := hexX
  obtain ⟨f, tf, hu⟩ := (ha.1 t).1 ht
  have hf : a.y.testBit f = true := (ha.2 f).2 ⟨t, tf, hu⟩
  have hny : a.y ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at hf; simp at hf
  have hx0 : Nat.beq (Nat.land a.x a.x) 0 = false := by
    cases h : Nat.beq (Nat.land a.x a.x) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true h; change a.x &&& a.x = 0 at this; rw [Nat.and_self] at this; exact absurd this hne
  have hy0 : Nat.beq (Nat.land a.y a.y) 0 = false := by
    cases h : Nat.beq (Nat.land a.y a.y) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true h; change a.y &&& a.y = 0 at this; rw [Nat.and_self] at this; exact absurd this hny
  unfold hit; rw [bR, bR, hx0, hy0]; rfl

lemma hits_false {f : X} {m : List X} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e)) = false
    rw [bR, h e (by simp), Bool.cond_false]
    exact ih fun e' he' => h e' (by simp [he'])

lemma hits_eq_true {f : X} {m : List X} : hits f m = true ↔ ∃ e ∈ m, hit f e = true := by
  induction m with
  | nil => simp [hits]
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e)) = true ↔ _
    rw [bR]
    cases h : hit f e <;> simp [ih, h]

lemma rect_false {xs : List X} : ∀ {m : List X},
    xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = false) →
    (∀ a ∈ xs, a.x ≠ 0 → ∀ e ∈ m, hit a e = false) → rect xs m = false := by
  induction xs with
  | nil => intros; rfl
  | cons f xs ih =>
    intro m hp hm
    rw [List.pairwise_cons] at hp
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rect xs (f :: m)) true (hits f m))
      (rect xs m) (Nat.beq f.x 0)) = false
    rw [bR]
    cases h0 : Nat.beq f.x 0 with
    | true => exact ih hp.2 fun a ha => hm a (by simp [ha])
    | false =>
      have hne : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      simp only [Bool.cond_false, hits_false (hm f (by simp) hne)]
      refine ih hp.2 fun a ha ha0 e he => ?_
      rcases List.mem_cons.1 he with rfl | he
      · exact hp.1 a ha hne ha0
      · exact hm a (by simp [ha]) ha0 e he

lemma appX_mem {x y : List X} {e : X} : e ∈ appX x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [appX]
  | cons a x ih => change e ∈ a :: appX x y ↔ _; simp only [List.mem_cons, ih, or_assoc]



lemma nodup_map_inj {α β : Type} {f : α → β} {L : List α} (h : (L.map f).Nodup) :
    ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro a ha b hb he
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exfalso; exact h.1 (List.mem_map.2 ⟨b, hb', he.symm⟩)
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exfalso; exact h.1 (List.mem_map.2 ⟨a, ha', he⟩)
      · exact ih h.2 a ha' b hb' he

lemma appX_nodup {x y : List X} (hx : x.Nodup) (hy : y.Nodup) (hd : ∀ e ∈ x, e ∉ y) : (appX x y).Nodup := by
  induction x with
  | nil => exact hy
  | cons a x ih =>
    rw [List.nodup_cons] at hx
    change (a :: appX x y).Nodup
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hx.2 (fun e he => hd e (by simp [he]))⟩
    rcases appX_mem.1 hmem with h1 | h2
    · exact hx.1 h1
    · exact hd a (by simp) h2

lemma le1_false {xs : List X} (h : le1 xs = false) : ∃ a b r, xs = a :: b :: r := by
  cases xs with
  | nil => simp [le1] at h
  | cons a t =>
    cases t with
    | nil => simp [le1] at h
    | cons b r => exact ⟨a, b, r, rfl⟩

def CmOk (r : List X) (col : ℕ → ℕ) (c : Cm) : Prop :=
  (∃ κ ≤ 1, (∀ e ∈ c.a, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ) ∧ (∀ e ∈ c.b, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - κ)) ∧
  ((c.b = [] → ∃ x, c.a = [x]) ∧ (c.b ≠ [] → (∀ e ∈ c.a, ∃ e' ∈ c.b, hit e e' = true) ∧ (∀ e' ∈ c.b, ∃ e ∈ c.a, hit e e' = true))) ∧
  c.a.Nodup ∧ c.b.Nodup

def CmDisj (cs : List Cm) : Prop :=
  cs.Pairwise (fun c1 c2 => ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false)

def TwoDisjEdges (r : List X) : Prop :=
  ∃ w1 w2 w3 w4, w1 ∈ r ∧ w2 ∈ r ∧ w3 ∈ r ∧ w4 ∈ r ∧
    w1.x ≠ 0 ∧ w2.x ≠ 0 ∧ w3.x ≠ 0 ∧ w4.x ≠ 0 ∧
    hit w1 w2 = true ∧ hit w3 w4 = true ∧
    w1.w.tt ≠ w2.w.tt ∧ w3.w.tt ≠ w4.w.tt ∧
    w1.w.tt ≠ w3.w.tt ∧ w1.w.tt ≠ w4.w.tt ∧ w2.w.tt ≠ w3.w.tt ∧ w2.w.tt ≠ w4.w.tt

lemma starCm_false {r : List X} {col : ℕ → ℕ}
    (hinj : ∀ e1 ∈ r, ∀ e2 ∈ r, e1.w.tt = e2.w.tt → e1 = e2)
    (hrefl : ∀ e ∈ r, e.x ≠ 0 → hit e e = true) :
    ∀ {cs : List Cm} {seen : Bool},
      (∀ c ∈ cs, CmOk r col c) → CmDisj cs →
      (seen = true → ∃ w1 w2, w1 ∈ r ∧ w2 ∈ r ∧ w1.x ≠ 0 ∧ w2.x ≠ 0 ∧
        hit w1 w2 = true ∧ w1.w.tt ≠ w2.w.tt ∧
        ∀ c ∈ cs, ∀ e ∈ c.a ++ c.b, hit w1 e = false ∧ hit w2 e = false) →
      starCm cs seen = false → TwoDisjEdges r := by
  intro cs
  induction cs with
  | nil => intro seen _ _ _ h; simp [starCm] at h
  | cons c cs ih =>
    intro seen hok hdisj hseen h
    have hc := hok c (by simp)
    have hcs : ∀ c' ∈ cs, CmOk r col c' := fun c' h' => hok c' (by simp [h'])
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
        obtain ⟨w1, w2, q1, q2, q3, q4, q5, q6, q7⟩ := hseen hs
        exact ⟨w1, w2, q1, q2, q3, q4, q5, q6, fun c' hc' => q7 c' (by simp [hc'])⟩) h
    | cons b1 tb =>
      rw [hb] at h
      have hcb_ne : c.b ≠ [] := by simp [hb]
      obtain ⟨⟨κ, hκ, hca, hcb⟩, ⟨_, hconn⟩, hnda, hndb⟩ := hc
      obtain ⟨hconnA, hconnB⟩ := hconn hcb_ne
      have hne_col : ∀ {w1 w2 : X}, col w1.w.tt = κ → col w2.w.tt = 1 - κ → w1.w.tt ≠ w2.w.tt :=
        fun c1 c2 e => by rw [e] at c1; omega
      have hne_f : ∀ {w1 w2 : X}, w1 ∈ r → w2 ∈ r → w1 ≠ w2 → w1.w.tt ≠ w2.w.tt :=
        fun {w1 w2} hw1 hw2 hne e => hne (hinj w1 hw1 w2 hw2 e)
      cases seen with
      | true =>
        obtain ⟨w1, w2, hw1, hw2, hx1, hx2, hh12, hne12, hdis⟩ := hseen rfl
        have hb1 : b1 ∈ c.b := by simp [hb]
        obtain ⟨ea, hea, hhe⟩ := hconnB b1 hb1
        obtain ⟨hea_r, hea_x, hea_c⟩ := hca ea hea
        obtain ⟨hb1_r, hb1_x, hb1_c⟩ := hcb b1 hb1
        have hda := hdis c (by simp) ea (List.mem_append_left _ hea)
        have hdb := hdis c (by simp) b1 (List.mem_append_right _ hb1)
        have n13 : w1 ≠ ea := fun e => by rw [← e, hrefl w1 hw1 hx1] at hda; simp at hda
        have n14 : w1 ≠ b1 := fun e => by rw [← e, hrefl w1 hw1 hx1] at hdb; simp at hdb
        have n23 : w2 ≠ ea := fun e => by rw [← e, hrefl w2 hw2 hx2] at hda; simp at hda
        have n24 : w2 ≠ b1 := fun e => by rw [← e, hrefl w2 hw2 hx2] at hdb; simp at hdb
        exact ⟨w1, w2, ea, b1, hw1, hw2, hea_r, hb1_r, hx1, hx2, hea_x, hb1_x, hh12, hhe,
          hne12, hne_col hea_c hb1_c, hne_f hw1 hea_r n13, hne_f hw1 hb1_r n14,
          hne_f hw2 hea_r n23, hne_f hw2 hb1_r n24⟩
      | false =>
        simp only [Bool.cond_false] at h
        have rec_seen : starCm cs true = false → TwoDisjEdges r := fun hst => by
          refine ih hcs hdisj.2 (fun _ => ?_) hst
          have hb1 : b1 ∈ c.b := by simp [hb]
          obtain ⟨ea, hea, hhe⟩ := hconnB b1 hb1
          obtain ⟨hea_r, hea_x, hea_c⟩ := hca ea hea
          obtain ⟨hb1_r, hb1_x, hb1_c⟩ := hcb b1 hb1
          exact ⟨ea, b1, hea_r, hb1_r, hea_x, hb1_x, hhe, hne_col hea_c hb1_c, fun c' hc' e he =>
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
            have mkPair : ∀ {p1 p2 q1 q2 : X}, p1 ∈ c.a → p2 ∈ c.a → q1 ∈ c.b → q2 ∈ c.b →
                p1 ≠ p2 → q1 ≠ q2 → hit p1 q1 = true → hit p2 q2 = true → TwoDisjEdges r := by
              intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 hnp hnq hh1 hh2
              obtain ⟨r1, x1, c1⟩ := hca p1 hp1
              obtain ⟨r2, x2, c2⟩ := hcb q1 hq1
              obtain ⟨r3, x3, c3⟩ := hca p2 hp2
              obtain ⟨r4, x4, c4⟩ := hcb q2 hq2
              exact ⟨p1, q1, p2, q2, r1, r2, r3, r4, x1, x2, x3, x4, hh1, hh2,
                hne_col c1 c2, hne_col c3 c4, hne_f r1 r3 hnp, hne_col c1 c4,
                (hne_col c3 c2).symm, hne_f r2 r4 hnq⟩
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

lemma bipStar_sound {col : ℕ → ℕ} :
    ∀ (xs r : List X) (cs : List Cm),
      (∀ w ∈ xs, col w.w.tt ≤ 1) →
      (∀ e1 ∈ xs ++ r, ∀ e2 ∈ xs ++ r, e1.w.tt = e2.w.tt → e1 = e2) →
      (∀ e ∈ xs ++ r, e.x ≠ 0 → hit e e = true) →
      (∀ c ∈ cs, CmOk r col c) → CmDisj cs →
      (∀ w ∈ xs, ∀ w' ∈ r, w.x ≠ 0 → w'.x ≠ 0 → hit w w' = true → col w.w.tt ≠ col w'.w.tt) →
      xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b.w.tt ≠ col a.w.tt) →
      ∃ y, (∀ F : ℕ → Bool, bipStar xs F cs = F y) ∧ (y = 0 ∨ (y = 1 ∧ TwoDisjEdges (xs ++ r))) := by
  intro xs
  induction xs with
  | nil =>
    intro r cs _ hinj hrefl hcs hcsd _ _
    cases hst : starCm cs false with
    | true => exact ⟨0, fun F => by change (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false)) = F 0; rw [hst], Or.inl rfl⟩
    | false =>
      refine ⟨1, fun F => by change (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (starCm cs false)) = F 1; rw [hst], Or.inr ⟨rfl, ?_⟩⟩
      exact starCm_false (r := r) (col := col) (fun e1 h1 e2 h2 => hinj e1 h1 e2 h2) (fun e he => hrefl e he) hcs hcsd (by simp) hst
  | cons f xs ih =>
    intro r cs h1 hinj hrefl h2 h2d h3 h4
    rw [List.pairwise_cons] at h4
    have hinj' : ∀ e1 ∈ xs ++ (f :: r), ∀ e2 ∈ xs ++ (f :: r), e1.w.tt = e2.w.tt → e1 = e2 := by
      intro e1 he1 e2 he2
      have m1 : e1 ∈ (f :: xs) ++ r := by simp at he1 ⊢; tauto
      have m2 : e2 ∈ (f :: xs) ++ r := by simp at he2 ⊢; tauto
      exact hinj e1 m1 e2 m2
    have hrefl' : ∀ e ∈ xs ++ (f :: r), e.x ≠ 0 → hit e e = true := by
      intro e he; exact hrefl e (by simp at he ⊢; tauto)
    have lift2 : TwoDisjEdges (xs ++ (f :: r)) → TwoDisjEdges ((f :: xs) ++ r) := by
      rintro ⟨w1, w2, w3, w4, q1, q2, q3, q4, rest⟩
      have mv : ∀ x, x ∈ xs ++ (f :: r) → x ∈ (f :: xs) ++ r := fun x hx => by simp at hx ⊢; tauto
      exact ⟨w1, w2, w3, w4, mv _ q1, mv _ q2, mv _ q3, mv _ q4, rest⟩
    have hf1 : col f.w.tt ≤ 1 := h1 f (by simp)
    cases h0 : Nat.beq f.x 0 with
    | true =>
      have hfx0 : f.x = 0 := Nat.eq_of_beq_eq_true h0
      have eqF : ∀ F : ℕ → Bool, bipStar (f :: xs) F cs = bipStar xs F cs := fun F => by
        change (Bool.rec (motive := fun _ => Bool) (joinP (bipStar xs F) f cs [f] [] []) (bipStar xs F cs) (Nat.beq f.x 0)) = _
        rw [h0]
      have liftC : ∀ c ∈ cs, CmOk (f :: r) col c := fun c hc => by
        obtain ⟨⟨κ, hκ, ha, hb⟩, hrest⟩ := h2 c hc
        exact ⟨⟨κ, hκ, fun e he => by obtain ⟨q1, q2, q3⟩ := ha e he; exact ⟨by simp [q1], q2, q3⟩,
                      fun e he => by obtain ⟨q1, q2, q3⟩ := hb e he; exact ⟨by simp [q1], q2, q3⟩⟩, hrest⟩
      obtain ⟨y, hyF, hy2⟩ := ih (f :: r) cs (fun x hx => h1 x (by simp [hx])) hinj' hrefl' liftC h2d (fun x hx w' hw' => by
        simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
        · intro _ hfx; exact absurd hfx0 hfx
        · exact h3 x (by simp [hx]) w' hw') h4.2
      exact ⟨y, fun F => by rw [eqF, hyF], hy2.imp id fun ⟨e1, e2⟩ => ⟨e1, lift2 e2⟩⟩
    | false =>
      have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      have hex : ∃ cs', (∀ F : ℕ → Bool, joinP (bipStar xs F) f cs [f] [] [] = bipStar xs F cs') ∧
          (∀ c ∈ cs', CmOk (f :: r) col c) ∧ CmDisj cs' := by
        have hstep : ∀ (cs0 : List Cm) (S O : List X) (Q : List Cm),
            (∀ c ∈ cs0, CmOk r col c) → CmDisj cs0 →
            (∀ c ∈ Q, CmOk (f :: r) col c) → CmDisj Q →
            (∀ c1 ∈ cs0, ∀ c2 ∈ Q, ∀ e1 ∈ c1.a ++ c1.b, ∀ e2 ∈ c2.a ++ c2.b, hit e1 e2 = false) →
            (∀ e ∈ S, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = col f.w.tt) →
            (∀ e ∈ O, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - col f.w.tt) →
            S.Nodup → O.Nodup → f ∈ S →
            (O = [] → S = [f]) →
            (O ≠ [] → (∀ e ∈ S, ∃ e' ∈ O, hit e e' = true) ∧ (∀ e' ∈ O, ∃ e ∈ S, hit e e' = true)) →
            (∀ c ∈ cs0, ∀ e1 ∈ c.a ++ c.b, (∀ e2 ∈ O, hit e1 e2 = false) ∧ (∀ e2 ∈ S, e2 ≠ f → hit e1 e2 = false)) →
            (∀ c ∈ Q, ∀ e1 ∈ c.a ++ c.b, ∀ e2 ∈ S ++ O, hit e1 e2 = false) →
            ∃ cs', (∀ k : List Cm → Bool, joinP k f cs0 S O Q = k cs') ∧ (∀ c ∈ cs', CmOk (f :: r) col c) ∧ CmDisj cs' := by
          intro cs0
          induction cs0 with
          | nil =>
            intro S O Q _ _ hQ hQd _ hS hO hSnd hOnd hfS hO0 hO1 _ hQSO
            refine ⟨⟨S, O⟩ :: Q, fun _ => rfl, ?_, ?_⟩
            · intro c hc; simp only [List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact ⟨⟨col f.w.tt, hf1, hS, hO⟩, ⟨fun h0' => ⟨f, hO0 h0'⟩, hO1⟩, hSnd, hOnd⟩
              · exact hQ c hc
            · rw [CmDisj, List.pairwise_cons]
              exact ⟨fun c2 hc2 e1 he1 e2 he2 => by rw [hit_comm]; exact hQSO c2 hc2 e2 he2 e1 he1, hQd⟩
          | cons c cs0 ih0 =>
            intro S O Q hcs0 hcsd0 hQ hQd hcsQ hS hO hSnd hOnd hfS hO0 hO1 hcsSO hQSO
            have hc := hcs0 c (by simp)
            have hcs' : ∀ c' ∈ cs0, CmOk r col c' := fun c' h' => hcs0 c' (by simp [h'])
            rw [CmDisj, List.pairwise_cons] at hcsd0
            obtain ⟨⟨κ, hκ, ha, hb⟩, ⟨hcb0, hcb1⟩, hnda, hndb⟩ := hc
            have hA : hits f c.a = true → κ = 1 - col f.w.tt := by
              intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := ha x hx
              have := h3 f (by simp) x xr hfx xx hhx; omega
            have hB : hits f c.b = true → κ = col f.w.tt := by
              intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := hb x hx
              have := h3 f (by simp) x xr hfx xx hhx; omega
            have up : ∀ {κ' : ℕ} {L : List X}, (∀ e ∈ L, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ') → ∀ e ∈ L, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = κ' := by
              intro κ' L h e he; obtain ⟨q1, q2, q3⟩ := h e he; exact ⟨by simp [q1], q2, q3⟩
            have hc_refl : ∀ e ∈ c.a ++ c.b, hit e e = true := by
              intro e he; rw [List.mem_append] at he
              rcases he with ha' | hb'
              · obtain ⟨er, ex, _⟩ := ha e ha'; exact hrefl e (by simp [er]) ex
              · obtain ⟨er, ex, _⟩ := hb e hb'; exact hrefl e (by simp [er]) ex
            have hcs_so : ∀ c' ∈ cs0, ∀ e1 ∈ c'.a ++ c'.b, ∀ e2 ∈ c.a ++ c.b, hit e1 e2 = false := fun c' hc' e1 he1 e2 he2 => by
              rw [hit_comm]; exact hcsd0.1 c' hc' e2 he2 e1 he1
            have hdisjO : ∀ e ∈ c.a ++ c.b, e ∉ O := fun e he hm => by
              have := (hcsSO c (by simp) e he).1 e hm; rw [hc_refl e he] at this; simp at this
            have hnohit_mem : ∀ {L : List X}, hits f L = false → ∀ e ∈ L, hit f e = false := by
              intro L hnh e he
              cases h' : hit f e
              · rfl
              · exfalso; have := hits_eq_true.2 ⟨e, he, h'⟩; rw [this] at hnh; simp at hnh
            have hdisjS_of_nohit : ∀ {L : List X}, (∀ e ∈ L, e ∈ c.a ++ c.b) → hits f L = false → ∀ e ∈ L, e ∉ S := by
              intro L hsub hnh e he hm
              by_cases hef : e = f
              · subst hef; have := hnohit_mem hnh e he; rw [hc_refl e (hsub e he)] at this; simp at this
              · have := (hcsSO c (by simp) e (hsub e he)).2 e hm hef; rw [hc_refl e (hsub e he)] at this; simp at this
            have hconn_old : ∀ {S' O' : List X}, (∀ e ∈ S, e ∈ S') → (∀ e ∈ O, e ∈ O') →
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
                bif hits f c.a then (bif hits f c.b then false else joinP k f cs0 (appX c.b S) (appX c.a O) Q)
                else (bif hits f c.b then joinP k f cs0 (appX c.a S) (appX c.b O) Q else joinP k f cs0 S O (c :: Q)) := fun k => by
              change (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) (joinP k f cs0 S O (c :: Q)) (joinP k f cs0 (appX c.a S) (appX c.b O) Q) (hits f c.b))
                (Bool.rec (motive := fun _ => Bool) (joinP k f cs0 (appX c.b S) (appX c.a O) Q) false (hits f c.b)) (hits f c.a) : Bool) = _
              rw [bR, bR, bR]
            cases ha1 : hits f c.a with
            | true =>
              have k1 := hA ha1
              cases hb1 : hits f c.b with
              | true => have k2 := hB hb1; omega
              | false =>
                obtain ⟨a0, ha0, hfa0⟩ := hits_eq_true.1 ha1
                have hSnd' := appX_nodup hndb hSnd (hdisjS_of_nohit (fun e he => List.mem_append_right _ he) hb1)
                have hOnd' := appX_nodup hnda hOnd (fun e he => hdisjO e (List.mem_append_left _ he))
                have hO'ne : appX c.a O ≠ [] := fun e0 => by have hmem : a0 ∈ appX c.a O := appX_mem.2 (Or.inl ha0); rw [e0] at hmem; simp at hmem
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 (appX c.b S) (appX c.a O) Q hcs' hcsd0.2 hQ hQd (fun c1 hc1 => hcsQ c1 (by simp [hc1]))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up hb e h; exact ⟨q1, q2, by omega⟩) (hS e))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up ha e h; exact ⟨q1, q2, by omega⟩) (hO e))
                  hSnd' hOnd' (appX_mem.2 (Or.inr hfS)) (fun h0' => absurd h0' hO'ne)
                  (fun _ => by
                    obtain ⟨hSo, hOo⟩ := hconn_old (fun e he => appX_mem.2 (Or.inr he)) (fun e he => appX_mem.2 (Or.inr he)) ⟨a0, appX_mem.2 (Or.inl ha0), hfa0⟩
                    refine ⟨fun e he => ?_, fun e' he' => ?_⟩
                    · rcases appX_mem.1 he with h | h
                      · have hcne : c.b ≠ [] := fun e0 => by rw [e0] at h; simp at h
                        obtain ⟨e', he', hh'⟩ := (hcb1 hcne).2 e h
                        exact ⟨e', appX_mem.2 (Or.inl he'), by rw [hit_comm]; exact hh'⟩
                      · exact hSo e h
                    · rcases appX_mem.1 he' with h | h
                      · by_cases hcb0' : c.b = []
                        · obtain ⟨x, hx⟩ := hcb0 hcb0'; rw [hx, List.mem_singleton] at h ha0; subst h; subst ha0
                          exact ⟨f, appX_mem.2 (Or.inr hfS), hfa0⟩
                        · obtain ⟨e, he, hh'⟩ := (hcb1 hcb0').1 e' h
                          exact ⟨e, appX_mem.2 (Or.inl he), by rw [hit_comm]; exact hh'⟩
                      · exact hOo e' h)
                  (fun c' hc' e1 he1 => ⟨
                    fun e2 he2 => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).1 e2 h),
                    fun e2 he2 hnef => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hnef)⟩)
                  (fun c' hc' e1 he1 e2 he2 => by
                    rw [List.mem_append] at he2
                    rcases he2 with h | h <;> rcases appX_mem.1 h with h' | h'
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h')
                    · rw [hit_comm]; exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h') e1 he1
                    · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h'))
                exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok, hcs'd⟩
            | false =>
              cases hb1 : hits f c.b with
              | true =>
                have k2 := hB hb1
                obtain ⟨b0, hb0, hfb0⟩ := hits_eq_true.1 hb1
                have hcne : c.b ≠ [] := fun e0 => by rw [e0] at hb0; simp at hb0
                have hSnd' := appX_nodup hnda hSnd (hdisjS_of_nohit (fun e he => List.mem_append_left _ he) ha1)
                have hOnd' := appX_nodup hndb hOnd (fun e he => hdisjO e (List.mem_append_right _ he))
                have hO'ne : appX c.b O ≠ [] := fun e0 => by have hmem : b0 ∈ appX c.b O := appX_mem.2 (Or.inl hb0); rw [e0] at hmem; simp at hmem
                obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := ih0 (appX c.a S) (appX c.b O) Q hcs' hcsd0.2 hQ hQd (fun c1 hc1 => hcsQ c1 (by simp [hc1]))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up ha e h; exact ⟨q1, q2, by omega⟩) (hS e))
                  (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up hb e h; exact ⟨q1, q2, by omega⟩) (hO e))
                  hSnd' hOnd' (appX_mem.2 (Or.inr hfS)) (fun h0' => absurd h0' hO'ne)
                  (fun _ => by
                    obtain ⟨hSo, hOo⟩ := hconn_old (fun e he => appX_mem.2 (Or.inr he)) (fun e he => appX_mem.2 (Or.inr he)) ⟨b0, appX_mem.2 (Or.inl hb0), hfb0⟩
                    refine ⟨fun e he => ?_, fun e' he' => ?_⟩
                    · rcases appX_mem.1 he with h | h
                      · obtain ⟨e', he', hh'⟩ := (hcb1 hcne).1 e h; exact ⟨e', appX_mem.2 (Or.inl he'), hh'⟩
                      · exact hSo e h
                    · rcases appX_mem.1 he' with h | h
                      · obtain ⟨e, he, hh'⟩ := (hcb1 hcne).2 e' h; exact ⟨e, appX_mem.2 (Or.inl he), hh'⟩
                      · exact hOo e' h)
                  (fun c' hc' e1 he1 => ⟨
                    fun e2 he2 => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).1 e2 h),
                    fun e2 he2 hnef => (appX_mem.1 he2).elim (fun h => hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h)) (fun h => (hcsSO c' (by simp [hc']) e1 he1).2 e2 h hnef)⟩)
                  (fun c' hc' e1 he1 e2 he2 => by
                    rw [List.mem_append] at he2
                    rcases he2 with h | h <;> rcases appX_mem.1 h with h' | h'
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
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨by simp, hfx, rfl⟩)
          (by simp) (List.nodup_singleton f) List.nodup_nil (by simp) (fun _ => rfl) (by simp)
          (fun _ _ _ _ => ⟨by simp, fun e2 he2 hne => by simp only [List.mem_singleton] at he2; exact absurd he2 hne⟩)
          (by simp)
        exact ⟨cs', fun F => hcs'eq (bipStar xs F), hcs'ok, hcs'd⟩
      obtain ⟨cs', hcs'eq, hcs'ok, hcs'd⟩ := hex
      obtain ⟨y, hyF, hy2⟩ := ih (f :: r) cs' (fun x hx => h1 x (by simp [hx])) hinj' hrefl' hcs'ok hcs'd
        (fun x hx w' hw' => by
          simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
          · exact fun hxx _ hh' => h4.1 x hx hfx hxx hh'
          · exact h3 x (by simp [hx]) w' hw') h4.2
      refine ⟨y, fun F => ?_, hy2.imp id fun ⟨e1, e2⟩ => ⟨e1, lift2 e2⟩⟩
      change (Bool.rec (motive := fun _ => Bool) (joinP (bipStar xs F) f cs [f] [] []) (bipStar xs F cs) (Nat.beq f.x 0)) = F y
      rw [h0]; dsimp only; rw [hcs'eq, hyF]

lemma fltHitK_eq (f : X) (m : List X) : ∀ k, fltHitK f m k = k (m.filter (hit f)) := by
  induction m with
  | nil => intro k; rfl
  | cons e m ih =>
    intro k
    change (Bool.rec (motive := fun _ => Bool) (fltHitK f m k) (fltHitK f m (fun r => k (e :: r))) (hit f e)) = _
    rw [bR, ih, ih, List.filter_cons]
    cases hit f e <;> rfl

lemma anyE_false {m : List X} (hp : m.Pairwise (fun a b => hit a b = false)) : anyE m = false := by
  induction m with
  | nil => rfl
  | cons f t ih =>
    rw [List.pairwise_cons] at hp
    cases t with
    | nil => rfl
    | cons f1 t1 =>
      change (Bool.rec (motive := fun _ => Bool) (anyE (f1 :: t1)) true (hits f (f1 :: t1))) = false
      rw [bR, hits_false hp.1, Bool.cond_false]
      exact ih hp.2

lemma hasK3_false {col : X → ℕ} {c0 : ℕ} (hc0 : c0 < 3) :
    ∀ {m : List X},
      (∀ a ∈ m, col a < 3 ∧ col a ≠ c0) →
      m.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
      hasK3 m = false := by
  intro m
  induction m with
  | nil => intros; rfl
  | cons f t ih =>
    intro hc hpw
    rw [List.pairwise_cons] at hpw
    have hc_t : ∀ x ∈ t, col x < 3 ∧ col x ≠ c0 := fun x hx => hc x (by simp [hx])
    have hcf := hc f (by simp)
    cases t with
    | nil => rfl
    | cons f1 t1 =>
      cases t1 with
      | nil => rfl
      | cons f2 t2 =>
        change (Bool.rec (motive := fun _ => Bool) (hasK3 (f1 :: f2 :: t2)) true (fltHitK f (f1 :: f2 :: t2) anyE)) = false
        have ha : anyE ((f1 :: f2 :: t2).filter (hit f)) = false := by
          refine anyE_false ((hpw.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_)
          have ha' := List.mem_filter.1 ha
          have hb' := List.mem_filter.1 hb
          have hca := hc_t a ha'.1
          have hcb := hc_t b hb'.1
          have hfa : col f ≠ col a := hpw.1 a ha'.1 ha'.2
          have hfb : col f ≠ col b := hpw.1 b hb'.1 hb'.2
          cases hh : hit a b with
          | false => rfl
          | true => have := hab hh; omega
        rw [bR, fltHitK_eq, ha, Bool.cond_false]
        exact ih hc_t hpw.2

lemma hasK4Inc_false {col : X → ℕ} :
    ∀ {xs acc : List X},
      (∀ a ∈ xs ++ acc, col a < 3) →
      xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b ≠ col a) →
      acc.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
      (∀ a ∈ xs, a.x ≠ 0 → ∀ b ∈ acc, hit a b = true → col a ≠ col b) →
      (∀ b ∈ acc, b.x ≠ 0) →
      hasK4Inc xs acc = false := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons f xs ih =>
    intro acc hc hpv hpa hva hacc0
    rw [List.pairwise_cons] at hpv
    have hcf : col f < 3 := hc f (by simp)
    have hc' : ∀ x ∈ xs ++ (f :: acc), col x < 3 := fun x hx => hc x (by simp at hx ⊢; tauto)
    change (Bool.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) (fun _ t1 _ =>
        List.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) (fun _ t2 _ =>
          List.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) (fun _ _ _ =>
            Bool.rec (motive := fun _ => Bool) (hasK4Inc xs (f :: acc)) true (fltHitK f acc hasK3)) t2) t1) acc)
      (hasK4Inc xs acc) (Nat.beq f.x 0)) = false
    rw [bR]
    cases h0 : Nat.beq f.x 0 with
    | true =>
      exact ih (fun x hx => hc x (by simp at hx ⊢; tauto)) hpv.2 hpa (fun x hx => hva x (by simp [hx])) hacc0
    | false =>
      have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      simp only [Bool.cond_false]
      have hpa' : (f :: acc).Pairwise (fun a b => hit a b = true → col a ≠ col b) :=
        List.pairwise_cons.2 ⟨hva f (by simp) hfx, hpa⟩
      have hva' : ∀ x ∈ xs, x.x ≠ 0 → ∀ b ∈ f :: acc, hit x b = true → col x ≠ col b := by
        intro x hx hxx b hb hh
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hpv.1 x hx hfx hxx hh
        · exact hva x (by simp [hx]) hxx b hb hh
      have hacc0' : ∀ b ∈ f :: acc, b.x ≠ 0 := fun b hb =>
        (List.mem_cons.1 hb).elim (fun e => e ▸ hfx) (hacc0 b)
      cases acc with
      | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
      | cons a1 t1 =>
        cases t1 with
        | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
        | cons a2 t2 =>
          cases t2 with
          | nil => exact ih hc' hpv.2 hpa' hva' hacc0'
          | cons a3 t3 =>
            rw [bR, fltHitK_eq]
            have hk3 : hasK3 ((a1 :: a2 :: a3 :: t3).filter (hit f)) = false := by
              refine hasK3_false hcf ?_ (hpa.sublist List.filter_sublist)
              intro x hx
              have hx' := List.mem_filter.1 hx
              exact ⟨hc x (by simp [hx'.1]), (hva f (by simp) hfx x hx'.1 hx'.2).symm⟩
            rw [hk3, Bool.cond_false]
            exact ih hc' hpv.2 hpa' hva' hacc0'

lemma fm_testBit_false {mz tm : ℕ} (htm : tm = T &&& mz) {f : ℕ} (hf : (mz ^^^ tm).testBit f = true) :
    tm.testBit f = false := by
  rw [Nat.testBit_xor] at hf
  cases h : tm.testBit f
  · rfl
  · have hmz : mz.testBit f = true := by rw [htm, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    rw [hmz, h] at hf; simp at hf

def NK (R : ℕ → ℕ) (m tg k' : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m tg k0 S1 → S1.card < S.card

lemma nk_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {v : List W} {xs : List X} {S : Finset ℕ}
    (hrep : Rep v S) (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hm : Min R mz tm k' S) (hx : k' ≤ S.card) (htwo : TwoDisjEdges xs) :
    NK R mz tm k' S := by
  have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf =>
    fm_testBit_false htm (hfm ▸ hf)
  have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha =>
    hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
  obtain ⟨w1, w2, w3, w4, hw1, hw2, hw3, hw4, _, _, _, _, hh12, hh34, n12, n34, n13, n14, n23, n24⟩ := htwo
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht tm fm S p q := by
    intro a _
    by_cases h1 : a = w1.w.tt ∨ a = w2.w.tt
    · have ha3 : w3.w.tt ≠ a := by rcases h1 with rfl | rfl; exacts [n13.symm, n23.symm]
      have ha4 : w4.w.tt ≠ a := by rcases h1 with rfl | rfl; exacts [n14.symm, n24.symm]
      exact ⟨w3.w.tt, w4.w.tt, hmemS w3 hw3, hmemS w4 hw4, n34, ha3, ha4, hit_ht (hxok w3 hw3) (hxok w4 hw4) hh34⟩
    · push Not at h1
      exact ⟨w1.w.tt, w2.w.tt, hmemS w1 hw1, hmemS w2 hw2, n12, h1.1.symm, h1.2.symm, hit_ht (hxok w1 hw1) (hxok w2 hw2) hh12⟩
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R mz tm k0 S1 →
      ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (fun _ h => h) hfm_f hl (hb.min hl hm.2).2
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have mapU : ∀ {u t0 f0}, u ≠ a → TF tm fm t0 f0 → Uq (insert a (insert b U)) u t0 f0 →
        Uq (insert (op d a b) U) (if u = b then op d a b else u) t0 f0 := by
      intro u t0 f0 hua htf hu
      have hres := bi_uq htf.1 (hfm_f f0 htf.2) hl (fun e => absurd e hua) (fun _ => hbU) hu
      have eif : (if u = a ∨ u = b then op d a b else u) = (if u = b then op d a b else u) := by
        by_cases hub : u = b <;> simp [hua, hub]
      rwa [eif] at hres
    have hht' : Ht tm fm (insert (op d a b) U) (if p = b then op d a b else p) (if q = b then op d a b else q) := by
      obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
      exact ⟨⟨t, f1, f2, tf1, tf2, mapU hpa tf1 u1, mapU hqa tf2 u2⟩,
             ⟨f0, t1, t2, tf3, tf4, mapU hpa tf3 u3, mapU hqa tf4 u4⟩⟩
    have mp : (if p = b then op d a b else p) ∈ insert (op d a b) U := by
      rw [eS, Finset.mem_insert] at hp; split_ifs with hpb
      · simp
      · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
    have mq : (if q = b then op d a b else q) ∈ insert (op d a b) U := by
      rw [eS, Finset.mem_insert] at hq; split_ifs with hqb
      · simp
      · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
    have hne : (if p = b then op d a b else p) ≠ (if q = b then op d a b else q) := by
      rw [eS, Finset.mem_insert] at hp hq
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ hq.resolve_left s)
      · intro e; exact hf (e.symm ▸ hp.resolve_left r)
      · exact hpq
    have k1 := h3 _ mp _ mq hne hht'; have c1 := h2 _ mp; have c2 := h2 _ mq; omega
  intro d a b S1 k0 hk' hb hl
  by_contra hc
  obtain ⟨hab, U, e1, e2, _⟩ := id hb
  have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
  have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size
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

lemma tst_sound {mz tm fm k k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {v : List W} {xs : List X} {S : Finset ℕ}
    (hrep : Rep v S) (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hm : Min R mz tm k' S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (k + 1) v.length xs F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK R mz tm k' S)) := by
  have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf =>
    fm_testBit_false htm (hfm ▸ hf)
  have hsz := hm.size
  have hcard := hrep.card
  have hndX : (xs.map (fun a => a.w.tt)).Nodup := by
    have : xs.map (fun a => a.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
    rw [this]; exact hrep.1
  have hpwX : xs.Pairwise (fun a b => a.w.tt ≠ b.w.tt) := List.pairwise_map.1 hndX
  have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha =>
    hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
  have e : ∀ F : ℕ → Bool, tst (k + 1) v.length xs F =
      bif Nat.beq v.length (k + 1) then (bif rect xs [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1) then bipStar xs F [] else
        (bif Nat.beq (v.length + 2) (k + 1) then (bif hasK4Inc xs [] then false else F 0) else F 0)) := by
    intro F; unfold tst; simp only [bR]
  cases h1 : Nat.beq v.length (k + 1) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hrect : rect xs [] = false := by
      obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
      refine rect_false (hpwX.imp_of_mem fun {a b} ha hb hab _ _ => ?_) (by simp)
      cases hh : hit b a with
      | false => rfl
      | true =>
        have hcol := q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (hit_ht (hxok b hb) (hxok a ha) hh)
        have ca := q2 a.w.tt (hmemS a ha); have cb := q2 b.w.tt (hmemS b hb); omega
    exact ⟨0, fun F => by rw [e, h1, hrect]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1) with
    | false =>
      cases h2b : Nat.beq (v.length + 2) (k + 1) with
      | false => exact ⟨0, fun F => by rw [e, h1, h2, h2b]; rfl, Or.inl rfl⟩
      | true =>
        have h2b' := Nat.eq_of_beq_eq_true h2b
        have hk4 : hasK4Inc xs [] = false := by
          obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
          refine hasK4Inc_false (col := fun a => f a.w.tt) (acc := []) ?_ ?_ List.Pairwise.nil (by simp) (by simp)
          · intro a ha; simp only [List.append_nil] at ha; have := q2 a.w.tt (hmemS a ha); omega
          · exact hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
              q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (hit_ht (hxok b hb) (hxok a ha) hh)
        exact ⟨0, fun F => by rw [e, h1, h2, h2b, hk4]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      obtain ⟨x, f, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
      obtain ⟨y, hyF, hy2⟩ := bipStar_sound (col := f) xs [] []
        (fun a ha => by have := q2 a.w.tt (hmemS a ha); omega)
        (fun e1 he1 e2 he2 => nodup_map_inj hndX e1 (by simpa using he1) e2 (by simpa using he2))
        (fun e he hne => hit_refl (hxok e (by simpa using he)) hne)
        (by simp) (by simp [CmDisj]) (by simp)
        (hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
          q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (hit_ht (hxok b hb) (hxok a ha) hh))
      refine ⟨y, fun F => by rw [e, h1, h2]; simp only [Bool.cond_false, Bool.cond_true]; exact hyF F, ?_⟩
      rcases hy2 with rfl | ⟨rfl, htwo⟩
      · exact Or.inl rfl
      · rw [List.append_nil] at htwo
        exact Or.inr ⟨rfl, by omega, nk_ok htm hfm hrep hmap hxok hm (by omega) htwo⟩


def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 6 = 0 ∧ i / 6 < n

lemma pk_of {n : ℕ} {x : ℕ} (h : isPk n x) : x = pk n (fun j => (x.testBit (6 * j)).toNat) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pk_testBit (fun j _ => by cases x.testBit (6 * j) <;> simp)]
  split_ifs with hi
  · by_cases hm : i % 6 = 0
    · have he : 6 * (i / 6) = i := by omega
      rw [hm, he]; cases x.testBit i <;> simp
    · cases hx : x.testBit i
      · cases x.testBit (6 * (i / 6))
        · simp [Nat.zero_testBit]
        · have h1 : (1 : ℕ).testBit (i % 6) = false := by
            cases hb : (1 : ℕ).testBit (i % 6)
            · rfl
            · exact absurd ((Nat.testBit_one_eq_true_iff_self_eq_zero).1 hb) hm
          simpa using h1.symm
      · exact absurd (h i hx).1 hm
  · cases hx : x.testBit i
    · rfl
    · exact absurd (h i hx).2 hi

lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) :=
  fun i hi => hx i (by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1)

lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) :=
  fun i hi => by rw [Nat.testBit_or, Bool.or_eq_true] at hi; exact hi.elim (hx i) (hy i)

lemma pk_zero (n : ℕ) : pk n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pk, ih]

lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) (i : ℕ) :
    (pL L).testBit i = true ↔ (i % 6 = 0 ∧ i / 6 < L.length ∧ L.getD (i / 6) 0 = 1) := by
  have hlt : ∀ j < L.length, L.getD j 0 ≤ 1 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
  rw [pL_pk, pk_testBit (fun j hj => by have := hlt j hj; omega)]
  split_ifs with hi
  · have := hlt (i / 6) hi
    generalize L.getD (i / 6) 0 = d at *
    interval_cases d
    · simp
    · simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hi]
  · simp [hi]

lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩

def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (6 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (6 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq

structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (6 * j) = true → w.tt &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (6 * j) = true → w.tt &&& P.getD j 0 = P.getD j 0

lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb

lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (6 * j) = true) :
    Cst (P.getD j 0) w.tt := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))

def Cl (P : List ℕ) (tm k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q, q + b j < k → ¬ Sol Z0 (P.getD j 0) (tm &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))

structure StOk (mode : Bool) (dom mz : ℕ) (P : List ℕ) (tm k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  sub : ∀ w ∈ v, w.tt &&& mz = w.tt
  aux : ∀ w ∈ v, w.aux = auxOf mode dom w.tt
  wok : ∀ w ∈ v, WOk P w
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 31) ∧ Cl P tm k b S ∧ z = pk P.length (fun j => 32 + b j - cnt v j)

structure Ctx (mode : Bool) (dom mz tm fm g : ℕ) (P : List ℕ) : Prop where
  hmz : mz < 2 ^ NCELLS
  htm : tm = T &&& mz
  hfm : fm = mz ^^^ tm
  hdom : dom = bif mode then tm else fm
  hT0 : tm ≠ 0
  hT1 : tm ≠ mz
  hP : ∀ j < P.length, P.getD j 0 &&& mz = P.getD j 0 ∧ tm &&& P.getD j 0 ≠ 0 ∧ tm &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 32)

lemma cnt_le {mode : Bool} {dom mz tm fm g k k' : ℕ} {P : List ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ}
    (X : Ctx mode dom mz tm fm g P) (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P tm k b S) (hm : Min R mz tm k' S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨_, p2, p3⟩ := X.hP j hj
  have hcnt_card : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (6 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (6 * j) <;> simp; omega
    rw [e, ← List.length_map W.tt, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  obtain ⟨q, hq, hs⟩ := hm.const p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  omega

lemma guard_ok {mode : Bool} {dom mz tm fm g k k' z : ℕ} {P : List ℕ} {v : List W} {S : Finset ℕ}
    (X : Ctx mode dom mz tm fm g P) (hr : StOk mode dom mz P tm k z v S) (hm : Min R mz tm k' S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  change (z &&& g == g) = true
  rw [beq_iff_eq, hz, X.hg, pk_guard_eq (fun j hj => by have := hb j hj; omega)]
  intro j hj; have := hle j hj; omega

lemma child_sound {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (X : Ctx mode dom mz tm fm g P)
    {f : ℕ → List W → Bool} {z k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk mode dom mz P tm k z r S) (hm : Min R mz tm k' S) (hk : k' ≤ k) (h : child f g mk z = false) :
    f z r = false := by
  simp only [child, st_eq, guard_ok X hr hm hk, hmk] at h
  exact h

def opW (mode : Bool) (dom : ℕ) (d : Bool) (a c : W) : W :=
  let tt := op d a.tt c.tt
  let x := bif d then a.a &&& c.a else a.a ||| c.a
  let y := bif d then a.b ||| c.b else a.b &&& c.b
  ⟨tt, auxOf mode dom tt, x, y, x ||| y, 0⟩

lemma opW_ok {mode : Bool} {dom : ℕ} {P : List ℕ} (d : Bool) {a c : W} (ha : WOk P a) (hc : WOk P c) :
    WOk P (opW mode dom d a c) := by
  cases d with
  | false =>
    refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · change op false a.tt c.tt &&& P.getD j 0 = 0
      rw [and_op]
      simp only [opW, Bool.cond_false, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · change op false a.tt c.tt &&& P.getD j 0 = P.getD j 0
      rw [and_op]
      simp only [opW, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true] at h
      rw [ha.cb j hj h.1, hc.cb j hj h.2]; simp [op]
  | true =>
    refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · change op true a.tt c.tt &&& P.getD j 0 = 0
      rw [and_op]
      simp only [opW, Bool.cond_true, Nat.testBit_and, Bool.and_eq_true] at h
      rw [ha.ca j hj h.1, hc.ca j hj h.2]; simp [op]
    · change op true a.tt c.tt &&& P.getD j 0 = P.getD j 0
      rw [and_op]
      simp only [opW, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]

lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.tt x || Nat.beq w.tt y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.tt y)) (rm x y v h) (Nat.beq w.tt x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> simp

lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.tt ≠ o.tt) :
    ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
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

lemma filter_perm_tt {v : List W} (hv : (v.map W.tt).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.tt a.tt)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.tt a.tt) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · have httne : w.tt ≠ a.tt := fun e => hv.1 a ha e.symm
      rw [List.filter_cons, hne w.tt a.tt httne]
      simp only [Bool.not_false, ↓reduceIte]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)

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
    (ha : a ∈ v) (hc : c ∈ v) (_hac : a.tt ≠ c.tt) (ho : o.tt ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.tt ∨ (x ∈ S ∧ (x = a.tt → ka = true) ∧ (x = c.tt → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.tt).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.tt ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.tt ↔ x = o.tt ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.tt).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.tt).1 (List.mem_map_of_mem hc)
  have hao : a.tt ≠ o.tt := fun e => ho (e ▸ haS)
  have hco : c.tt ≠ o.tt := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.tt).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.tt := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.tt := fun e => hn.2.1 (e ▸ h1)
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
    have hn := (h.map W.tt).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.tt := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, _, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.tt).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.tt := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, _⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.tt).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.tt).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp

lemma shape_all_tt {o a c : W} {v r : List W}
    (ho : ∀ w ∈ v, w.tt ≠ o.tt) (hp : r.Perm (o :: v)) (hv : (v.map W.tt).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.tt ≠ c.tt) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt c.tt))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.tt c.tt || Nat.beq w.tt c.tt))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.tt).Nodup := by
    refine (hp.map W.tt).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  have p1 := filter_perm_tt hnd har
  have p2 := filter_perm_tt hnd hcr
  have hcr' : c ∈ r.filter (fun w => !Nat.beq w.tt a.tt) := by
    rw [List.mem_filter]; refine ⟨hcr, ?_⟩
    have : Nat.beq c.tt a.tt = false := Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm
    rw [this]; rfl
  have hnd' : ((r.filter (fun w => !Nat.beq w.tt a.tt)).map W.tt).Nodup := hnd.sublist (List.filter_sublist.map _)
  have p12 := filter_perm_tt hnd' hcr'
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2_tt]; exact ((p12.cons a).trans p1).trans hp
  · rw [filter1_tt]; exact p2.trans hp
  · rw [filter1_tt]; exact p1.trans hp

lemma fl_pk {P : List ℕ} {w : W} (h : WOk P w) : w.c = pk P.length (fl w) := pk_of h.pc

lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and ha.pc)]
  refine pk_congr fun j _ => ?_
  unfold fl; rw [Nat.testBit_and]
  cases a.c.testBit (6 * j) <;> cases c.c.testBit (6 * j) <;> rfl

lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (j : ℕ) : fl a j ≤ cnt v j := by
  classical
  have e := ((List.perm_cons_erase ha).map (fun w => fl w j)).sum_eq
  change cnt v j = fl a j + _ at e; omega

lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hne : a.tt ≠ c.tt) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  classical
  have hne' : c ≠ a := fun e => hne (by rw [e])
  have hc' : c ∈ v.erase a := (List.mem_erase_of_ne hne').2 hc
  have e := ((List.perm_cons_erase ha).trans ((List.perm_cons_erase hc').cons a)).map (fun w => fl w j) |>.sum_eq
  change cnt v j = fl a j + (fl c j + _) at e; omega

lemma drop_and_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {S S' : Finset ℕ} {ax : X} {c : W}
    (hax : XOk tm fm S ax) (hb : Bi R false ax.w.tt c.tt S S') (hl : Live R mz tm k' S') (hk : ax.w.tt ∉ S') :
    Nat.beq (Nat.land ax.x c.tt) ax.x = true := by
  change (ax.x &&& c.tt == ax.x) = true
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and]
  cases hx : ax.x.testBit t
  · simp
  · simp only [Bool.true_and]
    obtain ⟨f, htf, huq⟩ := (hax.1 t).1 hx
    obtain ⟨w, hwS', hsep⟩ := hl.cov htf.1 (fm_testBit_false htm (hfm ▸ htf.2))
    have hsub := hb.sub.2.2 hwS'
    rw [Finset.mem_insert] at hsub
    rcases hsub with rfl | hwS
    · have h1 := hsep.1
      change (ax.w.tt &&& c.tt).testBit t = true at h1
      rw [Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2
    · exact absurd hsep (huq.2 w hwS (fun e => hk (e ▸ hwS')))

lemma drop_or_ok {mz tm fm k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {S S' : Finset ℕ} {ax : X} {c : W}
    (hax : XOk tm fm S ax) (hb : Bi R true ax.w.tt c.tt S S') (hl : Live R mz tm k' S') (hk : ax.w.tt ∉ S') :
    Nat.beq (Nat.land ax.y c.tt) 0 = true := by
  change (ax.y &&& c.tt == 0) = true
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro f
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hy : ax.y.testBit f
  · simp
  · simp only [Bool.true_and]
    obtain ⟨t, htf, huq⟩ := (hax.2 f).1 hy
    obtain ⟨w, hwS', hsep⟩ := hl.cov htf.1 (fm_testBit_false htm (hfm ▸ htf.2))
    have hsub := hb.sub.2.2 hwS'
    rw [Finset.mem_insert] at hsub
    rcases hsub with rfl | hwS
    · have h2 := hsep.2
      change (ax.w.tt ||| c.tt).testBit f = false at h2
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2; exact h2.2
    · exact absurd hsep (huq.2 w hwS (fun e => hk (e ▸ hwS')))

def modeF (e n : ℕ) (h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool) :
    W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 h else f1 h) else f0 h

lemma modeF_false {e n : ℕ} {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {a c : W} {oa oc : Bool} {tt x y : ℕ}
    (hp : modeF e n h a c oa oc tt x y = false)
    (h0 : ¬ (n ≤ e) → oa = true ∧ oc = true) (h1 : ¬ (n + 1 ≤ e) → oa = true ∨ oc = true) :
    h a c oa oc tt x y = false := by
  unfold modeF at hp
  cases b1 : Nat.ble n e with
  | false =>
    rw [b1, Bool.cond_false] at hp
    have hle : ¬ (n ≤ e) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at b1; simp at b1
    obtain ⟨rfl, rfl⟩ := h0 hle
    unfold f0 at hp; exact hp
  | true =>
    rw [b1, Bool.cond_true] at hp
    cases b2 : Nat.ble (Nat.succ n) e with
    | true => rw [b2, Bool.cond_true] at hp; exact hp
    | false =>
      rw [b2, Bool.cond_false] at hp
      have hle : ¬ (n + 1 ≤ e) := fun h' => by rw [Nat.ble_eq_true_of_le h'] at b2; simp at b2
      unfold f1 at hp; simp only [bR] at hp
      rcases h1 hle with rfl | rfl
      · simpa using hp
      · cases oa <;> simpa using hp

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

lemma midP_false {mode : Bool} {dom ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {mz g e n z : ℕ} {v : List W}
    {a c : W} {oa oc : Bool} {tt x y : ℕ}
    (hp : midP mode dom ls0 f mz g e n z v a c oa oc tt x y = false)
    (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
    mid mode dom (f tt) mz g e n z v a c oa oc tt x y = false := by
  unfold midP at hp; unfold mid
  rw [st_eq, bR, porOk_true hpor, Bool.cond_true] at hp
  rw [st_eq]; exact hp

lemma modeF_midP {mode : Bool} {dom ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {mz g e n z : ℕ} {v : List W}
    {a c : W} {oa oc : Bool} {tt x y : ℕ}
    (hp : modeF e n (midP mode dom ls0 f mz g e n z v) a c oa oc tt x y = false)
    (hpor : ls0 = 0 ∨ a.tt = ls0 ∨ c.tt = ls0 ∨ ls0 < tt) :
    modeF e n (mid mode dom (f tt) mz g e n z v) a c oa oc tt x y = false := by
  unfold modeF at hp ⊢
  revert hp
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
  · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
    exact midP_false hp hpor
  · unfold f0 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases oa <;> cases oc <;> intro hp <;> simp only [Bool.cond_false, Bool.cond_true] at hp ⊢
    exact midP_false hp hpor
  · unfold f1 at hp ⊢; simp only [bR] at hp ⊢; revert hp
    cases oa with
    | true => simp only [Bool.cond_true]; intro hp; exact midP_false hp hpor
    | false =>
      simp only [Bool.cond_false]
      cases oc with
      | false => simp only [Bool.cond_false]; intro hp; exact hp
      | true => simp only [Bool.cond_true]; intro hp; exact midP_false hp hpor
  · exact midP_false hp hpor

lemma put_eq {mode : Bool} {dom mz : ℕ} {d : Bool} {a c : W} {v : List W}
    (h0 : (opW mode dom d a c).tt ≠ 0) (h1 : (opW mode dom d a c).tt ≠ mz) (h : List W → Bool) :
    put mode dom mz (opW mode dom d a c).tt (opW mode dom d a c).a (opW mode dom d a c).b v h = ins (opW mode dom d a c) v h := by
  have hb0 : Nat.beq (opW mode dom d a c).tt 0 = false := Bool.eq_false_iff.2 fun h' => h0 (Nat.eq_of_beq_eq_true h')
  have hb1 : Nat.beq (opW mode dom d a c).tt mz = false := Bool.eq_false_iff.2 fun h' => h1 (Nat.eq_of_beq_eq_true h')
  simp only [put, st_eq, hb0, hb1]
  cases d <;> rfl

lemma mid_false {mode : Bool} {dom : ℕ} {f : ℕ → List W → Bool} {mz g e n z : ℕ} {v : List W}
    {a c : W} {oa oc : Bool} {d' : Bool}
    (h : mid mode dom f mz g e n z v a c oa oc (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW mode dom d' a c).c) a.c c.c a.tt c.tt oa oc
      (put mode dom mz (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b v) = false := by
  have ec : Nat.lor (opW mode dom d' a c).a (opW mode dom d' a c).b = (opW mode dom d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, bR, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW mode dom d' a c).c) g) g = true := hg
  rw [hg', Bool.cond_true] at h; exact h

lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 1 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n ≤ e → Nat.ble n e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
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

lemma pair_false {h : W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
    (hp : pair h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ) :
    h ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
  rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
  simp only [pair, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  cases d'
  · exact h1
  · exact hp

lemma pairO_false {lb : ℕ} {h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
    (hp : pairO lb h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ) (hlb : lb ≤ gkey ax.w.r cx.w.r d') :
    h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
  rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
  simp only [pairO, bR, st_eq, gkeyF_eq] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp

lemma pairOC_false {lb H : ℕ} {h : ℕ → W → W → Bool → Bool → ℕ → ℕ → ℕ → Bool} {ax cx : X}
    (hp : pairOC lb H h ax cx = false) (d' : Bool) (mode : Bool) (dom : ℕ)
    (hlb : lb ≤ gkey ax.w.r cx.w.r d') (hhb : hb H (gkey ax.w.r cx.w.r d') = true) :
    h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false := by
  rcases ax with ⟨a, xa, ya⟩; rcases cx with ⟨c, xc, yc⟩
  simp only [pairOC, bR, st_eq, gkeyF_eq] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hble := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at h1; exact h1
  · rw [hble, Bool.cond_true, hhb, Bool.cond_true] at hp; exact hp

lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h; intro c hc; simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc; revert h; cases scan p r <;> simp

lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) :
    xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp; rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp

lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X}
    (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) : h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : X => h a c = false ∨ h c a = false) := ⟨fun _ _ h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne

lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')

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

lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X}
    (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (hr : a.w.r = 0 ∨ c.w.r = 0) :
    h a c = false ∨ h c a = false := by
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

lemma nodeP_eq (mode : Bool) (dom ls0 : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) :
    nodeP mode dom ls0 f mz g e n z v xs = pairsN (pair (modeF e n (midP mode dom ls0 f mz g e n z v))) xs := by
  unfold nodeP modeF; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma nodeO_eq (mode : Bool) (dom lb : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) :
    nodeO mode dom lb f mz g e n z v xs = pairsS (pairO lb (fun nl => modeF e n (mid mode dom (f nl) mz g e n z v))) xs := by
  unfold nodeO modeF; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma nodeOC_eq (mode : Bool) (dom lb H : ℕ) (f : ℕ → ℕ → List W → Bool) (mz g e n z : ℕ) (v : List W) (xs : List X) :
    nodeOC mode dom lb H f mz g e n z v xs = pairsS (pairOC lb H (fun nl => modeF e n (mid mode dom (f nl) mz g e n z v))) xs := by
  unfold nodeOC modeF; cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma NK.sizeB {m tg k k' : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m tg (k' + 1) S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m tg k' S1) (hy : y = 0 ∨ (y = 1 ∧ n = k ∧ NK R m tg (k' + 1) S)) :
    S1.card ≤ k - y := by
  have hs := (hb.min hl hm.2).size
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2 d a b S1 k' rfl hb hl; omega

def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.tt
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b

lemma Live.rel {R' : ℕ → ℕ} {m tg k : ℕ} {S : Finset ℕ} (h : Live R m tg k S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m tg k S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih

lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩

lemma Min.Z {m tg k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) : Min Z0 m tg k S := ⟨h.1.toZ0, h.2⟩

lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  cases a <;> simp_all

lemma gkey_mem_allKeys {ra rb : ℕ} {d : Bool} (ha1 : 1 ≤ ra) (ham : ra ≤ MAXR)
    (hb1 : 1 ≤ rb) (hbm : rb ≤ MAXR) (hne : ra ≠ rb) :
    gkey ra rb d ∈ allKeys := by
  have aux : ∀ {a b : ℕ} {d' : Bool}, 1 ≤ a → a < b → b ≤ MAXR → gkey a b d' ∈ allKeys := by
    intro a b d' ha hab hb
    unfold allKeys
    rw [List.mem_flatMap]
    refine ⟨a - 1, List.mem_range.2 (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b - 1, List.mem_range.2 (by omega), ?_⟩
    have hlt : a - 1 < b - 1 := by omega
    rw [ite_eq_left hlt, show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
    cases d' <;> simp
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact aux ha1 hlt hbm
  · rw [gkey_comm]; exact aux hb1 hgt ham

set_option maxRecDepth 32000 in
lemma hb_FF : ∀ k ∈ allKeys, hb FF k = true := by decide +kernel

lemma hmW_step {R : ℕ → ℕ} {m tg k0 : ℕ} {d : Bool} {a b : ℕ} {S S1 : Finset ℕ}
    (hbi : Bi Z0 d a b S S1)
    (hmW : ∀ q < k0 + 1, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    ∀ q < k0, ¬ Sol Z0 m tg q (C m ({x | R x ≠ 0} ∪ (S1 : Set ℕ))) := by
  intro q hq hs'
  refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
  rintro x ((hx | hx) | hx)
  · exact Or.inr (Or.inl (Or.inl hx))
  · have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
  · exact Or.inr (Or.inr hx)

section SoundSearch
variable {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} (Xctx : Ctx mode dom mz tm fm g P)
include Xctx

lemma bi_st {k k' z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k)
    (hb : Bi R d' a.tt c.tt S S') (hl : Live R mz tm k' S') (ha : a ∈ v) (hc : c ∈ v)
    (hka : ka = decide (a.tt ∈ S')) (hkc : kc = decide (c.tt ∈ S'))
    (hsh : Shape (opW mode dom d' a c) a c v ka kc r) :
    StOk mode dom mz P tm k (z + (a.c &&& c.c) - (opW mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true := by
  obtain ⟨b, hb31, hcl, hz⟩ := hs.bud
  have hle := cnt_le Xctx hs.rep hs.wok hcl hm (by omega)
  have hab : a.tt ≠ c.tt := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW mode dom d' a c).tt ∉ S := fun h => hfr (sub_C _ _ (by simpa [opW] using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo : WOk P (opW mode dom d' a c) := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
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
  have hsub : ∀ w ∈ r, w.tt &&& mz = w.tt := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · change op d' a.tt c.tt &&& mz = op d' a.tt c.tt
      rw [and_op, hs.sub a ha, hs.sub c hc]
    · exact hs.sub w h
  have haux : ∀ w ∈ r, w.aux = auxOf mode dom w.tt := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rfl
    · exact hs.aux w h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P tm k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj; have h2 := cnt_two ha hc hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (6 * j) = true ∨ c.c.testBit (6 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le Xctx hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 32 + b j - cnt v j + fl a j * fl c j ∧ fl (opW mode dom d' a c) j ≤ 1 ∧
      32 ≤ 32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j ∧
      32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j < 64 ∧
      32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 32 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hab j; have q4 := hb31 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW mode dom d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW mode dom d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW mode dom d' a c).c = pk P.length (fun j => 32 + b j - cnt v j + fl a j * fl c j - fl (opW mode dom d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hsub, haux, hwok, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb31 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · exact (pk_zero P.length).symm
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · exact (pk_zero P.length).symm
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · change ((z + (a.c &&& c.c) - (opW mode dom d' a c).c) &&& g == g) = true
    rw [beq_iff_eq, e1, Xctx.hg, pk_guard_eq (fun j hj => (num j hj).2.2.2.1)]
    intro j hj; exact (num j hj).2.2.1

lemma gate_sound_core {f : ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {S S' : Finset ℕ} {ax cx : X} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' ax.w.tt cx.w.tt S S') (hl : Live R mz tm k' S')
    (ha : ax.w ∈ v) (hc : cx.w ∈ v) (hax : XOk tm fm S ax) (hcx : XOk tm fm S cx)
    (hp : modeF e n (mid mode dom f mz g e n z v) ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      (opW mode dom d' ax.w cx.w).tt (opW mode dom d' ax.w cx.w).a (opW mode dom d' ax.w cx.w).b = false) :
    ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, w = opW mode dom d' ax.w cx.w ∨ w ∈ v := by
  subst hn
  set a := ax.w; set c := cx.w
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hop_tt : (opW mode dom d' a c).tt = op d' a.tt c.tt := rfl
  have hosS : ∀ w ∈ v, w.tt ≠ (opW mode dom d' a c).tt := fun w hw e' => hfr (by
    rw [← hop_tt, ← e']; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW mode dom d' a c).tt ≠ 0 := fun e' => hfr (by rw [← hop_tt, e']; simp [C])
  have ho1 : (opW mode dom d' a c).tt ≠ mz := fun e' => hfr (by rw [← hop_tt, e']; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW mode dom d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all_tt hosS hr0 hs.rep.1 ha hc hb.1
  set oa := bif d' then Nat.beq (Nat.land ax.y c.tt) 0 else Nat.beq (Nat.land ax.x c.tt) ax.x
  set oc := bif d' then Nat.beq (Nat.land cx.y a.tt) 0 else Nat.beq (Nat.land cx.x a.tt) cx.x
  have fa : a.tt ∉ S' → oa = true := fun h => by
    cases d'
    · exact drop_and_ok Xctx.htm Xctx.hfm hax hb hl h
    · exact drop_or_ok Xctx.htm Xctx.hfm hax hb hl h
  have fc : c.tt ∉ S' → oc = true := fun h => by
    cases d'
    · exact drop_and_ok Xctx.htm Xctx.hfm hcx hb.symm hl h
    · exact drop_or_ok Xctx.htm Xctx.hfm hcx hb.symm hl h
  have hput : ∀ h, put mode dom mz (opW mode dom d' a c).tt (opW mode dom d' a c).a (opW mode dom d' a c).b v h = h r0 := fun h => by
    rw [put_eq ho0 ho1, hins]
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.tt ∈ S') → kc = decide (c.tt ∈ S') → Shape (opW mode dom d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk mode dom mz P tm k (z + (a.c &&& c.c) - (opW mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st Xctx hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW mode dom d' a c).c) g) g = true := by
    by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) →
      StOk mode dom mz P tm k z' r S' → (∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, w = opW mode dom d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound Xctx h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (fc q2) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (fa q1) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (fa q1) (fc q2))

lemma nodeP_bi {R : ℕ → ℕ} {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
    {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hSe : S'.card ≤ e) (hbi : Bi R d' x y S S') (hl : Live Z0 mz tm k' S')
    (hcod : Cod R v) (hpor : ls0 = 0 ∨ x = ls0 ∨ y = ls0 ∨ ls0 < op d' x y)
    (hp : nodeP mode dom ls0 f mz g e n z v xs = false) :
    ∃ z' r, f (op d' x y) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧ ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeP_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have hbi0 : Bi Z0 d' ax.w.tt cx.w.tt S S' := hbi.rel fun _ _ _ _ => al0 _ _ _
  have hr0 : ax.w.r = 0 ∨ cx.w.r = 0 := by
    obtain ⟨_, _, _, _, hal⟩ := hbi
    rcases hal with h1 | h1
    · rcases hcod ax.w ha with h2 | h2; exact Or.inl h2; exact Or.inl (h2.trans h1)
    · rcases hcod cx.w hc with h2 | h2; exact Or.inr h2; exact Or.inr (h2.trans h1)
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  rcases pairsN_false hp haxm hcxm hne hr0 with h | h
  · have h1 := modeF_midP (pair_false h d' mode dom) hpor
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm) h1
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
  · have hpor' : ls0 = 0 ∨ cx.w.tt = ls0 ∨ ax.w.tt = ls0 ∨ ls0 < op d' cx.w.tt ax.w.tt := by
      rw [op_comm]; rcases hpor with h1 | h1 | h1 | h1; exacts [Or.inl h1, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inr h1))]
    have h1 := modeF_midP (pair_false h d' mode dom) hpor'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) h1
    change f (op d' cx.w.tt ax.w.tt) z' r = false at hf
    rw [op_comm] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact op_comm d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩

lemma nodeO_bi {R : ℕ → ℕ} {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
    {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hSe : S'.card ≤ e) (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
    (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0) (hlb : lb ≤ gkey (R x) (R y) d')
    (hp : nodeO mode dom lb f mz g e n z v xs = false) :
    ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
  have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
  rcases pairs_any hp (fs_mem haxm har) (fs_mem hcxm hcr) hne with h | h
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (pairO_false h d' mode dom hlb')
    rw [hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
  · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (pairO_false h d' mode dom hlb2)
    rw [gkey_comm, hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact op_comm d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩

lemma nodeOC_bi {R : ℕ → ℕ} {lb H : ℕ} {f : ℕ → ℕ → List W → Bool} {e n z k k' : ℕ} {v : List W} {xs : List X} {S S' : Finset ℕ}
    {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hSe : S'.card ≤ e) (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
    (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0)
    (hlb : lb ≤ gkey (R x) (R y) d') (hhb : hb H (gkey (R x) (R y) d') = true)
    (hp : nodeOC mode dom lb H f mz g e n z v xs = false) :
    ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeOC_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
  have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
  have hhb' : hb H (gkey ax.w.r cx.w.r d') = true := by rw [hcod ax.w ha, hcod cx.w hc]; exact hhb
  rcases pairs_any hp (fs_mem haxm har) (fs_mem hcxm hcr) hne with h | h
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi hl ha hc (hxok ax haxm) (hxok cx hcxm) (pairOC_false h d' mode dom hlb' hhb')
    rw [hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; rfl, by rw [e']; rfl⟩) id⟩
  · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [gkey_comm]; exact hlb'
    have hhb2 : hb H (gkey cx.w.r ax.w.r d') = true := by rw [gkey_comm]; exact hhb'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hSe hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) (pairOC_false h d' mode dom hlb2 hhb2)
    rw [gkey_comm, hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; exact op_comm d' cx.w.tt ax.w.tt, by rw [e']; rfl⟩) id⟩

theorem look_sound : ∀ (fuel : ℕ) (R : ℕ → ℕ) (k ls0 z : ℕ) (v : List W) (S : Finset ℕ),
    look mode dom mz g (bif mode then mkBits fm else mkBits tm) fuel k ls0 z v = false →
    StOk mode dom mz P tm k z v S → Cod R v →
    ∀ k' ≤ k, Canon mz tm R ls0 k' S → (∀ q < k', ¬ Sol Z0 mz tm q (C mz S)) → False := by
  intro fuel
  induction fuel with
  | zero => intro R k ls0 z v S h; simp [look] at h
  | succ fuel ih =>
    intro R k ls0 z v S h hs hcod k' hk hc hmin
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ k) n xs fun y =>
          st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
            nodeP mode dom ls0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) fuel k1) mz g e n z v xs)
      true (Nat.ble n 1)) = false at h
    rw [st_eq, lenW_eq, bR] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
        hc.live.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
      have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
        Xctx.hdom ▸ hs.aux w hw
      rw [Xctx.hdom] at h
      obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at h
      obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok ⟨hc.live, hmin⟩ hk
      have hy := (hFy _).symm.trans h
      simp only [st_eq] at hy
      cases hc with
      | stop hcard1 _ =>
        have := hs.rep.card; omega
      | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
        have hSe := NK.sizeB hs.rep.card ⟨hbi0.live hc1.live, hmin⟩ hk hbi0 hc1.live hyk
        rw [← Xctx.hdom] at hy
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin⟩ (by omega) rfl hmap hxok hSe hbi hc1.live hcod hpor hy
        have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (hcod w)
        exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2

lemma live_nodeP_false {R : ℕ → ℕ} {K k z y : ℕ} {v : List W} {xs : List X} {S : Finset ℕ}
    (hs : StOk mode dom mz P tm k z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hlen : 2 ≤ v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    {k' : ℕ} (hk : k' ≤ k) (hkK : k' ≤ K) (hlR : Live R mz tm k' S)
    (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S))
    (hnp : nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K (k - 1)) mz g (k - y) v.length z v xs = false) : False := by
  have hmin2 : ∀ q < k', ¬ Sol Z0 mz tm q (C mz S) := fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))
  have hcanon := min_to_canon k' R 0 S ⟨hlR, hmin2⟩ (ok_ls0 R mz tm k' S)
  cases hcanon with
  | stop hcard1 _ =>
    have := hs.rep.card; omega
  | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
    have hSe := NK.sizeB hs.rep.card ⟨hbi0.live hc1.live, hmin2⟩ hk hbi0 hc1.live hy
    obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin2⟩ (by omega) rfl hmap hxok hSe hbi hc1.live (fun w hw => Or.inr (hcod w hw)) hpor hnp
    have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (fun h => Or.inr (hcod w h))
    exact look_sound Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2

theorem look1_sound {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) fuel k lb z v = false →
    StOk mode dom mz P tm k z v S → (∀ w ∈ v, w.r = R w.tt) →
    ∀ k' ≤ k, k' ≤ K → LiveL R lb mz tm k' S →
    (∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k lb z v S h hs hcod k' hk hkK hl hmW
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ k) n xs fun y =>
          st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
            Bool.rec (motive := fun _ => Bool)
              (nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K k1) mz g e n z v xs)
              true
              (nodeO mode dom lb (look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) fuel k1) mz g e n z v xs))
      true (Nat.ble n 1)) = false at h
    rw [st_eq, lenW_eq, bR] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 mz tm k' S := ⟨hl.toZ0, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
      have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
        hl.toZ0.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
      have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
        Xctx.hdom ▸ hs.aux w hw
      rw [Xctx.hdom] at h
      obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at h
      obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hmin hk
      have hy := (hFy _).symm.trans h
      simp only [st_eq] at hy
      obtain ⟨hyO, hyP⟩ := or_false' hy
      rw [← Xctx.hdom] at hyO hyP
      rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hbi, hl1⟩
      · exact live_nodeP_false Xctx hs hcod hlen hmap hxok hk hkK hlR hmW hyk hyP
      · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hSe := NK.sizeB hs.rep.card hmin hk hbi hl1.toZ0 hyk
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeO_bi Xctx hs hmin (by omega) rfl hmap hxok hSe hbi hl1.toZ0 hcod ha hb' hlb hyO
        have hfr : R (op d a b) = 0 := by
          by_contra hne
          refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
          have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
        have hcod' : ∀ w ∈ r, w.r = R w.tt := fun w hw => by
          rcases hmem w hw with ⟨e1, e2⟩ | h'
          · rw [e1, e2, hfr]
          · exact hcod w h'
        exact ih k (gkey (R a) (R b) d + 1) z' r S1 hf hst hcod' k0 (by omega) (by omega) hl1 (hmW_step hbi hmW)

lemma topC2_unpack {K H2 ph2 k lb z : ℕ} {v : List W} {S : Finset ℕ} {k' : ℕ}
    (htc : topC2 mode dom mz g K H2 ph2 (bif mode then mkBits fm else mkBits tm) k lb z v = false)
    (hs : StOk mode dom mz P tm k z v S) (hk : k' ≤ k) (hmin : Min Z0 mz tm k' S) :
    ∃ xs y, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
      (y = 0 ∨ (y = 1 ∧ v.length = k ∧ NK Z0 mz tm k' S)) ∧
      nodeOC mode dom lb H2 (look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) K (k - 1)) mz g (k - y) v.length z v xs = false ∧
      (Nat.beq ph2 1 = true → nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K (k - 1)) mz g (k - y) v.length z v xs = false) := by
  change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
    (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
      tst (Nat.succ k) n xs fun y =>
        st (Nat.sub k 1) fun k1 => st (Nat.sub k y) fun e =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (nodeP mode dom 0 (look mode dom mz g (bif mode then mkBits fm else mkBits tm) K k1) mz g e n z v xs)
              (Nat.beq ph2 1))
            true
            (nodeOC mode dom lb H2 (look1 mode dom mz g K (bif mode then mkBits fm else mkBits tm) K k1) mz g e n z v xs))
    true (Nat.ble n 1)) = false at htc
  rw [st_eq, lenW_eq, bR] at htc
  cases h0 : Nat.ble v.length 1 with
  | true => rw [h0] at htc; simp at htc
  | false =>
    rw [h0, Bool.cond_false] at htc
    have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
    have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
      hmin.1.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
    have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
      Xctx.hdom ▸ hs.aux w hw
    rw [Xctx.hdom] at htc
    obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
    rw [hxs] at htc
    obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hmin hk
    have hy := (hFy _).symm.trans htc
    simp only [st_eq] at hy
    obtain ⟨h1, h2⟩ := or_false' hy
    rw [← Xctx.hdom] at h1 h2
    refine ⟨xs, y, hlen, hmap, hxok, hyk, h1, fun hph => ?_⟩
    rw [bR, hph, Bool.cond_true] at h2; exact h2

lemma topC_sound {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ MAXR) (hR15 : MAXR ≤ 15)
    (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hM : mFull M = true)
    (h : ∀ p ∈ M, topC mode dom mz g K p.1 p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) z v = false)
    (hs : StOk mode dom mz P tm K z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hallR : ∀ x ∈ S, R x ≠ 0)
    {k' : ℕ} (hk : k' ≤ K) (hl : Live Z0 mz tm k' S)
    (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have hRle15 : ∀ x, R x ≤ 15 := fun x => le_trans (hRle x) hR15
  simp only [mFull, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hM
  have hM_ph2 : ∀ k1 ∈ allKeys, ∃ p ∈ M, hb p.1 k1 = true ∧ Nat.beq p.2.2 1 = true := by
    intro k1 hk1
    rcases hM k1 hk1 with ⟨p, hpM, ⟨h1, _⟩, h3⟩ | ⟨⟨p, hpM, h1, h2⟩, _⟩
    · exact ⟨p, hpM, h1, h3⟩
    · exact ⟨p, hpM, h1, h2⟩
  have hM_k2 : ∀ k1 ∈ allKeys, ∀ k2 ∈ allKeys, k1 < k2 → ∃ p ∈ M, hb p.1 k1 = true ∧ hb p.2.1 k2 = true := by
    intro k1 hk1 k2 hk2 hlt
    rcases hM k1 hk1 with ⟨p, hpM, ⟨h1, h2⟩, _⟩ | ⟨_, h2⟩
    · exact ⟨p, hpM, h1, by rw [Nat.eq_of_beq_eq_true h2]; exact hb_FF k2 hk2⟩
    · rcases h2 k2 hk2 with hble | ⟨p, hpM, h1, h3⟩
      · have := Nat.le_of_ble_eq_true hble; omega
      · exact ⟨p, hpM, h1, h3⟩
  have hmin : Min Z0 mz tm k' S := ⟨hl, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
  have un : ∀ p ∈ M, ∃ xs y, 2 ≤ v.length ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧
      (y = 0 ∨ (y = 1 ∧ v.length = K ∧ NK Z0 mz tm k' S)) ∧
      nodeOC mode dom 0 p.1 (topC2 mode dom mz g K p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) (K - 1)) mz g (K - y) v.length z v xs = false := by
    intro p hp
    have hp' := h p hp
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ K) n xs fun y =>
          st (Nat.sub K 1) fun k1 => st (Nat.sub K y) fun e =>
            nodeOC mode dom 0 p.1 (topC2 mode dom mz g K p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) k1) mz g e n z v xs)
      true (Nat.ble n 1)) = false at hp'
    rw [st_eq, lenW_eq, bR] at hp'
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at hp'; simp at hp'
    | false =>
      rw [h0, Bool.cond_false] at hp'
      have hlen : 2 ≤ v.length := by by_contra hc'; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hcov : ∀ t f, TF tm fm t f → ∃ w ∈ S, Sep w t f := fun t f htf =>
        hl.cov htf.1 (fm_testBit_false Xctx.htm (Xctx.hfm ▸ htf.2))
      have haux' : ∀ w ∈ v, w.aux = auxOf mode (bif mode then tm else fm) w.tt := fun w hw =>
        Xctx.hdom ▸ hs.aux w hw
      rw [Xctx.hdom] at hp'
      obtain ⟨xs, hxs, hmap, hxok⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at hp'
      obtain ⟨y, hFy, hyk⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hmin hk
      have hy := (hFy _).symm.trans hp'
      simp only [st_eq] at hy
      rw [← Xctx.hdom] at hy
      exact ⟨xs, y, hlen, hmap, hxok, hyk, hy⟩
  rcases front_ord hRle15 hRinj (LiveL.ofZ0 (R := R) hl) hmW with hlR | ⟨k0, d1, a1, b1, S1, rfl, ha1, hb1, _, hbi1, hl1⟩
  · cases hlR with
    | stop =>
      have hk_in : gkey 1 2 false ∈ allKeys := gkey_mem_allKeys (by omega) (by decide) (by omega) (by decide) (by omega)
      obtain ⟨p0, hp0, _, _⟩ := hM_ph2 _ hk_in
      obtain ⟨_, _, hlen, _, _, _, _⟩ := un p0 hp0
      have h1 : ({tm} : Finset ℕ).card = 1 := by simp
      have := hs.rep.card; omega
    | @bi k0 d a b U _ hal _ =>
      rcases hal with ha0 | hb0
      · exact hallR a (by simp) ha0
      · exact hallR b (by simp) hb0
  · obtain ⟨K, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    have hne1 : R a1 ≠ R b1 := fun e => hbi1.1 (hRinj a1 b1 ha1 e)
    have hk1_mem : gkey (R a1) (R b1) d1 ∈ allKeys :=
      gkey_mem_allKeys (by omega) (hRle a1) (by omega) (hRle b1) hne1
    have hfr1 : R (op d1 a1 b1) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
      have hx' := hbi1.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
    have hmW1 := hmW_step hbi1 hmW
    have hmin1 : Min Z0 mz tm k0 S1 := ⟨hl1.toZ0, fun q hq hs' => hmW1 q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
    have step1 : ∀ p ∈ M, hb p.1 (gkey (R a1) (R b1) d1) = true →
        ∃ z1 r1, topC2 mode dom mz g (K + 1) p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1 = false ∧
          StOk mode dom mz P tm K z1 r1 S1 ∧ ∀ w ∈ r1, w.r = R w.tt := by
      intro p hp hhb1
      obtain ⟨xs, y, _, hmap, hxok, hyk, hnode⟩ := un p hp
      have hSe := NK.sizeB hs.rep.card hmin hk hbi1 hl1.toZ0 hyk
      obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nodeOC_bi Xctx hs hmin (by omega) rfl hmap hxok hSe hbi1 hl1.toZ0 hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
      refine ⟨z1, r1, hf1, hst1, fun w hw => ?_⟩
      rcases hmem1 w hw with ⟨e1, e2⟩ | h'
      · rw [e1, e2, hfr1]
      · exact hcod w h'
    rcases front_ord hRle15 hRinj hl1 hmW1 with hlR1 | ⟨k1, d2, a2, b2, S2, rfl, ha2, hb2, hlb2, hbi2, hl2⟩
    · obtain ⟨p, hpM, hhb1, hph2⟩ := hM_ph2 _ hk1_mem
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
      obtain ⟨xs1, y1, hlen1, hmap1, hxok1, hyk1, _, hnp1⟩ := topC2_unpack Xctx htc2 hst1 (by omega) hmin1
      exact live_nodeP_false Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) hlR1 hmW1 hyk1 (hnp1 hph2)
    · have hne2 : R a2 ≠ R b2 := fun e => hbi2.1 (hRinj a2 b2 ha2 e)
      have hk2_mem : gkey (R a2) (R b2) d2 ∈ allKeys :=
        gkey_mem_allKeys (by omega) (hRle a2) (by omega) (hRle b2) hne2
      obtain ⟨p, hpM, hhb1, hhb2⟩ := hM_k2 _ hk1_mem _ hk2_mem (by omega)
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
      obtain ⟨xs1, y1, _, hmap1, hxok1, hyk1, hnode2, _⟩ := topC2_unpack Xctx htc2 hst1 (by omega) hmin1
      obtain ⟨K', rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      have hSe2 := NK.sizeB hst1.rep.card hmin1 (by omega) hbi2 hl2.toZ0 hyk1
      obtain ⟨z2, r2, hf2, hst2, hmem2⟩ := nodeOC_bi Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hSe2 hbi2 hl2.toZ0 hcod1 ha2 hb2 hlb2 hhb2 hnode2
      have hfr2 : R (op d2 a2 b2) = 0 := by
        by_contra hne
        refine hmW1 k1 (by omega) (hl2.toZ0.sol.mono le_rfl fun x hx => ?_)
        have hx' := hbi2.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
      have hcod2 : ∀ w ∈ r2, w.r = R w.tt := fun w hw => by
        rcases hmem2 w hw with ⟨e1, e2⟩ | h'
        · rw [e1, e2, hfr2]
        · exact hcod1 w h'
      exact look1_sound Xctx hRle15 hRinj (K' + 2) K' (gkey (R a2) (R b2) d2 + 1) z2 r2 S2 hf2 hst2 hcod2 k1 (by omega) (by omega) hl2 (hmW_step hbi2 hmW1)

end SoundSearch

lemma anySub_false {g K : ℕ} {P : List ℕ} (hg : g = pk P.length (fun _ => 32)) :
    ∀ (v : List W) (n : ℕ) (b : ℕ → ℕ) (acc : List W) (h : ℕ → List W → Bool),
    (∀ w ∈ v, WOk P w) → (∀ j < P.length, b j ≤ 31) →
    anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false →
    ∀ r : List W, r.Sublist v → 2 ≤ n + r.length → n + r.length ≤ K + 1 →
    (∀ j < P.length, cnt acc j + cnt r j ≤ b j) →
    h (pk P.length (fun j => 32 + b j - (cnt acc j + cnt r j))) r = false := by
  intro v
  induction v with
  | nil =>
    intro n b acc h _ _ hh r hr h2 _ _
    rcases List.sublist_nil.1 hr with rfl
    change (Bool.rec (motive := fun _ => Bool) false (h (pk P.length (fun j => 32 + b j - cnt acc j)) []) (Nat.ble 2 n)) = false at hh
    rw [bR, Nat.ble_eq_true_of_le (by simpa using h2), Bool.cond_true] at hh
    simpa [cnt] using hh
  | cons w v ih =>
    intro n b acc h hwok hb hh r hr h2 hK hcnt
    have hww := hwok w (by simp)
    have hvw : ∀ u ∈ v, WOk P u := fun u hu => hwok u (by simp [hu])
    change (Bool.rec (motive := fun _ => Bool)
      (anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h)
      (st (Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) w.c) fun z' =>
        Bool.rec (motive := fun _ => Bool)
          (anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h)
          (Bool.rec (motive := fun _ => Bool)
            (anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h)
            true
            (anySub g K v (Nat.succ n) z' (fun z0 r => h z0 (w :: r))))
          (Nat.beq (Nat.land z' g) g))
      (Nat.ble (Nat.succ n) (Nat.succ K))) = false at hh
    rw [bR] at hh
    cases hr with
    | cons _ hr' =>
      have hskip : anySub g K v n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false := by
        cases hble : Nat.ble (Nat.succ n) (Nat.succ K)
        · rw [hble, Bool.cond_false] at hh; exact hh
        · rw [hble, Bool.cond_true, st_eq, bR] at hh
          cases hgd : Nat.beq (Nat.land _ g) g
          · rw [hgd, Bool.cond_false] at hh; exact hh
          · rw [hgd, Bool.cond_true, bR] at hh
            revert hh; cases anySub g K v (Nat.succ n) _ _ <;> simp
      exact ih n b acc h hvw hb hskip r hr' h2 hK hcnt
    | cons_cons _ hr' =>
      rename_i r'
      have hn1 : Nat.ble (Nat.succ n) (Nat.succ K) = true := Nat.ble_eq_true_of_le (by simp at hK; omega)
      rw [hn1, Bool.cond_true, st_eq, bR] at hh
      have hsub_z : Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) w.c =
          pk P.length (fun j => 32 + b j - cnt (w :: acc) j) := by
        change pk P.length (fun j => 32 + b j - cnt acc j) - w.c = _
        rw [fl_pk hww, pk_sub]
        · refine pk_congr fun j hj => ?_
          have hc := hcnt j hj; simp only [cnt_cons] at hc ⊢; omega
        · intro j hj; have hc := hcnt j hj; simp only [cnt_cons] at hc; omega
      have hgd : Nat.beq (Nat.land (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) g) g = true := by
        change (pk P.length (fun j => 32 + b j - cnt (w :: acc) j) &&& g == g) = true
        rw [beq_iff_eq, hg, pk_guard_eq (fun j hj => by have := hb j hj; omega)]
        intro j hj; have hc := hcnt j hj; simp only [cnt_cons] at hc ⊢; omega
      rw [hsub_z, hgd, Bool.cond_true, bR] at hh
      have hrec : anySub g K v (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) (fun z0 r0 => h z0 (w :: r0)) = false := by
        revert hh; cases anySub g K v (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) (fun z0 r0 => h z0 (w :: r0)) <;> simp
      have hres := ih (n + 1) b (w :: acc) (fun z0 r0 => h z0 (w :: r0)) hvw hb hrec r' hr' (by simp at h2; omega) (by simp at hK; omega)
        (fun j hj => by have hc := hcnt j hj; simp only [cnt_cons] at hc ⊢; omega)
      have heq : pk P.length (fun j => 32 + b j - (cnt (w :: acc) j + cnt r' j)) =
          pk P.length (fun j => 32 + b j - (cnt acc j + cnt (w :: r') j)) :=
        pk_congr fun j _ => by simp only [cnt_cons]; omega
      rw [heq] at hres; exact hres

lemma rIdxAux_bound (L : List ℕ) (m s k : ℕ) : rIdxAux L m s k = 0 ∨ (k ≤ rIdxAux L m s k ∧ rIdxAux L m s k < k + L.length) := by
  induction L generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩

lemma rIdxAux_inj (L : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux L m s k ≠ 0 → rIdxAux L m s k = rIdxAux L m s' k → s = s' := by
  induction L with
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

lemma rIdxAux_pos (L : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ L, w &&& m = s) → rIdxAux L m s k ≠ 0 := by
  induction L with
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

lemma rIdxAux_mem (L : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux L m s k ≠ 0 → ∃ w ∈ L, w &&& m = s := by
  induction L with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩

lemma rIdx_le (m s : ℕ) : rIdx m s ≤ MAXR := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = MAXR := rfl
    change rIdx m s < 1 + rawP.length at h; omega

lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he

lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩

lemma mkW_ok (mode : Bool) (dom : ℕ) (P : List ℕ) (mz s : ℕ) : WOk P (mkW mode dom P mz s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd; obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (6 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 6 * j / 6 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢; cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)

lemma addS_cons (o w : W) (t : List W) :
    addS o (w :: t) = bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then w :: t else o :: w :: t) else w :: addS o t := by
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

lemma avl_spec (mode : Bool) (dom : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) :
    Srt (avl mode dom P m L) ∧ (∀ w ∈ avl mode dom P m L, ∃ x ∈ L, w = mkW mode dom P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl mode dom P m L, w.tt = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl mode dom P m (y :: L) =
        bif Nat.beq (Nat.land y m) 0 then avl mode dom P m L
        else bif Nat.beq (Nat.land y m) m then avl mode dom P m L
        else addS (mkW mode dom P m (Nat.land y m)) (avl mode dom P m L) := by
      change Bool.rec (motive := fun _ => List W)
        (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom P m (Nat.land y m)) (avl mode dom P m L)) (avl mode dom P m L) (Nat.beq (Nat.land y m) m))
        (avl mode dom P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl mode dom P m L, ∃ x ∈ y :: L, w = mkW mode dom P m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e'⟩ := i2 w hw; exact ⟨x, by simp [hx], e'⟩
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
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW mode dom P m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e'⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e'⟩

lemma anyHit_false {L : List ℕ} {mz tm : ℕ} (h : anyHit L mz tm = false) : ∀ w ∈ L, w &&& mz ≠ tm := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (Bool.rec (motive := fun _ => Bool) (anyHit t mz tm) true (Nat.beq (Nat.land a mz) tm)) = false at h
    rw [bR] at h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · intro he; rw [nl, he, Nat.beq_refl] at h; simp at h
    · refine ih ?_ w hw
      revert h; cases Nat.beq (Nat.land a mz) tm <;> simp

lemma anyHit_true {L : List ℕ} {mz tm : ℕ} (h : anyHit L mz tm = true) : ∃ w ∈ L, w &&& mz = tm := by
  induction L with
  | nil => simp [anyHit] at h
  | cons a t ih =>
    change (Bool.rec (motive := fun _ => Bool) (anyHit t mz tm) true (Nat.beq (Nat.land a mz) tm)) = true at h
    rw [bR] at h
    cases ha : Nat.beq (Nat.land a mz) tm
    · rw [ha, Bool.cond_false] at h; obtain ⟨w, hw, he⟩ := ih h; exact ⟨w, by simp [hw], he⟩
    · exact ⟨a, by simp, Nat.eq_of_beq_eq_true ha⟩

def WZ (m : ℕ) : Set ℕ := (fun w => w &&& m) '' {w | w ∈ rawP}

def Imp (m L : ℕ) : Prop :=
  T &&& m ≠ 0 ∧ T &&& m ≠ m ∧ ∀ q < L, ¬ Sol Z0 m (T &&& m) q (C m (WZ m))

lemma Sol.project {m n tg q : ℕ} {S : Set ℕ} (hnm : n &&& m = n) (h : Sol Z0 m tg q (C m S)) :
    Sol Z0 n (tg &&& n) q (C n ((fun x => x &&& n) '' S)) := by
  have sub_C_img : ∀ {A : Set ℕ} {x : ℕ}, x ∈ C m A → x &&& n ∈ C n ((fun y => y &&& n) '' A) := by
    intro A x hx
    rcases hx with hx | (rfl | rfl)
    · exact Or.inl ⟨x, hx, rfl⟩
    · simp [C]
    · rw [Nat.and_comm, hnm]; simp [C]
  have aux : ∀ {q : ℕ} {U : Set ℕ}, Sol Z0 m tg q U → Sol Z0 n (tg &&& n) q ((fun x => x &&& n) '' U) := by
    intro q U hs
    induction hs with
    | done h => exact .done ⟨tg, h, rfl⟩
    | @bi q U d a b ha hb _ _ ih =>
      refine .bi (d := d) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) (ih.mono le_rfl ?_)
      rintro y ⟨x, hx, rfl⟩
      rcases Set.mem_insert_iff.1 hx with rfl | hx
      · dsimp only; rw [and_op]; exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩
  exact (aux h).mono le_rfl (by rintro y ⟨x, hx, rfl⟩; exact sub_C_img hx)

lemma imp_inherit {m m' L : ℕ} (hm' : m' &&& m = m') (h0 : T &&& m ≠ 0) (h1 : T &&& m ≠ m) (hi : Imp m' L) : Imp m L := by
  refine ⟨h0, h1, fun q hq hs => ?_⟩
  have hp := hs.project hm'
  have hT : (T &&& m) &&& m' = T &&& m' := by rw [Nat.and_assoc, Nat.and_comm m m', hm']
  have hW : (fun x => x &&& m') '' WZ m = WZ m' := by
    ext y; simp only [Set.mem_image, WZ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by rw [Nat.and_assoc, Nat.and_comm m m', hm']⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w &&& m, ⟨w, hw, rfl⟩, by rw [Nat.and_assoc, Nat.and_comm m m', hm']⟩
  rw [hT, hW] at hp
  exact hi.2.2 q hq hp

theorem imp_of_chk {Q : List (ℕ × ℕ)} {mz K : ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hmz : mz < 2 ^ NCELLS) (hK31 : K ≤ 31)
    (hQsub : ∀ e ∈ Q, e.1 &&& mz = e.1)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hM : mFull M = true)
    (hchk : ∀ p ∈ M, chk Q mz K p.1 p.2.1 p.2.2 = false) :
    Imp mz (K + 1) := by
  have hk_in : gkey 1 2 false ∈ allKeys := gkey_mem_allKeys (by omega) (by decide) (by omega) (by decide) (by omega)
  have hM' := hM
  simp only [mFull, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true] at hM'
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ M := by
    rcases hM' _ hk_in with ⟨p, hp, _⟩ | ⟨⟨p, hp, _⟩, _⟩; exacts [⟨p, hp⟩, ⟨p, hp⟩]
  set tm := T &&& mz
  set fm := mz ^^^ tm
  have hchk0 := hchk p0 hp0
  unfold chk at hchk0
  simp only [bR] at hchk0
  have hT0 : tm ≠ 0 := by
    intro e; change T &&& mz = 0 at e; rw [nl, e, Nat.beq_refl] at hchk0; simp at hchk0
  have hT1 : tm ≠ mz := by
    intro e; change T &&& mz = mz at e
    have hb0 : Nat.beq (T &&& mz) 0 = false := beq_f hT0
    rw [nl, hb0, Bool.cond_false, e, Nat.beq_refl] at hchk0; simp at hchk0
  have hraw : ∀ w ∈ rawP, w &&& mz ≠ tm := by
    have hb0 : Nat.beq (T &&& mz) 0 = false := beq_f hT0
    have hb1 : Nat.beq (T &&& mz) mz = false := beq_f hT1
    rw [nl, hb0, hb1, Bool.cond_false, Bool.cond_false] at hchk0
    refine anyHit_false ?_
    revert hchk0; cases anyHit rawP mz (T &&& mz) <;> simp
  refine ⟨hT0, hT1, fun q hq hsol => ?_⟩
  obtain ⟨k', hk', S, hSsub, hl⟩ := hsol.live
  have hk'K : k' ≤ K := by omega
  classical
  have hex0 : ∃ r, Sol Z0 mz tm r (C mz (WZ mz)) := ⟨k', hl.sol.mono le_rfl hSsub⟩
  obtain ⟨k0, hk0_le, hk0_sol, hk0_min⟩ : ∃ k0 ≤ K, Sol Z0 mz tm k0 (C mz (WZ mz)) ∧ ∀ r < k0, ¬ Sol Z0 mz tm r (C mz (WZ mz)) :=
    ⟨Nat.find hex0, le_trans (Nat.find_min' hex0 (hl.sol.mono le_rfl hSsub)) hk'K, Nat.find_spec hex0, fun r hr => Nat.find_min hex0 hr⟩
  obtain ⟨k1, hk1, S0, hS0sub, hl0⟩ := hk0_sol.live
  have hk1_eq : k0 = k1 := by
    by_contra hne
    exact hk0_min k1 (by omega) (hl0.sol.mono le_rfl hS0sub)
  rcases hk1_eq with rfl
  have hS0_min : ∀ r < k0, ¬ Sol Z0 mz tm r (C mz S0) := fun r hr hs' =>
    hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx); exact hS0sub hx; exact Or.inr hx))
  have hS0_sub_mz : ∀ x ∈ S0, x &&& mz = x := by
    intro x hx
    rcases hS0sub hx with ⟨w, _, rfl⟩ | (rfl | rfl)
    · rw [Nat.and_assoc, Nat.and_self]
    · simp
    · rw [Nat.and_self]
  have hT_mz : tm &&& mz = tm := by change (T &&& mz) &&& mz = T &&& mz; rw [Nat.and_assoc, Nat.and_self]
  have hprop := (Min.proper hT_mz hT0 hT1 hS0_sub_mz ⟨hl0, hS0_min⟩)
  have hS0_WZ : (S0 : Set ℕ) ⊆ WZ mz := by
    intro x hx
    rcases hS0sub hx with hw | (rfl | rfl)
    · exact hw
    · exact absurd hx hprop.1
    · exact absurd hx hprop.2
  have hS0_card2 : 2 ≤ S0.card := by
    by_contra hc
    have hpos : 0 < S0.card := by cases hl0 <;> simp
    have hcard1 : S0.card = 1 := by omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.1 hcard1
    have hsol0 : Sol Z0 mz tm 0 (C mz (WZ mz)) := by
      cases hl0 with
      | stop => exact .done (sub_C _ _ (hS0_WZ (by simp)))
      | @bi k2 d a b U hab _ _ =>
        have ha : a ∈ ({x} : Finset ℕ) := by rw [← hx_eq]; simp
        have hb : b ∈ ({x} : Finset ℕ) := by rw [← hx_eq]; simp
        simp at ha hb; exact absurd (ha.trans hb.symm) hab
    have hk0_zero : k0 = 0 := by by_contra hne; exact hk0_min 0 (by omega) hsol0
    subst hk0_zero
    cases hl0 with
    | stop =>
      obtain ⟨w, hw, he⟩ := hS0_WZ (by simp : tm ∈ ({tm} : Finset ℕ))
      exact hraw w hw he

  set mode := Nat.blt (mkBits fm).length (mkBits tm).length
  set dom := bif mode then tm else fm
  set P := Q.map Prod.fst
  set g := pL (Q.map fun _ => 32)
  set v := avl mode dom P mz rawP
  have hXctx : Ctx mode dom mz tm fm g P := by
    refine ⟨hmz, rfl, rfl, rfl, hT0, hT1, ?_, ?_⟩
    · intro j hj
      rw [List.length_map] at hj
      have hget : P.getD j 0 = (Q[j]).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
      rw [hget]
      have hmem : Q[j] ∈ Q := List.getElem_mem hj
      have hsub := hQsub _ hmem
      have himp := hQimp _ hmem
      have hTeq : tm &&& (Q[j]).1 = T &&& (Q[j]).1 := by
        change (T &&& mz) &&& (Q[j]).1 = _; rw [Nat.and_assoc, Nat.and_comm mz, hsub]
      rw [hTeq]; exact ⟨hsub, himp.1, himp.2.1⟩
    · change pL (Q.map fun _ => 32) = _
      rw [pL_pk, List.length_map, List.length_map]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  obtain ⟨hv_srt, hv_mem, hv_cov⟩ := avl_spec mode dom P mz rawP
  have hv_nd : (v.map W.tt).Nodup := by
    change (v.map W.tt).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact hv_srt.imp fun h => ne_of_gt h
  let r := v.filter (fun w => decide (w.tt ∈ S0))
  have hr_sub : r.Sublist v := List.filter_sublist
  have hr_rep : Rep r S0 := by
    refine ⟨hv_nd.sublist (hr_sub.map _), Finset.ext fun x => ?_⟩
    simp only [r, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hS⟩, rfl⟩; exact hS
    · intro hx
      obtain ⟨w0, hw0, rfl⟩ := hS0_WZ hx
      have h0 : w0 &&& mz ≠ 0 := fun e => hprop.1 (e ▸ hx)
      have h1 : w0 &&& mz ≠ mz := fun e => hprop.2 (e ▸ hx)
      obtain ⟨w, hwv, htt⟩ := hv_cov w0 hw0 h0 h1
      exact ⟨w, ⟨hwv, htt.symm ▸ hx⟩, htt⟩
  let b : ℕ → ℕ := fun j => K - (Q.getD j (0, 0)).2
  have hb31 : ∀ j < P.length, b j ≤ 31 := fun j _ => by simp only [b]; omega
  have hcl : Cl P tm K b S0 := by
    intro j hj q hq hsol'
    rw [List.length_map] at hj
    have hgetP : P.getD j 0 = (Q[j]).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hgetQ : (Q.getD j (0, 0)).2 = (Q[j]).2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hgetP] at hsol'
    simp only [b, hgetQ] at hq
    have hmem : Q[j] ∈ Q := List.getElem_mem hj
    have hsub := hQsub _ hmem
    have himp := hQimp _ hmem
    have hTeq : tm &&& (Q[j]).1 = T &&& (Q[j]).1 := by
      change (T &&& mz) &&& (Q[j]).1 = _; rw [Nat.and_assoc, Nat.and_comm mz, hsub]
    have hIm_sub : Im (Q[j]).1 S0 ⊆ WZ (Q[j]).1 := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hS0_WZ hx
      exact ⟨w, hw, by dsimp only; rw [Nat.and_assoc, Nat.and_comm mz, hsub]⟩
    rw [hTeq] at hsol'
    exact himp.2.2 q (by omega) (hsol'.mono le_rfl (C_mono hIm_sub))
  have hv_wok : ∀ w ∈ v, WOk P w := fun w hw => by
    obtain ⟨x, _, rfl⟩ := hv_mem w hw; exact mkW_ok mode dom P mz (x &&& mz)
  have hr_cnt : ∀ j < P.length, cnt r j ≤ b j :=
    cnt_le hXctx hr_rep (fun w hw => hv_wok w (hr_sub.subset hw)) hcl ⟨hl0, hS0_min⟩ hk0_le
  have hr_len : r.length = S0.card := hr_rep.card.symm
  have hr_st : StOk mode dom mz P tm K (pk P.length (fun j => 32 + b j - cnt r j)) r S0 := by
    refine ⟨hr_rep, fun w hw => ?_, fun w hw => ?_, fun w hw => hv_wok w (hr_sub.subset hw), b, hb31, hcl, rfl⟩
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); change (x &&& mz) &&& mz = x &&& mz; rw [Nat.and_assoc, Nat.and_self]
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
  have hr_cod : ∀ w ∈ r, w.r = rIdx mz w.tt := fun w hw => by
    obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
  have hallR : ∀ x ∈ S0, rIdx mz x ≠ 0 := fun x hx =>
    (rIdx_iff mz x).2 (hS0_WZ hx)
  have hmW : ∀ r' < k0, ¬ Sol Z0 mz tm r' (C mz ({x | rIdx mz x ≠ 0} ∪ (S0 : Set ℕ))) := by
    intro r' hr' hs'
    refine hk0_min r' hr' (hs'.mono le_rfl (C_mono ?_))
    rintro x (hx | hx)
    · exact (rIdx_iff mz x).1 hx
    · exact hS0_WZ hx
  have hB_eq : pL (Q.map fun e => 32 + (K - e.2)) = pk P.length (fun j => 32 + b j - cnt [] j) := by
    rw [pL_pk, List.length_map, List.length_map]
    refine pk_congr fun j hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    simp only [b, cnt, List.map_nil, List.sum_nil, Nat.sub_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have htop : ∀ p ∈ M, topC mode dom mz g K p.1 p.2.1 p.2.2 (bif mode then mkBits fm else mkBits tm) (pk P.length (fun j => 32 + b j - cnt r j)) r = false := by
    intro p hp
    have hc := hchk p hp
    unfold chk at hc
    have hb0 : Nat.beq tm 0 = false := beq_f hT0
    have hb1 : Nat.beq tm mz = false := beq_f hT1
    have hhit : anyHit rawP mz tm = false := by
      cases h' : anyHit rawP mz tm
      · rfl
      · exfalso; obtain ⟨w, hw, he⟩ := anyHit_true h'; exact hraw w hw he
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (frcW v fun v => frcL (bif mode then mkBits fm else mkBits tm) fun bits =>
            st dom fun dom => st mz fun mz => st g fun g => st (pL (Q.map fun e => 32 + (K - e.2))) fun B =>
              anySub g K v 0 B (fun z acc => topC mode dom mz g K p.1 p.2.1 p.2.2 bits z acc))
          true (anyHit rawP mz tm))
        true (Nat.beq tm mz))
      true (Nat.beq tm 0) = false at hc
    rw [bR, bR, bR, hb0, hb1, hhit, Bool.cond_false, Bool.cond_false, Bool.cond_false,
        frcW_eq, frcL_eq, st_eq, st_eq, st_eq, st_eq, hB_eq] at hc
    have hsz := Min.size ⟨hl0, hS0_min⟩
    have hres := anySub_false hXctx.hg v 0 b [] _ hv_wok hb31 hc r hr_sub (by omega) (by omega) (fun j hj => by simpa [cnt] using hr_cnt j hj)
    simpa [cnt] using hres
  exact topC_sound hXctx (rIdx_le mz) (by decide) (rIdx_inj mz) hM htop hr_st hr_cod hallR hk0_le hl0 hmW

end Soundness

section Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bit (k : ℕ) (z : ℕ) : Bool := z.testBit k

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma read_bit (w : List ℕ) (i k : ℕ) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List ℕ) (g : Gate) : ℕ := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) FULL
  | .or  => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _    => 0

lemma full_testBit (k : ℕ) (hk : k < NCELLS) : FULL.testBit k = true := by
  have h : ∀ j : Fin NCELLS, FULL.testBit j.val = true := by decide
  exact h ⟨k, hk⟩

lemma full_ge_zero (k : ℕ) (hk : NCELLS ≤ k) : FULL.testBit k = false := by
  have hlt : FULL < 2 ^ NCELLS := by decide
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))

lemma action_sub (w : List ℕ) (g : Gate) (hg : legal g) (hw : ∀ u ∈ w, u &&& FULL = u) :
    action w g &&& FULL = action w g := by
  have hget : ∀ i, w.getD i 0 &&& FULL = w.getD i 0 := fun i => by
    by_cases h : i < w.length
    · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons, Nat.or_zero, Nat.zero_and, Nat.and_self]
  · rw [hget i, hget i]
  · exact hget i
  · apply Nat.eq_of_testBit_eq; intro k
    have hi := congrArg (fun n => n.testBit k) (hget i)
    have hj := congrArg (fun n => n.testBit k) (hget j)
    simp only [Nat.testBit_and] at hi hj ⊢; cases FULL.testBit k <;> simp_all
  · exact (and_op true (w.getD i 0) (w.getD j 0) FULL).trans (by rw [hget i, hget j]; rfl)

lemma action_spec (w : List ℕ) (g : Gate) (hg : legal g) (k : ℕ) (hk : k < NCELLS) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, full_testBit k hk]

lemma compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g) (hTsub : T &&& FULL = T)
    (w : List ℕ) (S : Set ℕ) (h0 : 0 ∈ S) (hF : FULL ∈ S)
    (hw : ∀ u ∈ w, u ∈ S ∧ u &&& FULL = u)
    (he : ∀ k < NCELLS, (gs.foldl step (w.map (bit k))).getD out false = T.testBit k) :
    Sol Z0 FULL T gs.length S := by
  induction gs generalizing w S with
  | nil =>
    have hv : w.getD out 0 = T := by
      have hout_sub : w.getD out 0 &&& FULL = w.getD out 0 := by
        by_cases h : out < w.length
        · exact (hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])).2
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; simp
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < NCELLS
      · simpa only [List.foldl_nil, read_bit, bit] using he k hk
      · have h1 : (w.getD out 0).testBit k = false := by
          rw [← hout_sub, Nat.testBit_and, full_ge_zero k (by omega), Bool.and_false]
        have h2 : T.testBit k = false := by
          rw [← hTsub, Nat.testBit_and, full_ge_zero k (by omega), Bool.and_false]
        rw [h1, h2]
    refine .done ?_
    rw [← hv]
    by_cases h : out < w.length
    · exact (hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])).1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact h0
  | cons g gs ih =>
    let z := action w g
    have hgl := hg g (by simp)
    have hget : ∀ i, w.getD i 0 ∈ S ∧ w.getD i 0 &&& FULL = w.getD i 0 := fun i => by
      by_cases h : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact ⟨h0, by simp⟩
    have hz_sub : z &&& FULL = z := action_sub w g hgl (fun u hu => (hw u hu).2)
    have hnext : ∀ k < NCELLS, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = T.testBit k := fun k hk => by
      simpa only [List.foldl_cons, action_spec w g hgl k hk] using he k hk
    have cont : ∀ {S' : Set ℕ}, S ⊆ S' → z ∈ S' → Sol Z0 FULL T gs.length S' := fun {S'} hsub hz' =>
      ih (fun t ht => hg t (by simp [ht])) (w ++ [z]) S' (hsub h0) (hsub hF) (fun u hu => by
        rcases List.mem_append.1 hu with hu | hu
        · exact ⟨hsub (hw u hu).1, (hw u hu).2⟩
        · rw [List.mem_singleton.1 hu]; exact ⟨hz', hz_sub⟩) hnext
    obtain ⟨opg, args⟩ := g; obtain ⟨hop, cap⟩ := hgl
    change opg = .and ∨ opg = .or at hop; change args.length ≤ 2 at cap
    rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
    · rcases hop with rfl | rfl
      · exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl
      · exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl
    · rcases hop with rfl | rfl
      · have hz_eq : z = w.getD i 0 := by
          change w.getD i 0 &&& FULL = w.getD i 0; exact (hget i).2
        exact (cont subset_rfl (hz_eq ▸ (hget i).1)).mono (Nat.le_succ _) subset_rfl
      · have hz_eq : z = w.getD i 0 := by
          change w.getD i 0 ||| 0 = w.getD i 0; simp
        exact (cont subset_rfl (hz_eq ▸ (hget i).1)).mono (Nat.le_succ _) subset_rfl
    · rcases hop with rfl | rfl
      · have hz_eq : z = op false (w.getD i 0) (w.getD j 0) := by
          change w.getD i 0 &&& (w.getD j 0 &&& FULL) = w.getD i 0 &&& w.getD j 0; rw [(hget j).2]
        exact .bi (d := false) (hget i).1 (hget j).1 (al0 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq]; simp))
      · have hz_eq : z = op true (w.getD i 0) (w.getD j 0) := by
          simp [z, action, op]
        exact .bi (d := true) (hget i).1 (hget j).1 (al0 _ _ _) (cont (Set.subset_insert _ _) (by rw [hz_eq]; simp))

lemma sample_inputs : ∀ (u : Fin NR) (v : Fin NC),
    rawP.map (bit (NC * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by decide

lemma rawP_sub : ∀ w ∈ rawP, w &&& FULL = w := by decide

lemma T_sub : T &&& FULL = T := by decide

theorem no_rep (s : ℕ) (hi : Imp FULL (s + 1)) :
    ¬ (∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      PEqualNP.Represents.Represents (fun (u : Fin NR) (v : Fin NC) => T.testBit (NC * u.val + v.val)) C) := by
  rintro ⟨Cir, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ Cir.gates, legal g := fun g hgm => by
    obtain ⟨hop, hlen⟩ := hmono g hgm; exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k < NCELLS, (Cir.gates.foldl step (rawP.map (bit k))).getD Cir.output false = T.testBit k := by
    intro k hk
    have hu : k / NC < NR := by unfold NR NC NCELLS at *; omega
    have hv : k % NC < NC := Nat.mod_lt k (by decide)
    have hidx : NC * (k / NC) + k % NC = k := by unfold NC at *; omega
    have h := hrep ⟨k / NC, hu⟩ ⟨k % NC, hv⟩
    rw [← sample_inputs ⟨k / NC, hu⟩ ⟨k % NC, hv⟩] at h
    dsimp only at h
    rw [hidx] at h
    exact h
  have hw : ∀ u ∈ rawP, u ∈ C FULL (WZ FULL) ∧ u &&& FULL = u := fun u hu =>
    ⟨Or.inl ⟨u, hu, rawP_sub u hu⟩, rawP_sub u hu⟩
  have hsol := compile Cir.gates Cir.output hg T_sub rawP (C FULL (WZ FULL)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw he
  have himp := hi.2.2 Cir.gates.length (by change Cir.gates.length ≤ s at hsize; omega)
  rw [T_sub] at himp
  exact himp hsol

end Bridge

def oneKey : List (Nat × Nat × Nat) := [(FF, FF, 1)]
theorem oneComplete : mFull oneKey = true := by decide +kernel

def q_0 : List (Nat × Nat) := []
def m_0 : List (Nat × Nat × Nat) := [(0x130000003c000000000000000ffc00003fff00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002c00000003c000003ff00000300000000000000000100000000000000003fc003f0000000000000, FF, 1), (0xfc0003fff0000003c000000ffff000000000, FF, 1), (0xf0003fc00000000000000000000, FF, 1)]
theorem mFull_0 : mFull m_0 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_0_s0 : chk q_0 0xb2cb0002c 4 0x130000003c000000000000000ffc00003fff00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_0_s1 : chk q_0 0xb2cb0002c 4 0x300000003c0000002c00000003c000003ff00000300000000000000000100000000000000003fc003f0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_0_s2 : chk q_0 0xb2cb0002c 4 0xfc0003fff0000003c000000ffff000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_0_s3 : chk q_0 0xb2cb0002c 4 0xf0003fc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_0 : Imp 0xb2cb0002c 5 :=
  imp_of_chk (Q := q_0) (M := m_0) (by decide) (by decide) (by decide)
    (by intro e h; cases h) mFull_0
    (by intro p h; simp only [m_0, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_0_s0; exact p_0_s1; exact p_0_s2; exact p_0_s3;)

def q_1 : List (Nat × Nat) := [(0xb2cb0002c, 5)]
def m_1 : List (Nat × Nat × Nat) := [(0x27fc00003e800000000000000000000002000000008000000000000, FF, 1), (0x40000000000000010000000017f00003fc000000000000000000000000000000000000, FF, 1), (0x300000003c0000003f0000003b000000000000000800000000000000000000000000000000000000000000000000000, FF, 1), (0xc000003ff0000000000000000000000010000000000000000040003c0000000000000, FF, 1), (0x7fbc00037800000000000, FF, 1), (0xfc00000200000000000000007ff000000000, FF, 1), (0x2000003fdff00000000000000000000000000, FF, 1), (0x3d800000000000000000000, FF, 1)]
theorem mFull_1 : mFull m_1 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s0 : chk q_1 0xb2cb00b2c 7 0x27fc00003e800000000000000000000002000000008000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s1 : chk q_1 0xb2cb00b2c 7 0x40000000000000010000000017f00003fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s2 : chk q_1 0xb2cb00b2c 7 0x300000003c0000003f0000003b000000000000000800000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s3 : chk q_1 0xb2cb00b2c 7 0xc000003ff0000000000000000000000010000000000000000040003c0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s4 : chk q_1 0xb2cb00b2c 7 0x7fbc00037800000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s5 : chk q_1 0xb2cb00b2c 7 0xfc00000200000000000000007ff000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s6 : chk q_1 0xb2cb00b2c 7 0x2000003fdff00000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s7 : chk q_1 0xb2cb00b2c 7 0x3d800000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_1 : Imp 0xb2cb00b2c 8 :=
  imp_of_chk (Q := q_1) (M := m_1) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_1, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl; exact p_0;) mFull_1
    (by intro p h; simp only [m_1, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_1_s0; exact p_1_s1; exact p_1_s2; exact p_1_s3; exact p_1_s4; exact p_1_s5; exact p_1_s6; exact p_1_s7;)

def q_2 : List (Nat × Nat) := [(0xb2cb0002c, 5)]
def m_2 : List (Nat × Nat × Nat) := [(0x100000001c000000000000000ffc00003fff00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000023c000003ff000003000000000000000001000000000000000002c003e0000000000000, FF, 1), (0x40003ff80000003fd00001fffe000000000, FF, 1), (0xf80000007f0003fc00000000001000000000, FF, 1)]
theorem mFull_2 : mFull m_2 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_2_s0 : chk q_2 0xb2cb2c02c 5 0x100000001c000000000000000ffc00003fff00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_2_s1 : chk q_2 0xb2cb2c02c 5 0x300000003c0000002f00000023c000003ff000003000000000000000001000000000000000002c003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_2_s2 : chk q_2 0xb2cb2c02c 5 0x40003ff80000003fd00001fffe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_2_s3 : chk q_2 0xb2cb2c02c 5 0xf80000007f0003fc00000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_2 : Imp 0xb2cb2c02c 6 :=
  imp_of_chk (Q := q_2) (M := m_2) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl; exact p_0;) mFull_2
    (by intro p h; simp only [m_2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_2_s0; exact p_2_s1; exact p_2_s2; exact p_2_s3;)

def q_3 : List (Nat × Nat) := [(0xb2cb00b2c, 8), (0xb2cb2c02c, 6)]
def m_3 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_3 : mFull m_3 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s0 : chk q_3 0xb2cb2cb2c 8 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s1 : chk q_3 0xb2cb2cb2c 8 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s2 : chk q_3 0xb2cb2cb2c 8 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s3 : chk q_3 0xb2cb2cb2c 8 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s4 : chk q_3 0xb2cb2cb2c 8 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s5 : chk q_3 0xb2cb2cb2c 8 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s6 : chk q_3 0xb2cb2cb2c 8 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s7 : chk q_3 0xb2cb2cb2c 8 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_3 : Imp 0xb2cb2cb2c 9 :=
  imp_of_chk (Q := q_3) (M := m_3) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_3, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_1; exact p_2;) mFull_3
    (by intro p h; simp only [m_3, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_3_s0; exact p_3_s1; exact p_3_s2; exact p_3_s3; exact p_3_s4; exact p_3_s5; exact p_3_s6; exact p_3_s7;)

def q_4 : List (Nat × Nat) := [(0xb2cb0002c, 5)]
def m_4 : List (Nat × Nat × Nat) := [(0x100000001c000000000000000ffc00003fff00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000023c000003ff000003000000000000000001000000000000000002c003e0000000000000, FF, 1), (0x40003ff80000003fd00001fffe000000000, FF, 1), (0xf80000007f0003fc00000000001000000000, FF, 1)]
theorem mFull_4 : mFull m_4 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_4_s0 : chk q_4 0xb6db4002d 5 0x100000001c000000000000000ffc00003fff00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_4_s1 : chk q_4 0xb6db4002d 5 0x300000003c0000002f00000023c000003ff000003000000000000000001000000000000000002c003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_4_s2 : chk q_4 0xb6db4002d 5 0x40003ff80000003fd00001fffe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_4_s3 : chk q_4 0xb6db4002d 5 0xf80000007f0003fc00000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_4 : Imp 0xb6db4002d 6 :=
  imp_of_chk (Q := q_4) (M := m_4) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_4, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl; exact p_0;) mFull_4
    (by intro p h; simp only [m_4, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_4_s0; exact p_4_s1; exact p_4_s2; exact p_4_s3;)

def q_5 : List (Nat × Nat) := [(0xb2cb00b2c, 8), (0xb6db4002d, 6)]
def m_5 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_5 : mFull m_5 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s0 : chk q_5 0xb6db40b6d 8 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s1 : chk q_5 0xb6db40b6d 8 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s2 : chk q_5 0xb6db40b6d 8 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s3 : chk q_5 0xb6db40b6d 8 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s4 : chk q_5 0xb6db40b6d 8 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s5 : chk q_5 0xb6db40b6d 8 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s6 : chk q_5 0xb6db40b6d 8 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s7 : chk q_5 0xb6db40b6d 8 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_5 : Imp 0xb6db40b6d 9 :=
  imp_of_chk (Q := q_5) (M := m_5) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_5, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_1; exact p_4;) mFull_5
    (by intro p h; simp only [m_5, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_5_s0; exact p_5_s1; exact p_5_s2; exact p_5_s3; exact p_5_s4; exact p_5_s5; exact p_5_s6; exact p_5_s7;)

def q_6 : List (Nat × Nat) := [(0xb2cb2c02c, 6), (0xb6db4002d, 6)]
def m_6 : List (Nat × Nat × Nat) := [(0x100000001c000000000000000ffc00003fff00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000023c000003ff000003000000000000000001000000000000000002c003e0000000000000, FF, 1), (0x40003ff80000003fd00001fffe000000000, FF, 1), (0xf80000007f0003fc00000000001000000000, FF, 1)]
theorem mFull_6 : mFull m_6 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_6_s0 : chk q_6 0xb6db6d02d 6 0x100000001c000000000000000ffc00003fff00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_6_s1 : chk q_6 0xb6db6d02d 6 0x300000003c0000002f00000023c000003ff000003000000000000000001000000000000000002c003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_6_s2 : chk q_6 0xb6db6d02d 6 0x40003ff80000003fd00001fffe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_6_s3 : chk q_6 0xb6db6d02d 6 0xf80000007f0003fc00000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_6 : Imp 0xb6db6d02d 7 :=
  imp_of_chk (Q := q_6) (M := m_6) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_6, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_2; exact p_4;) mFull_6
    (by intro p h; simp only [m_6, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_6_s0; exact p_6_s1; exact p_6_s2; exact p_6_s3;)

def q_7 : List (Nat × Nat) := [(0xb2cb2cb2c, 9), (0xb6db40b6d, 9), (0xb6db6d02d, 7)]
def m_7 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_7 : mFull m_7 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s0 : chk q_7 0xb6db6db6d 9 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s1 : chk q_7 0xb6db6db6d 9 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s2 : chk q_7 0xb6db6db6d 9 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s3 : chk q_7 0xb6db6db6d 9 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s4 : chk q_7 0xb6db6db6d 9 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s5 : chk q_7 0xb6db6db6d 9 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s6 : chk q_7 0xb6db6db6d 9 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s7 : chk q_7 0xb6db6db6d 9 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_7 : Imp 0xb6db6db6d 10 :=
  imp_of_chk (Q := q_7) (M := m_7) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_7, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_3; exact p_5; exact p_6;) mFull_7
    (by intro p h; simp only [m_7, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_7_s0; exact p_7_s1; exact p_7_s2; exact p_7_s3; exact p_7_s4; exact p_7_s5; exact p_7_s6; exact p_7_s7;)

def q_8 : List (Nat × Nat) := [(0xb2cb0002c, 5)]
def m_8 : List (Nat × Nat × Nat) := [(0x2000000000000000000000000000000022fc00003e60000000000000000000000000000000a000000000000, FF, 1), (0x5000000019f00003fd000000000000000000000000000000000000, FF, 1), (0x300000001c0000003f0000003f000000000000000800000000000000000000000000000000000000000000000000000, FF, 1), (0xc000003ff000001000000000000000000000000000000000008400380000000000000, FF, 1), (0xff7800075800000000000, FF, 1), (0xfc00000200000000000000007ff000000000, FF, 1), (0x2000003fdff00000000000000000000000000, FF, 1), (0x3f000000000000000000000, FF, 1)]
theorem mFull_8 : mFull m_8 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s0 : chk q_8 0xbaeb8002e 7 0x2000000000000000000000000000000022fc00003e60000000000000000000000000000000a000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s1 : chk q_8 0xbaeb8002e 7 0x5000000019f00003fd000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s2 : chk q_8 0xbaeb8002e 7 0x300000001c0000003f0000003f000000000000000800000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s3 : chk q_8 0xbaeb8002e 7 0xc000003ff000001000000000000000000000000000000000008400380000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s4 : chk q_8 0xbaeb8002e 7 0xff7800075800000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s5 : chk q_8 0xbaeb8002e 7 0xfc00000200000000000000007ff000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s6 : chk q_8 0xbaeb8002e 7 0x2000003fdff00000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s7 : chk q_8 0xbaeb8002e 7 0x3f000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_8 : Imp 0xbaeb8002e 8 :=
  imp_of_chk (Q := q_8) (M := m_8) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_8, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl; exact p_0;) mFull_8
    (by intro p h; simp only [m_8, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_8_s0; exact p_8_s1; exact p_8_s2; exact p_8_s3; exact p_8_s4; exact p_8_s5; exact p_8_s6; exact p_8_s7;)

def q_9 : List (Nat × Nat) := [(0xb2cb00b2c, 8), (0xbaeb8002e, 8)]
def m_9 : List (Nat × Nat × Nat) := [(0x20000008000000000000, FF, 1), (0x2080000000000, FF, 1), (0x800000000000000000000000200000000000000000000002000000000000000000000, FF, 1), (0x200000000000000000000000000000002200000000000000220000000000000000008000000000000000000, FF, 1), (0x4000000140000000a000000000000000800000110000000000000, FF, 1), (0x80000030800000010000000000000020200000000002000000000, FF, 1), (0x100000000000000104000000000000000000000224220000000000, FF, 1), (0x22000000000000001020000002020000000200000000000000002000000000000000000, FF, 1), (0x1c000000220000000000000000000000000000000c000000000080000000000000000000000000000000000, FF, 1), (0x3000000000000000010000001000000004000000000c000000000000000000000000000000000000000001000000000, FF, 1), (0xc0000000d400000300000000000000000000000000000000000000000000000000000000000000, FF, 1), (0xbf000000010000000000000000000000000000000000000000000000000000, FF, 1), (0x1000000000000000000000000c00000000000000000000000000300018001000000000000000000, FF, 1), (0x55d4000000000000000000, FF, 1), (0x400000000c000c1c00000000000, FF, 1), (0xc000000000000080000000000000000015c000000000, FF, 1), (0x100000c1d40000000000000000000000000000000000, FF, 1), (0x1000000000000037c0000000000000000000000000000, FF, 1), (0x3f800000000000000000000000000, FF, 1)]
theorem mFull_9 : mFull m_9 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s0 : chk q_9 0xbaeb80bae 10 0x20000008000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s1 : chk q_9 0xbaeb80bae 10 0x2080000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s2 : chk q_9 0xbaeb80bae 10 0x800000000000000000000000200000000000000000000002000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s3 : chk q_9 0xbaeb80bae 10 0x200000000000000000000000000000002200000000000000220000000000000000008000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s4 : chk q_9 0xbaeb80bae 10 0x4000000140000000a000000000000000800000110000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s5 : chk q_9 0xbaeb80bae 10 0x80000030800000010000000000000020200000000002000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s6 : chk q_9 0xbaeb80bae 10 0x100000000000000104000000000000000000000224220000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s7 : chk q_9 0xbaeb80bae 10 0x22000000000000001020000002020000000200000000000000002000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s8 : chk q_9 0xbaeb80bae 10 0x1c000000220000000000000000000000000000000c000000000080000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s9 : chk q_9 0xbaeb80bae 10 0x3000000000000000010000001000000004000000000c000000000000000000000000000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s10 : chk q_9 0xbaeb80bae 10 0xc0000000d400000300000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s11 : chk q_9 0xbaeb80bae 10 0xbf000000010000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s12 : chk q_9 0xbaeb80bae 10 0x1000000000000000000000000c00000000000000000000000000300018001000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s13 : chk q_9 0xbaeb80bae 10 0x55d4000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s14 : chk q_9 0xbaeb80bae 10 0x400000000c000c1c00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s15 : chk q_9 0xbaeb80bae 10 0xc000000000000080000000000000000015c000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s16 : chk q_9 0xbaeb80bae 10 0x100000c1d40000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s17 : chk q_9 0xbaeb80bae 10 0x1000000000000037c0000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s18 : chk q_9 0xbaeb80bae 10 0x3f800000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_9 : Imp 0xbaeb80bae 11 :=
  imp_of_chk (Q := q_9) (M := m_9) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_9, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_1; exact p_8;) mFull_9
    (by intro p h; simp only [m_9, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_9_s0; exact p_9_s1; exact p_9_s2; exact p_9_s3; exact p_9_s4; exact p_9_s5; exact p_9_s6; exact p_9_s7; exact p_9_s8; exact p_9_s9; exact p_9_s10; exact p_9_s11; exact p_9_s12; exact p_9_s13; exact p_9_s14; exact p_9_s15; exact p_9_s16; exact p_9_s17; exact p_9_s18;)

def q_10 : List (Nat × Nat) := [(0xb2cb2c02c, 6), (0xbaeb8002e, 8)]
def m_10 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_10 : mFull m_10 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s0 : chk q_10 0xbaebae02e 8 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s1 : chk q_10 0xbaebae02e 8 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s2 : chk q_10 0xbaebae02e 8 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s3 : chk q_10 0xbaebae02e 8 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s4 : chk q_10 0xbaebae02e 8 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s5 : chk q_10 0xbaebae02e 8 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s6 : chk q_10 0xbaebae02e 8 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s7 : chk q_10 0xbaebae02e 8 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_10 : Imp 0xbaebae02e 9 :=
  imp_of_chk (Q := q_10) (M := m_10) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_10, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_2; exact p_8;) mFull_10
    (by intro p h; simp only [m_10, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_10_s0; exact p_10_s1; exact p_10_s2; exact p_10_s3; exact p_10_s4; exact p_10_s5; exact p_10_s6; exact p_10_s7;)

def q_11 : List (Nat × Nat) := [(0xb2cb2cb2c, 9), (0xbaeb80bae, 11), (0xbaebae02e, 9)]
def m_11 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_11 : mFull m_11 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s0 : chk q_11 0xbaebaebae 11 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s1 : chk q_11 0xbaebaebae 11 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s2 : chk q_11 0xbaebaebae 11 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s3 : chk q_11 0xbaebaebae 11 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s4 : chk q_11 0xbaebaebae 11 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s5 : chk q_11 0xbaebaebae 11 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s6 : chk q_11 0xbaebaebae 11 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s7 : chk q_11 0xbaebaebae 11 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s8 : chk q_11 0xbaebaebae 11 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s9 : chk q_11 0xbaebaebae 11 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s10 : chk q_11 0xbaebaebae 11 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s11 : chk q_11 0xbaebaebae 11 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s12 : chk q_11 0xbaebaebae 11 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s13 : chk q_11 0xbaebaebae 11 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s14 : chk q_11 0xbaebaebae 11 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s15 : chk q_11 0xbaebaebae 11 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s16 : chk q_11 0xbaebaebae 11 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_11 : Imp 0xbaebaebae 12 :=
  imp_of_chk (Q := q_11) (M := m_11) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_11, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_3; exact p_9; exact p_10;) mFull_11
    (by intro p h; simp only [m_11, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_11_s0; exact p_11_s1; exact p_11_s2; exact p_11_s3; exact p_11_s4; exact p_11_s5; exact p_11_s6; exact p_11_s7; exact p_11_s8; exact p_11_s9; exact p_11_s10; exact p_11_s11; exact p_11_s12; exact p_11_s13; exact p_11_s14; exact p_11_s15; exact p_11_s16;)

def q_12 : List (Nat × Nat) := [(0xb6db4002d, 6), (0xbaeb8002e, 8)]
def m_12 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_12 : mFull m_12 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s0 : chk q_12 0xbefbc002f 8 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s1 : chk q_12 0xbefbc002f 8 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s2 : chk q_12 0xbefbc002f 8 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s3 : chk q_12 0xbefbc002f 8 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s4 : chk q_12 0xbefbc002f 8 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s5 : chk q_12 0xbefbc002f 8 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s6 : chk q_12 0xbefbc002f 8 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s7 : chk q_12 0xbefbc002f 8 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_12 : Imp 0xbefbc002f 9 :=
  imp_of_chk (Q := q_12) (M := m_12) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_12, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_4; exact p_8;) mFull_12
    (by intro p h; simp only [m_12, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_12_s0; exact p_12_s1; exact p_12_s2; exact p_12_s3; exact p_12_s4; exact p_12_s5; exact p_12_s6; exact p_12_s7;)

def q_13 : List (Nat × Nat) := [(0xb6db40b6d, 9), (0xbaeb80bae, 11), (0xbefbc002f, 9)]
def m_13 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_13 : mFull m_13 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s0 : chk q_13 0xbefbc0bef 11 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s1 : chk q_13 0xbefbc0bef 11 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s2 : chk q_13 0xbefbc0bef 11 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s3 : chk q_13 0xbefbc0bef 11 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s4 : chk q_13 0xbefbc0bef 11 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s5 : chk q_13 0xbefbc0bef 11 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s6 : chk q_13 0xbefbc0bef 11 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s7 : chk q_13 0xbefbc0bef 11 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s8 : chk q_13 0xbefbc0bef 11 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s9 : chk q_13 0xbefbc0bef 11 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s10 : chk q_13 0xbefbc0bef 11 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s11 : chk q_13 0xbefbc0bef 11 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s12 : chk q_13 0xbefbc0bef 11 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s13 : chk q_13 0xbefbc0bef 11 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s14 : chk q_13 0xbefbc0bef 11 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s15 : chk q_13 0xbefbc0bef 11 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s16 : chk q_13 0xbefbc0bef 11 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_13 : Imp 0xbefbc0bef 12 :=
  imp_of_chk (Q := q_13) (M := m_13) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_13, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_5; exact p_9; exact p_12;) mFull_13
    (by intro p h; simp only [m_13, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_13_s0; exact p_13_s1; exact p_13_s2; exact p_13_s3; exact p_13_s4; exact p_13_s5; exact p_13_s6; exact p_13_s7; exact p_13_s8; exact p_13_s9; exact p_13_s10; exact p_13_s11; exact p_13_s12; exact p_13_s13; exact p_13_s14; exact p_13_s15; exact p_13_s16;)

def q_14 : List (Nat × Nat) := [(0xb6db6d02d, 7), (0xbaebae02e, 9), (0xbefbc002f, 9)]
def m_14 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_14 : mFull m_14 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s0 : chk q_14 0xbefbef02f 9 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s1 : chk q_14 0xbefbef02f 9 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s2 : chk q_14 0xbefbef02f 9 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s3 : chk q_14 0xbefbef02f 9 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s4 : chk q_14 0xbefbef02f 9 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s5 : chk q_14 0xbefbef02f 9 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s6 : chk q_14 0xbefbef02f 9 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s7 : chk q_14 0xbefbef02f 9 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_14 : Imp 0xbefbef02f 10 :=
  imp_of_chk (Q := q_14) (M := m_14) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_14, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_6; exact p_10; exact p_12;) mFull_14
    (by intro p h; simp only [m_14, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_14_s0; exact p_14_s1; exact p_14_s2; exact p_14_s3; exact p_14_s4; exact p_14_s5; exact p_14_s6; exact p_14_s7;)

def q_15 : List (Nat × Nat) := [(0xb6db6db6d, 10), (0xbaebaebae, 12), (0xbefbc0bef, 12), (0xbefbef02f, 10)]
def m_15 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_15 : mFull m_15 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s0 : chk q_15 0xbefbefbef 12 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s1 : chk q_15 0xbefbefbef 12 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s2 : chk q_15 0xbefbefbef 12 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s3 : chk q_15 0xbefbefbef 12 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s4 : chk q_15 0xbefbefbef 12 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s5 : chk q_15 0xbefbefbef 12 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s6 : chk q_15 0xbefbefbef 12 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s7 : chk q_15 0xbefbefbef 12 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s8 : chk q_15 0xbefbefbef 12 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s9 : chk q_15 0xbefbefbef 12 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s10 : chk q_15 0xbefbefbef 12 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s11 : chk q_15 0xbefbefbef 12 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s12 : chk q_15 0xbefbefbef 12 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s13 : chk q_15 0xbefbefbef 12 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s14 : chk q_15 0xbefbefbef 12 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s15 : chk q_15 0xbefbefbef 12 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s16 : chk q_15 0xbefbefbef 12 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_15 : Imp 0xbefbefbef 13 :=
  imp_of_chk (Q := q_15) (M := m_15) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_15, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_7; exact p_11; exact p_13; exact p_14;) mFull_15
    (by intro p h; simp only [m_15, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_15_s0; exact p_15_s1; exact p_15_s2; exact p_15_s3; exact p_15_s4; exact p_15_s5; exact p_15_s6; exact p_15_s7; exact p_15_s8; exact p_15_s9; exact p_15_s10; exact p_15_s11; exact p_15_s12; exact p_15_s13; exact p_15_s14; exact p_15_s15; exact p_15_s16;)

theorem p_16 : Imp 0xf3cf0003c 5 := imp_inherit (by decide) (by decide) (by decide) p_0

theorem p_17 : Imp 0xf3cf00f3c 8 := imp_inherit (by decide) (by decide) (by decide) p_1

def q_18 : List (Nat × Nat) := [(0xb2cb2c02c, 6), (0xf3cf0003c, 5)]
def m_18 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_18 : mFull m_18 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s0 : chk q_18 0xf3cf3c03c 7 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s1 : chk q_18 0xf3cf3c03c 7 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s2 : chk q_18 0xf3cf3c03c 7 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s3 : chk q_18 0xf3cf3c03c 7 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s4 : chk q_18 0xf3cf3c03c 7 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s5 : chk q_18 0xf3cf3c03c 7 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s6 : chk q_18 0xf3cf3c03c 7 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s7 : chk q_18 0xf3cf3c03c 7 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s8 : chk q_18 0xf3cf3c03c 7 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s9 : chk q_18 0xf3cf3c03c 7 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s10 : chk q_18 0xf3cf3c03c 7 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s11 : chk q_18 0xf3cf3c03c 7 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s12 : chk q_18 0xf3cf3c03c 7 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s13 : chk q_18 0xf3cf3c03c 7 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s14 : chk q_18 0xf3cf3c03c 7 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s15 : chk q_18 0xf3cf3c03c 7 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s16 : chk q_18 0xf3cf3c03c 7 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_18 : Imp 0xf3cf3c03c 8 :=
  imp_of_chk (Q := q_18) (M := m_18) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_18, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_2; exact p_16;) mFull_18
    (by intro p h; simp only [m_18, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_18_s0; exact p_18_s1; exact p_18_s2; exact p_18_s3; exact p_18_s4; exact p_18_s5; exact p_18_s6; exact p_18_s7; exact p_18_s8; exact p_18_s9; exact p_18_s10; exact p_18_s11; exact p_18_s12; exact p_18_s13; exact p_18_s14; exact p_18_s15; exact p_18_s16;)

def q_19 : List (Nat × Nat) := [(0xb2cb2cb2c, 9), (0xf3cf00f3c, 8), (0xf3cf3c03c, 8)]
def m_19 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_19 : mFull m_19 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s0 : chk q_19 0xf3cf3cf3c 9 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s1 : chk q_19 0xf3cf3cf3c 9 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s2 : chk q_19 0xf3cf3cf3c 9 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s3 : chk q_19 0xf3cf3cf3c 9 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s4 : chk q_19 0xf3cf3cf3c 9 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s5 : chk q_19 0xf3cf3cf3c 9 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s6 : chk q_19 0xf3cf3cf3c 9 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s7 : chk q_19 0xf3cf3cf3c 9 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s8 : chk q_19 0xf3cf3cf3c 9 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s9 : chk q_19 0xf3cf3cf3c 9 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s10 : chk q_19 0xf3cf3cf3c 9 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s11 : chk q_19 0xf3cf3cf3c 9 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s12 : chk q_19 0xf3cf3cf3c 9 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s13 : chk q_19 0xf3cf3cf3c 9 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s14 : chk q_19 0xf3cf3cf3c 9 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s15 : chk q_19 0xf3cf3cf3c 9 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s16 : chk q_19 0xf3cf3cf3c 9 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_19 : Imp 0xf3cf3cf3c 10 :=
  imp_of_chk (Q := q_19) (M := m_19) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_19, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_3; exact p_17; exact p_18;) mFull_19
    (by intro p h; simp only [m_19, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_19_s0; exact p_19_s1; exact p_19_s2; exact p_19_s3; exact p_19_s4; exact p_19_s5; exact p_19_s6; exact p_19_s7; exact p_19_s8; exact p_19_s9; exact p_19_s10; exact p_19_s11; exact p_19_s12; exact p_19_s13; exact p_19_s14; exact p_19_s15; exact p_19_s16;)

theorem p_20 : Imp 0xf7df4003d 6 := imp_inherit (by decide) (by decide) (by decide) p_4

theorem p_21 : Imp 0xf7df40f7d 9 := imp_inherit (by decide) (by decide) (by decide) p_5

def q_22 : List (Nat × Nat) := [(0xb6db6d02d, 7), (0xf3cf3c03c, 8), (0xf7df4003d, 6)]
def m_22 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_22 : mFull m_22 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s0 : chk q_22 0xf7df7d03d 8 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s1 : chk q_22 0xf7df7d03d 8 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s2 : chk q_22 0xf7df7d03d 8 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s3 : chk q_22 0xf7df7d03d 8 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s4 : chk q_22 0xf7df7d03d 8 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s5 : chk q_22 0xf7df7d03d 8 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s6 : chk q_22 0xf7df7d03d 8 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s7 : chk q_22 0xf7df7d03d 8 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s8 : chk q_22 0xf7df7d03d 8 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s9 : chk q_22 0xf7df7d03d 8 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s10 : chk q_22 0xf7df7d03d 8 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s11 : chk q_22 0xf7df7d03d 8 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s12 : chk q_22 0xf7df7d03d 8 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s13 : chk q_22 0xf7df7d03d 8 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s14 : chk q_22 0xf7df7d03d 8 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s15 : chk q_22 0xf7df7d03d 8 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s16 : chk q_22 0xf7df7d03d 8 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_22 : Imp 0xf7df7d03d 9 :=
  imp_of_chk (Q := q_22) (M := m_22) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_22, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_6; exact p_18; exact p_20;) mFull_22
    (by intro p h; simp only [m_22, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_22_s0; exact p_22_s1; exact p_22_s2; exact p_22_s3; exact p_22_s4; exact p_22_s5; exact p_22_s6; exact p_22_s7; exact p_22_s8; exact p_22_s9; exact p_22_s10; exact p_22_s11; exact p_22_s12; exact p_22_s13; exact p_22_s14; exact p_22_s15; exact p_22_s16;)

def q_23 : List (Nat × Nat) := [(0xb6db6db6d, 10), (0xf3cf3cf3c, 10), (0xf7df40f7d, 9), (0xf7df7d03d, 9)]
def m_23 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_23 : mFull m_23 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s0 : chk q_23 0xf7df7df7d 10 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s1 : chk q_23 0xf7df7df7d 10 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s2 : chk q_23 0xf7df7df7d 10 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s3 : chk q_23 0xf7df7df7d 10 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s4 : chk q_23 0xf7df7df7d 10 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s5 : chk q_23 0xf7df7df7d 10 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s6 : chk q_23 0xf7df7df7d 10 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s7 : chk q_23 0xf7df7df7d 10 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s8 : chk q_23 0xf7df7df7d 10 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s9 : chk q_23 0xf7df7df7d 10 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s10 : chk q_23 0xf7df7df7d 10 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s11 : chk q_23 0xf7df7df7d 10 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s12 : chk q_23 0xf7df7df7d 10 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s13 : chk q_23 0xf7df7df7d 10 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s14 : chk q_23 0xf7df7df7d 10 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s15 : chk q_23 0xf7df7df7d 10 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s16 : chk q_23 0xf7df7df7d 10 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_23 : Imp 0xf7df7df7d 11 :=
  imp_of_chk (Q := q_23) (M := m_23) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_23, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_7; exact p_19; exact p_21; exact p_22;) mFull_23
    (by intro p h; simp only [m_23, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_23_s0; exact p_23_s1; exact p_23_s2; exact p_23_s3; exact p_23_s4; exact p_23_s5; exact p_23_s6; exact p_23_s7; exact p_23_s8; exact p_23_s9; exact p_23_s10; exact p_23_s11; exact p_23_s12; exact p_23_s13; exact p_23_s14; exact p_23_s15; exact p_23_s16;)

def q_24 : List (Nat × Nat) := [(0xbaeb8002e, 8), (0xf3cf0003c, 5)]
def m_24 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_24 : mFull m_24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s0 : chk q_24 0xfbef8003e 8 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s1 : chk q_24 0xfbef8003e 8 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s2 : chk q_24 0xfbef8003e 8 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s3 : chk q_24 0xfbef8003e 8 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s4 : chk q_24 0xfbef8003e 8 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s5 : chk q_24 0xfbef8003e 8 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s6 : chk q_24 0xfbef8003e 8 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s7 : chk q_24 0xfbef8003e 8 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_24 : Imp 0xfbef8003e 9 :=
  imp_of_chk (Q := q_24) (M := m_24) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_24, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact p_8; exact p_16;) mFull_24
    (by intro p h; simp only [m_24, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_24_s0; exact p_24_s1; exact p_24_s2; exact p_24_s3; exact p_24_s4; exact p_24_s5; exact p_24_s6; exact p_24_s7;)

def q_25 : List (Nat × Nat) := [(0xbaeb80bae, 11), (0xf3cf00f3c, 8), (0xfbef8003e, 9)]
def m_25 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_25 : mFull m_25 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s0 : chk q_25 0xfbef80fbe 11 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s1 : chk q_25 0xfbef80fbe 11 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s2 : chk q_25 0xfbef80fbe 11 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s3 : chk q_25 0xfbef80fbe 11 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s4 : chk q_25 0xfbef80fbe 11 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s5 : chk q_25 0xfbef80fbe 11 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s6 : chk q_25 0xfbef80fbe 11 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s7 : chk q_25 0xfbef80fbe 11 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s8 : chk q_25 0xfbef80fbe 11 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s9 : chk q_25 0xfbef80fbe 11 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s10 : chk q_25 0xfbef80fbe 11 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s11 : chk q_25 0xfbef80fbe 11 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s12 : chk q_25 0xfbef80fbe 11 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s13 : chk q_25 0xfbef80fbe 11 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s14 : chk q_25 0xfbef80fbe 11 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s15 : chk q_25 0xfbef80fbe 11 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s16 : chk q_25 0xfbef80fbe 11 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_25 : Imp 0xfbef80fbe 12 :=
  imp_of_chk (Q := q_25) (M := m_25) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_25, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_9; exact p_17; exact p_24;) mFull_25
    (by intro p h; simp only [m_25, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_25_s0; exact p_25_s1; exact p_25_s2; exact p_25_s3; exact p_25_s4; exact p_25_s5; exact p_25_s6; exact p_25_s7; exact p_25_s8; exact p_25_s9; exact p_25_s10; exact p_25_s11; exact p_25_s12; exact p_25_s13; exact p_25_s14; exact p_25_s15; exact p_25_s16;)

def q_26 : List (Nat × Nat) := [(0xbaebae02e, 9), (0xf3cf3c03c, 8), (0xfbef8003e, 9)]
def m_26 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_26 : mFull m_26 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s0 : chk q_26 0xfbefbe03e 9 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s1 : chk q_26 0xfbefbe03e 9 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s2 : chk q_26 0xfbefbe03e 9 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s3 : chk q_26 0xfbefbe03e 9 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s4 : chk q_26 0xfbefbe03e 9 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s5 : chk q_26 0xfbefbe03e 9 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s6 : chk q_26 0xfbefbe03e 9 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s7 : chk q_26 0xfbefbe03e 9 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_26 : Imp 0xfbefbe03e 10 :=
  imp_of_chk (Q := q_26) (M := m_26) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_26, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_10; exact p_18; exact p_24;) mFull_26
    (by intro p h; simp only [m_26, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_26_s0; exact p_26_s1; exact p_26_s2; exact p_26_s3; exact p_26_s4; exact p_26_s5; exact p_26_s6; exact p_26_s7;)

def q_27 : List (Nat × Nat) := [(0xbaebaebae, 12), (0xf3cf3cf3c, 10), (0xfbef80fbe, 12), (0xfbefbe03e, 10)]
def m_27 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_27 : mFull m_27 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s0 : chk q_27 0xfbefbefbe 12 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s1 : chk q_27 0xfbefbefbe 12 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s2 : chk q_27 0xfbefbefbe 12 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s3 : chk q_27 0xfbefbefbe 12 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s4 : chk q_27 0xfbefbefbe 12 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s5 : chk q_27 0xfbefbefbe 12 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s6 : chk q_27 0xfbefbefbe 12 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s7 : chk q_27 0xfbefbefbe 12 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s8 : chk q_27 0xfbefbefbe 12 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s9 : chk q_27 0xfbefbefbe 12 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s10 : chk q_27 0xfbefbefbe 12 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s11 : chk q_27 0xfbefbefbe 12 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s12 : chk q_27 0xfbefbefbe 12 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s13 : chk q_27 0xfbefbefbe 12 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s14 : chk q_27 0xfbefbefbe 12 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s15 : chk q_27 0xfbefbefbe 12 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s16 : chk q_27 0xfbefbefbe 12 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_27 : Imp 0xfbefbefbe 13 :=
  imp_of_chk (Q := q_27) (M := m_27) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_27, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_11; exact p_19; exact p_25; exact p_26;) mFull_27
    (by intro p h; simp only [m_27, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_27_s0; exact p_27_s1; exact p_27_s2; exact p_27_s3; exact p_27_s4; exact p_27_s5; exact p_27_s6; exact p_27_s7; exact p_27_s8; exact p_27_s9; exact p_27_s10; exact p_27_s11; exact p_27_s12; exact p_27_s13; exact p_27_s14; exact p_27_s15; exact p_27_s16;)

def q_28 : List (Nat × Nat) := [(0xbefbc002f, 9), (0xf7df4003d, 6), (0xfbef8003e, 9)]
def m_28 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_28 : mFull m_28 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s0 : chk q_28 0xffffc003f 9 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s1 : chk q_28 0xffffc003f 9 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s2 : chk q_28 0xffffc003f 9 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s3 : chk q_28 0xffffc003f 9 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s4 : chk q_28 0xffffc003f 9 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s5 : chk q_28 0xffffc003f 9 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s6 : chk q_28 0xffffc003f 9 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s7 : chk q_28 0xffffc003f 9 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_28 : Imp 0xffffc003f 10 :=
  imp_of_chk (Q := q_28) (M := m_28) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_28, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl; exact p_12; exact p_20; exact p_24;) mFull_28
    (by intro p h; simp only [m_28, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_28_s0; exact p_28_s1; exact p_28_s2; exact p_28_s3; exact p_28_s4; exact p_28_s5; exact p_28_s6; exact p_28_s7;)

def q_29 : List (Nat × Nat) := [(0xbefbc0bef, 12), (0xf7df40f7d, 9), (0xfbef80fbe, 12), (0xffffc003f, 10)]
def m_29 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_29 : mFull m_29 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s0 : chk q_29 0xffffc0fff 12 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s1 : chk q_29 0xffffc0fff 12 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s2 : chk q_29 0xffffc0fff 12 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s3 : chk q_29 0xffffc0fff 12 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s4 : chk q_29 0xffffc0fff 12 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s5 : chk q_29 0xffffc0fff 12 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s6 : chk q_29 0xffffc0fff 12 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s7 : chk q_29 0xffffc0fff 12 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s8 : chk q_29 0xffffc0fff 12 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s9 : chk q_29 0xffffc0fff 12 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s10 : chk q_29 0xffffc0fff 12 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s11 : chk q_29 0xffffc0fff 12 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s12 : chk q_29 0xffffc0fff 12 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s13 : chk q_29 0xffffc0fff 12 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s14 : chk q_29 0xffffc0fff 12 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s15 : chk q_29 0xffffc0fff 12 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s16 : chk q_29 0xffffc0fff 12 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_29 : Imp 0xffffc0fff 13 :=
  imp_of_chk (Q := q_29) (M := m_29) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_29, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_13; exact p_21; exact p_25; exact p_28;) mFull_29
    (by intro p h; simp only [m_29, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_29_s0; exact p_29_s1; exact p_29_s2; exact p_29_s3; exact p_29_s4; exact p_29_s5; exact p_29_s6; exact p_29_s7; exact p_29_s8; exact p_29_s9; exact p_29_s10; exact p_29_s11; exact p_29_s12; exact p_29_s13; exact p_29_s14; exact p_29_s15; exact p_29_s16;)

def q_30 : List (Nat × Nat) := [(0xbefbef02f, 10), (0xf7df7d03d, 9), (0xfbefbe03e, 10), (0xffffc003f, 10)]
def m_30 : List (Nat × Nat × Nat) := [(0xffc00003fc00000000000000000000000000000000000000000000, FF, 1), (0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000, FF, 1), (0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000, FF, 1), (0x3ff0000030000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3fdc0001fc00000000000, FF, 1), (0x1ff00000000000000003fe000000000, FF, 1), (0xfc000200ff00030000000000001000000000, FF, 1), (0xfc00000000000000000000, FF, 1)]
theorem mFull_30 : mFull m_30 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s0 : chk q_30 0xffffff03f 10 0xffc00003fc00000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s1 : chk q_30 0xffffff03f 10 0x100000000c0000000000000000000000003f00003fe000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s2 : chk q_30 0xffffff03f 10 0x300000003c0000002f00000033c00000000000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s3 : chk q_30 0xffffff03f 10 0x3ff0000030000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s4 : chk q_30 0xffffff03f 10 0x3fdc0001fc00000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s5 : chk q_30 0xffffff03f 10 0x1ff00000000000000003fe000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s6 : chk q_30 0xffffff03f 10 0xfc000200ff00030000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s7 : chk q_30 0xffffff03f 10 0xfc00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_30 : Imp 0xffffff03f 11 :=
  imp_of_chk (Q := q_30) (M := m_30) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_30, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl; exact p_14; exact p_22; exact p_26; exact p_28;) mFull_30
    (by intro p h; simp only [m_30, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_30_s0; exact p_30_s1; exact p_30_s2; exact p_30_s3; exact p_30_s4; exact p_30_s5; exact p_30_s6; exact p_30_s7;)

def q_31 : List (Nat × Nat) := [(0xbefbefbef, 13), (0xf7df7df7d, 11), (0xfbefbefbe, 13), (0xffffc0fff, 13), (0xffffff03f, 11)]
def m_31 : List (Nat × Nat × Nat) := [(0x800003f800000000000000000000000000000000000000000000, FF, 1), (0x3f4000000400000000000000000000000000000000000000000000, FF, 1), (0xc000000003f0000000000000000000000000000000000000000000, FF, 1), (0x3fc000000000000000000000000000000000000, FF, 1), (0x130000003c000000000000000000000000000000002000000000000000000000000000000000000, FF, 1), (0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000, FF, 1), (0xff000000000000000000000000000000000000000000000000000000000000, FF, 1), (0x30000000000000000000000000000000000020003e0000000000000, FF, 1), (0x3dc00010000000000000, FF, 1), (0x3c000000f000000000000, FF, 1), (0xff0000000000, FF, 1), (0x10f000000000000000000e000000000, FF, 1), (0xc0002f08000000000000000000000000000, FF, 1), (0xf00000007000000000000000001000000000, FF, 1), (0xf0003c000000000000000000000, FF, 1), (0x3c00000000000000000000, FF, 1)]
theorem mFull_31 : mFull m_31 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s0 : chk q_31 0xfffffffff 13 0x800003f800000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s1 : chk q_31 0xfffffffff 13 0x3f4000000400000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s2 : chk q_31 0xfffffffff 13 0xc000000003f0000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s3 : chk q_31 0xfffffffff 13 0x3fc000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s4 : chk q_31 0xfffffffff 13 0x130000003c000000000000000000000000000000002000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s5 : chk q_31 0xfffffffff 13 0x3c0000002c00000002000000000000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s6 : chk q_31 0xfffffffff 13 0x30000000000000000000000001c00000300000000000000000000000001000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s7 : chk q_31 0xfffffffff 13 0xff000000000000000000000000000000000000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s8 : chk q_31 0xfffffffff 13 0x30000000000000000000000000000000000020003e0000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s9 : chk q_31 0xfffffffff 13 0x3dc00010000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s10 : chk q_31 0xfffffffff 13 0x3c000000f000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s11 : chk q_31 0xfffffffff 13 0xff0000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s12 : chk q_31 0xfffffffff 13 0x10f000000000000000000e000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s13 : chk q_31 0xfffffffff 13 0xc0002f08000000000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s14 : chk q_31 0xfffffffff 13 0xf00000007000000000000000001000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s15 : chk q_31 0xfffffffff 13 0xf0003c000000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s16 : chk q_31 0xfffffffff 13 0x3c00000000000000000000 FF 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
theorem p_31 : Imp 0xfffffffff 14 :=
  imp_of_chk (Q := q_31) (M := m_31) (by decide) (by decide) (by decide)
    (by intro e h; simp only [q_31, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl; exact p_15; exact p_23; exact p_27; exact p_29; exact p_30;) mFull_31
    (by intro p h; simp only [m_31, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact p_31_s0; exact p_31_s1; exact p_31_s2; exact p_31_s3; exact p_31_s4; exact p_31_s5; exact p_31_s6; exact p_31_s7; exact p_31_s8; exact p_31_s9; exact p_31_s10; exact p_31_s11; exact p_31_s12; exact p_31_s13; exact p_31_s14; exact p_31_s15; exact p_31_s16;)

def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 11]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 17]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [16, 19]⟩, ⟨.and, [15, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [24, 23]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessMono : PEqualNP.MetaComplexity.Monotone2 witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C := by
  refine ⟨witnessCircuit, witnessMono, witnessReadsBack, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C →
    14 ≤ C.size := by
  intro C hmon _ hrep
  by_contra hlt
  have hle : C.size ≤ 13 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
  exact no_rep 13 p_31 ⟨C, hmon, hle, hrep⟩

end PEqualNP.Outside.V_meta_124306__k14_aux

open PEqualNP.Outside.V_meta_124306__k14_aux in
theorem PEqualNP.Outside.V_meta_124306__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨upper, lower⟩
