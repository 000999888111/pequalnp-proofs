import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124160__k16_aux

-- Monotone 2-input AND/OR bipartite-graph lower-bound engine (v3, direct 25-bit/36-bit words).
-- Live-set and canonical-search lemmas adapted from the repository's merged proofs
-- L_meta_10123 / L_meta_9181 / L_meta_1449 and 8-vertex v5 (Apache-2.0).

def NR : ℕ := 6
def NC : ℕ := 6
def NCELLS : ℕ := 36
def FULL : ℕ := 0xfffffffff
def T : ℕ := 3334235788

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

-- Dominance, Projections & Min.const_dom (v3)
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp only [op_bit, Nat.testBit_and, Bool.cond_false, Bool.cond_true] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases n.testBit i <;> rfl

def Dom (m tg u v : ℕ) : Prop :=
  (∀ i, tg.testBit i = true → v.testBit i = true → u.testBit i = true) ∧
  (∀ i, m.testBit i = true → tg.testBit i = false → u.testBit i = true → v.testBit i = true)

lemma Dom.refl (m tg x : ℕ) : Dom m tg x x := ⟨fun _ _ h => h, fun _ _ _ h => h⟩

lemma Dom.op_mono {m tg u1 v1 u2 v2 : ℕ} (d : Bool) (h1 : Dom m tg u1 v1) (h2 : Dom m tg u2 v2) :
    Dom m tg (op d u1 u2) (op d v1 v2) := by
  refine ⟨fun i ht hv => ?_, fun i hm htf hu => ?_⟩
  · rw [op_bit] at hv ⊢
    cases d
    · simp only [Bool.cond_false, Bool.and_eq_true] at hv ⊢
      exact ⟨h1.1 i ht hv.1, h2.1 i ht hv.2⟩
    · simp only [Bool.cond_true, Bool.or_eq_true] at hv ⊢
      exact hv.imp (h1.1 i ht) (h2.1 i ht)
  · rw [op_bit] at hu ⊢
    cases d
    · simp only [Bool.cond_false, Bool.and_eq_true] at hu ⊢
      exact ⟨h1.2 i hm htf hu.1, h2.2 i hm htf hu.2⟩
    · simp only [Bool.cond_true, Bool.or_eq_true] at hu ⊢
      exact hu.imp (h1.2 i hm htf) (h2.2 i hm htf)

lemma Dom.eq_tg {m tg u : ℕ} (_hT : tg &&& m = tg) (hu : u &&& m = u) (hd : Dom m tg u tg) : u = tg := by
  apply Nat.eq_of_testBit_eq; intro i
  have hum : u.testBit i = true → m.testBit i = true := fun h => by
    have := congrArg (fun x => x.testBit i) hu; rw [Nat.testBit_and, h] at this; simpa using this
  cases ht : tg.testBit i
  · cases hu' : u.testBit i
    · rfl
    · have := hd.2 i (hum hu') ht hu'; rw [ht] at this; simp at this
  · exact hd.1 i ht ht

lemma Sol.dom_subst {m tg q : ℕ} {S S' : Set ℕ} (hT : tg &&& m = tg)
    (hS' : ∀ y ∈ S', y &&& m = y) (hdom : ∀ x ∈ S, ∃ y ∈ S', Dom m tg y x)
    (h : Sol Z0 m tg q S) : Sol Z0 m tg q S' := by
  induction h generalizing S' with
  | done htg =>
    obtain ⟨y, hy, hd⟩ := hdom _ htg
    exact .done ((hd.eq_tg hT (hS' y hy)) ▸ hy)
  | @bi q S d a b ha hb _ _ ih =>
    obtain ⟨ya, hya, hda⟩ := hdom a ha
    obtain ⟨yb, hyb, hdb⟩ := hdom b hb
    refine .bi (d := d) hya hyb (al0 _ _ _) (ih (fun y hy => ?_) (fun x hx => ?_))
    · rcases hy with rfl | hy
      · rw [and_op, hS' ya hya, hS' yb hyb]
      · exact hS' y hy
    · rcases hx with rfl | hx
      · exact ⟨op d ya yb, Or.inl rfl, hda.op_mono d hdb⟩
      · obtain ⟨y, hy, hd⟩ := hdom x hx
        exact ⟨y, Or.inr hy, hd⟩

lemma Bi.fresh_dom {m tg k a b u : ℕ} {d : Bool} {S S' : Finset ℕ}
    (hT : tg &&& m = tg) (hS : ∀ x ∈ S, x &&& m = x)
    (h : Bi R d a b S S') (hl : Live R m tg k S') (hm : ∀ q < k + 1, ¬ Sol Z0 m tg q (C m S))
    (hu : u ∈ C m S) : ¬ Dom m tg u (op d a b) := by
  intro hd
  apply hm k (by omega)
  refine hl.sol.dom_subst hT (fun y hy => ?_) (fun x hx => ?_)
  · rcases hy with hy | (rfl | rfl)
    · exact hS y hy
    · simp
    · rw [Nat.and_self]
  · have hx' := h.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'
    · exact ⟨u, hu, hd⟩
    · exact ⟨x, Or.inl hx', Dom.refl m tg x⟩

abbrev DomCst (n tg x : ℕ) : Prop :=
  x &&& (tg &&& n) = 0 ∨ x &&& (n ^^^ (tg &&& n)) = n ^^^ (tg &&& n)

def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩

lemma Dom.of_zero_and {n tg x : ℕ} (h : x &&& (tg &&& n) = 0) : Dom n (tg &&& n) 0 (x &&& n) := by
  refine ⟨fun i ht hx => ?_, fun i _ _ h0 => by simp at h0⟩
  have h1 := congrArg (fun z => z.testBit i) h
  rw [Nat.testBit_and, Nat.zero_testBit, ht, Bool.and_true] at h1
  rw [Nat.testBit_and, h1] at hx; simp at hx

lemma Dom.of_one_and {n tg x : ℕ} (h : x &&& (n ^^^ (tg &&& n)) = n ^^^ (tg &&& n)) :
    Dom n (tg &&& n) n (x &&& n) := by
  refine ⟨fun i ht _ => ?_, fun i hm htf _ => ?_⟩
  · rw [Nat.testBit_and, Bool.and_eq_true] at ht; exact ht.2
  · have h1 := congrArg (fun z => z.testBit i) h
    rw [Nat.testBit_and, Nat.testBit_xor, hm, htf] at h1
    simp only [Bool.xor_false, Bool.and_true] at h1
    rw [Nat.testBit_and, h1, hm]; rfl

lemma Dom.of_and_left {n tg a b : ℕ} (h : ((a &&& (n ^^^ (tg &&& n))) &&& (b &&& (n ^^^ (tg &&& n)))) = a &&& (n ^^^ (tg &&& n))) :
    Dom n (tg &&& n) (a &&& n) (op false a b &&& n) := by
  refine ⟨fun i _ hv => ?_, fun i hm htf hu => ?_⟩
  · simp only [op, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  · simp only [Nat.testBit_and, Bool.and_eq_true] at hu
    have h1 := congrArg (fun z => z.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_xor, hm, htf, Bool.xor_false, Bool.and_true, hu.1, Bool.true_and] at h1
    simp only [op, Bool.cond_false, Nat.testBit_and, hu.1, h1, hm]; rfl

lemma Dom.of_or_left {n tg a b : ℕ} (h : ((a &&& (tg &&& n)) &&& (b &&& (tg &&& n))) = b &&& (tg &&& n)) :
    Dom n (tg &&& n) (a &&& n) (op true a b &&& n) := by
  refine ⟨fun i ht hv => ?_, fun i _ _ hu => ?_⟩
  · simp only [op, Bool.cond_true, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hv ⊢
    rcases hv.1 with ha | hb
    · exact ⟨ha, hv.2⟩
    · have h1 := congrArg (fun z => z.testBit i) h
      simp only [Nat.testBit_and, ht, hb, Bool.and_true] at h1
      exact ⟨h1, hv.2⟩
  · simp only [op, Bool.cond_true, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hu ⊢
    exact ⟨Or.inl hu.1, hu.2⟩

lemma op_domcst2 {n tg a b : ℕ} (d : Bool) (ha : DomCst n tg a) (hb : DomCst n tg b) :
    DomCst n tg (op d a b) := by
  set tn := tg &&& n; set fn := n ^^^ tn
  cases d
  · rcases ha with h1 | h1
    · left; rw [and_op]; change (a &&& tn) &&& (b &&& tn) = 0; rw [h1]; simp
    · rcases hb with h2 | h2
      · left; rw [and_op]; change (a &&& tn) &&& (b &&& tn) = 0; rw [h2]; simp
      · right; rw [and_op]; change (a &&& fn) &&& (b &&& fn) = fn; rw [h1, h2, Nat.and_self]
  · rcases ha with h1 | h1
    · rcases hb with h2 | h2
      · left; rw [and_op]; change (a &&& tn) ||| (b &&& tn) = 0; rw [h1, h2]; simp
      · right; rw [and_op]; change (a &&& fn) ||| (b &&& fn) = fn
        rw [h2]; apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_or, Nat.testBit_and]; cases fn.testBit i <;> simp
    · right; rw [and_op]; change (a &&& fn) ||| (b &&& fn) = fn
      rw [h1]; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or, Nat.testBit_and]; cases fn.testBit i <;> simp

lemma Bi.im {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl ?_)
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := hsub hy; simp only [Finset.mem_insert] at this
    rcases this with rfl | h'
    · dsimp only; rw [and_op]; exact Or.inl rfl
    · exact Or.inr (Im_mem h')
  · exact Or.inr (Or.inr hx)

lemma Bi.kill_dom {tg n a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hu : u ∈ C n (Im n S)) (hd : Dom n (tg &&& n) u (op d a b &&& n))
    (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
  have hT : (tg &&& n) &&& n = tg &&& n := by rw [Nat.and_assoc, Nat.and_self]
  refine hs.dom_subst hT (fun y hy => ?_) (fun x hx => ?_)
  · rcases hy with ⟨z, _, rfl⟩ | (rfl | rfl)
    · simp only; rw [Nat.and_assoc, Nat.and_self]
    · simp
    · rw [Nat.and_self]
  · rcases hx with ⟨z, hz, rfl⟩ | (hx0 | hxn)
    · have hz' := h.sub.2.2 hz; simp only [Finset.mem_insert] at hz'
      rcases hz' with rfl | hz'
      · exact ⟨u, hu, hd⟩
      · exact ⟨z &&& n, Im_mem hz', Dom.refl n (tg &&& n) _⟩
    · exact ⟨0, Or.inr (Or.inl rfl), hx0 ▸ Dom.refl n (tg &&& n) 0⟩
    · exact ⟨n, Or.inr (Or.inr rfl), hxn ▸ Dom.refl n (tg &&& n) n⟩

lemma Bi.kill_domcst {tg n a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hc : DomCst n tg a ∨ DomCst n tg b) (hs : Sol Z0 n (tg &&& n) q (C n (Im n S'))) :
    Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
  have one : ∀ {x y : ℕ} {h' : Bi R d x y S S'}, DomCst n tg x →
      Sol Z0 n (tg &&& n) q (C n (Im n S')) → Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
    intro x y h' hx hs'
    rcases hx with hx0 | hx1
    · cases d
      · refine h'.kill_dom (u := 0) (Or.inr (Or.inl rfl)) (Dom.of_zero_and ?_) hs'
        rw [and_op]; change (x &&& (tg &&& n)) &&& (y &&& (tg &&& n)) = 0; rw [hx0]; simp
      · refine h'.kill_dom (u := y &&& n) (Im_mem h'.sub.2.1) ?_ hs'
        rw [op_comm]; refine Dom.of_or_left ?_
        rw [hx0]; simp
    · cases d
      · refine h'.kill_dom (u := y &&& n) (Im_mem h'.sub.2.1) ?_ hs'
        rw [op_comm]; refine Dom.of_and_left ?_
        rw [hx1, Nat.and_assoc, Nat.and_self]
      · refine h'.kill_dom (u := n) (Or.inr (Or.inr rfl)) (Dom.of_one_and ?_) hs'
        rw [and_op]; change (x &&& (n ^^^ (tg &&& n))) ||| (y &&& (n ^^^ (tg &&& n))) = n ^^^ (tg &&& n)
        rw [hx1]; apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_or, Nat.testBit_and]; cases (n ^^^ (tg &&& n)).testBit i <;> simp
  rcases hc with ha | hb
  · exact one (h' := h) ha hs
  · exact one (h' := h.symm) hb hs

lemma and_xor_and_self_eq_zero (a b : ℕ) : a &&& (b ^^^ (a &&& b)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases a.testBit i <;> cases b.testBit i <;> rfl

lemma and_xor_and_self_eq_self (a b : ℕ) : b &&& (b ^^^ (a &&& b)) = b ^^^ (a &&& b) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

lemma Min.const_dom {m tg n : ℕ} (hT0 : tg &&& n ≠ 0) (hT1 : tg &&& n ≠ n)
    {k : ℕ} {S : Finset ℕ} (h : Min R m tg k S) :
    ∃ q, q + (S.filter (DomCst n tg)).card ≤ k ∧ Sol Z0 n (tg &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; rw [hx]
    rintro (h1 | h1)
    · rw [← Nat.and_assoc, Nat.and_self] at h1; exact hT0 h1
    · rw [and_xor_and_self_eq_zero] at h1
      apply hT1; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun z => z.testBit i) h1
      simp only [Nat.zero_testBit, Nat.testBit_xor, Nat.testBit_and] at hi ⊢
      cases ht : tg.testBit i <;> cases hn : n.testBit i <;> simp [ht, hn] at hi ⊢
  | @bi k d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (DomCst n tg)).card ≤ ((insert (op d a b) U).filter (DomCst n tg)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (DomCst n tg))
    have cb := Finset.card_insert_le b (U.filter (DomCst n tg))
    by_cases hca : DomCst n tg a
    · refine ⟨q, ?_, hu.kill_domcst (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : DomCst n tg b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_domcst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (DomCst n tg))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : DomCst n tg b
      · refine ⟨q, ?_, hu.kill_domcst (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega

lemma Min.proper_dom {m tg k : ℕ} (hT : tg &&& m = tg) (hT0 : tg ≠ 0) (hT1 : tg ≠ m)
    {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x) (h : Min R m tg k S) :
    ∀ x ∈ S, ¬ DomCst m tg x := by
  obtain ⟨q, hq, hs⟩ := h.const_dom (n := m) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simp only; rw [hS y hy]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  intro x hx hc
  have : 0 < (S.filter (DomCst m tg)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
  exact h.2 q (by omega) hs

-- Exact (t, f) separation, uniqueness, and conflict graph coloring (chrom)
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

lemma keep1_chrom {m tg tm fm k k0 a b : ℕ} {d : Bool} {S S1 : Finset ℕ}
    (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
    (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
    (hb : Bi R d a b S S1) (hl : Live R m tg k0 S1)
    (hm : ∀ q < k0 + 1, ¬ Sol Z0 m tg q (C m S))
    (ha1 : a ∈ S1) (hk : k0 + 1 ≤ k) :
    ∃ f : ℕ → ℕ, (∀ u ∈ S, u ≠ a → f u + S.card ≤ k) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ a → v ≠ a → u ≠ v → Ht tm fm S u v → f u ≠ f v := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := hb
  have hbi : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hfS : op d a b ∉ insert a (insert b U) := fun h => hbi.fresh hl hm (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U := fun h => hfS (by simp [h])
  have hfa : op d a b ≠ a := fun e => hfS (by rw [e]; simp)
  have haU : a ∈ U := (Finset.mem_insert.1 ha1).resolve_left (Ne.symm hfa)
  obtain ⟨x, f, hx, hfx, hc⟩ := chrom htm hfm hl (hbi.min hl hm).2
  rw [Finset.card_insert_of_notMem hf] at hx
  by_cases hbU : b ∈ U
  · have eS : insert a (insert b U) = U := by
      rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
    refine ⟨fun u => if u = b then x + 1 else f u, ?_, ?_⟩
    · intro u hu _; rw [eS] at hu ⊢; dsimp only
      split_ifs
      · omega
      · have := hfx u (by simp [hu]); omega
    · intro u hu v hv hua hva huv hh
      rw [eS] at hu hv; dsimp only
      by_cases rub : u = b
      · have rvb : v ≠ b := fun e => huv (rub.trans e.symm)
        simp only [rub, rvb, ↓reduceIte]; have := hfx v (by simp [hv]); omega
      · by_cases rvb : v = b
        · simp only [rub, rvb, ↓reduceIte]; have := hfx u (by simp [hu]); omega
        · simp only [rub, rvb, ↓reduceIte]
          have mapU : ∀ {w t0 f0}, w ≠ a → w ≠ b → TF tm fm t0 f0 →
              Uq (insert a (insert b U)) w t0 f0 → Uq (insert (op d a b) U) w t0 f0 := by
            intro w t0 f0 hwa hwb htf huq
            have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hwa) (fun e => absurd e hwb) huq
            rwa [ite_eq_right (by rintro (rfl | rfl); exacts [hwa rfl, hwb rfl])] at hres
          obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
          exact hc u (by simp [hu]) v (by simp [hv]) huv
            ⟨⟨t, f1, f2, tf1, tf2, mapU hua rub tf1 u1, mapU hva rvb tf2 u2⟩,
             ⟨f0, t1, t2, tf3, tf4, mapU hua rub tf3 u3, mapU hva rvb tf4 u4⟩⟩
  · have eS : insert a (insert b U) = insert b U := by
      rw [Finset.insert_comm, Finset.insert_eq_of_mem haU]
    refine ⟨fun u => if u = b then f (op d a b) else f u, ?_, ?_⟩
    · intro u hu _; rw [eS] at hu ⊢; rw [Finset.card_insert_of_notMem hbU]; dsimp only
      by_cases rub : u = b
      · simp only [rub, ↓reduceIte]; have := hfx (op d a b) (by simp); omega
      · simp only [rub, ↓reduceIte]
        have huU : u ∈ U := (Finset.mem_insert.1 hu).resolve_left rub
        have := hfx u (by simp [huU]); omega
    · intro u hu v hv hua hva huv hh
      rw [eS] at hu hv; dsimp only
      have mapU : ∀ {w t0 f0}, w ≠ a → TF tm fm t0 f0 →
          Uq (insert a (insert b U)) w t0 f0 → Uq (insert (op d a b) U) (if w = b then op d a b else w) t0 f0 := by
        intro w t0 f0 hwa htf huq
        have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hwa) (fun _ => hbU) huq
        have eif : (if w = a ∨ w = b then op d a b else w) = (if w = b then op d a b else w) := by
          by_cases hwb : w = b <;> simp [hwa, hwb]
        rwa [eif] at hres
      have hht' : Ht tm fm (insert (op d a b) U) (if u = b then op d a b else u) (if v = b then op d a b else v) := by
        obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
        exact ⟨⟨t, f1, f2, tf1, tf2, mapU hua tf1 u1, mapU hva tf2 u2⟩,
               ⟨f0, t1, t2, tf3, tf4, mapU hua tf3 u3, mapU hva tf4 u4⟩⟩
      by_cases rub : u = b
      · have rvb : v ≠ b := fun e => huv (rub.trans e.symm)
        simp only [rub, rvb, ↓reduceIte] at hht' ⊢
        have hvU : v ∈ U := (Finset.mem_insert.1 hv).resolve_left rvb
        exact hc (op d a b) (by simp) v (by simp [hvU]) (fun e => hf (e ▸ hvU)) hht'
      · by_cases rvb : v = b
        · simp only [rub, rvb, ↓reduceIte] at hht' ⊢
          have huU : u ∈ U := (Finset.mem_insert.1 hu).resolve_left rub
          exact hc u (by simp [huU]) (op d a b) (by simp) (fun e => hf (e.symm ▸ huU)) hht'
        · simp only [rub, rvb, ↓reduceIte] at hht' ⊢
          have huU : u ∈ U := (Finset.mem_insert.1 hu).resolve_left rub
          have hvU : v ∈ U := (Finset.mem_insert.1 hv).resolve_left rvb
          exact hc u (by simp [huU]) v (by simp [hvU]) huv hht'

lemma keep2_chrom {m tg tm fm k k0 a b : ℕ} {d : Bool} {S S1 : Finset ℕ}
    (htm : ∀ t, tm.testBit t = true → tg.testBit t = true)
    (hfm : ∀ f, fm.testBit f = true → tg.testBit f = false)
    (hb : Bi R d a b S S1) (hl : Live R m tg k0 S1)
    (hm : ∀ q < k0 + 1, ¬ Sol Z0 m tg q (C m S))
    (ha1 : a ∈ S1) (hb1 : b ∈ S1) (hk : k0 + 1 ≤ k) :
    ∃ f : ℕ → ℕ, (∀ u ∈ S, u ≠ a → u ≠ b → f u + S.card + 1 ≤ k) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ a → u ≠ b → v ≠ a → v ≠ b → u ≠ v → Ht tm fm S u v → f u ≠ f v := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := hb
  have hbi : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hfS : op d a b ∉ insert a (insert b U) := fun h => hbi.fresh hl hm (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U := fun h => hfS (by simp [h])
  have hfa : op d a b ≠ a := fun e => hfS (by rw [e]; simp)
  have hfb : op d a b ≠ b := fun e => hfS (by rw [e]; simp)
  have haU : a ∈ U := (Finset.mem_insert.1 ha1).resolve_left (Ne.symm hfa)
  have hbU : b ∈ U := (Finset.mem_insert.1 hb1).resolve_left (Ne.symm hfb)
  have eS : insert a (insert b U) = U := by
    rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
  obtain ⟨x, f, hx, hfx, hc⟩ := chrom htm hfm hl (hbi.min hl hm).2
  rw [Finset.card_insert_of_notMem hf] at hx
  refine ⟨f, ?_, ?_⟩
  · intro u hu _ _; rw [eS] at hu ⊢; have := hfx u (by simp [hu]); omega
  · intro u hu v hv hua hub hva hvb huv hh
    rw [eS] at hu hv
    have mapU : ∀ {w t0 f0}, w ≠ a → w ≠ b → TF tm fm t0 f0 →
        Uq (insert a (insert b U)) w t0 f0 → Uq (insert (op d a b) U) w t0 f0 := by
      intro w t0 f0 hwa hwb htf huq
      have hres := bi_uq (htm t0 htf.1) (hfm f0 htf.2) hl (fun e => absurd e hwa) (fun e => absurd e hwb) huq
      rwa [ite_eq_right (by rintro (rfl | rfl); exacts [hwa rfl, hwb rfl])] at hres
    obtain ⟨⟨t, f1, f2, tf1, tf2, u1, u2⟩, ⟨f0, t1, t2, tf3, tf4, u3, u4⟩⟩ := hh
    exact hc u (by simp [hu]) v (by simp [hv]) huv
      ⟨⟨t, f1, f2, tf1, tf2, mapU hua hub tf1 u1, mapU hva hvb tf2 u2⟩,
       ⟨f0, t1, t2, tf3, tf4, mapU hua hub tf3 u3, mapU hva hvb tf4 u4⟩⟩

end CoreTheory

-- Packed 6-bit lane arithmetic (base 64 = 2^6, guard 32, supports K <= 31!)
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

-- Fast Pure-Recursor Evaluator (v3)
structure W where
  tt : ℕ
  aux : ℕ
  wt : ℕ
  wf : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ

structure Lane where
  t : ℕ
  f : ℕ

structure UF where
  tb : ℕ
  uf : ℕ

structure X where
  w : W
  x : ℕ
  y : ℕ
  k1 : Bool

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

-- mode = false (|T| <= |F|): w.aux = (~w.tt) & fm, scanT over tBits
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
        ih fun rest => k (⟨w, x, y, true⟩ :: rest))
    v k

-- mode = true (|F| < |T|): w.aux = w.tt & tm, scanF over fBits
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
        ih fun rest => k (⟨w, x, y, true⟩ :: rest))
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

def appX (x y : List X) : List X :=
  List.rec (motive := fun _ => List X) y (fun e _ ih => e :: ih) x

def joinP (k : List Cm → Bool) (f : X) (cs : List Cm) : List X → List X → List Cm → Bool :=
  List.rec (motive := fun _ => List X → List X → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (appX c.a S) (appX c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (appX c.b S) (appX c.a O) R) false (hits f c.b)) (hits f c.a)) cs

def isBip (xs : List X) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool)
    (fun _ => true)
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

-- Clique detector: hasK2Plus 0 = K_2 (edge), 1 = K_3, 2 = K_4, 3 = K_5, 4 = K_6
def hasK2Plus (d : ℕ) : List X → Bool :=
  Nat.rec (motive := fun _ => List X → Bool) anyE
    (fun _ ih =>
      List.rec (motive := fun _ => Bool) false
        (fun f t jh => Bool.rec (motive := fun _ => Bool) jh true (fltHitK f t ih)))
    d

def actXs (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) []
    (fun u _ ih => Bool.rec (motive := fun _ => List X) (u :: ih) ih (Nat.beq u.x 0)) xs

def rmX (t : ℕ) (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) []
    (fun u _ ih => Bool.rec (motive := fun _ => List X) (u :: ih) ih (Nat.beq u.w.tt t)) xs

def rmX2 (t1 t2 : ℕ) (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) []
    (fun u _ ih => Bool.rec (motive := fun _ => List X)
      (Bool.rec (motive := fun _ => List X) (u :: ih) ih (Nat.beq u.w.tt t2))
      ih (Nat.beq u.w.tt t1)) xs

def tagK1Aux (pred : List X → Bool) (act : List X) (xs : List X) : List X :=
  List.rec (motive := fun _ => List X) []
    (fun u _ ih =>
      Bool.rec (motive := fun _ => List X)
        (⟨u.w, u.x, u.y, pred (rmX u.w.tt act)⟩ :: ih)
        (⟨u.w, u.x, u.y, false⟩ :: ih)
        (Nat.beq u.x 0)) xs

def tagK1 (pred : List X → Bool) (act : List X) (xs : List X) : List X :=
  Bool.rec (motive := fun _ => List X) (tagK1Aux pred act xs) xs (pred act)

def actXsK (xs : List X) : (List X → Bool) → Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
    (fun u _ ih k => Bool.rec (motive := fun _ => Bool) (ih fun r => k (u :: r)) (ih k) (Nat.beq u.x 0)) xs

def rmXK (t : ℕ) (xs : List X) : (List X → Bool) → Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
    (fun u _ ih k => Bool.rec (motive := fun _ => Bool) (ih fun r => k (u :: r)) (ih k) (Nat.beq u.w.tt t)) xs

def rmX2K (t1 t2 : ℕ) (xs : List X) : (List X → Bool) → Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
    (fun u _ ih k => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih fun r => k (u :: r)) (ih k) (Nat.beq u.w.tt t2))
      (ih k) (Nat.beq u.w.tt t1)) xs

def tagK1AuxK (pred : List X → Bool) (act : List X) (xs : List X) : (List X → Bool) → Bool :=
  List.rec (motive := fun _ => (List X → Bool) → Bool) (fun k => k [])
    (fun u _ ih k =>
      Bool.rec (motive := fun _ => Bool)
        (rmXK u.w.tt act fun m =>
          Bool.rec (motive := fun _ => Bool)
            (ih fun rest => k (⟨u.w, u.x, u.y, false⟩ :: rest))
            (ih fun rest => k (⟨u.w, u.x, u.y, true⟩ :: rest))
            (pred m))
        (ih fun rest => k (⟨u.w, u.x, u.y, false⟩ :: rest))
        (Nat.beq u.x 0)) xs

def tagK1K (pred : List X → Bool) (act : List X) (xs : List X) (k : List X → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tagK1AuxK pred act xs k) (k xs) (pred act)

def tst (e n : ℕ) (xs : List X) (F : List X → (ℕ → ℕ → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (F xs (fun _ _ => true))
            (actXsK xs fun act =>
             Bool.rec (motive := fun _ => Bool)
               (tagK1K (fun m => Bool.not (hasK2Plus 3 m)) act xs fun xs' =>
                 F xs' (fun t1 t2 => rmX2K t1 t2 act fun m => Bool.not (hasK2Plus 2 m)))
               false (hasK2Plus 4 act))
            (Nat.beq (Nat.add n 4) e))
          (actXsK xs fun act =>
           Bool.rec (motive := fun _ => Bool)
             (tagK1K (fun m => Bool.not (hasK2Plus 2 m)) act xs fun xs' =>
               F xs' (fun t1 t2 => rmX2K t1 t2 act fun m => isBip m []))
             false (hasK2Plus 3 act))
          (Nat.beq (Nat.add n 3) e))
        (actXsK xs fun act =>
         Bool.rec (motive := fun _ => Bool)
           (tagK1K (fun m => isBip m []) act xs fun xs' =>
             F xs' (fun t1 t2 => rmX2K t1 t2 act fun m => Bool.not (anyE m)))
           false (hasK2Plus 2 act))
        (Nat.beq (Nat.add n 2) e))
      (actXsK xs fun act =>
       Bool.rec (motive := fun _ => Bool)
         false
         (tagK1K (fun m => Bool.not (anyE m)) act xs fun xs' => F xs' (fun _ _ => false))
         (isBip act []))
      (Nat.beq (Nat.succ n) e))
    (actXsK xs fun act =>
     Bool.rec (motive := fun _ => Bool) (F xs (fun _ _ => false)) false (anyE act))
    (Nat.beq n e)

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def domBy (wt wf : ℕ) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun u _ ih =>
      Bool.rec (motive := fun _ => Bool) ih
        (Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land u.wf wf) u.wf))
        (Nat.beq (Nat.land wt u.wt) wt)) v

def andEk0 (da dc : ℕ) (ln : Lane) (ac1 : Bool) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (Nat.land dc ln.f) 0))
      1 (Nat.beq (Nat.land da ln.f) 0))
    0 ac1

def orEk0 (da dc : ℕ) (ln : Lane) (ac1 : Bool) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq (Nat.land dc ln.t) 0))
      1 (Nat.beq (Nat.land da ln.t) 0))
    0 ac1

def updANDStep (da dc wtt : ℕ) (ln : Lane) (ac1 : Bool) (na ek : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (st (Nat.shiftLeft na 6) fun na' =>
     st (Nat.add (Nat.shiftLeft ek 6) (andEk0 da dc ln ac1)) fun ek' => k na' ek')
    (st (Nat.add (Nat.shiftLeft na 6) 1) fun na' =>
     st (Nat.add (Nat.shiftLeft ek 6) (Bool.rec (motive := fun _ => ℕ) 1 0 ac1)) fun ek' => k na' ek')
    (Nat.beq (Nat.land wtt ln.t) 0)

def updORStep (da dc wtt : ℕ) (ln : Lane) (ac1 : Bool) (nb ek : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (st (Nat.shiftLeft nb 6) fun nb' =>
     st (Nat.add (Nat.shiftLeft ek 6) (orEk0 da dc ln ac1)) fun ek' => k nb' ek')
    (st (Nat.add (Nat.shiftLeft nb 6) 1) fun nb' =>
     st (Nat.add (Nat.shiftLeft ek 6) (Bool.rec (motive := fun _ => ℕ) 1 0 ac1)) fun ek' => k nb' ek')
    (Nat.beq (Nat.land wtt ln.f) ln.f)

def updANDLoop (da dc wtt : ℕ) : List Lane → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → ℕ → Bool) → Bool)
    (fun _ k => k 0 0)
    (fun ln _ ih ac k =>
      st (Nat.shiftRight ac 6) fun ac' =>
        ih ac' fun na ek =>
          updANDStep da dc wtt ln (Nat.beq (Nat.land ac 1) 1) na ek k)

def updORLoop (da dc wtt : ℕ) : List Lane → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → ℕ → Bool) → Bool)
    (fun _ k => k 0 0)
    (fun ln _ ih ac k =>
      st (Nat.shiftRight ac 6) fun ac' =>
        ih ac' fun nb ek =>
          updORStep da dc wtt ln (Nat.beq (Nat.land ac 1) 1) nb ek k)

def updAND (att ctt wtt : ℕ) (L : List Lane) (ac : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool)
    (k 0 0)
    (fun _ _ _ => st (Nat.xor att wtt) fun da => st (Nat.xor ctt wtt) fun dc => updANDLoop da dc wtt L ac k)
    L

def updOR (att ctt wtt : ℕ) (L : List Lane) (ac : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool)
    (k 0 0)
    (fun _ _ _ => st (Nat.xor wtt att) fun da => st (Nat.xor wtt ctt) fun dc => updORLoop da dc wtt L ac k)
    L

def rm (x y : ℕ) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
    (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v

def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o])
    (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v

def child (f : ℕ → List W → Bool) (g : ℕ) (mk : (List W → Bool) → Bool) (z : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)

def childK2 (f : ℕ → List W → Bool) (g : ℕ) (ok2 : ℕ → ℕ → Bool) (at0 ct0 : ℕ) (mk : (List W → Bool) → Bool) (z : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (ok2 at0 ct0))
    (Nat.beq (Nat.land z g) g)

def auxOf (mode : Bool) (dom tt : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.xor dom (Nat.land tt dom)) (Nat.land tt dom) mode

def canAny (e n : ℕ) (oa oc k1a k1c : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      false
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false k1c k1a) (Nat.ble (Nat.succ n) e))
          true (Bool.rec (motive := fun _ => Bool) false k1c oa))
        true (Bool.rec (motive := fun _ => Bool) false k1a oc))
      (Nat.ble n e))
    true (Bool.rec (motive := fun _ => Bool) false oc oa)

def kids (c : ((List W → Bool) → Bool) → ℕ → Bool) (c2 : ((List W → Bool) → Bool) → ℕ → Bool)
    (e n z x y a c' : ℕ) (oa oc k1a k1c : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (c2 mk (Nat.sub (Nat.sub z x) y)) k1c) k1a)
        (Nat.ble (Nat.succ n) e))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) k1c) oa)
          true
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) k1a) oc))
        (Nat.ble n e)))
    true
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (c (fun h => mk (fun r => rm a c' r h)) z) oc) oa)

def midBody (mode : Bool) (dom : ℕ) (f : ℕ → List W → Bool) (g e n z : ℕ) (v : List W) (ok2 : ℕ → ℕ → Bool)
    (a c : W) (oa oc k1a k1c : Bool) (tt wt wf x y ek : ℕ) : Bool :=
  st x fun x1 => st y fun y1 => st (Nat.lor x1 y1) fun wc =>
  st (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) wc) ek) fun z' =>
    Bool.rec (motive := fun _ => Bool) false
      (kids (child f g) (childK2 f g ok2 a.tt c.tt) e n z' a.c c.c a.tt c.tt oa oc k1a k1c
        (fun h => st (auxOf mode dom tt) fun aux => ins ⟨tt, aux, wt, wf, x1, y1, wc, 0⟩ v h))
      (Nat.beq (Nat.land z' g) g)

def midCore (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (f : ℕ → List W → Bool) (g e n z : ℕ) (v : List W)
    (ok2 : ℕ → ℕ → Bool) (d : Bool) (a c : W) (oa oc k1a k1c : Bool) (tt : ℕ) : Bool :=
  st tt fun tt =>
    st (Nat.land tt tm) fun wt =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.land tt fm) fun wf =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (st (Nat.lor a.c c.c) fun ac =>
                Bool.rec (motive := fun _ => Bool)
                  (updAND a.tt c.tt tt Ptf ac fun x ek =>
                    midBody mode dom f g e n z v ok2 a c oa oc k1a k1c tt wt wf x (Nat.land a.b c.b) ek)
                  (updOR a.tt c.tt tt Ptf ac fun y ek =>
                    midBody mode dom f g e n z v ok2 a c oa oc k1a k1c tt wt wf (Nat.land a.a c.a) y ek)
                  d)
              false (domBy wt wf v))
            false (Nat.beq wf fm))
        false (Nat.beq wt 0)

def mid (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (f : ℕ → List W → Bool) (g e n z : ℕ) (v : List W)
    (ok2 : ℕ → ℕ → Bool) (d : Bool) (a c : W) (oa oc k1a k1c : Bool) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (midCore mode dom tm fm Ptf f g e n z v (fun _ _ => true) d a c false false true true tt)
              (ok2 a.tt c.tt))
            k1c) k1a) (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (midCore mode dom tm fm Ptf f g e n z v ok2 d a c false true true k1c tt)
          k1a) (Nat.ble n e))
      oc)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (midCore mode dom tm fm Ptf f g e n z v ok2 d a c true false k1a true tt)
          k1c) (Nat.ble n e))
      (midCore mode dom tm fm Ptf f g e n z v ok2 d a c true true k1a k1c tt)
      oc)
    oa

def midP (mode : Bool) (dom tm fm ls : ℕ) (Ptf : List Lane) (f : ℕ → ℕ → List W → Bool) (g e n z : ℕ) (v : List W)
    (ok2 : ℕ → ℕ → Bool) (d : Bool) (a c : W) (oa oc k1a k1c : Bool) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st tt fun tt => Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (midCore mode dom tm fm Ptf (f tt) g e n z v (fun _ _ => true) d a c false false true true tt)
                (ok2 a.tt c.tt))
              (porOk ls a.tt c.tt tt))
            k1c) k1a) (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (st tt fun tt => Bool.rec (motive := fun _ => Bool) false
            (midCore mode dom tm fm Ptf (f tt) g e n z v ok2 d a c false true true k1c tt)
            (porOk ls a.tt c.tt tt))
          k1a) (Nat.ble n e))
      oc)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (st tt fun tt => Bool.rec (motive := fun _ => Bool) false
            (midCore mode dom tm fm Ptf (f tt) g e n z v ok2 d a c true false k1a true tt)
            (porOk ls a.tt c.tt tt))
          k1c) (Nat.ble n e))
      (st tt fun tt => Bool.rec (motive := fun _ => Bool) false
        (midCore mode dom tm fm Ptf (f tt) g e n z v ok2 d a c true true k1a k1c tt)
        (porOk ls a.tt c.tt tt))
      oc)
    oa

def pair (h : Bool → W → W → Bool → Bool → Bool → Bool → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya k1a => X.rec (motive := fun _ => Bool) (fun c xc yc k1c =>
    Bool.rec (motive := fun _ => Bool)
      (h true a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) k1a k1c (Nat.lor a.tt c.tt))
      true
      (h false a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) k1a k1c (Nat.land a.tt c.tt))) cx) ax

def pairO (lb : ℕ) (h : ℕ → Bool → W → W → Bool → Bool → Bool → Bool → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya k1a => X.rec (motive := fun _ => Bool) (fun c xc yc k1c =>
    Bool.rec (motive := fun _ => Bool)
      (st (gkeyF a.r c.r true) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ gk) true a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) k1a k1c (Nat.lor a.tt c.tt))
          (Nat.ble lb gk))
      true
      (st (gkeyF a.r c.r false) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (h (Nat.succ gk) false a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) k1a k1c (Nat.land a.tt c.tt))
          (Nat.ble lb gk))) cx) ax

def pairOC (lb H : ℕ) (h : ℕ → Bool → W → W → Bool → Bool → Bool → Bool → ℕ → Bool) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a xa ya k1a => X.rec (motive := fun _ => Bool) (fun c xc yc k1c =>
    Bool.rec (motive := fun _ => Bool)
      (st (gkeyF a.r c.r true) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (h (Nat.succ gk) true a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) k1a k1c (Nat.lor a.tt c.tt))
            (hb H gk))
          (Nat.ble lb gk))
      true
      (st (gkeyF a.r c.r false) fun gk =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (h (Nat.succ gk) false a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) k1a k1c (Nat.land a.tt c.tt))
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

def nodeP (mode : Bool) (dom tm fm ls0 : ℕ) (Ptf : List Lane) (f : ℕ → ℕ → List W → Bool) (g e n z : ℕ) (v : List W) (xs : List X) (ok2 : ℕ → ℕ → Bool) : Bool :=
  pairsN (pair (midP mode dom tm fm ls0 Ptf f g e n z v ok2)) xs

def nodeO (mode : Bool) (dom tm fm lb : ℕ) (Ptf : List Lane) (f : ℕ → ℕ → List W → Bool) (g e n z : ℕ) (v : List W) (xs : List X) (ok2 : ℕ → ℕ → Bool) : Bool :=
  pairsS (pairO lb (fun nl => mid mode dom tm fm Ptf (f nl) g e n z v ok2)) xs

def nodeOC (mode : Bool) (dom tm fm lb H : ℕ) (Ptf : List Lane) (f : ℕ → ℕ → List W → Bool) (g e n z : ℕ) (v : List W) (xs : List X) (ok2 : ℕ → ℕ → Bool) : Bool :=
  pairsS (pairOC lb H (fun nl => mid mode dom tm fm Ptf (f nl) g e n z v ok2)) xs

def lenW (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) v

def look (mode : Bool) (dom tm fm g : ℕ) (Ptf : List Lane) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k ls0 z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun xs' ok2 =>
              st (Nat.sub k 1) fun k1 =>
                nodeP mode dom tm fm ls0 Ptf (ih k1) g k n z v xs' ok2)
          true (Nat.ble n 1))
    fuel

def look1 (mode : Bool) (dom tm fm g K : ℕ) (Ptf : List Lane) (bits : List ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k lb z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun xs' ok2 =>
              st (Nat.sub k 1) fun k1 =>
                Bool.rec (motive := fun _ => Bool)
                  (nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf bits K k1) g k n z v xs' ok2)
                  true
                  (nodeO mode dom tm fm lb Ptf (ih k1) g k n z v xs' ok2))
          true (Nat.ble n 1))
    fuel

def topC2 (mode : Bool) (dom tm fm g K H2 ph2 : ℕ) (Ptf : List Lane) (bits : List ℕ) (k lb z : ℕ) (v : List W) : Bool :=
  st (lenW v) fun n =>
    Bool.rec (motive := fun _ => Bool)
      (withXs mode dom bits v fun xs =>
        tst (Nat.succ k) n xs fun xs' ok2 =>
          st (Nat.sub k 1) fun k1 =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false
                (nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf bits K k1) g k n z v xs' ok2)
                (Nat.beq ph2 1))
              true
              (nodeOC mode dom tm fm lb H2 Ptf (look1 mode dom tm fm g K Ptf bits K k1) g k n z v xs' ok2))
      true (Nat.ble n 1)

def topC (mode : Bool) (dom tm fm g K H1 H2 ph2 : ℕ) (Ptf : List Lane) (bits : List ℕ) (z : ℕ) (v : List W) : Bool :=
  st (lenW v) fun n =>
    Bool.rec (motive := fun _ => Bool)
      (withXs mode dom bits v fun xs =>
        tst (Nat.succ K) n xs fun xs' ok2 =>
          st (Nat.sub K 1) fun k1 =>
            nodeOC mode dom tm fm 0 H1 Ptf (topC2 mode dom tm fm g K H2 ph2 Ptf bits k1) g K n z v xs' ok2)
      true (Nat.ble n 1)

def pL (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 6) d) L

def bit01 (b : Bool) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 1 b

def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)

def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1

def mkLanes (P : List ℕ) : List Lane :=
  P.map fun n => let tn := Nat.land T n; ⟨tn, Nat.xor n tn⟩

def mkW (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (mz tt : ℕ) : W :=
  let a := pL (Ptf.map fun ln => bit01 (Nat.beq (Nat.land tt ln.t) 0))
  let b := pL (Ptf.map fun ln => bit01 (Nat.beq (Nat.land tt ln.f) ln.f))
  ⟨tt, auxOf mode dom tt, Nat.land tt tm, Nat.land tt fm, a, b, Nat.lor a b, rIdx mz tt⟩

def addS (o : W) (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [o]
    (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih)
      (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.tt w.tt))
      (Nat.ble w.tt o.tt)) v

def avl (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (mz : ℕ) (L : List ℕ) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih =>
      let tt := Nat.land w mz
      Bool.rec (motive := fun _ => List W)
        (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom tm fm Ptf mz tt) ih) ih (Nat.beq (Nat.land tt fm) fm))
        ih (Nat.beq (Nat.land tt tm) 0)) L

def frcL (L : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => st x fun x => ih fun r => k (x :: r)) L k

def frcLanes (L : List Lane) (k : List Lane → Bool) : Bool :=
  List.rec (motive := fun _ => (List Lane → Bool) → Bool) (fun k => k [])
    (fun ln _ ih k => st ln.t fun t => st ln.f fun f => ih fun r => k (⟨t, f⟩ :: r)) L k

def frcW (v : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w.tt fun tt => st w.aux fun aux => st w.wt fun wt => st w.wf fun wf =>
      st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => ih fun rs => k (⟨tt, aux, wt, wf, a, b, c, r⟩ :: rs)) v k

def mkBits (m : ℕ) : List ℕ :=
  (List.range NCELLS).foldr (fun i acc => if Nat.testBit m i then (1 <<< i) :: acc else acc) []

def memNat (x : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq x y)) L

def anySub (g K : ℕ) (reqTts : List ℕ) (v : List W) (n z : ℕ) (h : ℕ → List W → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → List W → Bool) → Bool)
    (fun n z h => Bool.rec (motive := fun _ => Bool) false (h z []) (Nat.ble 2 n))
    (fun w _ ih n z h =>
      let skip := Bool.rec (motive := fun _ => Bool) (ih n z h) false (memNat w.tt reqTts)
      Bool.rec (motive := fun _ => Bool)
        skip
        (st (Nat.sub z w.c) fun z' =>
          Bool.rec (motive := fun _ => Bool)
            skip
            (Bool.rec (motive := fun _ => Bool) skip true (ih (Nat.succ n) z' (fun z0 r => h z0 (w :: r))))
            (Nat.beq (Nat.land z' g) g))
        (Nat.ble (Nat.succ n) (Nat.succ K)))
    v n z h

def anyHit (L : List ℕ) (mz tm : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land w mz) tm)) L

def chk (reqTts : List ℕ) (Q : List (ℕ × ℕ)) (mz K H1 H2 ph2 : ℕ) : Bool :=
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
         let Ptf := mkLanes P
         let g := pL (Q.map fun _ => 32)
         let B := pL (Q.map fun e => 32 + (K - e.2))
         let v := avl mode dom tm fm Ptf mz rawP
         frcW v fun v => frcLanes Ptf fun Ptf => frcL bits fun bits => frcL reqTts fun reqTts =>
           st dom fun dom => st tm fun tm => st fm fun fm => st g fun g => st B fun B =>
             Bool.rec (motive := fun _ => Bool)
               (anySub g K reqTts v 0 B (fun z acc => topC false dom tm fm g K H1 H2 ph2 Ptf bits z acc))
               (anySub g K reqTts v 0 B (fun z acc => topC true dom tm fm g K H1 H2 ph2 Ptf bits z acc))
               mode)
        true (anyHit rawP mz tm))
      true (Nat.beq tm mz))
    true (Nat.beq tm 0)

end FastEval

-- Forced-wire and submask-lifting checkers (evaluated by decide once per lemma)
def sepB (w t f : ℕ) : Bool := Bool.and (w.testBit t) (Bool.not (w.testBit f))
def domCstB (tn fn w : ℕ) : Bool := Bool.or (Nat.beq (Nat.land w tn) 0) (Nat.beq (Nat.land w fn) fn)
def isForcedB (m tm fm w t f : ℕ) : Bool :=
  Bool.and (tm.testBit t) (Bool.and (fm.testBit f)
    (rawP.all fun u => Bool.or (Bool.not (sepB (Nat.land u m) t f)) (Nat.beq (Nat.land u m) w)))
def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => Bool.and (xs.all fun y => Bool.not (Nat.beq x y)) (nodupNat xs)
def chkReq (m : ℕ) (req : List (ℕ × ℕ × ℕ)) : Bool :=
  let tm := Nat.land T m
  let fm := Nat.xor m tm
  req.all fun p => isForcedB m tm fm p.1 p.2.1 p.2.2
def chkLift (m m' : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  let tm := Nat.land T m
  let fm := Nat.xor m tm
  let tn := Nat.land tm m'
  let fn := Nat.xor m' tn
  Bool.and (Nat.beq (Nat.land m' m) m')
    (Bool.and (Bool.not (Nat.beq tm 0))
      (Bool.and (Bool.not (Nat.beq tm m))
        (Bool.and (nodupNat (ws.map Prod.fst))
          (ws.all fun p => Bool.and (isForcedB m tm fm p.1 p.2.1 p.2.2) (domCstB tn fn p.1)))))

-- Shard coverage checker
def allKeys : List ℕ :=
  ((List.range MAXR).flatMap fun i =>
    (List.range MAXR).flatMap fun j =>
      if i < j then [gkey (i + 1) (j + 1) false, gkey (i + 1) (j + 1) true] else [])

def mFull (M : List (ℕ × ℕ × ℕ)) : Bool :=
  allKeys.all fun k1 =>
    M.any (fun p => hb p.1 k1 && Nat.beq p.2.1 FF && Nat.beq p.2.2 1) ||
    (M.any (fun p => hb p.1 k1 && Nat.beq p.2.2 1) &&
     allKeys.all fun k2 => Nat.ble k2 k1 || M.any (fun p => hb p.1 k1 && hb p.2.1 k2))



-- Part 2: Soundness of FastEval, 2-level shard coverage, projection lemmas, and circuit bridge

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

lemma frcLanes_eq (L : List Lane) : ∀ k : List Lane → Bool, frcLanes L k = k L := by
  induction L with
  | nil => intro k; rfl
  | cons ln ls ih =>
    intro k
    change st ln.t (fun t => st ln.f (fun f => frcLanes ls (fun r => k (⟨t, f⟩ :: r)))) = _
    simp only [st_eq, ih]

lemma frcW_eq (v : List W) : ∀ k : List W → Bool, frcW v k = k v := by
  induction v with
  | nil => intro k; rfl
  | cons w ws ih =>
    intro k
    change st w.tt (fun tt => st w.aux (fun aux => st w.wt (fun wt => st w.wf (fun wf =>
      st w.a (fun a => st w.b (fun b => st w.c (fun c => st w.r (fun r =>
        frcW ws (fun rs => k (⟨tt, aux, wt, wf, a, b, c, r⟩ :: rs)))))))))) = _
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

-- Mode false (T-side scan)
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

-- Mode true (F-side scan)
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
    ∃ xs, mkXsT ufs v k = k xs ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧ ∀ a ∈ xs, a.k1 = true := by
  intro v
  induction v with
  | nil => intro k _; exact ⟨[], rfl, rfl, by simp, by simp⟩
  | cons w ws ih =>
    intro k hw
    have hw0 := hw w (by simp)
    have hstep : mkXsT ufs (w :: ws) k = wireXYT w.tt w.aux ufs 0 0 (fun x y => mkXsT ufs ws (fun rest => k (⟨w, x, y, true⟩ :: rest))) := rfl
    obtain ⟨x, y, hxy, hx, hy⟩ := wireXYT_spec hw0.1 hw0.2 ufs 0 0 (fun x y => mkXsT ufs ws (fun rest => k (⟨w, x, y, true⟩ :: rest))) (fun u hu => by
      obtain ⟨t, _, htm, htb, hsp⟩ := hufs.1 u hu; exact ⟨t, htm, htb, hsp⟩)
    simp only [hstep, hxy]
    obtain ⟨rest, hrest, hmap, hok, hk1⟩ := ih (fun rest => k (⟨w, x, y, true⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
      rintro t f ⟨z, _, huz⟩ hsw
      by_cases e : w.tt = z
      · exact e ▸ huz
      · exact absurd hsw (huz.2 w.tt hw0.1 e)
    refine ⟨⟨w, x, y, true⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_, fun a ha => (List.mem_cons.1 ha).elim (fun e => by rw [e]) (hk1 a)⟩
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
    ∃ xs, mkXsF ufs v k = k xs ∧ xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧ ∀ a ∈ xs, a.k1 = true := by
  intro v
  induction v with
  | nil => intro k _; exact ⟨[], rfl, rfl, by simp, by simp⟩
  | cons w ws ih =>
    intro k hw
    have hw0 := hw w (by simp)
    have hstep : mkXsF ufs (w :: ws) k = wireXYF w.tt w.aux ufs 0 0 (fun x y => mkXsF ufs ws (fun rest => k (⟨w, x, y, true⟩ :: rest))) := rfl
    obtain ⟨x, y, hxy, hx, hy⟩ := wireXYF_spec hw0.1 hw0.2 ufs 0 0 (fun x y => mkXsF ufs ws (fun rest => k (⟨w, x, y, true⟩ :: rest))) (fun u hu => by
      obtain ⟨f, _, hfm, hfb, hsp⟩ := hufs.1 u hu; exact ⟨f, hfm, hfb, hsp⟩)
    simp only [hstep, hxy]
    obtain ⟨rest, hrest, hmap, hok, hk1⟩ := ih (fun rest => k (⟨w, x, y, true⟩ :: rest)) (fun u hu => hw u (by simp [hu]))
    have inj_shl : ∀ a b, (1 <<< a : ℕ) = 1 <<< b ↔ a = b := fun a b => by
      constructor
      · intro he; have := congrArg (fun n => n.testBit a) he; rw [testBit_one_shl, testBit_one_shl] at this; simpa using this
      · rintro rfl; rfl
    have huniq_w : ∀ {t f}, (∃ z ∈ S, Uq S z t f) → Sep w.tt t f → Uq S w.tt t f := by
      rintro t f ⟨z, _, huz⟩ hsw
      by_cases e : w.tt = z
      · exact e ▸ huz
      · exact absurd hsw (huz.2 w.tt hw0.1 e)
    refine ⟨⟨w, x, y, true⟩ :: rest, hrest, by simp [hmap], fun a ha => ?_, fun a ha => (List.mem_cons.1 ha).elim (fun e => by rw [e]) (hk1 a)⟩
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
      xs.map X.w = v ∧ (∀ a ∈ xs, XOk tm fm S a) ∧ ∀ a ∈ xs, a.k1 = true := by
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

-- Soundness of hit, rect, bipStar, hasK4Inc, tst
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

lemma appX_mem {x y : List X} {e : X} : e ∈ appX x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [appX]
  | cons a x ih => change e ∈ a :: appX x y ↔ _; simp only [List.mem_cons, ih, or_assoc]

-- Part 2b: Graph pruning soundness (isBip, hasK2Plus, per-vertex k1, per-pair ok2, tst_sound)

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

def CmCol (r : List X) (col : ℕ → ℕ) (c : Cm) : Prop :=
  ∃ κ ≤ 1, (∀ e ∈ c.a, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ) ∧ (∀ e ∈ c.b, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - κ)

lemma isBip_true {col : ℕ → ℕ} :
    ∀ (xs r : List X) (cs : List Cm),
      (∀ w ∈ xs, col w.w.tt ≤ 1) →
      (∀ c ∈ cs, CmCol r col c) →
      (∀ w ∈ xs, ∀ w' ∈ r, w.x ≠ 0 → w'.x ≠ 0 → hit w w' = true → col w.w.tt ≠ col w'.w.tt) →
      xs.Pairwise (fun a b => a.x ≠ 0 → b.x ≠ 0 → hit b a = true → col b.w.tt ≠ col a.w.tt) →
      isBip xs cs = true := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons f xs ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    have hf1 : col f.w.tt ≤ 1 := h1 f (by simp)
    have upCm : ∀ c ∈ cs, CmCol (f :: r) col c := fun c hc => by
      obtain ⟨κ, hκ, ha, hb⟩ := h2 c hc
      exact ⟨κ, hκ, fun e he => by obtain ⟨q1, q2, q3⟩ := ha e he; exact ⟨by simp [q1], q2, q3⟩,
                   fun e he => by obtain ⟨q1, q2, q3⟩ := hb e he; exact ⟨by simp [q1], q2, q3⟩⟩
    cases h0 : Nat.beq f.x 0 with
    | true =>
      have hfx0 : f.x = 0 := Nat.eq_of_beq_eq_true h0
      change (Bool.rec (motive := fun _ => Bool) (joinP (isBip xs) f cs [f] [] []) (isBip xs cs) (Nat.beq f.x 0)) = true
      rw [h0]
      exact ih (f :: r) cs (fun x hx => h1 x (by simp [hx])) upCm (fun x hx w' hw' => by
        simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
        · intro _ hfx; exact absurd hfx0 hfx
        · exact h3 x (by simp [hx]) w' hw') h4.2
    | false =>
      have hfx : f.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      have hstep : ∀ (cs0 : List Cm) (S O : List X) (Q : List Cm),
          (∀ c ∈ cs0, CmCol r col c) →
          (∀ c ∈ Q, CmCol (f :: r) col c) →
          (∀ e ∈ S, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = col f.w.tt) →
          (∀ e ∈ O, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = 1 - col f.w.tt) →
          ∃ cs', (∀ k : List Cm → Bool, joinP k f cs0 S O Q = k cs') ∧ ∀ c ∈ cs', CmCol (f :: r) col c := by
        intro cs0
        induction cs0 with
        | nil =>
          intro S O Q _ hQ hS hO
          refine ⟨⟨S, O⟩ :: Q, fun _ => rfl, fun c hc => ?_⟩
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨col f.w.tt, hf1, hS, hO⟩
          · exact hQ c hc
        | cons c cs0 ih0 =>
          intro S O Q hcs0 hQ hS hO
          obtain ⟨κ, hκ, ha, hb⟩ := hcs0 c (by simp)
          have hcs' : ∀ c' ∈ cs0, CmCol r col c' := fun c' h' => hcs0 c' (by simp [h'])
          have hA : hits f c.a = true → κ = 1 - col f.w.tt := by
            intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := ha x hx
            have := h3 f (by simp) x xr hfx xx hhx; omega
          have hB : hits f c.b = true → κ = col f.w.tt := by
            intro h; obtain ⟨x, hx, hhx⟩ := hits_eq_true.1 h; obtain ⟨xr, xx, xc⟩ := hb x hx
            have := h3 f (by simp) x xr hfx xx hhx; omega
          have up : ∀ {κ' : ℕ} {L : List X}, (∀ e ∈ L, e ∈ r ∧ e.x ≠ 0 ∧ col e.w.tt = κ') →
              ∀ e ∈ L, e ∈ f :: r ∧ e.x ≠ 0 ∧ col e.w.tt = κ' := fun h e he => by
            obtain ⟨q1, q2, q3⟩ := h e he; exact ⟨by simp [q1], q2, q3⟩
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
              obtain ⟨cs', hcs'eq, hcs'ok⟩ := ih0 (appX c.b S) (appX c.a O) Q hcs' hQ
                (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up hb e h; exact ⟨q1, q2, by omega⟩) (hS e))
                (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up ha e h; exact ⟨q1, q2, by omega⟩) (hO e))
              exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok⟩
          | false =>
            cases hb1 : hits f c.b with
            | true =>
              have k2 := hB hb1
              obtain ⟨cs', hcs'eq, hcs'ok⟩ := ih0 (appX c.a S) (appX c.b O) Q hcs' hQ
                (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up ha e h; exact ⟨q1, q2, by omega⟩) (hS e))
                (fun e he => (appX_mem.1 he).elim (fun h => by obtain ⟨q1, q2, q3⟩ := up hb e h; exact ⟨q1, q2, by omega⟩) (hO e))
              exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok⟩
            | false =>
              obtain ⟨cs', hcs'eq, hcs'ok⟩ := ih0 S O (c :: Q) hcs'
                (fun c' hc' => (List.mem_cons.1 hc').elim (fun e => e ▸ ⟨κ, hκ, up ha, up hb⟩) (hQ c')) hS hO
              exact ⟨cs', fun k => by rw [stepEq, ha1, hb1]; exact hcs'eq k, hcs'ok⟩
      obtain ⟨cs', hcs'eq, hcs'ok⟩ := hstep cs [f] [] [] h2 (by simp)
        (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨by simp, hfx, rfl⟩) (by simp)
      change (Bool.rec (motive := fun _ => Bool) (joinP (isBip xs) f cs [f] [] []) (isBip xs cs) (Nat.beq f.x 0)) = true
      rw [h0]; dsimp only; rw [hcs'eq]
      exact ih (f :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs'ok (fun x hx w' hw' => by
        simp only [List.mem_cons] at hw'; rcases hw' with rfl | hw'
        · exact fun hxx _ hh' => h4.1 x hx hfx hxx hh'
        · exact h3 x (by simp [hx]) w' hw') h4.2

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

lemma hasK2Plus_false {col : X → ℕ} :
    ∀ (d : ℕ) (Sc : Finset ℕ) (m : List X),
      Sc.card ≤ d + 1 →
      (∀ a ∈ m, col a ∈ Sc) →
      m.Pairwise (fun a b => hit a b = true → col a ≠ col b) →
      hasK2Plus d m = false := by
  intro d
  induction d with
  | zero =>
    intro Sc m hcard hcol hpw
    refine anyE_false (hpw.imp_of_mem fun {a b} ha hb hab => ?_)
    cases hh : hit a b with
    | false => rfl
    | true =>
      have hne : col a ≠ col b := hab hh
      have hsub : ({col a, col b} : Finset ℕ) ⊆ Sc := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl; exacts [hcol a ha, hcol b hb]
      have h2 : ({col a, col b} : Finset ℕ).card = 2 := Finset.card_pair hne
      have := Finset.card_le_card hsub; omega
  | succ d ih =>
    intro Sc m hcard hcol hpw
    induction m with
    | nil => rfl
    | cons f t ihm =>
      rw [List.pairwise_cons] at hpw
      change (Bool.rec (motive := fun _ => Bool) (hasK2Plus (d + 1) t) true (fltHitK f t (hasK2Plus d))) = false
      rw [bR, fltHitK_eq]
      have hfS : col f ∈ Sc := hcol f (by simp)
      have hcard' : (Sc.erase (col f)).card ≤ d + 1 := by
        rw [Finset.card_erase_of_mem hfS]; omega
      have hsub : hasK2Plus d (t.filter (hit f)) = false := by
        refine ih (Sc.erase (col f)) (t.filter (hit f)) hcard' ?_ (hpw.2.sublist List.filter_sublist)
        intro x hx; rw [List.mem_filter] at hx
        exact Finset.mem_erase.2 ⟨(hpw.1 x hx.1 hx.2).symm, hcol x (by simp [hx.1])⟩
      rw [hsub, Bool.cond_false]
      exact ihm (fun x hx => hcol x (by simp [hx])) hpw.2

lemma hasK2Plus_false_le {col : X → ℕ} {d : ℕ} {m : List X}
    (hcol : ∀ a ∈ m, col a ≤ d)
    (hpw : m.Pairwise (fun a b => hit a b = true → col a ≠ col b)) :
    hasK2Plus d m = false :=
  hasK2Plus_false d (Finset.range (d + 1)) m (by simp)
    (fun a ha => Finset.mem_range.2 (by have := hcol a ha; omega)) hpw

lemma actXs_eq (xs : List X) : actXs xs = xs.filter (fun u => !Nat.beq u.x 0) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    change (Bool.rec (motive := fun _ => List X) (u :: actXs xs) (actXs xs) (Nat.beq u.x 0)) = _
    rw [ih, List.filter_cons]; cases Nat.beq u.x 0 <;> rfl

lemma rmX_eq (t : ℕ) (xs : List X) : rmX t xs = xs.filter (fun u => !Nat.beq u.w.tt t) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    change (Bool.rec (motive := fun _ => List X) (u :: rmX t xs) (rmX t xs) (Nat.beq u.w.tt t)) = _
    rw [ih, List.filter_cons]; cases Nat.beq u.w.tt t <;> rfl

lemma rmX2_eq (t1 t2 : ℕ) (xs : List X) :
    rmX2 t1 t2 xs = xs.filter (fun u => !(Nat.beq u.w.tt t1 || Nat.beq u.w.tt t2)) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    change (Bool.rec (motive := fun _ => List X)
      (Bool.rec (motive := fun _ => List X) (u :: rmX2 t1 t2 xs) (rmX2 t1 t2 xs) (Nat.beq u.w.tt t2))
      (rmX2 t1 t2 xs) (Nat.beq u.w.tt t1)) = _
    rw [ih, List.filter_cons]; cases Nat.beq u.w.tt t1 <;> cases Nat.beq u.w.tt t2 <;> rfl

lemma tagK1Aux_spec (pred : List X → Bool) (act xs : List X) :
    (tagK1Aux pred act xs).map X.w = xs.map X.w ∧
    ∀ a ∈ tagK1Aux pred act xs, ∃ a0 ∈ xs, a.w = a0.w ∧ a.x = a0.x ∧ a.y = a0.y ∧
      (a.k1 = true ↔ a0.x ≠ 0 ∧ pred (rmX a0.w.tt act) = true) := by
  induction xs with
  | nil => exact ⟨rfl, by simp [tagK1Aux]⟩
  | cons u xs ih =>
    obtain ⟨hm, hmem⟩ := ih
    change (Bool.rec (motive := fun _ => List X) (⟨u.w, u.x, u.y, pred (rmX u.w.tt act)⟩ :: tagK1Aux pred act xs)
      (⟨u.w, u.x, u.y, false⟩ :: tagK1Aux pred act xs) (Nat.beq u.x 0)).map X.w = _ ∧
      ∀ a ∈ Bool.rec (motive := fun _ => List X) (⟨u.w, u.x, u.y, pred (rmX u.w.tt act)⟩ :: tagK1Aux pred act xs)
        (⟨u.w, u.x, u.y, false⟩ :: tagK1Aux pred act xs) (Nat.beq u.x 0), _
    cases h0 : Nat.beq u.x 0 with
    | true =>
      have hux0 : u.x = 0 := Nat.eq_of_beq_eq_true h0
      refine ⟨by simp [hm], fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨u, by simp, rfl, rfl, rfl, by simp [hux0]⟩
      · obtain ⟨a0, ha0, r⟩ := hmem a ha; exact ⟨a0, by simp [ha0], r⟩
    | false =>
      have hux : u.x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h0; simp at h0
      refine ⟨by simp [hm], fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨u, by simp, rfl, rfl, rfl, by simp [hux]⟩
      · obtain ⟨a0, ha0, r⟩ := hmem a ha; exact ⟨a0, by simp [ha0], r⟩

lemma tagK1_spec {pred : List X → Bool} {xs : List X}
    (hnd : (xs.map (fun a => a.w.tt)).Nodup) (hk1 : ∀ a ∈ xs, a.k1 = true) :
    (tagK1 pred (actXs xs) xs).map X.w = xs.map X.w ∧
    (∀ a ∈ tagK1 pred (actXs xs) xs, ∃ a0 ∈ xs, a.w = a0.w ∧ a.x = a0.x ∧ a.y = a0.y) ∧
    ∀ a ∈ tagK1 pred (actXs xs) xs, pred (rmX a.w.tt (actXs xs)) = true → a.k1 = true := by
  unfold tagK1
  cases hp : pred (actXs xs) with
  | true =>
    exact ⟨rfl, fun a ha => ⟨a, ha, rfl, rfl, rfl⟩, fun a ha _ => hk1 a ha⟩
  | false =>
    obtain ⟨hm, hmem⟩ := tagK1Aux_spec pred (actXs xs) xs
    refine ⟨hm, fun a ha => by obtain ⟨a0, ha0, e1, e2, e3, _⟩ := hmem a ha; exact ⟨a0, ha0, e1, e2, e3⟩, ?_⟩
    intro a ha hpr
    obtain ⟨a0, ha0, e1, e2, _, hk⟩ := hmem a ha
    rw [hk]
    by_cases hax0 : a0.x = 0
    · exfalso
      have hrm : rmX a.w.tt (actXs xs) = actXs xs := by
        rw [rmX_eq, List.filter_eq_self]
        intro u hu
        rw [actXs_eq, List.mem_filter] at hu
        have hne : u.w.tt ≠ a.w.tt := by
          intro eq_tt
          have hnd_eq : u = a0 := by
            have := nodup_map_inj hnd u hu.1 a0 ha0 (eq_tt.trans (congrArg W.tt e1))
            exact this
          subst hnd_eq
          rw [hax0, Nat.beq_refl] at hu; simp at hu
        cases hb : Nat.beq u.w.tt a.w.tt
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hne
      rw [hrm, hp] at hpr; simp at hpr
    · exact ⟨hax0, e1 ▸ hpr⟩

lemma actXsK_eq (xs : List X) : ∀ k : List X → Bool, actXsK xs k = k (actXs xs) := by
  induction xs with
  | nil => intro k; rfl
  | cons u xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (actXsK xs fun r => k (u :: r)) (actXsK xs k) (Nat.beq u.x 0) = _
    rw [bR, ih, ih]
    change (bif Nat.beq u.x 0 then k (actXs xs) else k (u :: actXs xs)) =
      k (Bool.rec (motive := fun _ => List X) (u :: actXs xs) (actXs xs) (Nat.beq u.x 0))
    cases Nat.beq u.x 0 <;> rfl

lemma rmXK_eq (t : ℕ) (xs : List X) : ∀ k : List X → Bool, rmXK t xs k = k (rmX t xs) := by
  induction xs with
  | nil => intro k; rfl
  | cons u xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (rmXK t xs fun r => k (u :: r)) (rmXK t xs k) (Nat.beq u.w.tt t) = _
    rw [bR, ih, ih]
    change (bif Nat.beq u.w.tt t then k (rmX t xs) else k (u :: rmX t xs)) =
      k (Bool.rec (motive := fun _ => List X) (u :: rmX t xs) (rmX t xs) (Nat.beq u.w.tt t))
    cases Nat.beq u.w.tt t <;> rfl

lemma rmX2K_eq (t1 t2 : ℕ) (xs : List X) : ∀ k : List X → Bool, rmX2K t1 t2 xs k = k (rmX2 t1 t2 xs) := by
  induction xs with
  | nil => intro k; rfl
  | cons u xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rmX2K t1 t2 xs fun r => k (u :: r)) (rmX2K t1 t2 xs k) (Nat.beq u.w.tt t2))
      (rmX2K t1 t2 xs k) (Nat.beq u.w.tt t1) = _
    rw [bR, bR, ih, ih]
    change (bif Nat.beq u.w.tt t1 then k (rmX2 t1 t2 xs)
      else bif Nat.beq u.w.tt t2 then k (rmX2 t1 t2 xs) else k (u :: rmX2 t1 t2 xs)) =
      k (Bool.rec (motive := fun _ => List X)
        (Bool.rec (motive := fun _ => List X) (u :: rmX2 t1 t2 xs) (rmX2 t1 t2 xs) (Nat.beq u.w.tt t2))
        (rmX2 t1 t2 xs) (Nat.beq u.w.tt t1))
    cases Nat.beq u.w.tt t1 <;> cases Nat.beq u.w.tt t2 <;> rfl

lemma tagK1AuxK_eq (pred : List X → Bool) (act xs : List X) :
    ∀ k : List X → Bool, tagK1AuxK pred act xs k = k (tagK1Aux pred act xs) := by
  induction xs with
  | nil => intro k; rfl
  | cons u xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool)
      (rmXK u.w.tt act fun m =>
        Bool.rec (motive := fun _ => Bool)
          (tagK1AuxK pred act xs fun rest => k (⟨u.w, u.x, u.y, false⟩ :: rest))
          (tagK1AuxK pred act xs fun rest => k (⟨u.w, u.x, u.y, true⟩ :: rest))
          (pred m))
      (tagK1AuxK pred act xs fun rest => k (⟨u.w, u.x, u.y, false⟩ :: rest))
      (Nat.beq u.x 0) = _
    rw [bR, rmXK_eq, bR, ih, ih]
    change (bif Nat.beq u.x 0 then k (⟨u.w, u.x, u.y, false⟩ :: tagK1Aux pred act xs)
      else bif pred (rmX u.w.tt act) then k (⟨u.w, u.x, u.y, true⟩ :: tagK1Aux pred act xs)
      else k (⟨u.w, u.x, u.y, false⟩ :: tagK1Aux pred act xs)) =
      k (Bool.rec (motive := fun _ => List X)
        (⟨u.w, u.x, u.y, pred (rmX u.w.tt act)⟩ :: tagK1Aux pred act xs)
        (⟨u.w, u.x, u.y, false⟩ :: tagK1Aux pred act xs)
        (Nat.beq u.x 0))
    cases Nat.beq u.x 0 <;> cases pred (rmX u.w.tt act) <;> rfl

lemma tagK1K_eq (pred : List X → Bool) (act xs : List X) (k : List X → Bool) :
    tagK1K pred act xs k = k (tagK1 pred act xs) := by
  unfold tagK1K tagK1
  cases pred act <;> [exact tagK1AuxK_eq pred act xs k; rfl]

lemma fm_testBit_false {mz tm : ℕ} (htm : tm = T &&& mz) {f : ℕ} (hf : (mz ^^^ tm).testBit f = true) :
    tm.testBit f = false := by
  rw [Nat.testBit_xor] at hf
  cases h : tm.testBit f
  · rfl
  · have hmz : mz.testBit f = true := by rw [htm, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
    rw [hmz, h] at hf; simp at hf

lemma tst_sound {mz tm fm k k' : ℕ} (htm : tm = T &&& mz) (hfm : fm = mz ^^^ tm)
    {v : List W} {xs : List X} {S : Finset ℕ}
    (hrep : Rep v S) (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a) (hk1 : ∀ a ∈ xs, a.k1 = true)
    (hm : Min R mz tm k' S) (hk : k' ≤ k) :
    ∃ (xs' : List X) (ok2 : ℕ → ℕ → Bool),
      (∀ F : List X → (ℕ → ℕ → Bool) → Bool, tst (k + 1) v.length xs F = F xs' ok2) ∧
      xs'.map X.w = v ∧ (∀ a ∈ xs', XOk tm fm S a) ∧
      (∀ {d a b S1 k0}, k' = k0 + 1 → Bi R d a b S S1 → Live R mz tm k0 S1 →
        (a ∈ S1 → ∀ ax ∈ xs', ax.w.tt = a → ax.k1 = true) ∧
        (a ∈ S1 → b ∈ S1 → ok2 a b = true)) := by
  have hfm_f : ∀ f, fm.testBit f = true → tm.testBit f = false := fun f hf =>
    fm_testBit_false htm (hfm ▸ hf)
  have hcard := hrep.card
  have hndX : (xs.map (fun a => a.w.tt)).Nodup := by
    have : xs.map (fun a => a.w.tt) = v.map W.tt := by rw [← hmap, List.map_map]; rfl
    rw [this]; exact hrep.1
  have hpwX : xs.Pairwise (fun a b => a.w.tt ≠ b.w.tt) := List.pairwise_map.1 hndX
  have hmemS : ∀ a ∈ xs, a.w.tt ∈ S := fun a ha =>
    hrep.mem.2 ⟨a.w, hmap ▸ List.mem_map_of_mem ha, rfl⟩
  set act := actXs xs
  have hact_sub : act.Sublist xs := by dsimp only [act]; rw [actXs_eq]; exact List.filter_sublist
  have hact_pw : act.Pairwise (fun a b => a.w.tt ≠ b.w.tt) := hpwX.sublist hact_sub
  have hact_x : ∀ a ∈ act, a.x ≠ 0 := fun a ha => by
    dsimp only [act] at ha; rw [actXs_eq, List.mem_filter] at ha
    intro e; rw [e, Nat.beq_refl] at ha; simp at ha
  have hact_mem : ∀ a ∈ act, a ∈ xs := fun a ha => hact_sub.subset ha
  have liftXOk : ∀ {a a0 : X}, a.w = a0.w → a.x = a0.x → a.y = a0.y → XOk tm fm S a0 → XOk tm fm S a := by
    intro a a0 e1 e2 e3 h; exact ⟨by rw [e1, e2]; exact h.1, by rw [e1, e3]; exact h.2⟩
  have pw_of_col : ∀ {m : List X} {f : ℕ → ℕ}, m.Sublist act →
      (∀ u ∈ m, ∀ w ∈ m, u.w.tt ≠ w.w.tt → Ht tm fm S u.w.tt w.w.tt → f u.w.tt ≠ f w.w.tt) →
      m.Pairwise (fun a b => hit a b = true → f a.w.tt ≠ f b.w.tt) := fun {m f} hsub hcol =>
    (hact_pw.sublist hsub).imp_of_mem fun {a b} ha hb hab hh =>
      hcol a ha b hb hab (hit_ht (hxok a (hact_mem a (hsub.subset ha))) (hxok b (hact_mem b (hsub.subset hb))) hh)
  have bip_of_col : ∀ {m : List X} {f : ℕ → ℕ}, m.Sublist act →
      (∀ u ∈ m, f u.w.tt ≤ 1) →
      (∀ u ∈ m, ∀ w ∈ m, u.w.tt ≠ w.w.tt → Ht tm fm S u.w.tt w.w.tt → f u.w.tt ≠ f w.w.tt) →
      isBip m [] = true := fun {m f} hsub hle hcol =>
    isBip_true (col := f) m [] [] hle (by simp) (by simp)
      ((hact_pw.sublist hsub).imp_of_mem fun {a b} ha hb hab _ _ hh =>
        hcol b hb a ha hab.symm (hit_ht (hxok b (hact_mem b (hsub.subset hb))) (hxok a (hact_mem a (hsub.subset ha))) hh))
  have e : ∀ F : List X → (ℕ → ℕ → Bool) → Bool, tst (k + 1) v.length xs F =
      bif Nat.beq v.length (k + 1) then (bif anyE act then false else F xs (fun _ _ => false))
      else bif Nat.beq (v.length + 1) (k + 1) then
        (bif isBip act [] then F (tagK1 (fun m => !anyE m) act xs) (fun _ _ => false) else false)
      else bif Nat.beq (v.length + 2) (k + 1) then
        (bif hasK2Plus 2 act then false else F (tagK1 (fun m => isBip m []) act xs) (fun t1 t2 => !anyE (rmX2 t1 t2 act)))
      else bif Nat.beq (v.length + 3) (k + 1) then
        (bif hasK2Plus 3 act then false else F (tagK1 (fun m => !hasK2Plus 2 m) act xs) (fun t1 t2 => isBip (rmX2 t1 t2 act) []))
      else bif Nat.beq (v.length + 4) (k + 1) then
        (bif hasK2Plus 4 act then false else F (tagK1 (fun m => !hasK2Plus 3 m) act xs) (fun t1 t2 => !hasK2Plus 2 (rmX2 t1 t2 act)))
      else F xs (fun _ _ => true) := by
    intro F
    have hrm2 : ∀ (g : List X → Bool) (a : List X), (fun t1 t2 => rmX2K t1 t2 a g) = (fun t1 t2 => g (rmX2 t1 t2 a)) :=
      fun g a => funext fun t1 => funext fun t2 => rmX2K_eq t1 t2 a g
    unfold tst
    simp only [bR, actXsK_eq, tagK1K_eq, hrm2]; rfl
  obtain ⟨xg, fg, q1, q2, q3⟩ := chrom (fun _ h => h) hfm_f hm.1 hm.2
  have hrm1_sub : ∀ a, (rmX a act).Sublist act := fun a => by rw [rmX_eq]; exact List.filter_sublist
  have hrm1_ne : ∀ {a u}, u ∈ rmX a act → u.w.tt ≠ a := fun {a u} hu e => by
    rw [rmX_eq, List.mem_filter, e, Nat.beq_refl] at hu; simp at hu
  have hrm2_sub : ∀ a b, (rmX2 a b act).Sublist act := fun a b => by rw [rmX2_eq]; exact List.filter_sublist
  have hrm2_ne : ∀ {a b u}, u ∈ rmX2 a b act → u.w.tt ≠ a ∧ u.w.tt ≠ b := fun {a b u} hu => by
    rw [rmX2_eq, List.mem_filter] at hu
    exact ⟨fun e => by rw [e, Nat.beq_refl] at hu; simp at hu, fun e => by rw [e, Nat.beq_refl] at hu; simp at hu⟩
  cases h0 : Nat.beq v.length (k + 1) with
  | true =>
    have h0' := Nat.eq_of_beq_eq_true h0
    have hno : anyE act = false :=
      hasK2Plus_false_le (col := fun u => fg u.w.tt) (d := 0) (fun u hu => by have := q2 u.w.tt (hmemS u (hact_mem u hu)); omega)
        (pw_of_col (List.Sublist.refl _) fun u hu w hw hne hh => q3 u.w.tt (hmemS u (hact_mem u hu)) w.w.tt (hmemS w (hact_mem w hw)) hne hh)
    refine ⟨xs, fun _ _ => false, fun F => by rw [e, h0, hno]; rfl, hmap, hxok, ?_⟩
    rintro d a b S1 k0 rfl hb hl
    have hs1 := (hb.min hl hm.2).size
    obtain ⟨hab, U, e1, e2, hal⟩ := hb
    have hbi : Bi R d a b S S1 := ⟨hab, U, e1, e2, hal⟩
    have hf : op d a b ∉ U := fun h => hbi.fresh hl hm.2 (sub_C _ _ (by rw [e1]; simp [h]))
    have hS1c : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    have hne_a : a ∉ S1 := by
      intro ha1
      have hfa : op d a b ≠ a := fun eq => hbi.fresh hl hm.2 (sub_C _ _ (by rw [e1, eq]; simp))
      have haU : a ∈ U := (Finset.mem_insert.1 (e2 ▸ ha1)).resolve_left (Ne.symm hfa)
      have hSc : S.card ≤ U.card + 1 := by rw [e1, Finset.insert_comm, Finset.insert_eq_of_mem haU]; exact Finset.card_insert_le _ _
      omega
    exact ⟨fun ha1 => absurd ha1 hne_a, fun ha1 _ => absurd ha1 hne_a⟩
  | false =>
    cases h1 : Nat.beq (v.length + 1) (k + 1) with
    | true =>
      have h1' := Nat.eq_of_beq_eq_true h1
      have hbip : isBip act [] = true :=
        bip_of_col (List.Sublist.refl _) (fun u hu => by have := q2 u.w.tt (hmemS u (hact_mem u hu)); omega)
          (fun u hu w hw hne hh => q3 u.w.tt (hmemS u (hact_mem u hu)) w.w.tt (hmemS w (hact_mem w hw)) hne hh)
      obtain ⟨tm1, tm2, tm3⟩ := tagK1_spec (pred := fun m => !anyE m) hndX hk1
      refine ⟨tagK1 (fun m => !anyE m) act xs, fun _ _ => false, fun F => by rw [e, h0, h1, hbip]; rfl, tm1.trans hmap,
        fun a ha => by obtain ⟨a0, ha0, e1, e2, e3⟩ := tm2 a ha; exact liftXOk e1 e2 e3 (hxok a0 ha0), ?_⟩
      rintro d a b S1 k0 rfl hb hl
      refine ⟨fun ha1 ax hax htt => tm3 ax hax ?_, fun ha1 hb1 => ?_⟩
      · obtain ⟨f1, hf1_le, hf1_c⟩ := keep1_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hk
        have hno : anyE (rmX ax.w.tt act) = false :=
          hasK2Plus_false_le (col := fun u => f1 u.w.tt) (d := 0)
            (fun u hu => by have := hf1_le u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) (htt ▸ hrm1_ne hu); omega)
            (pw_of_col (hrm1_sub _) fun u hu w hw hne hh =>
              hf1_c u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm1_sub _).subset hw)))
                (htt ▸ hrm1_ne hu) (htt ▸ hrm1_ne hw) hne hh)
        rw [hno]; rfl
      · exfalso
        have hs1 := (hb.min hl hm.2).size
        obtain ⟨hab, U, e1, e2, hal⟩ := hb
        have hbi : Bi R d a b S S1 := ⟨hab, U, e1, e2, hal⟩
        have hf : op d a b ∉ U := fun h => hbi.fresh hl hm.2 (sub_C _ _ (by rw [e1]; simp [h]))
        have hfa : op d a b ≠ a := fun eq => hbi.fresh hl hm.2 (sub_C _ _ (by rw [e1, eq]; simp))
        have hfb : op d a b ≠ b := fun eq => hbi.fresh hl hm.2 (sub_C _ _ (by rw [e1, eq]; simp))
        have haU : a ∈ U := (Finset.mem_insert.1 (e2 ▸ ha1)).resolve_left (Ne.symm hfa)
        have hbU : b ∈ U := (Finset.mem_insert.1 (e2 ▸ hb1)).resolve_left (Ne.symm hfb)
        have eS : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
        have hS1c : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
        rw [eS] at hcard; omega
    | false =>
      cases h2 : Nat.beq (v.length + 2) (k + 1) with
      | true =>
        have h2' := Nat.eq_of_beq_eq_true h2
        have hno : hasK2Plus 2 act = false :=
          hasK2Plus_false_le (col := fun u => fg u.w.tt) (d := 2) (fun u hu => by have := q2 u.w.tt (hmemS u (hact_mem u hu)); omega)
            (pw_of_col (List.Sublist.refl _) fun u hu w hw hne hh => q3 u.w.tt (hmemS u (hact_mem u hu)) w.w.tt (hmemS w (hact_mem w hw)) hne hh)
        obtain ⟨tm1, tm2, tm3⟩ := tagK1_spec (pred := fun m => isBip m []) hndX hk1
        refine ⟨tagK1 (fun m => isBip m []) act xs, fun t1 t2 => !anyE (rmX2 t1 t2 act),
          fun F => by rw [e, h0, h1, h2, hno]; rfl, tm1.trans hmap,
          fun a ha => by obtain ⟨a0, ha0, e1, e2, e3⟩ := tm2 a ha; exact liftXOk e1 e2 e3 (hxok a0 ha0), ?_⟩
        rintro d a b S1 k0 rfl hb hl
        refine ⟨fun ha1 ax hax htt => tm3 ax hax ?_, fun ha1 hb1 => ?_⟩
        · obtain ⟨f1, hf1_le, hf1_c⟩ := keep1_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hk
          exact bip_of_col (hrm1_sub _)
            (fun u hu => by have := hf1_le u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) (htt ▸ hrm1_ne hu); omega)
            (fun u hu w hw hne hh =>
              hf1_c u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm1_sub _).subset hw)))
                (htt ▸ hrm1_ne hu) (htt ▸ hrm1_ne hw) hne hh)
        · obtain ⟨f2, hf2_le, hf2_c⟩ := keep2_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hb1 hk
          have hno2 : anyE (rmX2 a b act) = false :=
            hasK2Plus_false_le (col := fun u => f2 u.w.tt) (d := 0)
              (fun u hu => by have hne := hrm2_ne hu; have := hf2_le u.w.tt (hmemS u (hact_mem u ((hrm2_sub _ _).subset hu))) hne.1 hne.2; omega)
              (pw_of_col (hrm2_sub _ _) fun u hu w hw hne hh =>
                hf2_c u.w.tt (hmemS u (hact_mem u ((hrm2_sub _ _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm2_sub _ _).subset hw)))
                  (hrm2_ne hu).1 (hrm2_ne hu).2 (hrm2_ne hw).1 (hrm2_ne hw).2 hne hh)
          dsimp only; rw [hno2]; rfl
      | false =>
        cases h3 : Nat.beq (v.length + 3) (k + 1) with
        | true =>
          have h3' := Nat.eq_of_beq_eq_true h3
          have hno : hasK2Plus 3 act = false :=
            hasK2Plus_false_le (col := fun u => fg u.w.tt) (d := 3) (fun u hu => by have := q2 u.w.tt (hmemS u (hact_mem u hu)); omega)
              (pw_of_col (List.Sublist.refl _) fun u hu w hw hne hh => q3 u.w.tt (hmemS u (hact_mem u hu)) w.w.tt (hmemS w (hact_mem w hw)) hne hh)
          obtain ⟨tm1, tm2, tm3⟩ := tagK1_spec (pred := fun m => !hasK2Plus 2 m) hndX hk1
          refine ⟨tagK1 (fun m => !hasK2Plus 2 m) act xs, fun t1 t2 => isBip (rmX2 t1 t2 act) [],
            fun F => by rw [e, h0, h1, h2, h3, hno]; rfl, tm1.trans hmap,
            fun a ha => by obtain ⟨a0, ha0, e1, e2, e3⟩ := tm2 a ha; exact liftXOk e1 e2 e3 (hxok a0 ha0), ?_⟩
          rintro d a b S1 k0 rfl hb hl
          refine ⟨fun ha1 ax hax htt => tm3 ax hax ?_, fun ha1 hb1 => ?_⟩
          · obtain ⟨f1, hf1_le, hf1_c⟩ := keep1_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hk
            have hno1 : hasK2Plus 2 (rmX ax.w.tt act) = false :=
              hasK2Plus_false_le (col := fun u => f1 u.w.tt) (d := 2)
                (fun u hu => by have := hf1_le u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) (htt ▸ hrm1_ne hu); omega)
                (pw_of_col (hrm1_sub _) fun u hu w hw hne hh =>
                  hf1_c u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm1_sub _).subset hw)))
                    (htt ▸ hrm1_ne hu) (htt ▸ hrm1_ne hw) hne hh)
            rw [hno1]; rfl
          · obtain ⟨f2, hf2_le, hf2_c⟩ := keep2_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hb1 hk
            exact bip_of_col (hrm2_sub _ _)
              (fun u hu => by have hne := hrm2_ne hu; have := hf2_le u.w.tt (hmemS u (hact_mem u ((hrm2_sub _ _).subset hu))) hne.1 hne.2; omega)
              (fun u hu w hw hne hh =>
                hf2_c u.w.tt (hmemS u (hact_mem u ((hrm2_sub _ _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm2_sub _ _).subset hw)))
                  (hrm2_ne hu).1 (hrm2_ne hu).2 (hrm2_ne hw).1 (hrm2_ne hw).2 hne hh)
        | false =>
          cases h4 : Nat.beq (v.length + 4) (k + 1) with
          | true =>
            have h4' := Nat.eq_of_beq_eq_true h4
            have hno : hasK2Plus 4 act = false :=
              hasK2Plus_false_le (col := fun u => fg u.w.tt) (d := 4) (fun u hu => by have := q2 u.w.tt (hmemS u (hact_mem u hu)); omega)
                (pw_of_col (List.Sublist.refl _) fun u hu w hw hne hh => q3 u.w.tt (hmemS u (hact_mem u hu)) w.w.tt (hmemS w (hact_mem w hw)) hne hh)
            obtain ⟨tm1, tm2, tm3⟩ := tagK1_spec (pred := fun m => !hasK2Plus 3 m) hndX hk1
            refine ⟨tagK1 (fun m => !hasK2Plus 3 m) act xs, fun t1 t2 => !hasK2Plus 2 (rmX2 t1 t2 act),
              fun F => by rw [e, h0, h1, h2, h3, h4, hno]; rfl, tm1.trans hmap,
              fun a ha => by obtain ⟨a0, ha0, e1, e2, e3⟩ := tm2 a ha; exact liftXOk e1 e2 e3 (hxok a0 ha0), ?_⟩
            rintro d a b S1 k0 rfl hb hl
            refine ⟨fun ha1 ax hax htt => tm3 ax hax ?_, fun ha1 hb1 => ?_⟩
            · obtain ⟨f1, hf1_le, hf1_c⟩ := keep1_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hk
              have hno1 : hasK2Plus 3 (rmX ax.w.tt act) = false :=
                hasK2Plus_false_le (col := fun u => f1 u.w.tt) (d := 3)
                  (fun u hu => by have := hf1_le u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) (htt ▸ hrm1_ne hu); omega)
                  (pw_of_col (hrm1_sub _) fun u hu w hw hne hh =>
                    hf1_c u.w.tt (hmemS u (hact_mem u ((hrm1_sub _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm1_sub _).subset hw)))
                      (htt ▸ hrm1_ne hu) (htt ▸ hrm1_ne hw) hne hh)
              rw [hno1]; rfl
            · obtain ⟨f2, hf2_le, hf2_c⟩ := keep2_chrom (fun _ h => h) hfm_f hb hl hm.2 ha1 hb1 hk
              have hno2 : hasK2Plus 2 (rmX2 a b act) = false :=
                hasK2Plus_false_le (col := fun u => f2 u.w.tt) (d := 2)
                  (fun u hu => by have hne := hrm2_ne hu; have := hf2_le u.w.tt (hmemS u (hact_mem u ((hrm2_sub _ _).subset hu))) hne.1 hne.2; omega)
                  (pw_of_col (hrm2_sub _ _) fun u hu w hw hne hh =>
                    hf2_c u.w.tt (hmemS u (hact_mem u ((hrm2_sub _ _).subset hu))) w.w.tt (hmemS w (hact_mem w ((hrm2_sub _ _).subset hw)))
                      (hrm2_ne hu).1 (hrm2_ne hu).2 (hrm2_ne hw).1 (hrm2_ne hw).2 hne hh)
              dsimp only; rw [hno2]; rfl
          | false =>
            exact ⟨xs, fun _ _ => true, fun F => by rw [e, h0, h1, h2, h3, h4]; rfl, hmap, hxok,
              fun _ _ _ => ⟨fun _ ax hax _ => hk1 ax hax, fun _ _ => rfl⟩⟩

-- Part 2c: Packed state invariant (v3 DomCst + lane-dom), gate soundness, search soundness, shard coverage, imp_lift, imp_of_chk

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

lemma pk_01_bit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) (i : ℕ) :
    (pk n f).testBit i = true ↔ (i % 6 = 0 ∧ i / 6 < n ∧ f (i / 6) = 1) := by
  rw [pk_testBit (fun j hj => by have := hf j hj; omega)]
  split_ifs with hi
  · have := hf (i / 6) hi
    generalize f (i / 6) = d at *
    interval_cases d
    · simp
    · simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hi]
  · simp [hi]

lemma pk_01_isPk {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) : isPk n (pk n f) := fun i hi => by
  have := (pk_01_bit hf i).1 hi; exact ⟨this.1, this.2.1⟩

lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) (i : ℕ) :
    (pL L).testBit i = true ↔ (i % 6 = 0 ∧ i / 6 < L.length ∧ L.getD (i / 6) 0 = 1) := by
  have hlt : ∀ j < L.length, L.getD j 0 ≤ 1 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
  rw [pL_pk]; exact pk_01_bit hlt i

lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩

def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (6 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (6 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq

structure WOk (P : List ℕ) (tm : ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (6 * j) = true → w.tt &&& (tm &&& P.getD j 0) = 0
  cb : ∀ j < P.length, w.b.testBit (6 * j) = true →
    w.tt &&& (P.getD j 0 ^^^ (tm &&& P.getD j 0)) = P.getD j 0 ^^^ (tm &&& P.getD j 0)

lemma WOk.pc {P : List ℕ} {tm : ℕ} {w : W} (h : WOk P tm w) : isPk P.length w.c := by
  rw [h.ec]; exact isPk_or h.pa h.pb

lemma WOk.cst {P : List ℕ} {tm : ℕ} {w : W} (h : WOk P tm w) {j : ℕ} (hj : j < P.length)
    (hf : w.c.testBit (6 * j) = true) : DomCst (P.getD j 0) tm w.tt := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))

def Cl (P : List ℕ) (tm k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q, q + b j < k → ¬ Sol Z0 (P.getD j 0) (tm &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))

structure StOk (mode : Bool) (dom mz : ℕ) (P : List ℕ) (tm fm k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  sub : ∀ w ∈ v, w.tt &&& mz = w.tt
  aux : ∀ w ∈ v, w.aux = auxOf mode dom w.tt
  wt  : ∀ w ∈ v, w.wt = w.tt &&& tm
  wf  : ∀ w ∈ v, w.wf = w.tt &&& fm
  wok : ∀ w ∈ v, WOk P tm w
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 31) ∧ Cl P tm k b S ∧ z = pk P.length (fun j => 32 + b j - cnt v j)

structure Ctx (mode : Bool) (dom mz tm fm g : ℕ) (P : List ℕ) (Ptf : List Lane) : Prop where
  hmz : mz < 2 ^ NCELLS
  htm : tm = T &&& mz
  hfm : fm = mz ^^^ tm
  hdom : dom = bif mode then tm else fm
  hT0 : tm ≠ 0
  hT1 : tm ≠ mz
  hP : ∀ j < P.length, P.getD j 0 &&& mz = P.getD j 0 ∧ tm &&& P.getD j 0 ≠ 0 ∧ tm &&& P.getD j 0 ≠ P.getD j 0
  hPtf : Ptf = mkLanes P
  hg : g = pk P.length (fun _ => 32)

lemma Ctx.ptf_len {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane}
    (X : Ctx mode dom mz tm fm g P Ptf) : Ptf.length = P.length := by
  rw [X.hPtf, mkLanes, List.length_map]

lemma Ctx.ptf_get {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane}
    (X : Ctx mode dom mz tm fm g P Ptf) {j : ℕ} (hj : j < P.length) :
    (Ptf.getD j ⟨0, 0⟩).t = tm &&& P.getD j 0 ∧
    (Ptf.getD j ⟨0, 0⟩).f = P.getD j 0 ^^^ (tm &&& P.getD j 0) := by
  have hsub := (X.hP j hj).1
  have hget : Ptf.getD j ⟨0, 0⟩ = ⟨T &&& P.getD j 0, P.getD j 0 ^^^ (T &&& P.getD j 0)⟩ := by
    rw [X.hPtf, mkLanes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hte : tm &&& P.getD j 0 = T &&& P.getD j 0 := by
    rw [X.htm, Nat.and_assoc, Nat.and_comm mz, hsub]
  rw [hget, hte]; exact ⟨rfl, rfl⟩

lemma cnt_le {mode : Bool} {dom mz tm fm g k k' : ℕ} {P : List ℕ} {Ptf : List Lane} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ}
    (X : Ctx mode dom mz tm fm g P Ptf) (hr : Rep v S) (hw : ∀ w ∈ v, WOk P tm w)
    (hc : Cl P tm k b S) (hm : Min R mz tm k' S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨_, p2, p3⟩ := X.hP j hj
  have hcnt_card : cnt v j ≤ (S.filter (DomCst (P.getD j 0) tm)).card := by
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
  obtain ⟨q, hq, hs⟩ := hm.const_dom p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  omega

lemma guard_ok {mode : Bool} {dom mz tm fm g k k' z : ℕ} {P : List ℕ} {Ptf : List Lane} {v : List W} {S : Finset ℕ}
    (X : Ctx mode dom mz tm fm g P Ptf) (hr : StOk mode dom mz P tm fm k z v S) (hm : Min R mz tm k' S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  change (z &&& g == g) = true
  rw [beq_iff_eq, hz, X.hg, pk_guard_eq (fun j hj => by have := hb j hj; omega)]
  intro j hj; have := hle j hj; omega

lemma child_sound {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane} (X : Ctx mode dom mz tm fm g P Ptf)
    {f : ℕ → List W → Bool} {z k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk mode dom mz P tm fm k z r S) (hm : Min R mz tm k' S) (hk : k' ≤ k) (h : child f g mk z = false) :
    f z r = false := by
  simp only [child, st_eq, guard_ok X hr hm hk, hmk] at h
  exact h

lemma childK2_sound {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane} (X : Ctx mode dom mz tm fm g P Ptf)
    {f : ℕ → List W → Bool} {ok2 : ℕ → ℕ → Bool} {at0 ct0 z k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r) (hok2 : ok2 at0 ct0 = true)
    (hr : StOk mode dom mz P tm fm k z r S) (hm : Min R mz tm k' S) (hk : k' ≤ k)
    (h : childK2 f g ok2 at0 ct0 mk z = false) : f z r = false := by
  simp only [childK2, st_eq, guard_ok X hr hm hk, hok2, hmk] at h
  exact h

lemma land_one_beq_one (ac : ℕ) : Nat.beq (Nat.land ac 1) 1 = ac.testBit 0 := by
  rw [nl]
  cases h : ac.testBit 0
  · cases hb : Nat.beq (ac &&& 1) 1
    · rfl
    · exfalso
      have := congrArg (fun x => x.testBit 0) (Nat.eq_of_beq_eq_true hb)
      rw [Nat.testBit_and, h] at this; simp at this
  · have heq : ac &&& 1 = 1 := Nat.eq_of_testBit_eq fun i => by
      cases i with
      | zero => rw [Nat.testBit_and, h]; rfl
      | succ i =>
        have h1 : (1 : ℕ).testBit (i + 1) = false := Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (i + 1) := Nat.le_self_pow (by omega) 2; omega)
        rw [Nat.testBit_and, h1, Bool.and_false]
    rw [heq]; rfl

lemma and_xor_zero_imp_and_eq {a c f : ℕ} (h : (a ^^^ (a &&& c)) &&& f = 0) :
    (a &&& f) &&& (c &&& f) = a &&& f := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
  cases ha : a.testBit i <;> cases hc : c.testBit i <;> cases hf : f.testBit i <;> simp_all

lemma or_xor_zero_imp_and_eq {a c t : ℕ} (h : ((a ||| c) ^^^ a) &&& t = 0) :
    (a &&& t) &&& (c &&& t) = c &&& t := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
  cases ha : a.testBit i <;> cases hc : c.testBit i <;> cases ht : t.testBit i <;> simp_all

def andADigit (wtt : ℕ) (ln : Lane) : ℕ := bit01 (Nat.beq (Nat.land wtt ln.t) 0)

def andEkDigit (att ctt wtt : ℕ) (ln : Lane) (acBit : Bool) : ℕ :=
  bif acBit then 0
  else bif Nat.beq (Nat.land wtt ln.t) 0 then 1
  else bit01 (Nat.beq (Nat.land (Nat.xor att wtt) ln.f) 0 || Nat.beq (Nat.land (Nat.xor ctt wtt) ln.f) 0)

def orBDigit (wtt : ℕ) (ln : Lane) : ℕ := bit01 (Nat.beq (Nat.land wtt ln.f) ln.f)

def orEkDigit (att ctt wtt : ℕ) (ln : Lane) (acBit : Bool) : ℕ :=
  bif acBit then 0
  else bif Nat.beq (Nat.land wtt ln.f) ln.f then 1
  else bit01 (Nat.beq (Nat.land (Nat.xor wtt att) ln.t) 0 || Nat.beq (Nat.land (Nat.xor wtt ctt) ln.t) 0)

lemma andADigit_le (wtt : ℕ) (ln : Lane) : andADigit wtt ln ≤ 1 := by
  unfold andADigit bit01; cases Nat.beq (Nat.land wtt ln.t) 0 <;> simp

lemma andEkDigit_le (att ctt wtt : ℕ) (ln : Lane) (b : Bool) : andEkDigit att ctt wtt ln b ≤ 1 := by
  unfold andEkDigit bit01
  cases b <;> cases Nat.beq (Nat.land wtt ln.t) 0 <;> simp
  cases (Nat.beq (Nat.land (Nat.xor att wtt) ln.f) 0 ||
         Nat.beq (Nat.land (Nat.xor ctt wtt) ln.f) 0) <;> simp

lemma orBDigit_le (wtt : ℕ) (ln : Lane) : orBDigit wtt ln ≤ 1 := by
  unfold orBDigit bit01; cases Nat.beq (Nat.land wtt ln.f) ln.f <;> simp

lemma orEkDigit_le (att ctt wtt : ℕ) (ln : Lane) (b : Bool) : orEkDigit att ctt wtt ln b ≤ 1 := by
  unfold orEkDigit bit01
  cases b <;> cases Nat.beq (Nat.land wtt ln.f) ln.f <;> simp
  cases (Nat.beq (Nat.land (Nat.xor wtt att) ln.t) 0 ||
         Nat.beq (Nat.land (Nat.xor wtt ctt) ln.t) 0) <;> simp

lemma updANDStep_eq (att ctt wtt : ℕ) (ln : Lane) (ac1 : Bool) (na ek : ℕ) (k : ℕ → ℕ → Bool) :
    updANDStep (Nat.xor att wtt) (Nat.xor ctt wtt) wtt ln ac1 na ek k =
      k (na * 64 + andADigit wtt ln) (ek * 64 + andEkDigit att ctt wtt ln ac1) := by
  unfold updANDStep andEk0 andADigit andEkDigit bit01
  have hshl : ∀ a : ℕ, Nat.shiftLeft a 6 = a * 64 := fun a => Nat.shiftLeft_eq a 6
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  simp only [bR, st_eq, hshl, hadd]
  cases Nat.beq (Nat.land wtt ln.t) 0 <;> cases ac1 <;>
    cases Nat.beq (Nat.land (Nat.xor att wtt) ln.f) 0 <;>
    cases Nat.beq (Nat.land (Nat.xor ctt wtt) ln.f) 0 <;> rfl

lemma updORStep_eq (att ctt wtt : ℕ) (ln : Lane) (ac1 : Bool) (nb ek : ℕ) (k : ℕ → ℕ → Bool) :
    updORStep (Nat.xor wtt att) (Nat.xor wtt ctt) wtt ln ac1 nb ek k =
      k (nb * 64 + orBDigit wtt ln) (ek * 64 + orEkDigit att ctt wtt ln ac1) := by
  unfold updORStep orEk0 orBDigit orEkDigit bit01
  have hshl : ∀ a : ℕ, Nat.shiftLeft a 6 = a * 64 := fun a => Nat.shiftLeft_eq a 6
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  simp only [bR, st_eq, hshl, hadd]
  cases Nat.beq (Nat.land wtt ln.f) ln.f <;> cases ac1 <;>
    cases Nat.beq (Nat.land (Nat.xor wtt att) ln.t) 0 <;>
    cases Nat.beq (Nat.land (Nat.xor wtt ctt) ln.t) 0 <;> rfl

lemma updANDLoop_eq (att ctt wtt : ℕ) (L : List Lane) : ∀ (ac : ℕ) (k : ℕ → ℕ → Bool),
    updANDLoop (Nat.xor att wtt) (Nat.xor ctt wtt) wtt L ac k =
      k (pk L.length (fun j => andADigit wtt (L.getD j ⟨0, 0⟩)))
        (pk L.length (fun j => andEkDigit att ctt wtt (L.getD j ⟨0, 0⟩) (ac.testBit (6 * j)))) := by
  induction L with
  | nil => intro ac k; rfl
  | cons ln ls ih =>
    intro ac k
    change st (Nat.shiftRight ac 6) (fun ac' =>
      updANDLoop (Nat.xor att wtt) (Nat.xor ctt wtt) wtt ls ac' (fun na ek =>
        updANDStep (Nat.xor att wtt) (Nat.xor ctt wtt) wtt ln (Nat.beq (Nat.land ac 1) 1) na ek k)) = _
    rw [st_eq, ih, updANDStep_eq, land_one_beq_one]
    have hsr : pk ls.length (fun j => andEkDigit att ctt wtt (ls.getD j ⟨0, 0⟩) ((Nat.shiftRight ac 6).testBit (6 * j))) =
        pk ls.length (fun j => andEkDigit att ctt wtt (ls.getD j ⟨0, 0⟩) (ac.testBit (6 * (j + 1)))) := by
      refine pk_congr fun j _ => ?_
      change andEkDigit att ctt wtt _ ((ac >>> 6).testBit (6 * j)) = _
      rw [Nat.testBit_shiftRight, show 6 + 6 * j = 6 * (j + 1) by omega]
    rw [hsr]
    rfl

lemma updORLoop_eq (att ctt wtt : ℕ) (L : List Lane) : ∀ (ac : ℕ) (k : ℕ → ℕ → Bool),
    updORLoop (Nat.xor wtt att) (Nat.xor wtt ctt) wtt L ac k =
      k (pk L.length (fun j => orBDigit wtt (L.getD j ⟨0, 0⟩)))
        (pk L.length (fun j => orEkDigit att ctt wtt (L.getD j ⟨0, 0⟩) (ac.testBit (6 * j)))) := by
  induction L with
  | nil => intro ac k; rfl
  | cons ln ls ih =>
    intro ac k
    change st (Nat.shiftRight ac 6) (fun ac' =>
      updORLoop (Nat.xor wtt att) (Nat.xor wtt ctt) wtt ls ac' (fun nb ek =>
        updORStep (Nat.xor wtt att) (Nat.xor wtt ctt) wtt ln (Nat.beq (Nat.land ac 1) 1) nb ek k)) = _
    rw [st_eq, ih, updORStep_eq, land_one_beq_one]
    have hsr : pk ls.length (fun j => orEkDigit att ctt wtt (ls.getD j ⟨0, 0⟩) ((Nat.shiftRight ac 6).testBit (6 * j))) =
        pk ls.length (fun j => orEkDigit att ctt wtt (ls.getD j ⟨0, 0⟩) (ac.testBit (6 * (j + 1)))) := by
      refine pk_congr fun j _ => ?_
      change orEkDigit att ctt wtt _ ((ac >>> 6).testBit (6 * j)) = _
      rw [Nat.testBit_shiftRight, show 6 + 6 * j = 6 * (j + 1) by omega]
    rw [hsr]
    rfl

lemma updAND_eq (att ctt wtt : ℕ) (L : List Lane) (ac : ℕ) (k : ℕ → ℕ → Bool) :
    updAND att ctt wtt L ac k =
      k (pk L.length (fun j => andADigit wtt (L.getD j ⟨0, 0⟩)))
        (pk L.length (fun j => andEkDigit att ctt wtt (L.getD j ⟨0, 0⟩) (ac.testBit (6 * j)))) := by
  cases L with
  | nil => rfl
  | cons ln ls =>
    change st (Nat.xor att wtt) (fun da => st (Nat.xor ctt wtt) (fun dc => updANDLoop da dc wtt (ln :: ls) ac k)) = _
    rw [st_eq, st_eq, updANDLoop_eq]

lemma updOR_eq (att ctt wtt : ℕ) (L : List Lane) (ac : ℕ) (k : ℕ → ℕ → Bool) :
    updOR att ctt wtt L ac k =
      k (pk L.length (fun j => orBDigit wtt (L.getD j ⟨0, 0⟩)))
        (pk L.length (fun j => orEkDigit att ctt wtt (L.getD j ⟨0, 0⟩) (ac.testBit (6 * j)))) := by
  cases L with
  | nil => rfl
  | cons ln ls =>
    change st (Nat.xor wtt att) (fun da => st (Nat.xor wtt ctt) (fun dc => updORLoop da dc wtt (ln :: ls) ac k)) = _
    rw [st_eq, st_eq, updORLoop_eq]

def opW3 (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (d : Bool) (a c : W) : W × ℕ :=
  let tt := op d a.tt c.tt
  let ac := a.c ||| c.c
  if d = false then
    let x := pk Ptf.length (fun j => andADigit tt (Ptf.getD j ⟨0, 0⟩))
    let y := a.b &&& c.b
    let ek := pk Ptf.length (fun j => andEkDigit a.tt c.tt tt (Ptf.getD j ⟨0, 0⟩) (ac.testBit (6 * j)))
    (⟨tt, auxOf mode dom tt, tt &&& tm, tt &&& fm, x, y, x ||| y, 0⟩, ek)
  else
    let x := a.a &&& c.a
    let y := pk Ptf.length (fun j => orBDigit tt (Ptf.getD j ⟨0, 0⟩))
    let ek := pk Ptf.length (fun j => orEkDigit a.tt c.tt tt (Ptf.getD j ⟨0, 0⟩) (ac.testBit (6 * j)))
    (⟨tt, auxOf mode dom tt, tt &&& tm, tt &&& fm, x, y, x ||| y, 0⟩, ek)

lemma opW3_tt (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (d : Bool) (a c : W) :
    (opW3 mode dom tm fm Ptf d a c).1.tt = op d a.tt c.tt := by cases d <;> rfl

lemma opW3_r (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (d : Bool) (a c : W) :
    (opW3 mode dom tm fm Ptf d a c).1.r = 0 := by cases d <;> rfl

lemma opW3_ok {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane}
    (X : Ctx mode dom mz tm fm g P Ptf) (d : Bool) {a c : W} (ha : WOk P tm a) (hc : WOk P tm c) :
    WOk P tm (opW3 mode dom tm fm Ptf d a c).1 ∧
    isPk P.length (opW3 mode dom tm fm Ptf d a c).2 ∧
    ∀ j < P.length, (opW3 mode dom tm fm Ptf d a c).2.testBit (6 * j) = true →
      a.c.testBit (6 * j) = false ∧ c.c.testBit (6 * j) = false ∧
      (op d a.tt c.tt &&& (tm &&& P.getD j 0) = 0 ∨
       op d a.tt c.tt &&& (P.getD j 0 ^^^ (tm &&& P.getD j 0)) = P.getD j 0 ^^^ (tm &&& P.getD j 0) ∨
       Dom (P.getD j 0) (tm &&& P.getD j 0) (a.tt &&& P.getD j 0) (op d a.tt c.tt &&& P.getD j 0) ∨
       Dom (P.getD j 0) (tm &&& P.getD j 0) (c.tt &&& P.getD j 0) (op d a.tt c.tt &&& P.getD j 0)) := by
  have hlen := X.ptf_len
  cases d with
  | false =>
    simp only [opW3, ↓reduceIte]
    have hpx : isPk P.length (pk Ptf.length (fun j => andADigit (op false a.tt c.tt) (Ptf.getD j ⟨0, 0⟩))) := by
      rw [hlen]; exact pk_01_isPk fun j _ => andADigit_le _ _
    have hpek : isPk P.length (pk Ptf.length (fun j => andEkDigit a.tt c.tt (op false a.tt c.tt) (Ptf.getD j ⟨0, 0⟩) ((a.c ||| c.c).testBit (6 * j)))) := by
      rw [hlen]; exact pk_01_isPk fun j _ => andEkDigit_le _ _ _ _ _
    refine ⟨⟨hpx, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩, hpek, fun j hj h => ?_⟩
    · have hb := (pk_01_bit (fun k _ => andADigit_le _ _) (6 * j)).1 h
      rw [show 6 * j / 6 = j by omega] at hb
      obtain ⟨htj, _⟩ := X.ptf_get hj
      have h1 := hb.2.2; unfold andADigit bit01 at h1
      cases hq : Nat.beq (Nat.land (op false a.tt c.tt) (Ptf.getD j ⟨0, 0⟩).t) 0
      · rw [hq] at h1; simp at h1
      · rw [← htj]; exact Nat.eq_of_beq_eq_true hq
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      have h1 := ha.cb j hj h.1; have h2 := hc.cb j hj h.2
      change (op false a.tt c.tt) &&& _ = _; rw [and_op]; change (a.tt &&& _) &&& (c.tt &&& _) = _; rw [h1, h2, Nat.and_self]
    · have hb := (pk_01_bit (fun k _ => andEkDigit_le _ _ _ _ _) (6 * j)).1 h
      rw [show 6 * j / 6 = j by omega] at hb
      obtain ⟨htj, hfj⟩ := X.ptf_get hj
      have h1 := hb.2.2; unfold andEkDigit at h1
      cases hac : (a.c ||| c.c).testBit (6 * j)
      · rw [hac] at h1
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hac
        refine ⟨hac.1, hac.2, ?_⟩
        simp only [Bool.cond_false] at h1
        cases hz : Nat.beq (Nat.land (op false a.tt c.tt) (Ptf.getD j ⟨0, 0⟩).t) 0
        · simp only [hz, Bool.cond_false, bit01] at h1
          cases hq : (Nat.beq (Nat.land (Nat.xor a.tt (op false a.tt c.tt)) (Ptf.getD j ⟨0, 0⟩).f) 0 ||
                      Nat.beq (Nat.land (Nat.xor c.tt (op false a.tt c.tt)) (Ptf.getD j ⟨0, 0⟩).f) 0)
          · rw [hq] at h1; simp at h1
          · rw [Bool.or_eq_true] at hq
            rcases hq with hq | hq
            · right; right; left
              exact Dom.of_and_left (by rw [← hfj]; exact and_xor_zero_imp_and_eq (Nat.eq_of_beq_eq_true hq))
            · right; right; right; rw [op_comm]
              exact Dom.of_and_left (by rw [← hfj]; exact and_xor_zero_imp_and_eq (by rw [Nat.and_comm c.tt a.tt]; exact Nat.eq_of_beq_eq_true hq))
        · left; rw [← htj]; exact Nat.eq_of_beq_eq_true hz
      · rw [hac] at h1; simp at h1
  | true =>
    simp only [opW3, Bool.true_eq_false, ↓reduceIte]
    have hpy : isPk P.length (pk Ptf.length (fun j => orBDigit (op true a.tt c.tt) (Ptf.getD j ⟨0, 0⟩))) := by
      rw [hlen]; exact pk_01_isPk fun j _ => orBDigit_le _ _
    have hpek : isPk P.length (pk Ptf.length (fun j => orEkDigit a.tt c.tt (op true a.tt c.tt) (Ptf.getD j ⟨0, 0⟩) ((a.c ||| c.c).testBit (6 * j)))) := by
      rw [hlen]; exact pk_01_isPk fun j _ => orEkDigit_le _ _ _ _ _
    refine ⟨⟨isPk_and ha.pa, hpy, rfl, fun j hj h => ?_, fun j hj h => ?_⟩, hpek, fun j hj h => ?_⟩
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      have h1 := ha.ca j hj h.1; have h2 := hc.ca j hj h.2
      change (op true a.tt c.tt) &&& _ = 0; rw [and_op]; change (a.tt &&& _) ||| (c.tt &&& _) = 0; rw [h1, h2]; simp
    · have hb := (pk_01_bit (fun k _ => orBDigit_le _ _) (6 * j)).1 h
      rw [show 6 * j / 6 = j by omega] at hb
      obtain ⟨_, hfj⟩ := X.ptf_get hj
      have h1 := hb.2.2; unfold orBDigit bit01 at h1
      cases hq : Nat.beq (Nat.land (op true a.tt c.tt) (Ptf.getD j ⟨0, 0⟩).f) (Ptf.getD j ⟨0, 0⟩).f
      · rw [hq] at h1; simp at h1
      · rw [← hfj]; exact Nat.eq_of_beq_eq_true hq
    · have hb := (pk_01_bit (fun k _ => orEkDigit_le _ _ _ _ _) (6 * j)).1 h
      rw [show 6 * j / 6 = j by omega] at hb
      obtain ⟨htj, hfj⟩ := X.ptf_get hj
      have h1 := hb.2.2; unfold orEkDigit at h1
      cases hac : (a.c ||| c.c).testBit (6 * j)
      · rw [hac] at h1
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hac
        refine ⟨hac.1, hac.2, ?_⟩
        simp only [Bool.cond_false] at h1
        cases hz : Nat.beq (Nat.land (op true a.tt c.tt) (Ptf.getD j ⟨0, 0⟩).f) (Ptf.getD j ⟨0, 0⟩).f
        · simp only [hz, Bool.cond_false, bit01] at h1
          cases hq : (Nat.beq (Nat.land (Nat.xor (op true a.tt c.tt) a.tt) (Ptf.getD j ⟨0, 0⟩).t) 0 ||
                      Nat.beq (Nat.land (Nat.xor (op true a.tt c.tt) c.tt) (Ptf.getD j ⟨0, 0⟩).t) 0)
          · rw [hq] at h1; simp at h1
          · rw [Bool.or_eq_true] at hq
            rcases hq with hq | hq
            · right; right; left
              exact Dom.of_or_left (by rw [← htj]; exact or_xor_zero_imp_and_eq (Nat.eq_of_beq_eq_true hq))
            · right; right; right; rw [op_comm]
              exact Dom.of_or_left (by rw [← htj]; exact or_xor_zero_imp_and_eq (by rw [Nat.or_comm c.tt a.tt]; exact Nat.eq_of_beq_eq_true hq))
        · right; left; rw [← hfj]; exact Nat.eq_of_beq_eq_true hz
      · rw [hac] at h1; simp at h1

lemma domBy_false {mz tm fm wtt : ℕ} {v : List W}
    (hfm : fm = mz ^^^ tm)
    (hwt : ∀ w ∈ v, w.wt = w.tt &&& tm) (hwf : ∀ w ∈ v, w.wf = w.tt &&& fm)
    (hndom : ∀ u ∈ v, ¬ Dom mz tm u.tt wtt) :
    domBy (wtt &&& tm) (wtt &&& fm) v = false := by
  induction v with
  | nil => rfl
  | cons u vs ih =>
    change (Bool.rec (motive := fun _ => Bool) (domBy (wtt &&& tm) (wtt &&& fm) vs)
      (Bool.rec (motive := fun _ => Bool) (domBy (wtt &&& tm) (wtt &&& fm) vs) true
        (Nat.beq (Nat.land u.wf (wtt &&& fm)) u.wf))
      (Nat.beq (Nat.land (wtt &&& tm) u.wt) (wtt &&& tm))) = false
    rw [bR, bR]
    have hrest : domBy (wtt &&& tm) (wtt &&& fm) vs = false :=
      ih (fun w hw => hwt w (by simp [hw])) (fun w hw => hwf w (by simp [hw])) (fun w hw => hndom w (by simp [hw]))
    cases h1 : Nat.beq (Nat.land (wtt &&& tm) u.wt) (wtt &&& tm) with
    | false => exact hrest
    | true =>
      cases h2 : Nat.beq (Nat.land u.wf (wtt &&& fm)) u.wf with
      | false => exact hrest
      | true =>
        exfalso; apply hndom u (by simp)
        have e1 := Nat.eq_of_beq_eq_true h1; rw [nl, hwt u (by simp)] at e1
        have e2 := Nat.eq_of_beq_eq_true h2; rw [nl, hwf u (by simp)] at e2
        refine ⟨fun i ht hw => ?_, fun i hmz htf hu => ?_⟩
        · have hi := congrArg (fun x => x.testBit i) e1
          simp only [Nat.testBit_and, ht, hw, Bool.and_true, Bool.true_and] at hi
          exact hi
        · have hfm_i : fm.testBit i = true := by rw [hfm, Nat.testBit_xor, hmz, htf]; rfl
          have hi := congrArg (fun x => x.testBit i) e2
          simp only [Nat.testBit_and, hfm_i, hu, Bool.and_true, Bool.true_and] at hi
          exact hi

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

lemma fl_pk {P : List ℕ} {tm : ℕ} {w : W} (h : WOk P tm w) : w.c = pk P.length (fl w) := pk_of h.pc

lemma fl_and {P : List ℕ} {tm : ℕ} {a c : W} (ha : WOk P tm a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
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

lemma canAny_true {e n : ℕ} {oa oc k1a k1c : Bool}
    (h : (oa = true ∧ oc = true) ∨ (n ≤ e ∧ oc = true ∧ k1a = true) ∨
         (n ≤ e ∧ oa = true ∧ k1c = true) ∨ (n + 1 ≤ e ∧ k1a = true ∧ k1c = true)) :
    canAny e n oa oc k1a k1c = true := by
  unfold canAny; simp only [bR]
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · simp
  · rw [Nat.ble_eq_true_of_le h1]; cases oa <;> simp
  · rw [Nat.ble_eq_true_of_le h1]; cases oc <;> cases k1a <;> simp
  · rw [Nat.ble_eq_true_of_le (by omega : n ≤ e), Nat.ble_eq_true_of_le h1]; cases oa <;> cases oc <;> simp

lemma kids_false {c c2 : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c' : ℕ} {oa oc k1a k1c : Bool}
    {mk : (List W → Bool) → Bool}
    (h : kids c c2 e n z x y a c' oa oc k1a k1c mk = false) :
    (oa = true → oc = true → c (fun h => mk (fun r => rm a c' r h)) z = false) ∧
    (oc = true → k1a = true → n ≤ e → c (fun h => mk (fun r => rm c' c' r h)) (z - x) = false) ∧
    (oa = true → k1c = true → n ≤ e → c (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (k1a = true → k1c = true → n + 1 ≤ e → c2 mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n ≤ e → Nat.ble n e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases c (fun h => mk (fun r => rm a c' r h)) z <;> simp
  · intro h1 h2 h3; subst h1 h2; rw [b1 h3] at h
    revert h; simp only [Bool.cond_true]
    change _ → c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x) = false
    cases c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x) <;> simp
  · intro h1 h2 h3; subst h1 h2; rw [b1 h3] at h
    revert h; simp only [Bool.cond_true]
    change _ → c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h1 h2 h3; subst h1 h2; rw [b2 h3] at h
    revert h; simp only [Bool.cond_true]
    change _ → c2 mk (Nat.sub (Nat.sub z x) y) = false
    cases c2 mk (Nat.sub (Nat.sub z x) y) <;> simp

lemma pair_false {h : Bool → W → W → Bool → Bool → Bool → Bool → ℕ → Bool} {ax cx : X}
    (hp : pair h ax cx = false) (d' : Bool) :
    h d' ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      ax.k1 cx.k1 (op d' ax.w.tt cx.w.tt) = false := by
  rcases ax with ⟨a, xa, ya, ka⟩; rcases cx with ⟨c, xc, yc, kc⟩
  simp only [pair, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  cases d'
  · exact h1
  · exact hp

lemma pairO_false {lb : ℕ} {h : ℕ → Bool → W → W → Bool → Bool → Bool → Bool → ℕ → Bool} {ax cx : X}
    (hp : pairO lb h ax cx = false) (d' : Bool) (hlb : lb ≤ gkey ax.w.r cx.w.r d') :
    h (gkey ax.w.r cx.w.r d' + 1) d' ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      ax.k1 cx.k1 (op d' ax.w.tt cx.w.tt) = false := by
  rcases ax with ⟨a, xa, ya, ka⟩; rcases cx with ⟨c, xc, yc, kc⟩
  simp only [pairO, bR, st_eq, gkeyF_eq] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp

lemma pairOC_false {lb H : ℕ} {h : ℕ → Bool → W → W → Bool → Bool → Bool → Bool → ℕ → Bool} {ax cx : X}
    (hp : pairOC lb H h ax cx = false) (d' : Bool)
    (hlb : lb ≤ gkey ax.w.r cx.w.r d') (hhb : hb H (gkey ax.w.r cx.w.r d') = true) :
    h (gkey ax.w.r cx.w.r d' + 1) d' ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      ax.k1 cx.k1 (op d' ax.w.tt cx.w.tt) = false := by
  rcases ax with ⟨a, xa, ya, ka⟩; rcases cx with ⟨c, xc, yc, kc⟩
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

lemma mFull_FF : mFull [(FF, FF, 1)] = true := by
  simp only [mFull, List.all_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true]
  intro k hk
  exact Or.inl ⟨⟨hb_FF k hk, Nat.beq_refl FF⟩, rfl⟩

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
variable {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane} (Xctx : Ctx mode dom mz tm fm g P Ptf)
include Xctx

lemma bi_st {k k' z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk mode dom mz P tm fm (k + 1) z v S) (hm : Min R mz tm (k' + 1) S) (hk : k' ≤ k)
    (hb : Bi R d' a.tt c.tt S S') (hl : Live R mz tm k' S') (ha : a ∈ v) (hc : c ∈ v)
    (hka : ka = decide (a.tt ∈ S')) (hkc : kc = decide (c.tt ∈ S'))
    (hsh : Shape (opW3 mode dom tm fm Ptf d' a c).1 a c v ka kc r) :
    StOk mode dom mz P tm fm k
      (z + (a.c &&& c.c) - (opW3 mode dom tm fm Ptf d' a c).1.c - (opW3 mode dom tm fm Ptf d' a c).2
        - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW3 mode dom tm fm Ptf d' a c).1.c - (opW3 mode dom tm fm Ptf d' a c).2) g) g = true := by
  set o := (opW3 mode dom tm fm Ptf d' a c).1
  set ek := (opW3 mode dom tm fm Ptf d' a c).2
  have ho_tt : o.tt = op d' a.tt c.tt := by cases d' <;> rfl
  obtain ⟨b, hb31, hcl, hz⟩ := hs.bud
  have hle := cnt_le Xctx hs.rep hs.wok hcl hm (by omega)
  have hab : a.tt ≠ c.tt := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : o.tt ∉ S := fun h => hfr (sub_C _ _ (by simpa [ho_tt] using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  obtain ⟨wo, hek_pk, hek_spec⟩ := opW3_ok Xctx d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [e2, Finset.mem_insert, ho_tt]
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
    · rw [ho_tt, and_op, hs.sub a ha, hs.sub c hc]
    · exact hs.sub w h
  have haux : ∀ w ∈ r, w.aux = auxOf mode dom w.tt := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · cases d' <;> rfl
    · exact hs.aux w h
  have hwt : ∀ w ∈ r, w.wt = w.tt &&& tm := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · cases d' <;> rfl
    · exact hs.wt w h
  have hwf : ∀ w ∈ r, w.wf = w.tt &&& fm := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · cases d' <;> rfl
    · exact hs.wf w h
  have hwok : ∀ w ∈ r, WOk P tm w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  let fek : ℕ → ℕ := fun j => (ek.testBit (6 * j)).toNat
  have hfe_le : ∀ j, fek j ≤ 1 := fun j => by unfold fek; cases ek.testBit (6 * j) <;> simp
  let b' : ℕ → ℕ := fun j => b j - (if a.c.testBit (6 * j) = true ∨ c.c.testBit (6 * j) = true ∨ ek.testBit (6 * j) = true then 1 else 0)
  have hcl' : Cl P tm k b' S' := by
    intro j hj q hq hsol
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (6 * j) = true ∨ c.c.testBit (6 * j) = true
    · rw [ite_eq_left (by tauto)] at hq
      exact hcl j hj q (by omega) (hb.kill_domcst (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    · by_cases hek1 : ek.testBit (6 * j) = true
      · rw [ite_eq_left (Or.inr (Or.inr hek1))] at hq
        obtain ⟨_, _, hcase⟩ := hek_spec j hj hek1
        have hsol_s : Sol Z0 (P.getD j 0) (tm &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S)) := by
          rcases hcase with h0 | h1 | ha_d | hc_d
          · exact hb.kill_dom (u := 0) (Or.inr (Or.inl rfl)) (Dom.of_zero_and h0) hsol
          · exact hb.kill_dom (u := P.getD j 0) (Or.inr (Or.inr rfl)) (Dom.of_one_and h1) hsol
          · exact hb.kill_dom (u := a.tt &&& P.getD j 0) (Im_mem hb.sub.1) ha_d hsol
          · exact hb.kill_dom (u := c.tt &&& P.getD j 0) (Im_mem hb.sub.2.1) hc_d hsol
        exact hcl j hj q (by omega) hsol_s
      · rw [ite_eq_right (by tauto)] at hq
        exact hcl j hj (q + 1) (by omega) (hb.im hsol)
  have hmin := hb.min hl hm.2
  have hle' := cnt_le Xctx hrep hwok hcl' hmin hk
  have hdisj_ek : ∀ j < P.length, fl a j = 1 ∨ fl c j = 1 → fek j = 0 := by
    intro j hj hor
    cases hek1 : ek.testBit (6 * j)
    · simp [fek, hek1]
    · obtain ⟨hac, hcc, _⟩ := hek_spec j hj hek1
      rcases hor with h1 | h1 <;> simp [fl, hac, hcc] at h1
  have hkill_pos : ∀ j < P.length, fl a j = 1 ∨ fl c j = 1 ∨ fek j = 1 → 1 ≤ b j := by
    intro j hj hor
    obtain ⟨_, p2, p3⟩ := Xctx.hP j hj
    obtain ⟨q, hq, hsol⟩ := hmin.const_dom p2 p3
    have hsol_s : Sol Z0 (P.getD j 0) (tm &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S)) := by
      rcases hor with ha1 | hc1 | hek1
      · have h1 : a.c.testBit (6 * j) = true := by unfold fl at ha1; cases hb1 : a.c.testBit (6 * j) <;> simp [hb1] at ha1 ⊢
        exact hb.kill_domcst (Or.inl (wa.cst hj h1)) hsol
      · have h1 : c.c.testBit (6 * j) = true := by unfold fl at hc1; cases hb1 : c.c.testBit (6 * j) <;> simp [hb1] at hc1 ⊢
        exact hb.kill_domcst (Or.inr (wc.cst hj h1)) hsol
      · have h1 : ek.testBit (6 * j) = true := by unfold fek at hek1; cases hb1 : ek.testBit (6 * j) <;> simp [hb1] at hek1 ⊢
        obtain ⟨_, _, hcase⟩ := hek_spec j hj h1
        rcases hcase with h0 | h1' | ha_d | hc_d
        · exact hb.kill_dom (u := 0) (Or.inr (Or.inl rfl)) (Dom.of_zero_and h0) hsol
        · exact hb.kill_dom (u := P.getD j 0) (Or.inr (Or.inr rfl)) (Dom.of_one_and h1') hsol
        · exact hb.kill_dom (u := a.tt &&& P.getD j 0) (Im_mem hb.sub.1) ha_d hsol
        · exact hb.kill_dom (u := c.tt &&& P.getD j 0) (Im_mem hb.sub.2.1) hc_d hsol
    by_contra hb0
    exact hcl j hj q (by omega) hsol_s
  have num : ∀ j < P.length,
      fl o j ≤ 1 ∧ fek j ≤ 1 ∧
      fl o j ≤ 32 + b j - cnt v j + fl a j * fl c j ∧
      fek j ≤ 32 + b j - cnt v j + fl a j * fl c j - fl o j ∧
      32 ≤ 32 + b j - cnt v j + fl a j * fl c j - fl o j - fek j ∧
      32 + b j - cnt v j + fl a j * fl c j - fl o j - fek j < 64 ∧
      32 + b j - cnt v j + fl a j * fl c j - fl o j - fek j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 32 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hab j; have q4 := hb31 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le o j; have q9 := hfe_le j
    have qd := hdisj_ek j hj; have qp := hkill_pos j hj
    have hkill_eq : (if a.c.testBit (6 * j) = true ∨ c.c.testBit (6 * j) = true ∨ ek.testBit (6 * j) = true then 1 else 0) =
        (if fl a j = 1 ∨ fl c j = 1 ∨ fek j = 1 then 1 else 0) := by
      by_cases h1 : a.c.testBit (6 * j) = true <;> by_cases h2 : c.c.testBit (6 * j) = true <;> by_cases h3 : ek.testBit (6 * j) = true <;> simp [fl, fek, h1, h2, h3]
    simp only [b', hkill_eq] at q2 ⊢
    set k_j : ℕ := if fl a j = 1 ∨ fl c j = 1 ∨ fek j = 1 then 1 else 0
    have hkb : k_j ≤ b j := by
      dsimp only [k_j]; split_ifs with h
      · exact qp h
      · exact Nat.zero_le _
    have hk_id : fl a j * fl c j + k_j = fl a j + fl c j + fek j := by
      dsimp only [k_j]
      have ha01 : fl a j = 0 ∨ fl a j = 1 := by omega
      have hc01 : fl c j = 0 ∨ fl c j = 1 := by omega
      have he01 : fek j = 0 ∨ fek j = 1 := by omega
      rcases ha01 with h1 | h1 <;> rcases hc01 with h2 | h2 <;> rcases he01 with h3 | h3 <;>
        simp [h1, h2, h3] at qd ⊢
    have hka_id : (bif ka then fl a j else 0) + (bif ka then 0 else fl a j) = fl a j := by cases ka <;> simp
    have hkc_id : (bif kc then fl c j else 0) + (bif kc then 0 else fl c j) = fl c j := by cases kc <;> simp
    have hka_le : (bif ka then fl a j else 0) ≤ fl a j := by omega
    have hkc_le : (bif kc then fl c j else 0) ≤ fl c j := by omega
    omega
  have hek_pk_eq : ek = pk P.length fek := pk_of hek_pk
  have e1 : z + (a.c &&& c.c) - o.c - ek =
      pk P.length (fun j => 32 + b j - cnt v j + fl a j * fl c j - fl o j - fek j) := by
    rw [hz, fl_and wa, fl_pk wo, hek_pk_eq, pk_add, pk_sub, pk_sub]
    · intro j hj; exact (num j hj).2.2.2.1
    · intro j hj; exact (num j hj).2.2.1
  refine ⟨⟨hrep, hsub, haux, hwt, hwf, hwok, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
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
    · exact pk_congr fun j hj => (num j hj).2.2.2.2.2.2
    · intro j hj; have := (num j hj).2.2.2.2.1; have := le1 j; have := le2 j; omega
    · intro j hj; have := (num j hj).2.2.2.2.1; have := le1 j; omega
  · change ((z + (a.c &&& c.c) - o.c - ek) &&& g == g) = true
    rw [beq_iff_eq, e1, Xctx.hg, pk_guard_eq (fun j hj => (num j hj).2.2.2.2.2.1)]
    intro j hj; exact (num j hj).2.2.2.2.1

lemma gate_sound_core {f : ℕ → List W → Bool} {ok2 : ℕ → ℕ → Bool} {n z k k' : ℕ} {v : List W} {S S' : Finset ℕ} {ax cx : X} {d' : Bool}
    (hs : StOk mode dom mz P tm fm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hb : Bi Z0 d' ax.w.tt cx.w.tt S S') (hl : Live Z0 mz tm k' S')
    (ha : ax.w ∈ v) (hc : cx.w ∈ v) (hax : XOk tm fm S ax) (hcx : XOk tm fm S cx)
    (hk1a : ax.w.tt ∈ S' → ax.k1 = true) (hk1c : cx.w.tt ∈ S' → cx.k1 = true)
    (hok2 : ax.w.tt ∈ S' → cx.w.tt ∈ S' → ok2 ax.w.tt cx.w.tt = true)
    (hp : mid mode dom tm fm Ptf f g (k + 1) n z v ok2 d' ax.w cx.w
      (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x)
      (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x)
      ax.k1 cx.k1 (op d' ax.w.tt cx.w.tt) = false) :
    ∃ z' r, f z' r = false ∧ StOk mode dom mz P tm fm k z' r S' ∧
      ∀ w ∈ r, w = (opW3 mode dom tm fm Ptf d' ax.w cx.w).1 ∨ w ∈ v := by
  subst hn
  set a := ax.w; set c := cx.w
  set o := (opW3 mode dom tm fm Ptf d' a c).1
  set ek := (opW3 mode dom tm fm Ptf d' a c).2
  set tt := op d' a.tt c.tt
  have hmin := hb.min hl hm.2
  have hSe : S'.card ≤ k + 1 := le_trans hmin.size (by omega)
  have hT_mz : tm &&& mz = tm := by rw [Xctx.htm, Nat.and_assoc, Nat.and_self]
  have hS_mz : ∀ x ∈ S, x &&& mz = x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hs.rep.mem.1 hx; exact hs.sub w hw
  have hndom_all : ∀ u ∈ C mz S, ¬ Dom mz tm u tt := fun u hu => hb.fresh_dom hT_mz hS_mz hl hm.2 hu
  have hwt0 : tt &&& tm ≠ 0 := fun h => hndom_all 0 (Or.inr (Or.inl rfl)) (by
    refine ⟨fun i ht htt => ?_, fun _ _ _ h0 => by simp at h0⟩
    have hi := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, Nat.zero_testBit, ht, htt] at hi; simp at hi)
  have hwf1 : tt &&& fm ≠ fm := fun h => hndom_all mz (Or.inr (Or.inr rfl)) (by
    refine ⟨fun i ht _ => ?_, fun i hmz htf _ => ?_⟩
    · rw [Xctx.htm, Nat.testBit_and, Bool.and_eq_true] at ht; exact ht.2
    · have hfmi : fm.testBit i = true := by rw [Xctx.hfm, Nat.testBit_xor, hmz, htf]; rfl
      have hi := congrArg (fun x => x.testBit i) h
      rw [Nat.testBit_and, hfmi, Bool.and_true] at hi; exact hi)
  have hdomBy : domBy (tt &&& tm) (tt &&& fm) v = false :=
    domBy_false Xctx.hfm hs.wt hs.wf fun u hu => hndom_all u.tt (Or.inl (hs.rep.mem.2 ⟨u, hu, rfl⟩))
  have hosS : ∀ w ∈ v, w.tt ≠ o.tt := fun w hw e' => by
    have hfr := hb.fresh hl hm.2
    have hot : o.tt = tt := by cases d' <;> rfl
    rw [hot] at e'
    exact hfr (sub_C _ _ (by simpa [e'] using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec o v hosS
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
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.tt ∈ S') → kc = decide (c.tt ∈ S') → Shape o a c v ka kc r →
      r.length = S'.card ∧
      StOk mode dom mz P tm fm k (z + (a.c &&& c.c) - o.c - ek - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = o ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st Xctx hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - o.c - ek) g) g = true := by
    by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st Xctx hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have hmc_to_kids : ∀ (ok2' : ℕ → ℕ → Bool) (oa' oc' k1a' k1c' : Bool),
      midCore mode dom tm fm Ptf f g (k + 1) v.length z v ok2' d' a c oa' oc' k1a' k1c' tt = false →
      kids (child f g) (childK2 f g ok2' a.tt c.tt) (k + 1) v.length (z + (a.c &&& c.c) - o.c - ek)
        a.c c.c a.tt c.tt oa' oc' k1a' k1c' (fun h => ins o v h) = false := by
    intro ok2' oa' oc' k1a' k1c' hmc
    unfold midCore at hmc
    simp only [st_eq, bR, nl, no, beq_f hwt0, beq_f hwf1, hdomBy, Bool.cond_false] at hmc
    cases d' with
    | false =>
      simp only [Bool.cond_false, updAND_eq] at hmc
      unfold midBody at hmc
      simp only [st_eq, bR, nl, no] at hmc
      have hgd' : Nat.beq ((z + (a.c &&& c.c) - o.c - ek) &&& g) g = true := by rw [← nl]; exact hguard
      change (bif Nat.beq ((z + (a.c &&& c.c) - o.c - ek) &&& g) g then _ else false) = false at hmc
      rw [hgd', Bool.cond_true] at hmc; exact hmc
    | true =>
      simp only [Bool.cond_true, updOR_eq] at hmc
      unfold midBody at hmc
      simp only [st_eq, bR, nl, no] at hmc
      have hgd' : Nat.beq ((z + (a.c &&& c.c) - o.c - ek) &&& g) g = true := by rw [← nl]; exact hguard
      change (bif Nat.beq ((z + (a.c &&& c.c) - o.c - ek) &&& g) g then _ else false) = false at hmc
      rw [hgd', Bool.cond_true] at hmc; exact hmc
  have hble : ∀ x y, x ≤ y → Nat.ble x y = true := fun _ _ h => Nat.ble_eq_true_of_le h
  unfold mid at hp
  simp only [bR] at hp
  cases hoa : oa with
  | false =>
    have q1 : a.tt ∈ S' := by by_contra hna; rw [fa hna] at hoa; simp at hoa
    cases hoc : oc with
    | false =>
      have q2 : c.tt ∈ S' := by by_contra hnc; rw [fc hnc] at hoc; simp at hoc
      obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
      have hlen := s4.len; simp at hlen
      have hble2 : Nat.ble (Nat.succ v.length) (k + 1) = true := hble _ _ (by omega)
      simp only [hoa, hoc, hble2, hk1a q1, hk1c q2, hok2 q1 q2, Bool.cond_false, Bool.cond_true] at hp
      have hc2 := (kids_false (hmc_to_kids _ _ _ _ _ hp)).2.2.2 rfl rfl (by omega)
      exact ⟨_, r0, childK2_sound Xctx hins rfl c3 hmin hk hc2, c3, c4⟩
    | true =>
      by_cases q2 : c.tt ∈ S'
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
        have hlen := s4.len; simp at hlen
        have hble1 : Nat.ble v.length (k + 1) = true := hble _ _ (by omega)
        simp only [hoa, hoc, hble1, hk1a q1, Bool.cond_false, Bool.cond_true] at hp
        have hc2 := (kids_false (hmc_to_kids _ _ _ _ _ hp)).2.2.2 rfl (hk1c q2) (by omega)
        exact ⟨_, r0, childK2_sound Xctx hins (hok2 q1 q2) c3 hmin hk hc2, c3, c4⟩
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
        have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
        have hble1 : Nat.ble v.length (k + 1) = true := hble _ _ (by omega)
        simp only [hoa, hoc, hble1, hk1a q1, Bool.cond_false, Bool.cond_true] at hp
        have hc1 := (kids_false (hmc_to_kids _ _ _ _ _ hp)).2.1 rfl rfl (by omega)
        exact ⟨_, _, child_sound Xctx (fun h => by rw [hins, rm_eq]) (by simpa using c3) hmin hk hc1, by simpa using c3, c4⟩
  | true =>
    cases hoc : oc with
    | false =>
      have q2 : c.tt ∈ S' := by by_contra hnc; rw [fc hnc] at hoc; simp at hoc
      by_cases q1 : a.tt ∈ S'
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
        have hlen := s4.len; simp at hlen
        have hble1 : Nat.ble v.length (k + 1) = true := hble _ _ (by omega)
        simp only [hoa, hoc, hble1, hk1c q2, Bool.cond_false, Bool.cond_true] at hp
        have hc2 := (kids_false (hmc_to_kids _ _ _ _ _ hp)).2.2.2 (hk1a q1) rfl (by omega)
        exact ⟨_, r0, childK2_sound Xctx hins (hok2 q1 q2) c3 hmin hk hc2, c3, c4⟩
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
        have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
        have hble1 : Nat.ble v.length (k + 1) = true := hble _ _ (by omega)
        simp only [hoa, hoc, hble1, hk1c q2, Bool.cond_false, Bool.cond_true] at hp
        have hc1 := (kids_false (hmc_to_kids _ _ _ _ _ hp)).2.2.1 rfl rfl (by omega)
        exact ⟨_, _, child_sound Xctx (fun h => by rw [hins, rm_eq]) (by simpa using c3) hmin hk hc1, by simpa using c3, c4⟩
    | true =>
      simp only [hoa, hoc, Bool.cond_true] at hp
      have hkids := hmc_to_kids _ _ _ _ _ hp
      by_cases q1 : a.tt ∈ S' <;> by_cases q2 : c.tt ∈ S'
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
        have hlen := s4.len; simp at hlen
        have hc2 := (kids_false hkids).2.2.2 (hk1a q1) (hk1c q2) (by omega)
        exact ⟨_, r0, childK2_sound Xctx hins (hok2 q1 q2) c3 hmin hk hc2, c3, c4⟩
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
        have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
        have hc1 := (kids_false hkids).2.1 rfl (hk1a q1) (by omega)
        exact ⟨_, _, child_sound Xctx (fun h => by rw [hins, rm_eq]) (by simpa using c3) hmin hk hc1, by simpa using c3, c4⟩
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
        have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
        have hc1 := (kids_false hkids).2.2.1 rfl (hk1c q2) (by omega)
        exact ⟨_, _, child_sound Xctx (fun h => by rw [hins, rm_eq]) (by simpa using c3) hmin hk hc1, by simpa using c3, c4⟩
      · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
        have hlen := s1.len; simp only [Bool.cond_false] at hlen
        have hc0 := (kids_false hkids).1 rfl rfl
        exact ⟨_, _, child_sound Xctx (fun h => by rw [hins, rm_eq]) (by simpa using c3) hmin hk hc0, by simpa using c3, c4⟩

omit Xctx in
lemma midP_eq_mid {mode : Bool} {dom tm fm ls : ℕ} {Ptf : List Lane} {f : ℕ → ℕ → List W → Bool} {g e n z : ℕ}
    {v : List W} {ok2 : ℕ → ℕ → Bool} {d : Bool} {a c : W} {oa oc k1a k1c : Bool} {tt : ℕ}
    (hpor : porOk ls a.tt c.tt tt = true) :
    midP mode dom tm fm ls Ptf f g e n z v ok2 d a c oa oc k1a k1c tt =
    mid mode dom tm fm Ptf (f tt) g e n z v ok2 d a c oa oc k1a k1c tt := by
  unfold midP mid
  cases oa <;> cases oc <;> simp only [bR, st_eq, hpor, Bool.cond_true]

lemma nodeP_bi {R : ℕ → ℕ} {ls0 : ℕ} {f : ℕ → ℕ → List W → Bool} {ok2 : ℕ → ℕ → Bool} {n z k k' : ℕ}
    {v : List W} {xs : List X} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm fm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hbi : Bi R d' x y S S') (hl : Live Z0 mz tm k' S')
    (hk1 : (x ∈ S' → ∀ ax ∈ xs, ax.w.tt = x → ax.k1 = true) ∧ (y ∈ S' → ∀ cx ∈ xs, cx.w.tt = y → cx.k1 = true))
    (hok2 : (x ∈ S' → y ∈ S' → ok2 x y = true) ∧ (y ∈ S' → x ∈ S' → ok2 y x = true))
    (hcod : Cod R v) (hpor : ls0 = 0 ∨ x = ls0 ∨ y = ls0 ∨ ls0 < op d' x y)
    (hp : nodeP mode dom tm fm ls0 Ptf f g (k + 1) n z v xs ok2 = false) :
    ∃ z' r, f (op d' x y) z' r = false ∧ StOk mode dom mz P tm fm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  unfold nodeP at hp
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
  · have h1 := pair_false h d'
    rw [midP_eq_mid (porOk_true hpor)] at h1
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm)
      (fun h' => hk1.1 h' ax haxm rfl) (fun h' => hk1.2 h' cx hcxm rfl) hok2.1 h1
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; cases d' <;> rfl, by rw [e']; cases d' <;> rfl⟩) id⟩
  · have hpor' : ls0 = 0 ∨ cx.w.tt = ls0 ∨ ax.w.tt = ls0 ∨ ls0 < op d' cx.w.tt ax.w.tt := by
      rw [op_comm]; rcases hpor with h1 | h1 | h1 | h1; exacts [Or.inl h1, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inr h1))]
    have h1 := pair_false h d'
    rw [midP_eq_mid (porOk_true hpor')] at h1
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm)
      (fun h' => hk1.2 h' cx hcxm rfl) (fun h' => hk1.1 h' ax haxm rfl) hok2.2 h1
    change f (op d' cx.w.tt ax.w.tt) z' r = false at hf
    rw [op_comm] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e', opW3_tt]; exact op_comm _ _ _, by rw [e', opW3_r]⟩) id⟩

lemma nodeO_bi {R : ℕ → ℕ} {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {ok2 : ℕ → ℕ → Bool} {n z k k' : ℕ}
    {v : List W} {xs : List X} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm fm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
    (hk1 : (x ∈ S' → ∀ ax ∈ xs, ax.w.tt = x → ax.k1 = true) ∧ (y ∈ S' → ∀ cx ∈ xs, cx.w.tt = y → cx.k1 = true))
    (hok2 : (x ∈ S' → y ∈ S' → ok2 x y = true) ∧ (y ∈ S' → x ∈ S' → ok2 y x = true))
    (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0) (hlb : lb ≤ gkey (R x) (R y) d')
    (hp : nodeO mode dom tm fm lb Ptf f g (k + 1) n z v xs ok2 = false) :
    ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm fm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  unfold nodeO pairsS at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hbi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hbi.sub.2.1
  obtain ⟨ax, haxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ha)
  obtain ⟨cx, hcxm, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hc)
  have har : ax.w.r ≠ 0 := by rw [hcod ax.w ha]; exact hxR
  have hcr : cx.w.r ≠ 0 := by rw [hcod cx.w hc]; exact hyR
  have hne : ax ≠ cx := fun e' => hbi.1 (congrArg (fun u : X => u.w.tt) e')
  have hlb' : lb ≤ gkey ax.w.r cx.w.r d' := by rw [hcod ax.w ha, hcod cx.w hc]; exact hlb
  rcases pairs_any hp (fs_mem haxm har) (fs_mem hcxm hcr) hne with h | h
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hbi hl ha hc (hxok ax haxm) (hxok cx hcxm)
      (fun h' => hk1.1 h' ax haxm rfl) (fun h' => hk1.2 h' cx hcxm rfl) hok2.1 (pairO_false h d' hlb')
    rw [hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; cases d' <;> rfl, by rw [e']; cases d' <;> rfl⟩) id⟩
  · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm)
      (fun h' => hk1.2 h' cx hcxm rfl) (fun h' => hk1.1 h' ax haxm rfl) hok2.2 (pairO_false h d' hlb2)
    rw [gkey_comm, hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e', opW3_tt]; exact op_comm _ _ _, by rw [e', opW3_r]⟩) id⟩

lemma nodeOC_bi {R : ℕ → ℕ} {lb H : ℕ} {f : ℕ → ℕ → List W → Bool} {ok2 : ℕ → ℕ → Bool} {n z k k' : ℕ}
    {v : List W} {xs : List X} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    (hs : StOk mode dom mz P tm fm (k + 1) z v S) (hm : Min Z0 mz tm (k' + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hmap : xs.map X.w = v) (hxok : ∀ a ∈ xs, XOk tm fm S a)
    (hbi : Bi Z0 d' x y S S') (hl : Live Z0 mz tm k' S')
    (hk1 : (x ∈ S' → ∀ ax ∈ xs, ax.w.tt = x → ax.k1 = true) ∧ (y ∈ S' → ∀ cx ∈ xs, cx.w.tt = y → cx.k1 = true))
    (hok2 : (x ∈ S' → y ∈ S' → ok2 x y = true) ∧ (y ∈ S' → x ∈ S' → ok2 y x = true))
    (hcod : ∀ w ∈ v, w.r = R w.tt) (hxR : R x ≠ 0) (hyR : R y ≠ 0)
    (hlb : lb ≤ gkey (R x) (R y) d') (hhb : hb H (gkey (R x) (R y) d') = true)
    (hp : nodeOC mode dom tm fm lb H Ptf f g (k + 1) n z v xs ok2 = false) :
    ∃ z' r, f (gkey (R x) (R y) d' + 1) z' r = false ∧ StOk mode dom mz P tm fm k z' r S' ∧
      ∀ w ∈ r, (w.tt = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  unfold nodeOC pairsS at hp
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
  · obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hbi hl ha hc (hxok ax haxm) (hxok cx hcxm)
      (fun h' => hk1.1 h' ax haxm rfl) (fun h' => hk1.2 h' cx hcxm rfl) hok2.1 (pairOC_false h d' hlb' hhb')
    rw [hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e']; cases d' <;> rfl, by rw [e']; cases d' <;> rfl⟩) id⟩
  · have hlb2 : lb ≤ gkey cx.w.r ax.w.r d' := by rw [gkey_comm]; exact hlb'
    have hhb2 : hb H (gkey cx.w.r ax.w.r d') = true := by rw [gkey_comm]; exact hhb'
    obtain ⟨z', r, hf, hst, hmem⟩ := gate_sound_core Xctx hs hm hk hn hbi.symm hl hc ha (hxok cx hcxm) (hxok ax haxm)
      (fun h' => hk1.2 h' cx hcxm rfl) (fun h' => hk1.1 h' ax haxm rfl) hok2.2 (pairOC_false h d' hlb2 hhb2)
    rw [gkey_comm, hcod ax.w ha, hcod cx.w hc] at hf
    exact ⟨z', r, hf, hst, fun w hw => (hmem w hw).imp (fun e' => ⟨by rw [e', opW3_tt]; exact op_comm _ _ _, by rw [e', opW3_r]⟩) id⟩

theorem look_sound : ∀ (fuel : ℕ) (R : ℕ → ℕ) (k ls0 z : ℕ) (v : List W) (S : Finset ℕ),
    look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) fuel k ls0 z v = false →
    StOk mode dom mz P tm fm k z v S → Cod R v →
    ∀ k' ≤ k, Canon mz tm R ls0 k' S → (∀ q < k', ¬ Sol Z0 mz tm q (C mz S)) → False := by
  intro fuel
  induction fuel with
  | zero => intro R k ls0 z v S h; simp [look] at h
  | succ fuel ih =>
    intro R k ls0 z v S h hs hcod k' hk hc hmin
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ k) n xs fun xs' ok2 =>
          st (Nat.sub k 1) fun k1 =>
            nodeP mode dom tm fm ls0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) fuel k1) g k n z v xs' ok2)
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
      obtain ⟨xs, hxs, hmap, hxok, hk1⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at h
      obtain ⟨xs', ok2, hF, hmap', hxok', hkeep⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hk1 ⟨hc.live, hmin⟩ hk
      have hy := (hF _).symm.trans h
      simp only [st_eq] at hy
      cases hc with
      | stop hcard1 _ =>
        have := hs.rep.card; omega
      | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
        have hkp1 := hkeep rfl hbi0 hc1.live
        have hkp2 := hkeep rfl hbi0.symm hc1.live
        rw [← Xctx.hdom] at hy
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin⟩ (by omega) rfl hmap' hxok'
          hbi hc1.live ⟨hkp1.1, hkp2.1⟩ ⟨hkp1.2, hkp2.2⟩ hcod hpor hy
        have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (hcod w)
        exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2

lemma live_nodeP_false {R : ℕ → ℕ} {K k z : ℕ} {v : List W} {xs' : List X} {ok2 : ℕ → ℕ → Bool} {S : Finset ℕ}
    (hs : StOk mode dom mz P tm fm k z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hlen : 2 ≤ v.length)
    (hmap : xs'.map X.w = v) (hxok : ∀ a ∈ xs', XOk tm fm S a)
    {k' : ℕ} (hk : k' ≤ k) (hkK : k' ≤ K) (hlR : Live R mz tm k' S)
    (hmW : ∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hkeep : ∀ {d a b S1 k0}, k' = k0 + 1 → Bi Z0 d a b S S1 → Live Z0 mz tm k0 S1 →
      (a ∈ S1 → ∀ ax ∈ xs', ax.w.tt = a → ax.k1 = true) ∧ (a ∈ S1 → b ∈ S1 → ok2 a b = true))
    (hnp : nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) K (k - 1)) g k v.length z v xs' ok2 = false) : False := by
  have hmin2 : ∀ q < k', ¬ Sol Z0 mz tm q (C mz S) := fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))
  have hcanon := min_to_canon k' R 0 S ⟨hlR, hmin2⟩ (ok_ls0 R mz tm k' S)
  cases hcanon with
  | stop hcard1 _ =>
    have := hs.rep.card; omega
  | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hbi0 : Bi Z0 d a b S S1 := hbi.rel fun _ _ _ _ => al0 _ _ _
    have hkp1 := hkeep rfl hbi0 hc1.live
    have hkp2 := hkeep rfl hbi0.symm hc1.live
    obtain ⟨z', r, hf, hst, hmem⟩ := nodeP_bi Xctx hs ⟨hbi0.live hc1.live, hmin2⟩ (by omega) rfl hmap hxok hbi hc1.live
      ⟨hkp1.1, hkp2.1⟩ ⟨hkp1.2, hkp2.2⟩ (fun w hw => Or.inr (hcod w hw)) hpor hnp
    have hcod' : Cod R r := fun w hw => (hmem w hw).elim (fun e => Or.inl e.2) (fun h => Or.inr (hcod w h))
    exact look_sound Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2

theorem look1_sound {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 15) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) fuel k lb z v = false →
    StOk mode dom mz P tm fm k z v S → (∀ w ∈ v, w.r = R w.tt) →
    ∀ k' ≤ k, k' ≤ K → LiveL R lb mz tm k' S →
    (∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k lb z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k lb z v S h hs hcod k' hk hkK hl hmW
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ k) n xs fun xs' ok2 =>
          st (Nat.sub k 1) fun k1 =>
            Bool.rec (motive := fun _ => Bool)
              (nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) K k1) g k n z v xs' ok2)
              true
              (nodeO mode dom tm fm lb Ptf (look1 mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) fuel k1) g k n z v xs' ok2))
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
      obtain ⟨xs, hxs, hmap, hxok, hk1⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at h
      obtain ⟨xs', ok2, hF, hmap', hxok', hkeep⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hk1 hmin hk
      have hy := (hF _).symm.trans h
      simp only [st_eq] at hy
      obtain ⟨hyO, hyP⟩ := or_false' hy
      rw [← Xctx.hdom] at hyO hyP
      rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hbi, hl1⟩
      · exact live_nodeP_false Xctx hs hcod hlen hmap' hxok' hk hkK hlR hmW hkeep hyP
      · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hkp1 := hkeep rfl hbi hl1.toZ0
        have hkp2 := hkeep rfl hbi.symm hl1.toZ0
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeO_bi Xctx hs hmin (by omega) rfl hmap' hxok' hbi hl1.toZ0
          ⟨hkp1.1, hkp2.1⟩ ⟨hkp1.2, hkp2.2⟩ hcod ha hb' hlb hyO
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
    (htc : topC2 mode dom tm fm g K H2 ph2 Ptf (bif mode then mkBits fm else mkBits tm) k lb z v = false)
    (hs : StOk mode dom mz P tm fm k z v S) (hk : k' ≤ k) (hmin : Min Z0 mz tm k' S) :
    ∃ xs' ok2, 2 ≤ v.length ∧ xs'.map X.w = v ∧ (∀ a ∈ xs', XOk tm fm S a) ∧
      (∀ {d a b S1 k0}, k' = k0 + 1 → Bi Z0 d a b S S1 → Live Z0 mz tm k0 S1 →
        (a ∈ S1 → ∀ ax ∈ xs', ax.w.tt = a → ax.k1 = true) ∧ (a ∈ S1 → b ∈ S1 → ok2 a b = true)) ∧
      nodeOC mode dom tm fm lb H2 Ptf (look1 mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) K (k - 1)) g k v.length z v xs' ok2 = false ∧
      (Nat.beq ph2 1 = true → nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) K (k - 1)) g k v.length z v xs' ok2 = false) := by
  change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
    (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
      tst (Nat.succ k) n xs fun xs' ok2 =>
        st (Nat.sub k 1) fun k1 =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) K k1) g k n z v xs' ok2)
              (Nat.beq ph2 1))
            true
            (nodeOC mode dom tm fm lb H2 Ptf (look1 mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) K k1) g k n z v xs' ok2))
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
    obtain ⟨xs, hxs, hmap, hxok, hk1⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
    rw [hxs] at htc
    obtain ⟨xs', ok2, hF, hmap', hxok', hkeep⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hk1 hmin hk
    have hy := (hF _).symm.trans htc
    simp only [st_eq] at hy
    obtain ⟨h1, h2⟩ := or_false' hy
    rw [← Xctx.hdom] at h1 h2
    refine ⟨xs', ok2, hlen, hmap', hxok', hkeep, h1, fun hph => ?_⟩
    rw [bR, hph, Bool.cond_true] at h2; exact h2

lemma topC_sound {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ MAXR) (hR15 : MAXR ≤ 15)
    (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hM : mFull M = true)
    (h : ∀ p ∈ M, topC mode dom tm fm g K p.1 p.2.1 p.2.2 Ptf (bif mode then mkBits fm else mkBits tm) z v = false)
    (hs : StOk mode dom mz P tm fm K z v S) (hcod : ∀ w ∈ v, w.r = R w.tt) (hallR : ∀ x ∈ S, R x ≠ 0)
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
  have un : ∀ p ∈ M, ∃ xs' ok2, 2 ≤ v.length ∧ xs'.map X.w = v ∧ (∀ a ∈ xs', XOk tm fm S a) ∧
      (∀ {d a b S1 k0}, k' = k0 + 1 → Bi Z0 d a b S S1 → Live Z0 mz tm k0 S1 →
        (a ∈ S1 → ∀ ax ∈ xs', ax.w.tt = a → ax.k1 = true) ∧ (a ∈ S1 → b ∈ S1 → ok2 a b = true)) ∧
      nodeOC mode dom tm fm 0 p.1 Ptf (topC2 mode dom tm fm g K p.2.1 p.2.2 Ptf (bif mode then mkBits fm else mkBits tm) (K - 1)) g K v.length z v xs' ok2 = false := by
    intro p hp
    have hp' := h p hp
    change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
      (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
        tst (Nat.succ K) n xs fun xs' ok2 =>
          st (Nat.sub K 1) fun k1 =>
            nodeOC mode dom tm fm 0 p.1 Ptf (topC2 mode dom tm fm g K p.2.1 p.2.2 Ptf (bif mode then mkBits fm else mkBits tm) k1) g K n z v xs' ok2)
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
      obtain ⟨xs, hxs, hmap, hxok, hk1⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
      rw [hxs] at hp'
      obtain ⟨xs', ok2, hF, hmap', hxok', hkeep⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hk1 hmin hk
      have hy := (hF _).symm.trans hp'
      simp only [st_eq] at hy
      rw [← Xctx.hdom] at hy
      exact ⟨xs', ok2, hlen, hmap', hxok', hkeep, hy⟩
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
        ∃ z1 r1, topC2 mode dom tm fm g (K + 1) p.2.1 p.2.2 Ptf (bif mode then mkBits fm else mkBits tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1 = false ∧
          StOk mode dom mz P tm fm K z1 r1 S1 ∧ ∀ w ∈ r1, w.r = R w.tt := by
      intro p hp hhb1
      obtain ⟨xs', ok2, _, hmap', hxok', hkeep, hnode⟩ := un p hp
      have hkp1 := hkeep rfl hbi1 hl1.toZ0
      have hkp2 := hkeep rfl hbi1.symm hl1.toZ0
      obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nodeOC_bi Xctx hs hmin (by omega) rfl hmap' hxok' hbi1 hl1.toZ0
        ⟨hkp1.1, hkp2.1⟩ ⟨hkp1.2, hkp2.2⟩ hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
      refine ⟨z1, r1, hf1, hst1, fun w hw => ?_⟩
      rcases hmem1 w hw with ⟨e1, e2⟩ | h'
      · rw [e1, e2, hfr1]
      · exact hcod w h'
    rcases front_ord hRle15 hRinj hl1 hmW1 with hlR1 | ⟨k1, d2, a2, b2, S2, rfl, ha2, hb2, hlb2, hbi2, hl2⟩
    · obtain ⟨p, hpM, hhb1, hph2⟩ := hM_ph2 _ hk1_mem
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
      obtain ⟨xs1, ok2_1, hlen1, hmap1, hxok1, hkeep1, _, hnp1⟩ := topC2_unpack Xctx htc2 hst1 (by omega) hmin1
      exact live_nodeP_false Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) hlR1 hmW1 hkeep1 (hnp1 hph2)
    · have hne2 : R a2 ≠ R b2 := fun e => hbi2.1 (hRinj a2 b2 ha2 e)
      have hk2_mem : gkey (R a2) (R b2) d2 ∈ allKeys :=
        gkey_mem_allKeys (by omega) (hRle a2) (by omega) (hRle b2) hne2
      obtain ⟨p, hpM, hhb1, hhb2⟩ := hM_k2 _ hk1_mem _ hk2_mem (by omega)
      obtain ⟨z1, r1, htc2, hst1, hcod1⟩ := step1 p hpM hhb1
      obtain ⟨xs1, ok2_1, _, hmap1, hxok1, hkeep1, hnode2, _⟩ := topC2_unpack Xctx htc2 hst1 (by omega) hmin1
      obtain ⟨K', rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      have hkp1 := hkeep1 rfl hbi2 hl2.toZ0
      have hkp2 := hkeep1 rfl hbi2.symm hl2.toZ0
      obtain ⟨z2, r2, hf2, hst2, hmem2⟩ := nodeOC_bi Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hbi2 hl2.toZ0
        ⟨hkp1.1, hkp2.1⟩ ⟨hkp1.2, hkp2.2⟩ hcod1 ha2 hb2 hlb2 hhb2 hnode2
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

-- anySub (with forced-wire skipping), avl (with DomCst filtering), rIdx, Imp, imp_lift, imp_of_chk
lemma memNat_iff {x : ℕ} {L : List ℕ} : memNat x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memNat]
  | cons y ys ih =>
    change (Bool.rec (motive := fun _ => Bool) (memNat x ys) true (Nat.beq x y)) = true ↔ _
    rw [bR]
    cases h : Nat.beq x y
    · simp only [Bool.cond_false, List.mem_cons, ih]
      have hne : x ≠ y := fun e => by rw [e, Nat.beq_refl] at h; simp at h
      simp [hne]
    · simp [Nat.eq_of_beq_eq_true h]

lemma anySub_false {g K : ℕ} {reqTts : List ℕ} {P : List ℕ} {tm : ℕ} (hg : g = pk P.length (fun _ => 32)) :
    ∀ (v : List W) (n : ℕ) (b : ℕ → ℕ) (acc : List W) (h : ℕ → List W → Bool),
    (v.map W.tt).Nodup → (∀ w ∈ v, WOk P tm w) → (∀ j < P.length, b j ≤ 31) →
    anySub g K reqTts v n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false →
    ∀ r : List W, r.Sublist v → (∀ w ∈ v, w.tt ∈ reqTts → w ∈ r) →
    2 ≤ n + r.length → n + r.length ≤ K + 1 →
    (∀ j < P.length, cnt acc j + cnt r j ≤ b j) →
    h (pk P.length (fun j => 32 + b j - (cnt acc j + cnt r j))) r = false := by
  intro v
  induction v with
  | nil =>
    intro n b acc h _ _ _ hh r hr _ h2 _ _
    rcases List.sublist_nil.1 hr with rfl
    change (Bool.rec (motive := fun _ => Bool) false (h (pk P.length (fun j => 32 + b j - cnt acc j)) []) (Nat.ble 2 n)) = false at hh
    rw [bR, Nat.ble_eq_true_of_le (by simpa using h2), Bool.cond_true] at hh
    simpa [cnt] using hh
  | cons w v ih =>
    intro n b acc h hnd hwok hb hh r hr hreq h2 hK hcnt
    rw [List.map_cons, List.nodup_cons] at hnd
    have hww := hwok w (by simp)
    have hvw : ∀ u ∈ v, WOk P tm u := fun u hu => hwok u (by simp [hu])
    let skip := Bool.rec (motive := fun _ => Bool) (anySub g K reqTts v n (pk P.length (fun j => 32 + b j - cnt acc j)) h) false (memNat w.tt reqTts)
    change (Bool.rec (motive := fun _ => Bool)
      skip
      (st (Nat.sub (pk P.length (fun j => 32 + b j - cnt acc j)) w.c) fun z' =>
        Bool.rec (motive := fun _ => Bool)
          skip
          (Bool.rec (motive := fun _ => Bool)
            skip
            true
            (anySub g K reqTts v (Nat.succ n) z' (fun z0 r => h z0 (w :: r))))
          (Nat.beq (Nat.land z' g) g))
      (Nat.ble (Nat.succ n) (Nat.succ K))) = false at hh
    rw [bR] at hh
    cases hr with
    | cons _ hr' =>
      have hnotmem : w ∉ r := fun hwr => hnd.1 (List.mem_map_of_mem (hr'.subset hwr))
      have hnotreq : memNat w.tt reqTts = false := by
        cases hm : memNat w.tt reqTts
        · rfl
        · exact absurd (hreq w (by simp) (memNat_iff.1 hm)) hnotmem
      have hskip_eq : skip = anySub g K reqTts v n (pk P.length (fun j => 32 + b j - cnt acc j)) h := by
        simp only [skip, hnotreq]
      have hskip : anySub g K reqTts v n (pk P.length (fun j => 32 + b j - cnt acc j)) h = false := by
        rw [← hskip_eq]
        cases hble : Nat.ble (Nat.succ n) (Nat.succ K)
        · rw [hble, Bool.cond_false] at hh; exact hh
        · rw [hble, Bool.cond_true, st_eq, bR] at hh
          cases hgd : Nat.beq (Nat.land _ g) g
          · rw [hgd, Bool.cond_false] at hh; exact hh
          · rw [hgd, Bool.cond_true, bR] at hh
            revert hh; cases anySub g K reqTts v (Nat.succ n) _ _ <;> simp
      exact ih n b acc h hnd.2 hvw hb hskip r hr' (fun u hu hru => hreq u (by simp [hu]) hru) h2 hK hcnt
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
      have hrec : anySub g K reqTts v (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) (fun z0 r0 => h z0 (w :: r0)) = false := by
        revert hh; cases anySub g K reqTts v (Nat.succ n) (pk P.length (fun j => 32 + b j - cnt (w :: acc) j)) (fun z0 r0 => h z0 (w :: r0)) <;> simp
      have hreq' : ∀ u ∈ v, u.tt ∈ reqTts → u ∈ r' := fun u hu hru => by
        rcases List.mem_cons.1 (hreq u (by simp [hu]) hru) with rfl | h'
        · exact absurd (List.mem_map_of_mem hu) hnd.1
        · exact h'
      have hres := ih (n + 1) b (w :: acc) (fun z0 r0 => h z0 (w :: r0)) hnd.2 hvw hb hrec r' hr' hreq' (by simp at h2; omega) (by simp at hK; omega)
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

lemma mkW_ok {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane}
    (X : Ctx mode dom mz tm fm g P Ptf) (s : ℕ) : WOk P tm (mkW mode dom tm fm Ptf mz s) := by
  have hlen := X.ptf_len
  have h01 : ∀ f : Lane → Bool, ∀ d ∈ Ptf.map (fun ln => bit01 (f ln)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd; obtain ⟨ln, _, rfl⟩ := hd; cases f ln <;> simp [bit01]
  have bt : ∀ f : Lane → Bool, ∀ j < P.length, (pL (Ptf.map fun ln => bit01 (f ln))).testBit (6 * j) = true → f (Ptf.getD j ⟨0, 0⟩) = true := by
    intro f j hj h
    have hj' : j < Ptf.length := hlen.symm ▸ hj
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 6 * j / 6 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj'] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    simp at h ⊢; cases hf : f Ptf[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun ln => Nat.beq (Nat.land s ln.t) 0); rwa [List.length_map, hlen] at this
  · have := pL_isPk (h01 fun ln => Nat.beq (Nat.land s ln.f) ln.f); rwa [List.length_map, hlen] at this
  · obtain ⟨htj, _⟩ := X.ptf_get hj
    rw [← htj]; exact Nat.eq_of_beq_eq_true (bt (fun ln => Nat.beq (Nat.land s ln.t) 0) j hj h)
  · obtain ⟨_, hfj⟩ := X.ptf_get hj
    rw [← hfj]; exact Nat.eq_of_beq_eq_true (bt (fun ln => Nat.beq (Nat.land s ln.f) ln.f) j hj h)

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

lemma avl_spec (mode : Bool) (dom tm fm : ℕ) (Ptf : List Lane) (m : ℕ) (L : List ℕ) :
    Srt (avl mode dom tm fm Ptf m L) ∧
    (∀ w ∈ avl mode dom tm fm Ptf m L, ∃ x ∈ L, w = mkW mode dom tm fm Ptf m (x &&& m)) ∧
    ∀ x ∈ L, (x &&& m) &&& tm ≠ 0 → (x &&& m) &&& fm ≠ fm → ∃ w ∈ avl mode dom tm fm Ptf m L, w.tt = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl mode dom tm fm Ptf m (y :: L) =
        bif Nat.beq (Nat.land (Nat.land y m) tm) 0 then avl mode dom tm fm Ptf m L
        else bif Nat.beq (Nat.land (Nat.land y m) fm) fm then avl mode dom tm fm Ptf m L
        else addS (mkW mode dom tm fm Ptf m (Nat.land y m)) (avl mode dom tm fm Ptf m L) := by
      change Bool.rec (motive := fun _ => List W)
        (Bool.rec (motive := fun _ => List W) (addS (mkW mode dom tm fm Ptf m (Nat.land y m)) (avl mode dom tm fm Ptf m L))
          (avl mode dom tm fm Ptf m L) (Nat.beq (Nat.land (Nat.land y m) fm) fm))
        (avl mode dom tm fm Ptf m L) (Nat.beq (Nat.land (Nat.land y m) tm) 0) = _
      cases Nat.beq (Nat.land (Nat.land y m) tm) 0 <;> cases Nat.beq (Nat.land (Nat.land y m) fm) fm <;> rfl
    have old : ∀ w ∈ avl mode dom tm fm Ptf m L, ∃ x ∈ y :: L, w = mkW mode dom tm fm Ptf m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e'⟩ := i2 w hw; exact ⟨x, by simp [hx], e'⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land (Nat.land y m) tm) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land (Nat.land y m) fm) fm with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx; rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW mode dom tm fm Ptf m (Nat.land y m)) i1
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
    cases hc : Nat.beq (Nat.land a mz) tm with
    | true => exact ⟨a, by simp, Nat.eq_of_beq_eq_true hc⟩
    | false =>
      rw [hc, Bool.cond_false] at h
      obtain ⟨w, hw, he⟩ := ih h; exact ⟨w, by simp [hw], he⟩

def WZ (m : ℕ) : Set ℕ := (fun w => w &&& m) '' {w | w ∈ rawP}

def Imp (m L : ℕ) : Prop :=
  T &&& m ≠ 0 ∧ T &&& m ≠ m ∧ ∀ q < L, ¬ Sol Z0 m (T &&& m) q (C m (WZ m))

lemma Sol.project {m n tg q : ℕ} {S : Set ℕ} (hnm : n &&& m = n) (h : Sol Z0 m tg q (C m S)) :
    Sol Z0 n (tg &&& n) q (C n ((fun x => x &&& n) '' S)) := by
  have hsub : (fun x => x &&& n) '' (C m S) ⊆ C n ((fun x => x &&& n) '' S) := by
    rintro _ ⟨x, (hx | (rfl | rfl)), rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · simp [C]
    · dsimp only; rw [Nat.and_comm, hnm]; simp [C]
  have aux : ∀ {q : ℕ} {U : Set ℕ}, Sol Z0 m tg q U → Sol Z0 n (tg &&& n) q ((fun x => x &&& n) '' U) := by
    intro q U h'
    induction h' with
    | done htg => exact .done ⟨tg, htg, rfl⟩
    | @bi q U d a b ha hb _ _ ih =>
      refine .bi (d := d) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) (ih.mono le_rfl ?_)
      rintro _ ⟨x, (rfl | hx), rfl⟩
      · dsimp only; rw [and_op]; exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩
  exact (aux h).mono le_rfl hsub

lemma imp_inherit {m m' L : ℕ} (hm' : m' &&& m = m') (h0 : T &&& m ≠ 0) (h1 : T &&& m ≠ m) (hi : Imp m' L) : Imp m L := by
  refine ⟨h0, h1, fun q hq hs => ?_⟩
  have hproj := hs.project hm'
  have hT : (T &&& m) &&& m' = T &&& m' := by rw [Nat.and_assoc, Nat.and_comm m, hm']
  have hW : (fun x => x &&& m') '' (WZ m) = WZ m' := by
    ext y; simp only [WZ, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by rw [Nat.and_assoc, Nat.and_comm m, hm']⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w &&& m, ⟨w, hw, rfl⟩, by rw [Nat.and_assoc, Nat.and_comm m, hm']⟩
  rw [hT, hW] at hproj
  exact hi.2.2 q hq hproj

lemma nodupNat_sound {L : List ℕ} (h : nodupNat L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, ih h.2⟩
    have := h.1 x hx; rw [Nat.beq_refl] at this; simp at this

lemma isForcedB_sound {m tm fm w t f k0 : ℕ} {S0 : Finset ℕ}
    (htm : tm = T &&& m) (hfm : fm = m ^^^ tm)
    (hS0 : (S0 : Set ℕ) ⊆ WZ m) (hl : Live Z0 m tm k0 S0)
    (hf : isForcedB m tm fm w t f = true) : w ∈ S0 := by
  simp only [isForcedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨ht, hf_bit, hall⟩ := hf
  obtain ⟨u, huS, hsep⟩ := hl.cov ht (fm_testBit_false htm (hfm ▸ hf_bit))
  obtain ⟨r, hrP, rfl⟩ := hS0 huS
  have hr := hall r hrP
  rcases hr with hns | heq
  · exfalso
    have hsb : sepB (Nat.land r m) t f = true := by
      unfold sepB; rw [nl, hsep.1, hsep.2]; rfl
    rw [hsb] at hns; simp at hns
  · rw [← Nat.eq_of_beq_eq_true heq]; exact huS

lemma chkReq_sound {m k0 : ℕ} {req : List (ℕ × ℕ × ℕ)} {S0 : Finset ℕ}
    (hS0 : (S0 : Set ℕ) ⊆ WZ m) (hl : Live Z0 m (T &&& m) k0 S0)
    (hreq : chkReq m req = true) : ∀ w ∈ req.map Prod.fst, w ∈ S0 := by
  simp only [chkReq, List.all_eq_true] at hreq
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact isForcedB_sound rfl rfl hS0 hl (hreq p hp)

theorem imp_lift {m m' L : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (hchk : chkLift m m' ws = true) (hi : Imp m' L) : Imp m (L + ws.length) := by
  set tm := T &&& m
  set fm := m ^^^ tm
  set tn := tm &&& m'
  set fn := m' ^^^ tn
  simp only [chkLift, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨hm'b, h0b, h1b, hndb, hall⟩ := hchk
  have hm' : m' &&& m = m' := Nat.eq_of_beq_eq_true hm'b
  have hT0 : tm ≠ 0 := fun e => by change Nat.beq tm 0 = false at h0b; rw [e, Nat.beq_refl] at h0b; simp at h0b
  have hT1 : tm ≠ m := fun e => by change Nat.beq tm m = false at h1b; rw [e, Nat.beq_refl] at h1b; simp at h1b
  have hnd : (ws.map Prod.fst).Nodup := nodupNat_sound hndb
  refine ⟨hT0, hT1, fun q hq hsol => ?_⟩
  classical
  obtain ⟨k', hk', S, hSsub, hl⟩ := hsol.live
  have hex0 : ∃ r, Sol Z0 m tm r (C m (WZ m)) := ⟨k', hl.sol.mono le_rfl hSsub⟩
  obtain ⟨k0, hk0_le, hk0_sol, hk0_min⟩ : ∃ k0 ≤ q, Sol Z0 m tm k0 (C m (WZ m)) ∧ ∀ r < k0, ¬ Sol Z0 m tm r (C m (WZ m)) :=
    ⟨Nat.find hex0, le_trans (Nat.find_min' hex0 (hl.sol.mono le_rfl hSsub)) (by omega), Nat.find_spec hex0, fun r hr => Nat.find_min hex0 hr⟩
  obtain ⟨k1, hk1, S0, hS0sub, hl0⟩ := hk0_sol.live
  have hk1_eq : k0 = k1 := by by_contra hne; exact hk0_min k1 (by omega) (hl0.sol.mono le_rfl hS0sub)
  rcases hk1_eq with rfl
  have hS0_min : ∀ r < k0, ¬ Sol Z0 m tm r (C m S0) := fun r hr hs' =>
    hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx); exact hS0sub hx; exact Or.inr hx))
  have hS0_sub_m : ∀ x ∈ S0, x &&& m = x := by
    intro x hx
    rcases hS0sub hx with ⟨w, _, rfl⟩ | (rfl | rfl)
    · rw [Nat.and_assoc, Nat.and_self]
    · simp
    · rw [Nat.and_self]
  have hT_m : tm &&& m = tm := by change (T &&& m) &&& m = T &&& m; rw [Nat.and_assoc, Nat.and_self]
  have hprop := Min.proper_dom hT_m hT0 hT1 hS0_sub_m ⟨hl0, hS0_min⟩
  have hS0_WZ : (S0 : Set ℕ) ⊆ WZ m := by
    intro x hx
    rcases hS0sub hx with hw | (hx0 | hxm)
    · exact hw
    · exact absurd (Or.inl (by simp)) (hprop 0 (hx0 ▸ hx))
    · exact absurd (Or.inr (and_xor_and_self_eq_self tm m)) (hprop m (hxm ▸ hx))
  have htn_eq : tm &&& m' = T &&& m' := by change (T &&& m) &&& m' = T &&& m'; rw [Nat.and_assoc, Nat.and_comm m, hm']
  obtain ⟨q', hq', hsol'⟩ := (Min.const_dom (n := m') (by rw [htn_eq]; exact hi.1) (by rw [htn_eq]; exact hi.2.1) ⟨hl0, hS0_min⟩)
  have hIm_sub : Im m' S0 ⊆ WZ m' := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hS0_WZ hx
    exact ⟨w, hw, by dsimp only; rw [Nat.and_assoc, Nat.and_comm m, hm']⟩
  have hq'_ge : L ≤ q' := by
    by_contra hlt
    rw [htn_eq] at hsol'
    exact hi.2.2 q' (by omega) (hsol'.mono le_rfl (C_mono hIm_sub))
  have hsub_filt : (ws.map Prod.fst).toFinset ⊆ S0.filter (DomCst m' tm) := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hfp, hdcp⟩ := hall p hp
    rw [Finset.mem_filter]
    refine ⟨isForcedB_sound rfl rfl hS0_WZ hl0 hfp, ?_⟩
    simp only [domCstB, Bool.or_eq_true] at hdcp
    exact hdcp.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  have hcard_le : ws.length ≤ (S0.filter (DomCst m' tm)).card := by
    have := Finset.card_le_card hsub_filt
    rwa [List.toFinset_card_of_nodup hnd, List.length_map] at this
  omega

theorem imp_of_chk {req : List (ℕ × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {mz K : ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hmz : mz < 2 ^ NCELLS) (hK31 : K ≤ 31)
    (hreq : chkReq mz req = true)
    (hQsub : ∀ e ∈ Q, e.1 &&& mz = e.1)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hM : mFull M = true)
    (hchk : ∀ p ∈ M, chk (req.map Prod.fst) Q mz K p.1 p.2.1 p.2.2 = false) :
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
  have hprop := Min.proper_dom hT_mz hT0 hT1 hS0_sub_mz ⟨hl0, hS0_min⟩
  have hS0_WZ : (S0 : Set ℕ) ⊆ WZ mz := by
    intro x hx
    rcases hS0sub hx with hw | (hx0 | hxm)
    · exact hw
    · exact absurd (Or.inl (by simp)) (hprop 0 (hx0 ▸ hx))
    · exact absurd (Or.inr (and_xor_and_self_eq_self tm mz)) (hprop mz (hxm ▸ hx))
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
  set Ptf := mkLanes P
  set g := pL (Q.map fun _ => 32)
  set v := avl mode dom tm fm Ptf mz rawP
  have hXctx : Ctx mode dom mz tm fm g P Ptf := by
    refine ⟨hmz, rfl, rfl, rfl, hT0, hT1, ?_, rfl, ?_⟩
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
  obtain ⟨hv_srt, hv_mem, hv_cov⟩ := avl_spec mode dom tm fm Ptf mz rawP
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
      have hnc := hprop (w0 &&& mz) hx
      have h0 : (w0 &&& mz) &&& tm ≠ 0 := fun e => hnc (Or.inl (by rwa [hT_mz]))
      have h1 : (w0 &&& mz) &&& fm ≠ fm := fun e => hnc (Or.inr (by rwa [hT_mz]))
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
  have hv_wok : ∀ w ∈ v, WOk P tm w := fun w hw => by
    obtain ⟨x, _, rfl⟩ := hv_mem w hw; exact mkW_ok hXctx (x &&& mz)
  have hr_cnt : ∀ j < P.length, cnt r j ≤ b j :=
    cnt_le hXctx hr_rep (fun w hw => hv_wok w (hr_sub.subset hw)) hcl ⟨hl0, hS0_min⟩ hk0_le
  have hr_len : r.length = S0.card := hr_rep.card.symm
  have hr_st : StOk mode dom mz P tm fm K (pk P.length (fun j => 32 + b j - cnt r j)) r S0 := by
    refine ⟨hr_rep, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => hv_wok w (hr_sub.subset hw), b, hb31, hcl, rfl⟩
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); change (x &&& mz) &&& mz = x &&& mz; rw [Nat.and_assoc, Nat.and_self]
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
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
  have hreq_mem : ∀ w ∈ v, w.tt ∈ req.map Prod.fst → w ∈ r := fun w hw hwr => by
    simp only [r, List.mem_filter, decide_eq_true_eq]
    exact ⟨hw, chkReq_sound hS0_WZ hl0 hreq w.tt hwr⟩
  have htop : ∀ p ∈ M, topC mode dom tm fm g K p.1 p.2.1 p.2.2 Ptf (bif mode then mkBits fm else mkBits tm) (pk P.length (fun j => 32 + b j - cnt r j)) r = false := by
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
          (frcW v fun v => frcLanes Ptf fun Ptf => frcL (bif mode then mkBits fm else mkBits tm) fun bits =>
            frcL (req.map Prod.fst) fun reqTts =>
              st dom fun dom => st tm fun tm => st fm fun fm => st g fun g => st (pL (Q.map fun e => 32 + (K - e.2))) fun B =>
                Bool.rec (motive := fun _ => Bool)
                  (anySub g K reqTts v 0 B (fun z acc => topC false dom tm fm g K p.1 p.2.1 p.2.2 Ptf bits z acc))
                  (anySub g K reqTts v 0 B (fun z acc => topC true dom tm fm g K p.1 p.2.1 p.2.2 Ptf bits z acc))
                  mode)
          true (anyHit rawP mz tm))
        true (Nat.beq tm mz))
      true (Nat.beq tm 0) = false at hc
    have hbm : ∀ (F : Bool → Bool), Bool.rec (motive := fun _ => Bool) (F false) (F true) mode = F mode := fun F => by cases mode <;> rfl
    rw [bR, bR, bR, hb0, hb1, hhit, Bool.cond_false, Bool.cond_false, Bool.cond_false,
        frcW_eq, frcLanes_eq, frcL_eq, frcL_eq, st_eq, st_eq, st_eq, st_eq, st_eq, hB_eq,
        hbm (fun md => anySub g K (req.map Prod.fst) v 0 (pk P.length fun j => 32 + b j - cnt [] j)
          (fun z acc => topC md dom tm fm g K p.1 p.2.1 p.2.2 Ptf (bif mode then mkBits fm else mkBits tm) z acc))] at hc
    have hsz := Min.size ⟨hl0, hS0_min⟩
    have hres := anySub_false hXctx.hg v 0 b [] _ hv_nd hv_wok hb31 hc r hr_sub hreq_mem (by omega) (by omega)
      (fun j hj => by simpa [cnt] using hr_cnt j hj)
    simpa [cnt] using hres
  exact topC_sound hXctx (rIdx_le mz) (by decide) (rIdx_inj mz) hM htop hr_st hr_cod hallR hk0_le hl0 hmW

lemma forall_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

lemma forall_cons {α : Type} {P : α → Prop} {a : α} {L : List α} (ha : P a) (hL : ∀ x ∈ L, P x) :
    ∀ x ∈ a :: L, P x := fun _ h => match h with | .head _ => ha | .tail _ ht => hL _ ht

def chkMeta (mz K : ℕ) (req : List (ℕ × ℕ × ℕ)) (Q : List (ℕ × ℕ)) : Bool :=
  Nat.ble (Nat.succ mz) (2 ^ NCELLS) && Nat.ble K 31 && chkReq mz req &&
    Q.all (fun e => Nat.beq (Nat.land e.1 mz) e.1)

theorem imp_of_chk_meta {req : List (ℕ × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {mz K : ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hmeta : chkMeta mz K req Q = true)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hM : mFull M = true)
    (hchk : ∀ p ∈ M, chk (req.map Prod.fst) Q mz K p.1 p.2.1 p.2.2 = false) :
    Imp mz (K + 1) := by
  simp only [chkMeta, Bool.and_eq_true, List.all_eq_true] at hmeta
  obtain ⟨⟨⟨hmz, hK⟩, hreq⟩, hQ⟩ := hmeta
  exact imp_of_chk (Nat.le_of_ble_eq_true hmz) (Nat.le_of_ble_eq_true hK) hreq
    (fun e he => Nat.eq_of_beq_eq_true (hQ e he)) hQimp hM hchk

theorem imp_of_chk1 {req : List (ℕ × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {mz K : ℕ}
    (hmeta : chkMeta mz K req Q = true)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hchk0 : chk (req.map Prod.fst) Q mz K FF FF 1 = false) :
    Imp mz (K + 1) :=
  imp_of_chk_meta hmeta hQimp mFull_FF (forall_cons hchk0 forall_nil)

end Soundness

-- Exact Monotone2 / Represents Circuit Bridge (direct NR x NC truth table in Nat)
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

-- Deeper shard levels for the v3 engine above (the engine is the merged one of V_meta_124466__k15 / V_meta_124205__k16
-- by Niklas Hummel, copied unchanged; this part is new).  A shard is a list of levels (H, ph): at level i the i-th
-- gate of the canonical order is a raw-raw gate whose key lies in H, or (only when ph = 1) a gate reading an earlier
-- gate; after the last level the full look1 search runs.  covG checks that a list of shards covers every case, and
-- topG_sound / imp_of_chkG lift the refutation of every shard to the lower bound, exactly as topC_sound / imp_of_chk
-- do for the two fixed levels (H1, H2, ph2).
noncomputable section FastEvalG

def topG (mode : Bool) (dom tm fm g K : ℕ) (Ptf : List Lane) (bits : List ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → List W → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun k lb z v => look1 mode dom tm fm g K Ptf bits K k lb z v)
    (fun hp _ ih k lb z v =>
      st (lenW v) fun n =>
        Bool.rec (motive := fun _ => Bool)
          (withXs mode dom bits v fun xs =>
            tst (Nat.succ k) n xs fun xs' ok2 =>
              st (Nat.sub k 1) fun k1 =>
                Bool.rec (motive := fun _ => Bool)
                  (Bool.rec (motive := fun _ => Bool) false
                    (nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf bits K k1) g k n z v xs' ok2)
                    (Nat.beq hp.2 1))
                  true
                  (nodeOC mode dom tm fm lb hp.1 Ptf (ih k1) g k n z v xs' ok2))
          true (Nat.ble n 1))

def chkG (reqTts : List ℕ) (Q : List (ℕ × ℕ)) (mz K : ℕ) (sh : List (ℕ × ℕ)) : Bool :=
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
         let Ptf := mkLanes P
         let g := pL (Q.map fun _ => 32)
         let B := pL (Q.map fun e => 32 + (K - e.2))
         let v := avl mode dom tm fm Ptf mz rawP
         frcW v fun v => frcLanes Ptf fun Ptf => frcL bits fun bits => frcL reqTts fun reqTts =>
           st dom fun dom => st tm fun tm => st fm fun fm => st g fun g => st B fun B =>
             Bool.rec (motive := fun _ => Bool)
               (anySub g K reqTts v 0 B (fun z acc => topG false dom tm fm g K Ptf bits sh K 0 z acc))
               (anySub g K reqTts v 0 B (fun z acc => topG true dom tm fm g K Ptf bits sh K 0 z acc))
               mode)
        true (anyHit rawP mz tm))
      true (Nat.beq tm mz))
    true (Nat.beq tm 0)

end FastEvalG

def shStep (k : ℕ) (s : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  match s with
  | [] => none
  | hp :: t => bif hb hp.1 k then some t else none

def shTail (k : ℕ) (M : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) := M.filterMap (shStep k)

def isNilB (s : List (ℕ × ℕ)) : Bool :=
  match s with
  | [] => true
  | _ :: _ => false

def phOne (s : List (ℕ × ℕ)) : Bool :=
  match s with
  | [] => false
  | hp :: _ => Nat.beq hp.2 1

def covG : ℕ → List (List (ℕ × ℕ)) → ℕ → Bool
  | 0, M, _ => M.any isNilB
  | f + 1, M, lb => M.any isNilB ||
      (M.any phOne && allKeys.all (fun k => Nat.blt k lb || covG f (shTail k M) (k + 1)))

section SoundG

lemma isNilB_eq {s : List (ℕ × ℕ)} (h : isNilB s = true) : s = [] := by
  cases s with
  | nil => rfl
  | cons _ _ => simp [isNilB] at h

lemma phOne_eq {s : List (ℕ × ℕ)} (h : phOne s = true) : ∃ hp t, s = hp :: t ∧ Nat.beq hp.2 1 = true := by
  cases s with
  | nil => simp [phOne] at h
  | cons hp t => exact ⟨hp, t, rfl, h⟩

lemma mem_shTail {k : ℕ} {M : List (List (ℕ × ℕ))} {s : List (ℕ × ℕ)} (h : s ∈ shTail k M) :
    ∃ hp : ℕ × ℕ, (hp :: s) ∈ M ∧ hb hp.1 k = true := by
  obtain ⟨a, haM, he⟩ := List.mem_filterMap.1 h
  cases a with
  | nil => simp [shStep] at he
  | cons hp t =>
    cases hc : hb hp.1 k with
    | false => simp [shStep, hc] at he
    | true =>
      simp only [shStep, hc, Bool.cond_true, Option.some.injEq] at he
      subst he
      exact ⟨hp, haM, hc⟩

lemma covG_ne {f : ℕ} {M : List (List (ℕ × ℕ))} {lb : ℕ} (h : covG f M lb = true) : ∃ s, s ∈ M := by
  cases f with
  | zero =>
    obtain ⟨s, hs, _⟩ := List.any_eq_true.1 (by simpa [covG] using h)
    exact ⟨s, hs⟩
  | succ f =>
    simp only [covG, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, _⟩
    · obtain ⟨s, hs, _⟩ := List.any_eq_true.1 h; exact ⟨s, hs⟩
    · obtain ⟨s, hs, _⟩ := List.any_eq_true.1 h; exact ⟨s, hs⟩

lemma covG_cases {f : ℕ} {M : List (List (ℕ × ℕ))} {lb : ℕ} (h : covG f M lb = true) :
    (∃ s ∈ M, isNilB s = true) ∨
    (∃ f', f = f' + 1 ∧ (∃ s ∈ M, phOne s = true) ∧
      ∀ k ∈ allKeys, lb ≤ k → covG f' (shTail k M) (k + 1) = true) := by
  cases f with
  | zero => exact Or.inl (List.any_eq_true.1 (by simpa [covG] using h))
  | succ f =>
    simp only [covG, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (List.any_eq_true.1 h)
    · refine Or.inr ⟨f, rfl, List.any_eq_true.1 h1, fun k hk hle => ?_⟩
      rcases h2 k hk with h3 | h3
      · have : k < lb := by simpa [Nat.blt_eq] using h3
        omega
      · exact h3

end SoundG

section SoundSearchG
variable {mode : Bool} {dom mz tm fm g : ℕ} {P : List ℕ} {Ptf : List Lane} (Xctx : Ctx mode dom mz tm fm g P Ptf)
include Xctx

lemma topG_unpack {K k lb z : ℕ} {hp : ℕ × ℕ} {rest : List (ℕ × ℕ)} {v : List W} {S : Finset ℕ} {k' : ℕ}
    (htc : topG mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) (hp :: rest) k lb z v = false)
    (hs : StOk mode dom mz P tm fm k z v S) (hk : k' ≤ k) (hmin : Min Z0 mz tm k' S) :
    ∃ xs' ok2, 2 ≤ v.length ∧ xs'.map X.w = v ∧ (∀ a ∈ xs', XOk tm fm S a) ∧
      (∀ {d a b S1 k0}, k' = k0 + 1 → Bi Z0 d a b S S1 → Live Z0 mz tm k0 S1 →
        (a ∈ S1 → ∀ ax ∈ xs', ax.w.tt = a → ax.k1 = true) ∧ (a ∈ S1 → b ∈ S1 → ok2 a b = true)) ∧
      nodeOC mode dom tm fm lb hp.1 Ptf (topG mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) rest (k - 1)) g k v.length z v xs' ok2 = false ∧
      (Nat.beq hp.2 1 = true → nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) K (k - 1)) g k v.length z v xs' ok2 = false) := by
  change st (lenW v) (fun n => Bool.rec (motive := fun _ => Bool)
    (withXs mode dom (bif mode then mkBits fm else mkBits tm) v fun xs =>
      tst (Nat.succ k) n xs fun xs' ok2 =>
        st (Nat.sub k 1) fun k1 =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (nodeP mode dom tm fm 0 Ptf (look mode dom tm fm g Ptf (bif mode then mkBits fm else mkBits tm) K k1) g k n z v xs' ok2)
              (Nat.beq hp.2 1))
            true
            (nodeOC mode dom tm fm lb hp.1 Ptf (topG mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) rest k1) g k n z v xs' ok2))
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
    obtain ⟨xs, hxs, hmap, hxok, hk1⟩ := withXs_spec Xctx.hmz Xctx.htm Xctx.hfm mode hs.rep haux' hcov _
    rw [hxs] at htc
    obtain ⟨xs', ok2, hF, hmap', hxok', hkeep⟩ := tst_sound Xctx.htm Xctx.hfm hs.rep hmap hxok hk1 hmin hk
    have hy := (hF _).symm.trans htc
    simp only [st_eq] at hy
    obtain ⟨h1, h2⟩ := or_false' hy
    rw [← Xctx.hdom] at h1 h2
    refine ⟨xs', ok2, hlen, hmap', hxok', hkeep, h1, fun hph => ?_⟩
    rw [bR, hph, Bool.cond_true] at h2; exact h2

theorem topG_sound {R : ℕ → ℕ} (hRle15 : ∀ x, R x ≤ 15) (hRle : ∀ x, R x ≤ MAXR)
    (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) (K : ℕ) :
    ∀ (f : ℕ) (M : List (List (ℕ × ℕ))) (lb k : ℕ) (S : Finset ℕ) (k' : ℕ),
    covG f M lb = true →
    (∀ s ∈ M, ∃ z v, topG mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) s k lb z v = false ∧
        StOk mode dom mz P tm fm k z v S ∧ ∀ w ∈ v, w.r = R w.tt) →
    k' ≤ k → k' ≤ K → LiveL R lb mz tm k' S →
    (∀ q < k', ¬ Sol Z0 mz tm q (C mz ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro f
  induction f with
  | zero =>
    intro M lb k S k' hcov hM hk hkK hl hmW
    rcases covG_cases hcov with ⟨s, hsM, hnil⟩ | ⟨f', hf', _⟩
    · have hs0 := isNilB_eq hnil
      subst hs0
      obtain ⟨z, v, h, hst, hcod⟩ := hM [] hsM
      exact look1_sound Xctx hRle15 hRinj K k lb z v S h hst hcod k' hk hkK hl hmW
    · omega
  | succ f ih =>
    intro M lb k S k' hcov hM hk hkK hl hmW
    rcases covG_cases hcov with ⟨s, hsM, hnil⟩ | ⟨f', hf', ⟨s, hsM, hph⟩, hall⟩
    · have hs0 := isNilB_eq hnil
      subst hs0
      obtain ⟨z, v, h, hst, hcod⟩ := hM [] hsM
      exact look1_sound Xctx hRle15 hRinj K k lb z v S h hst hcod k' hk hkK hl hmW
    · have hff : f' = f := by omega
      subst hff
      have hmin : Min Z0 mz tm k' S :=
        ⟨hl.toZ0, fun q hq hs' => hmW q hq (hs'.mono le_rfl (C_mono Set.subset_union_right))⟩
      rcases front_ord hRle15 hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hbi, hl1⟩
      · obtain ⟨hp, t, rfl, hph1⟩ := phOne_eq hph
        obtain ⟨z, v, h, hst, hcod⟩ := hM _ hsM
        obtain ⟨xs', ok2, hlen, hmap, hxok, hkeep, _, hnp⟩ := topG_unpack Xctx h hst hk hmin
        exact live_nodeP_false Xctx hst hcod hlen hmap hxok hk hkK hlR hmW hkeep (hnp hph1)
      · have hne : R a ≠ R b := fun e => hbi.1 (hRinj a b ha e)
        have hkm : gkey (R a) (R b) d ∈ allKeys :=
          gkey_mem_allKeys (by omega) (hRle a) (by omega) (hRle b) hne
        have hcov' := hall _ hkm hlb
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hfr : R (op d a b) = 0 := by
          by_contra hne'
          refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
          have hx' := hbi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne'), Or.inl (Or.inr hx')]
        refine ih _ _ j S1 k0 hcov' ?_ (by omega) (by omega) hl1 (hmW_step hbi hmW)
        intro s' hs'
        obtain ⟨hp, hpM, hhb⟩ := mem_shTail hs'
        obtain ⟨z, v, h, hst, hcod⟩ := hM _ hpM
        obtain ⟨xs', ok2, _, hmap, hxok, hkeep, hnode, _⟩ := topG_unpack Xctx h hst hk hmin
        have hkp1 := hkeep rfl hbi hl1.toZ0
        have hkp2 := hkeep rfl hbi.symm hl1.toZ0
        obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nodeOC_bi Xctx hst hmin (by omega) rfl hmap hxok hbi hl1.toZ0
          ⟨hkp1.1, hkp2.1⟩ ⟨hkp1.2, hkp2.2⟩ hcod ha hb' hlb hhb hnode
        refine ⟨z1, r1, hf1, hst1, fun w hw => ?_⟩
        rcases hmem1 w hw with ⟨e1, e2⟩ | h'
        · rw [e1, e2, hfr]
        · exact hcod w h'

end SoundSearchG

section ImpG

theorem imp_of_chkG {req : List (ℕ × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {mz K F : ℕ} {M : List (List (ℕ × ℕ))}
    (hmz : mz < 2 ^ NCELLS) (hK31 : K ≤ 31)
    (hreq : chkReq mz req = true)
    (hQsub : ∀ e ∈ Q, e.1 &&& mz = e.1)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hM : covG F M 0 = true)
    (hchk : ∀ p ∈ M, chkG (req.map Prod.fst) Q mz K p = false) :
    Imp mz (K + 1) := by
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ M := covG_ne hM
  set tm := T &&& mz
  set fm := mz ^^^ tm
  have hchk0 := hchk p0 hp0
  unfold chkG at hchk0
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
  have hprop := Min.proper_dom hT_mz hT0 hT1 hS0_sub_mz ⟨hl0, hS0_min⟩
  have hS0_WZ : (S0 : Set ℕ) ⊆ WZ mz := by
    intro x hx
    rcases hS0sub hx with hw | (hx0 | hxm)
    · exact hw
    · exact absurd (Or.inl (by simp)) (hprop 0 (hx0 ▸ hx))
    · exact absurd (Or.inr (and_xor_and_self_eq_self tm mz)) (hprop mz (hxm ▸ hx))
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
  set Ptf := mkLanes P
  set g := pL (Q.map fun _ => 32)
  set v := avl mode dom tm fm Ptf mz rawP
  have hXctx : Ctx mode dom mz tm fm g P Ptf := by
    refine ⟨hmz, rfl, rfl, rfl, hT0, hT1, ?_, rfl, ?_⟩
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
  obtain ⟨hv_srt, hv_mem, hv_cov⟩ := avl_spec mode dom tm fm Ptf mz rawP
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
      have hnc := hprop (w0 &&& mz) hx
      have h0 : (w0 &&& mz) &&& tm ≠ 0 := fun e => hnc (Or.inl (by rwa [hT_mz]))
      have h1 : (w0 &&& mz) &&& fm ≠ fm := fun e => hnc (Or.inr (by rwa [hT_mz]))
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
  have hv_wok : ∀ w ∈ v, WOk P tm w := fun w hw => by
    obtain ⟨x, _, rfl⟩ := hv_mem w hw; exact mkW_ok hXctx (x &&& mz)
  have hr_cnt : ∀ j < P.length, cnt r j ≤ b j :=
    cnt_le hXctx hr_rep (fun w hw => hv_wok w (hr_sub.subset hw)) hcl ⟨hl0, hS0_min⟩ hk0_le
  have hr_len : r.length = S0.card := hr_rep.card.symm
  have hr_st : StOk mode dom mz P tm fm K (pk P.length (fun j => 32 + b j - cnt r j)) r S0 := by
    refine ⟨hr_rep, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => hv_wok w (hr_sub.subset hw), b, hb31, hcl, rfl⟩
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); change (x &&& mz) &&& mz = x &&& mz; rw [Nat.and_assoc, Nat.and_self]
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
    · obtain ⟨x, _, rfl⟩ := hv_mem w (hr_sub.subset hw); rfl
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
  have hreq_mem : ∀ w ∈ v, w.tt ∈ req.map Prod.fst → w ∈ r := fun w hw hwr => by
    simp only [r, List.mem_filter, decide_eq_true_eq]
    exact ⟨hw, chkReq_sound hS0_WZ hl0 hreq w.tt hwr⟩
  have htop : ∀ p ∈ M, topG mode dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) p K 0 (pk P.length (fun j => 32 + b j - cnt r j)) r = false := by
    intro p hp
    have hc := hchk p hp
    unfold chkG at hc
    have hb0 : Nat.beq tm 0 = false := beq_f hT0
    have hb1 : Nat.beq tm mz = false := beq_f hT1
    have hhit : anyHit rawP mz tm = false := by
      cases h' : anyHit rawP mz tm
      · rfl
      · exfalso; obtain ⟨w, hw, he⟩ := anyHit_true h'; exact hraw w hw he
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (frcW v fun v => frcLanes Ptf fun Ptf => frcL (bif mode then mkBits fm else mkBits tm) fun bits =>
            frcL (req.map Prod.fst) fun reqTts =>
              st dom fun dom => st tm fun tm => st fm fun fm => st g fun g => st (pL (Q.map fun e => 32 + (K - e.2))) fun B =>
                Bool.rec (motive := fun _ => Bool)
                  (anySub g K reqTts v 0 B (fun z acc => topG false dom tm fm g K Ptf bits p K 0 z acc))
                  (anySub g K reqTts v 0 B (fun z acc => topG true dom tm fm g K Ptf bits p K 0 z acc))
                  mode)
          true (anyHit rawP mz tm))
        true (Nat.beq tm mz))
      true (Nat.beq tm 0) = false at hc
    have hbm : ∀ (F : Bool → Bool), Bool.rec (motive := fun _ => Bool) (F false) (F true) mode = F mode := fun F => by cases mode <;> rfl
    rw [bR, bR, bR, hb0, hb1, hhit, Bool.cond_false, Bool.cond_false, Bool.cond_false,
        frcW_eq, frcLanes_eq, frcL_eq, frcL_eq, st_eq, st_eq, st_eq, st_eq, st_eq, hB_eq,
        hbm (fun md => anySub g K (req.map Prod.fst) v 0 (pk P.length fun j => 32 + b j - cnt [] j)
          (fun z acc => topG md dom tm fm g K Ptf (bif mode then mkBits fm else mkBits tm) p K 0 z acc))] at hc
    have hsz := Min.size ⟨hl0, hS0_min⟩
    have hres := anySub_false hXctx.hg v 0 b [] _ hv_nd hv_wok hb31 hc r hr_sub hreq_mem (by omega) (by omega)
      (fun j hj => by simpa [cnt] using hr_cnt j hj)
    simpa [cnt] using hres
  exact topG_sound hXctx (fun x => le_trans (rIdx_le mz x) (by decide)) (rIdx_le mz) (rIdx_inj mz) K F M 0 K S0 k0 hM
    (fun s hs => ⟨_, r, htop s hs, hr_st, hr_cod⟩) hk0_le hk0_le (LiveL.ofZ0 hl0) hmW

theorem imp_of_chkG_meta {req : List (ℕ × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {mz K F : ℕ} {M : List (List (ℕ × ℕ))}
    (hmeta : chkMeta mz K req Q = true)
    (hQimp : ∀ e ∈ Q, Imp e.1 e.2)
    (hM : covG F M 0 = true)
    (hchk : ∀ p ∈ M, chkG (req.map Prod.fst) Q mz K p = false) :
    Imp mz (K + 1) := by
  simp only [chkMeta, Bool.and_eq_true, List.all_eq_true] at hmeta
  obtain ⟨⟨⟨hmz, hK⟩, hreq⟩, hQ⟩ := hmeta
  exact imp_of_chkG (Nat.le_of_ble_eq_true hmz) (Nat.le_of_ble_eq_true hK) hreq
    (fun e he => Nat.eq_of_beq_eq_true (hQ e he)) hQimp hM hchk

end ImpG

def r_0 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0xc80000, 19, 1), (0x820820820, 23, 22), (0x3b000000, 25, 1)]
def q_0 : List (ℕ × ℕ) := []
def m_0 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_0_s0 : chk (r_0.map Prod.fst) q_0 0xf3bcb9df3 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_0 : Imp 0xf3bcb9df3 7 :=
  imp_of_chk_meta (req := r_0) (Q := q_0) (M := m_0)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_0_s0 forall_nil)

def r_1 : List (ℕ × ℕ × ℕ) := [(0x208208008, 3, 0), (0x3b, 3, 15), (0xe80000, 19, 1), (0x2080002, 19, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1)]
def q_1 : List (ℕ × ℕ) := []
def m_1 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_1_s0 : chk (r_1.map Prod.fst) q_1 0xf3beb997b 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_1 : Imp 0xf3beb997b 7 :=
  imp_of_chk_meta (req := r_1) (Q := q_1) (M := m_1)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_1_s0 forall_nil)

def r_2 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0xe80000, 19, 1), (0x820820820, 23, 22), (0x3b000000, 25, 1)]
def q_2 : List (ℕ × ℕ) := [(0xf3bcb9df3, 7), (0xf3beb997b, 7)]
def m_2 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_2_s0 : chk (r_2.map Prod.fst) q_2 0xf3beb9ffb 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_2 : Imp 0xf3beb9ffb 10 :=
  imp_of_chk_meta (req := r_2) (Q := q_2) (M := m_2)
    (by decide +kernel) (forall_cons p_0 (forall_cons p_1 forall_nil)) (by decide +kernel) (forall_cons p_2_s0 forall_nil)

def r_3 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0xec0000, 18, 0), (0x1041041, 18, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1)]
def q_3 : List (ℕ × ℕ) := [(0xf3beb9ffb, 10)]
def m_3 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_3_s0 : chk (r_3.map Prod.fst) q_3 0xf3bef9ffb 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_3 : Imp 0xf3bef9ffb 11 :=
  imp_of_chk_meta (req := r_3) (Q := q_3) (M := m_3)
    (by decide +kernel) (forall_cons p_2 forall_nil) (by decide +kernel) (forall_cons p_3_s0 forall_nil)

def r_4 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xf40, 9, 15), (0x410410410, 10, 6), (0xe00000, 21, 15), (0x820820820, 23, 22)]
def q_4 : List (ℕ × ℕ) := []
def m_4 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_4_s0 : chk (r_4.map Prod.fst) q_4 0xf39e39f7b 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_4 : Imp 0xf39e39f7b 7 :=
  imp_of_chk_meta (req := r_4) (Q := q_4) (M := m_4)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_4_s0 forall_nil)

def r_5 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xf40, 9, 15), (0x410410410, 10, 6), (0x700000, 20, 8), (0x3d000000, 26, 8)]
def q_5 : List (ℕ × ℕ) := []
def m_5 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_5_s0 : chk (r_5.map Prod.fst) q_5 0xf3d739f7f 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_5 : Imp 0xf3d739f7f 8 :=
  imp_of_chk_meta (req := r_5) (Q := q_5) (M := m_5)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_5_s0 forall_nil)

def r_6 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0xf00000, 20, 8), (0x820820820, 23, 22), (0x3d000000, 26, 8)]
def q_6 : List (ℕ × ℕ) := []
def m_6 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_6_s0 : chk (r_6.map Prod.fst) q_6 0xf3df3997f 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_6 : Imp 0xf3df3997f 7 :=
  imp_of_chk_meta (req := r_6) (Q := q_6) (M := m_6)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_6_s0 forall_nil)

def r_7 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xf40, 9, 15), (0x410410410, 10, 6), (0xf00000, 20, 8), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8)]
def q_7 : List (ℕ × ℕ) := []
def m_7 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_7_s0 : chk (r_7.map Prod.fst) q_7 0xf3df39f73 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_7 : Imp 0xf3df39f73 8 :=
  imp_of_chk_meta (req := r_7) (Q := q_7) (M := m_7)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_7_s0 forall_nil)

def r_8 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xf40, 9, 15), (0x410410410, 10, 6), (0xf00000, 20, 8), (0x820820820, 23, 22), (0x3d000000, 26, 8)]
def q_8 : List (ℕ × ℕ) := [(0xf39e39f7b, 7), (0xf3d739f7f, 8), (0xf3df3997f, 7), (0xf3df39f73, 8)]
def m_8 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_8_s0 : chk (r_8.map Prod.fst) q_8 0xf3df39f7f 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_8 : Imp 0xf3df39f7f 10 :=
  imp_of_chk_meta (req := r_8) (Q := q_8) (M := m_8)
    (by decide +kernel) (forall_cons p_4 (forall_cons p_5 (forall_cons p_6 (forall_cons p_7 forall_nil)))) (by decide +kernel) (forall_cons p_8_s0 forall_nil)

def r_9 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0x780000, 19, 1), (0x2080002, 19, 22), (0x3f000000, 25, 1)]
def q_9 : List (ℕ × ℕ) := []
def m_9 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_9_s0 : chk (r_9.map Prod.fst) q_9 0xf3f7b997f 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_9 : Imp 0xf3f7b997f 7 :=
  imp_of_chk_meta (req := r_9) (Q := q_9) (M := m_9)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_9_s0 forall_nil)

def r_10 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x2080082, 7, 6), (0x208208200, 9, 6), (0x780000, 19, 1), (0x104100100, 20, 22), (0x3f000000, 25, 1)]
def q_10 : List (ℕ × ℕ) := []
def m_10 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_10_s0 : chk (r_10.map Prod.fst) q_10 0xf3f7b9bf3 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_10 : Imp 0xf3f7b9bf3 7 :=
  imp_of_chk_meta (req := r_10) (Q := q_10) (M := m_10)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_10_s0 forall_nil)

def r_11 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x2080082, 7, 6), (0x780000, 19, 1), (0x3f000000, 25, 1)]
def q_11 : List (ℕ × ℕ) := [(0xf3f7b997f, 7), (0xf3f7b9bf3, 7)]
def m_11 : List (List (ℕ × ℕ)) := [[(0x1fff000000000, 1)], [(0x3fe000000000000, 0)], [(0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff0003ffffc00000000000000000, 0)]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s0 : chkG (r_11.map Prod.fst) q_11 0xf3f7b9bff 9 [(0x1fff000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s1 : chkG (r_11.map Prod.fst) q_11 0xf3f7b9bff 9 [(0x3fe000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_11_s2 : chkG (r_11.map Prod.fst) q_11 0xf3f7b9bff 9 [(0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff0003ffffc00000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_11 : Imp 0xf3f7b9bff 10 :=
  imp_of_chkG_meta (req := r_11) (Q := q_11) (M := m_11) (F := 1)
    (by decide +kernel) (forall_cons p_9 (forall_cons p_10 forall_nil)) (by decide +kernel) (forall_cons p_11_s0 (forall_cons p_11_s1 (forall_cons p_11_s2 forall_nil)))

def r_12 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x2080082, 7, 6), (0x7c0000, 18, 0), (0x1041041, 18, 22), (0x3f000000, 25, 1)]
def q_12 : List (ℕ × ℕ) := [(0xf3f7b9bff, 10)]
def m_12 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_12_s0 : chk (r_12.map Prod.fst) q_12 0xf3f7f9bff 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_12 : Imp 0xf3f7f9bff 11 :=
  imp_of_chk_meta (req := r_12) (Q := q_12) (M := m_12)
    (by decide +kernel) (forall_cons p_11 forall_nil) (by decide +kernel) (forall_cons p_12_s0 forall_nil)

def r_13 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xfc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0x7c0000, 18, 0), (0x1041041, 18, 22), (0x3f000000, 25, 1)]
def q_13 : List (ℕ × ℕ) := [(0xf3f7f9bff, 11)]
def m_13 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_13_s0 : chk (r_13.map Prod.fst) q_13 0xf3f7f9fff 11 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_13 : Imp 0xf3f7f9fff 12 :=
  imp_of_chk_meta (req := r_13) (Q := q_13) (M := m_13)
    (by decide +kernel) (forall_cons p_12 forall_nil) (by decide +kernel) (forall_cons p_13_s0 forall_nil)

def r_14 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x80082, 7, 6), (0x410410410, 10, 6), (0xd80000, 19, 1), (0x820820820, 23, 22)]
def q_14 : List (ℕ × ℕ) := []
def m_14 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_14_s0 : chk (r_14.map Prod.fst) q_14 0xf39db9df7 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_14 : Imp 0xf39db9df7 8 :=
  imp_of_chk_meta (req := r_14) (Q := q_14) (M := m_14)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_14_s0 forall_nil)

def r_15 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0x580000, 19, 1), (0x3f000000, 25, 1)]
def q_15 : List (ℕ × ℕ) := []
def m_15 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_15_s0 : chk (r_15.map Prod.fst) q_15 0xf3f5b9df7 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_15 : Imp 0xf3f5b9df7 8 :=
  imp_of_chk_meta (req := r_15) (Q := q_15) (M := m_15)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_15_s0 forall_nil)

def r_16 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xd80000, 19, 1), (0x2080002, 19, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_16 : List (ℕ × ℕ) := []
def m_16 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_16_s0 : chk (r_16.map Prod.fst) q_16 0xf3fdb9977 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_16 : Imp 0xf3fdb9977 7 :=
  imp_of_chk_meta (req := r_16) (Q := q_16) (M := m_16)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_16_s0 forall_nil)

def r_17 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0xd80000, 19, 1), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_17 : List (ℕ × ℕ) := [(0xf39db9df7, 8), (0xf3bcb9df3, 7), (0xf3f5b9df7, 8), (0xf3fdb9977, 7)]
def m_17 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_17_s0 : chk (r_17.map Prod.fst) q_17 0xf3fdb9df7 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_17 : Imp 0xf3fdb9df7 10 :=
  imp_of_chk_meta (req := r_17) (Q := q_17) (M := m_17)
    (by decide +kernel) (forall_cons p_14 (forall_cons p_0 (forall_cons p_15 (forall_cons p_16 forall_nil)))) (by decide +kernel) (forall_cons p_17_s0 forall_nil)

def r_18 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0xdc0000, 18, 0), (0x1041041, 18, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_18 : List (ℕ × ℕ) := [(0xf3fdb9df7, 10)]
def m_18 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_18_s0 : chk (r_18.map Prod.fst) q_18 0xf3fdf9df7 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_18 : Imp 0xf3fdf9df7 11 :=
  imp_of_chk_meta (req := r_18) (Q := q_18) (M := m_18)
    (by decide +kernel) (forall_cons p_17 forall_nil) (by decide +kernel) (forall_cons p_18_s0 forall_nil)

def r_19 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x2080082, 7, 6), (0xf80000, 19, 1), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_19 : List (ℕ × ℕ) := [(0xf3f7b9bff, 10)]
def m_19 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_19_s0 : chk (r_19.map Prod.fst) q_19 0xf3ffb9bff 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_19 : Imp 0xf3ffb9bff 11 :=
  imp_of_chk_meta (req := r_19) (Q := q_19) (M := m_19)
    (by decide +kernel) (forall_cons p_11 forall_nil) (by decide +kernel) (forall_cons p_19_s0 forall_nil)

def r_20 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x2080082, 7, 6), (0xfc0000, 18, 0), (0x1041041, 18, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_20 : List (ℕ × ℕ) := [(0xf3ffb9bff, 11)]
def m_20 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_20_s0 : chk (r_20.map Prod.fst) q_20 0xf3fff9bff 11 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_20 : Imp 0xf3fff9bff 12 :=
  imp_of_chk_meta (req := r_20) (Q := q_20) (M := m_20)
    (by decide +kernel) (forall_cons p_19 forall_nil) (by decide +kernel) (forall_cons p_20_s0 forall_nil)

def r_21 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xf40, 9, 15), (0x410410410, 10, 6), (0x740000, 18, 0), (0x1041041, 18, 22), (0x104100100, 20, 22), (0x3d000000, 26, 8)]
def q_21 : List (ℕ × ℕ) := []
def m_21 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_21_s0 : chk (r_21.map Prod.fst) q_21 0xf3d779f73 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_21 : Imp 0xf3d779f73 8 :=
  imp_of_chk_meta (req := r_21) (Q := q_21) (M := m_21)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_21_s0 forall_nil)

def r_22 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xf40, 9, 15), (0x410410410, 10, 6), (0x740000, 18, 0), (0x41041041, 18, 22), (0x100100100, 20, 22), (0xf40000000, 30, 0)]
def q_22 : List (ℕ × ℕ) := []
def m_22 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_22_s0 : chk (r_22.map Prod.fst) q_22 0xf79779f73 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_22 : Imp 0xf79779f73 8 :=
  imp_of_chk_meta (req := r_22) (Q := q_22) (M := m_22)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_22_s0 forall_nil)

def r_23 : List (ℕ × ℕ × ℕ) := [(0x740000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x208208000, 21, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_23 : List (ℕ × ℕ) := []
def m_23 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_23_s0 : chk (r_23.map Prod.fst) q_23 0xf7d779973 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_23 : Imp 0xf7d779973 7 :=
  imp_of_chk_meta (req := r_23) (Q := q_23) (M := m_23)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_23_s0 forall_nil)

def r_24 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xf40, 9, 15), (0x410410410, 10, 6), (0x740000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_24 : List (ℕ × ℕ) := [(0xf3d779f73, 8), (0xf79779f73, 8), (0xf7d779973, 7)]
def m_24 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_24_s0 : chk (r_24.map Prod.fst) q_24 0xf7d779f73 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_24 : Imp 0xf7d779f73 10 :=
  imp_of_chk_meta (req := r_24) (Q := q_24) (M := m_24)
    (by decide +kernel) (forall_cons p_21 (forall_cons p_22 (forall_cons p_23 forall_nil))) (by decide +kernel) (forall_cons p_24_s0 forall_nil)

def r_25 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xf40, 9, 15), (0x410410410, 10, 6), (0x740000, 18, 0), (0x41041041, 18, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_25 : List (ℕ × ℕ) := [(0xf7d779f73, 10)]
def m_25 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_25_s0 : chk (r_25.map Prod.fst) q_25 0xf7d779f7f 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_25 : Imp 0xf7d779f7f 11 :=
  imp_of_chk_meta (req := r_25) (Q := q_25) (M := m_25)
    (by decide +kernel) (forall_cons p_24 forall_nil) (by decide +kernel) (forall_cons p_25_s0 forall_nil)

def r_26 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xb40, 9, 15), (0xf00000, 20, 8), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8)]
def q_26 : List (ℕ × ℕ) := []
def m_26 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_26_s0 : chk (r_26.map Prod.fst) q_26 0xf3df39b73 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_26 : Imp 0xf3df39b73 7 :=
  imp_of_chk_meta (req := r_26) (Q := q_26) (M := m_26)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_26_s0 forall_nil)

def r_27 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xb40, 9, 15), (0xe40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_27 : List (ℕ × ℕ) := []
def m_27 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_27_s0 : chk (r_27.map Prod.fst) q_27 0xf79e79b73 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_27 : Imp 0xf79e79b73 7 :=
  imp_of_chk_meta (req := r_27) (Q := q_27) (M := m_27)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_27_s0 forall_nil)

def r_28 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xb40, 9, 15), (0x740000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_28 : List (ℕ × ℕ) := []
def m_28 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_28_s0 : chk (r_28.map Prod.fst) q_28 0xf7d779b73 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_28 : Imp 0xf7d779b73 8 :=
  imp_of_chk_meta (req := r_28) (Q := q_28) (M := m_28)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_28_s0 forall_nil)

def r_29 : List (ℕ × ℕ × ℕ) := [(0xd40000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_29 : List (ℕ × ℕ) := []
def m_29 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_29_s0 : chk (r_29.map Prod.fst) q_29 0xf7dd79973 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_29 : Imp 0xf7dd79973 7 :=
  imp_of_chk_meta (req := r_29) (Q := q_29) (M := m_29)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_29_s0 forall_nil)

def r_30 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xb40, 9, 15), (0xf40000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_30 : List (ℕ × ℕ) := [(0xf3df39b73, 7), (0xf79e79b73, 7), (0xf7d779b73, 8), (0xf7dd79973, 7)]
def m_30 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_30_s0 : chk (r_30.map Prod.fst) q_30 0xf7df79b73 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_30 : Imp 0xf7df79b73 10 :=
  imp_of_chk_meta (req := r_30) (Q := q_30) (M := m_30)
    (by decide +kernel) (forall_cons p_26 (forall_cons p_27 (forall_cons p_28 (forall_cons p_29 forall_nil)))) (by decide +kernel) (forall_cons p_30_s0 forall_nil)

def r_31 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xb40, 9, 15), (0xf40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_31 : List (ℕ × ℕ) := [(0xf7df79b73, 10)]
def m_31 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_31_s0 : chk (r_31.map Prod.fst) q_31 0xf7df79b7f 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_31 : Imp 0xf7df79b7f 11 :=
  imp_of_chk_meta (req := r_31) (Q := q_31) (M := m_31)
    (by decide +kernel) (forall_cons p_30 forall_nil) (by decide +kernel) (forall_cons p_31_s0 forall_nil)

def r_32 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xf40, 9, 15), (0x410410410, 10, 6), (0xf40000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_32 : List (ℕ × ℕ) := [(0xf7df79b73, 10)]
def m_32 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_32_s0 : chk (r_32.map Prod.fst) q_32 0xf7df79f73 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_32 : Imp 0xf7df79f73 11 :=
  imp_of_chk_meta (req := r_32) (Q := q_32) (M := m_32)
    (by decide +kernel) (forall_cons p_30 forall_nil) (by decide +kernel) (forall_cons p_32_s0 forall_nil)

def r_33 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x82080082, 7, 6), (0x780000, 19, 1), (0x3f000000, 25, 1), (0xf80000000, 31, 1)]
def q_33 : List (ℕ × ℕ) := [(0xf3f7b9bff, 10)]
def m_33 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_33_s0 : chk (r_33.map Prod.fst) q_33 0xfbf7b9bff 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_33 : Imp 0xfbf7b9bff 11 :=
  imp_of_chk_meta (req := r_33) (Q := q_33) (M := m_33)
    (by decide +kernel) (forall_cons p_11 forall_nil) (by decide +kernel) (forall_cons p_33_s0 forall_nil)

def r_34 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xfc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0x780000, 19, 1), (0x3f000000, 25, 1), (0xf80000000, 31, 1)]
def q_34 : List (ℕ × ℕ) := [(0xfbf7b9bff, 11)]
def m_34 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_34_s0 : chk (r_34.map Prod.fst) q_34 0xfbf7b9fff 11 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_34 : Imp 0xfbf7b9fff 12 :=
  imp_of_chk_meta (req := r_34) (Q := q_34) (M := m_34)
    (by decide +kernel) (forall_cons p_33 forall_nil) (by decide +kernel) (forall_cons p_34_s0 forall_nil)

def r_35 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x82080082, 7, 6), (0xf80000, 19, 1), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xf80000000, 31, 1)]
def q_35 : List (ℕ × ℕ) := [(0xfbf7b9bff, 11)]
def m_35 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_35_s0 : chk (r_35.map Prod.fst) q_35 0xfbffb9bff 11 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_35 : Imp 0xfbffb9bff 12 :=
  imp_of_chk_meta (req := r_35) (Q := q_35) (M := m_35)
    (by decide +kernel) (forall_cons p_33 forall_nil) (by decide +kernel) (forall_cons p_35_s0 forall_nil)

def r_36 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x37, 2, 8), (0x9c0, 7, 1), (0x80082, 7, 6), (0xdc0000, 18, 0), (0x1041041, 18, 22), (0x820820820, 23, 22)]
def q_36 : List (ℕ × ℕ) := []
def m_36 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_36_s0 : chk (r_36.map Prod.fst) q_36 0xf39df99f7 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_36 : Imp 0xf39df99f7 8 :=
  imp_of_chk_meta (req := r_36) (Q := q_36) (M := m_36)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_36_s0 forall_nil)

def r_37 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x37, 2, 8), (0xd40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_37 : List (ℕ × ℕ) := []
def m_37 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_37_s0 : chk (r_37.map Prod.fst) q_37 0xf79d79977 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_37 : Imp 0xf79d79977 7 :=
  imp_of_chk_meta (req := r_37) (Q := q_37) (M := m_37)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_37_s0 forall_nil)

def r_38 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x37, 2, 8), (0x9c0, 7, 1), (0x80080082, 7, 6), (0xd80000, 19, 1), (0x820820820, 23, 22), (0xf80000000, 31, 1)]
def q_38 : List (ℕ × ℕ) := []
def m_38 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_38_s0 : chk (r_38.map Prod.fst) q_38 0xfb9db99f7 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_38 : Imp 0xfb9db99f7 8 :=
  imp_of_chk_meta (req := r_38) (Q := q_38) (M := m_38)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_38_s0 forall_nil)

def r_39 : List (ℕ × ℕ × ℕ) := [(0x9c0, 7, 1), (0x80080082, 7, 6), (0xcc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_39 : List (ℕ × ℕ) := []
def m_39 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_39_s0 : chk (r_39.map Prod.fst) q_39 0xff9cf99f3 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_39 : Imp 0xff9cf99f3 7 :=
  imp_of_chk_meta (req := r_39) (Q := q_39) (M := m_39)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_39_s0 forall_nil)

def r_40 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x37, 2, 8), (0x9c0, 7, 1), (0x80080082, 7, 6), (0xdc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_40 : List (ℕ × ℕ) := [(0xf39df99f7, 8), (0xf79d79977, 7), (0xfb9db99f7, 8), (0xff9cf99f3, 7)]
def m_40 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_40_s0 : chk (r_40.map Prod.fst) q_40 0xff9df99f7 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_40 : Imp 0xff9df99f7 10 :=
  imp_of_chk_meta (req := r_40) (Q := q_40) (M := m_40)
    (by decide +kernel) (forall_cons p_36 (forall_cons p_37 (forall_cons p_38 (forall_cons p_39 forall_nil)))) (by decide +kernel) (forall_cons p_40_s0 forall_nil)

def r_41 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x80080082, 7, 6), (0x410410410, 10, 6), (0xdc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_41 : List (ℕ × ℕ) := [(0xff9df99f7, 10)]
def m_41 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_41_s0 : chk (r_41.map Prod.fst) q_41 0xff9df9df7 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_41 : Imp 0xff9df9df7 11 :=
  imp_of_chk_meta (req := r_41) (Q := q_41) (M := m_41)
    (by decide +kernel) (forall_cons p_40 forall_nil) (by decide +kernel) (forall_cons p_41_s0 forall_nil)

def r_42 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x80082, 7, 6), (0xf80000, 19, 1), (0x820820820, 23, 22)]
def q_42 : List (ℕ × ℕ) := []
def m_42 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_42_s0 : chk (r_42.map Prod.fst) q_42 0xf39fb9bff 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_42 : Imp 0xf39fb9bff 9 :=
  imp_of_chk_meta (req := r_42) (Q := q_42) (M := m_42)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_42_s0 forall_nil)

def r_43 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x80082, 7, 6), (0xfc0000, 18, 0), (0x1041041, 18, 22), (0x820820820, 23, 22)]
def q_43 : List (ℕ × ℕ) := [(0xf39fb9bff, 9)]
def m_43 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_43_s0 : chk (r_43.map Prod.fst) q_43 0xf39ff9bff 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_43 : Imp 0xf39ff9bff 10 :=
  imp_of_chk_meta (req := r_43) (Q := q_43) (M := m_43)
    (by decide +kernel) (forall_cons p_42 forall_nil) (by decide +kernel) (forall_cons p_43_s0 forall_nil)

def r_44 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xb40, 9, 15), (0xf00000, 20, 8), (0x820820820, 23, 22)]
def q_44 : List (ℕ × ℕ) := []
def m_44 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_44_s0 : chk (r_44.map Prod.fst) q_44 0xf39f39b7f 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_44 : Imp 0xf39f39b7f 7 :=
  imp_of_chk_meta (req := r_44) (Q := q_44) (M := m_44)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_44_s0 forall_nil)

def r_45 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xb40, 9, 15), (0xe40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_45 : List (ℕ × ℕ) := []
def m_45 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_45_s0 : chk (r_45.map Prod.fst) q_45 0xf79e79b7b 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_45 : Imp 0xf79e79b7b 8 :=
  imp_of_chk_meta (req := r_45) (Q := q_45) (M := m_45)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_45_s0 forall_nil)

def r_46 : List (ℕ × ℕ × ℕ) := [(0x208208200, 9, 6), (0xb40, 9, 15), (0xf40000, 18, 0), (0x41041041, 18, 22), (0x100100100, 20, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_46 : List (ℕ × ℕ) := []
def m_46 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_46_s0 : chk (r_46.map Prod.fst) q_46 0xf79f79b73 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_46 : Imp 0xf79f79b73 8 :=
  imp_of_chk_meta (req := r_46) (Q := q_46) (M := m_46)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_46_s0 forall_nil)

def r_47 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xb40, 9, 15), (0xf40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_47 : List (ℕ × ℕ) := [(0xf39f39b7f, 7), (0xf79d79977, 7), (0xf79e79b7b, 8), (0xf79f79b73, 8)]
def m_47 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_47_s0 : chk (r_47.map Prod.fst) q_47 0xf79f79b7f 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_47 : Imp 0xf79f79b7f 10 :=
  imp_of_chk_meta (req := r_47) (Q := q_47) (M := m_47)
    (by decide +kernel) (forall_cons p_44 (forall_cons p_37 (forall_cons p_45 (forall_cons p_46 forall_nil)))) (by decide +kernel) (forall_cons p_47_s0 forall_nil)

def r_48 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x80080082, 7, 6), (0xf80000, 19, 1), (0x820820820, 23, 22), (0xf80000000, 31, 1)]
def q_48 : List (ℕ × ℕ) := []
def m_48 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_48_s0 : chk (r_48.map Prod.fst) q_48 0xfb9fb9bff 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_48 : Imp 0xfb9fb9bff 10 :=
  imp_of_chk_meta (req := r_48) (Q := q_48) (M := m_48)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_48_s0 forall_nil)

def r_49 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x80080082, 7, 6), (0x7c0000, 18, 0), (0x41041041, 18, 22), (0xfc0000000, 30, 0)]
def q_49 : List (ℕ × ℕ) := []
def m_49 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_49_s0 : chk (r_49.map Prod.fst) q_49 0xff97f9bff 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_49 : Imp 0xff97f9bff 10 :=
  imp_of_chk_meta (req := r_49) (Q := q_49) (M := m_49)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_49_s0 forall_nil)

def r_50 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x80080082, 7, 6), (0x208208200, 9, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_50 : List (ℕ × ℕ) := []
def m_50 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_50_s0 : chk (r_50.map Prod.fst) q_50 0xff9ef9bf3 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_50 : Imp 0xff9ef9bf3 8 :=
  imp_of_chk_meta (req := r_50) (Q := q_50) (M := m_50)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_50_s0 forall_nil)

def r_51 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xbc0, 7, 1), (0x80080082, 7, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_51 : List (ℕ × ℕ) := [(0xff9ef9bf3, 8)]
def m_51 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_51_s0 : chk (r_51.map Prod.fst) q_51 0xff9ef9bfb 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_51 : Imp 0xff9ef9bfb 10 :=
  imp_of_chk_meta (req := r_51) (Q := q_51) (M := m_51)
    (by decide +kernel) (forall_cons p_50 forall_nil) (by decide +kernel) (forall_cons p_51_s0 forall_nil)

def r_52 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x80080082, 7, 6), (0x208208200, 9, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_52 : List (ℕ × ℕ) := []
def m_52 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_52_s0 : chk (r_52.map Prod.fst) q_52 0xff9ef9bf3 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_52 : Imp 0xff9ef9bf3 9 :=
  imp_of_chk_meta (req := r_52) (Q := q_52) (M := m_52)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_52_s0 forall_nil)

def r_53 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x80080082, 7, 6), (0x208208200, 9, 6), (0xfc0000, 18, 0), (0x41041041, 18, 22), (0x100100100, 20, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_53 : List (ℕ × ℕ) := [(0xff9ef9bf3, 9)]
def m_53 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_53_s0 : chk (r_53.map Prod.fst) q_53 0xff9ff9bf3 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_53 : Imp 0xff9ff9bf3 10 :=
  imp_of_chk_meta (req := r_53) (Q := q_53) (M := m_53)
    (by decide +kernel) (forall_cons p_52 forall_nil) (by decide +kernel) (forall_cons p_53_s0 forall_nil)

def r_54 : List (ℕ × ℕ × ℕ) := [(0x100100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xbc0, 7, 1), (0x80080082, 7, 6), (0xfc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_54 : List (ℕ × ℕ) := [(0xf39ff9bff, 10), (0xf79f79b7f, 10), (0xfb9fb9bff, 10), (0xff97f9bff, 10), (0xff9df99f7, 10), (0xff9ef9bfb, 10), (0xff9ff9bf3, 10)]
def m_54 : List (List (ℕ × ℕ)) := [[(0x1fff000000000, 1)], [(0x7fc003fe000000000000, 0)], [(0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff0003ff80000000000000000000, 0)]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_54_s0 : chkG (r_54.map Prod.fst) q_54 0xff9ff9bff 11 [(0x1fff000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_54_s1 : chkG (r_54.map Prod.fst) q_54 0xff9ff9bff 11 [(0x7fc003fe000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_54_s2 : chkG (r_54.map Prod.fst) q_54 0xff9ff9bff 11 [(0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff0003ff80000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_54 : Imp 0xff9ff9bff 12 :=
  imp_of_chkG_meta (req := r_54) (Q := q_54) (M := m_54) (F := 1)
    (by decide +kernel) (forall_cons p_43 (forall_cons p_47 (forall_cons p_48 (forall_cons p_49 (forall_cons p_40 (forall_cons p_51 (forall_cons p_53 forall_nil))))))) (by decide +kernel) (forall_cons p_54_s0 (forall_cons p_54_s1 (forall_cons p_54_s2 forall_nil)))

def r_55 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x6c0000, 18, 0), (0x41041041, 18, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_55 : List (ℕ × ℕ) := []
def m_55 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_55_s0 : chk (r_55.map Prod.fst) q_55 0xffb6f9bf3 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_55 : Imp 0xffb6f9bf3 8 :=
  imp_of_chk_meta (req := r_55) (Q := q_55) (M := m_55)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_55_s0 forall_nil)

def r_56 : List (ℕ × ℕ × ℕ) := [(0xfc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x410410410, 10, 6), (0x6c0000, 18, 0), (0x41041041, 18, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_56 : List (ℕ × ℕ) := [(0xffb6f9bf3, 8)]
def m_56 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_56_s0 : chk (r_56.map Prod.fst) q_56 0xffb6f9ff3 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_56 : Imp 0xffb6f9ff3 10 :=
  imp_of_chk_meta (req := r_56) (Q := q_56) (M := m_56)
    (by decide +kernel) (forall_cons p_55 forall_nil) (by decide +kernel) (forall_cons p_56_s0 forall_nil)

def r_57 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0x6c0000, 18, 0), (0x41041041, 18, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_57 : List (ℕ × ℕ) := [(0xffb6f9ff3, 10)]
def m_57 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_57_s0 : chk (r_57.map Prod.fst) q_57 0xffb6f9ffb 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_57 : Imp 0xffb6f9ffb 11 :=
  imp_of_chk_meta (req := r_57) (Q := q_57) (M := m_57)
    (by decide +kernel) (forall_cons p_56 forall_nil) (by decide +kernel) (forall_cons p_57_s0 forall_nil)

def r_58 : List (ℕ × ℕ × ℕ) := [(0x208208008, 3, 0), (0x3b, 3, 15), (0xec0000, 18, 0), (0x1041041, 18, 22), (0x2080002, 19, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1)]
def q_58 : List (ℕ × ℕ) := []
def m_58 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_58_s0 : chk (r_58.map Prod.fst) q_58 0xf3bef997b 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_58 : Imp 0xf3bef997b 8 :=
  imp_of_chk_meta (req := r_58) (Q := q_58) (M := m_58)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_58_s0 forall_nil)

def r_59 : List (ℕ × ℕ × ℕ) := [(0x208208008, 3, 0), (0x3b, 3, 15), (0xe40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_59 : List (ℕ × ℕ) := []
def m_59 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_59_s0 : chk (r_59.map Prod.fst) q_59 0xf79e7997b 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_59 : Imp 0xf79e7997b 7 :=
  imp_of_chk_meta (req := r_59) (Q := q_59) (M := m_59)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_59_s0 forall_nil)

def r_60 : List (ℕ × ℕ × ℕ) := [(0x208208008, 3, 0), (0x3b, 3, 15), (0x6c0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_60 : List (ℕ × ℕ) := []
def m_60 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_60_s0 : chk (r_60.map Prod.fst) q_60 0xffb6f997b 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_60 : Imp 0xffb6f997b 8 :=
  imp_of_chk_meta (req := r_60) (Q := q_60) (M := m_60)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_60_s0 forall_nil)

def r_61 : List (ℕ × ℕ × ℕ) := [(0xcc0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_61 : List (ℕ × ℕ) := []
def m_61 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_61_s0 : chk (r_61.map Prod.fst) q_61 0xffbcf9973 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_61 : Imp 0xffbcf9973 7 :=
  imp_of_chk_meta (req := r_61) (Q := q_61) (M := m_61)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_61_s0 forall_nil)

def r_62 : List (ℕ × ℕ × ℕ) := [(0x208208008, 3, 0), (0x3b, 3, 15), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_62 : List (ℕ × ℕ) := [(0xf3bef997b, 8), (0xf79e7997b, 7), (0xffb6f997b, 8), (0xffbcf9973, 7)]
def m_62 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_62_s0 : chk (r_62.map Prod.fst) q_62 0xffbef997b 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_62 : Imp 0xffbef997b 10 :=
  imp_of_chk_meta (req := r_62) (Q := q_62) (M := m_62)
    (by decide +kernel) (forall_cons p_58 (forall_cons p_59 (forall_cons p_60 (forall_cons p_61 forall_nil)))) (by decide +kernel) (forall_cons p_62_s0 forall_nil)

def r_63 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xf40, 9, 15), (0x410410410, 10, 6), (0xe40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xf40000000, 30, 0)]
def q_63 : List (ℕ × ℕ) := []
def m_63 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_63_s0 : chk (r_63.map Prod.fst) q_63 0xf79e79f7b 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_63 : Imp 0xf79e79f7b 9 :=
  imp_of_chk_meta (req := r_63) (Q := q_63) (M := m_63)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_63_s0 forall_nil)

def r_64 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x80080082, 7, 6), (0x410410410, 10, 6), (0xc80000, 19, 1), (0x820820820, 23, 22), (0xf80000000, 31, 1)]
def q_64 : List (ℕ × ℕ) := []
def m_64 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_64_s0 : chk (r_64.map Prod.fst) q_64 0xfb9cb9df3 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_64 : Imp 0xfb9cb9df3 7 :=
  imp_of_chk_meta (req := r_64) (Q := q_64) (M := m_64)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_64_s0 forall_nil)

def r_65 : List (ℕ × ℕ × ℕ) := [(0x208208008, 3, 0), (0x3b, 3, 15), (0xe80000, 19, 1), (0x80080002, 19, 22), (0x820820820, 23, 22), (0xf80000000, 31, 1)]
def q_65 : List (ℕ × ℕ) := []
def m_65 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_65_s0 : chk (r_65.map Prod.fst) q_65 0xfb9eb997b 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_65 : Imp 0xfb9eb997b 7 :=
  imp_of_chk_meta (req := r_65) (Q := q_65) (M := m_65)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_65_s0 forall_nil)

def r_66 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x80080082, 7, 6), (0x410410410, 10, 6), (0xe80000, 19, 1), (0x820820820, 23, 22), (0xf80000000, 31, 1)]
def q_66 : List (ℕ × ℕ) := [(0xfb9cb9df3, 7), (0xfb9eb997b, 7)]
def m_66 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_66_s0 : chk (r_66.map Prod.fst) q_66 0xfb9eb9ffb 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_66 : Imp 0xfb9eb9ffb 10 :=
  imp_of_chk_meta (req := r_66) (Q := q_66) (M := m_66)
    (by decide +kernel) (forall_cons p_64 (forall_cons p_65 forall_nil)) (by decide +kernel) (forall_cons p_66_s0 forall_nil)

def r_67 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0xe80000, 19, 1), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xf80000000, 31, 1)]
def q_67 : List (ℕ × ℕ) := [(0xfb9eb9ffb, 10)]
def m_67 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_67_s0 : chk (r_67.map Prod.fst) q_67 0xfbbeb9ffb 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_67 : Imp 0xfbbeb9ffb 11 :=
  imp_of_chk_meta (req := r_67) (Q := q_67) (M := m_67)
    (by decide +kernel) (forall_cons p_66 forall_nil) (by decide +kernel) (forall_cons p_67_s0 forall_nil)

def r_68 : List (ℕ × ℕ × ℕ) := [(0xfc0, 7, 1), (0x80080082, 7, 6), (0x208208200, 9, 6), (0x410410410, 10, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_68 : List (ℕ × ℕ) := []
def m_68 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_68_s0 : chk (r_68.map Prod.fst) q_68 0xff9ef9ff3 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_68 : Imp 0xff9ef9ff3 10 :=
  imp_of_chk_meta (req := r_68) (Q := q_68) (M := m_68)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_68_s0 forall_nil)

def r_69 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x80080082, 7, 6), (0x410410410, 10, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_69 : List (ℕ × ℕ) := [(0xff9ef9ff3, 10)]
def m_69 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_69_s0 : chk (r_69.map Prod.fst) q_69 0xff9ef9ffb 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_69 : Imp 0xff9ef9ffb 11 :=
  imp_of_chk_meta (req := r_69) (Q := q_69) (M := m_69)
    (by decide +kernel) (forall_cons p_68 forall_nil) (by decide +kernel) (forall_cons p_69_s0 forall_nil)

def r_70 : List (ℕ × ℕ × ℕ) := [(0x208008208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x82000082, 7, 6), (0x410410410, 10, 6), (0x3b000000, 25, 1), (0xfc0000000, 30, 0), (0x41001041, 30, 32)]
def q_70 : List (ℕ × ℕ) := []
def m_70 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_70_s0 : chk (r_70.map Prod.fst) q_70 0xffb439ffb 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_70 : Imp 0xffb439ffb 9 :=
  imp_of_chk_meta (req := r_70) (Q := q_70) (M := m_70)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_70_s0 forall_nil)

def r_71 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0xc80000, 19, 1), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xf80000000, 31, 1)]
def q_71 : List (ℕ × ℕ) := []
def m_71 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_71_s0 : chk (r_71.map Prod.fst) q_71 0xfbbcb9df3 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_71 : Imp 0xfbbcb9df3 8 :=
  imp_of_chk_meta (req := r_71) (Q := q_71) (M := m_71)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_71_s0 forall_nil)

def r_72 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x80080082, 7, 6), (0x410410410, 10, 6), (0xcc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0xfc0000000, 30, 0)]
def q_72 : List (ℕ × ℕ) := []
def m_72 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_72_s0 : chk (r_72.map Prod.fst) q_72 0xff9cf9df3 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_72 : Imp 0xff9cf9df3 8 :=
  imp_of_chk_meta (req := r_72) (Q := q_72) (M := m_72)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_72_s0 forall_nil)

def r_73 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x82000082, 7, 6), (0x410410410, 10, 6), (0x3b000000, 25, 1), (0xfc0000000, 30, 0), (0x41001041, 30, 32)]
def q_73 : List (ℕ × ℕ) := []
def m_73 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_73_s0 : chk (r_73.map Prod.fst) q_73 0xffb439df3 6 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_73 : Imp 0xffb439df3 7 :=
  imp_of_chk_meta (req := r_73) (Q := q_73) (M := m_73)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_73_s0 forall_nil)

def r_74 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0xcc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_74 : List (ℕ × ℕ) := [(0xfbbcb9df3, 8), (0xff9cf9df3, 8), (0xffb439df3, 7), (0xffbcf9973, 7)]
def m_74 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_74_s0 : chk (r_74.map Prod.fst) q_74 0xffbcf9df3 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_74 : Imp 0xffbcf9df3 10 :=
  imp_of_chk_meta (req := r_74) (Q := q_74) (M := m_74)
    (by decide +kernel) (forall_cons p_71 (forall_cons p_72 (forall_cons p_73 (forall_cons p_61 forall_nil)))) (by decide +kernel) (forall_cons p_74_s0 forall_nil)

def r_75 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x6c0000, 18, 0), (0x41041041, 18, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_75 : List (ℕ × ℕ) := []
def m_75 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_75_s0 : chk (r_75.map Prod.fst) q_75 0xffb6f9bf3 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_75 : Imp 0xffb6f9bf3 9 :=
  imp_of_chk_meta (req := r_75) (Q := q_75) (M := m_75)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_75_s0 forall_nil)

def r_76 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_76 : List (ℕ × ℕ) := [(0xffb6f9bf3, 9)]
def m_76 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_76_s0 : chk (r_76.map Prod.fst) q_76 0xffbef9bf3 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_76 : Imp 0xffbef9bf3 10 :=
  imp_of_chk_meta (req := r_76) (Q := q_76) (M := m_76)
    (by decide +kernel) (forall_cons p_75 forall_nil) (by decide +kernel) (forall_cons p_76_s0 forall_nil)

def r_77 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xbc0, 7, 1), (0x82080082, 7, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_77 : List (ℕ × ℕ) := [(0xffbef9bf3, 10)]
def m_77 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_77_s0 : chk (r_77.map Prod.fst) q_77 0xffbef9bfb 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_77 : Imp 0xffbef9bfb 11 :=
  imp_of_chk_meta (req := r_77) (Q := q_77) (M := m_77)
    (by decide +kernel) (forall_cons p_76 forall_nil) (by decide +kernel) (forall_cons p_77_s0 forall_nil)

def r_78 : List (ℕ × ℕ × ℕ) := [(0xfc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x410410410, 10, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_78 : List (ℕ × ℕ) := [(0xffbef9bf3, 10)]
def m_78 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_78_s0 : chk (r_78.map Prod.fst) q_78 0xffbef9ff3 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_78 : Imp 0xffbef9ff3 11 :=
  imp_of_chk_meta (req := r_78) (Q := q_78) (M := m_78)
    (by decide +kernel) (forall_cons p_76 forall_nil) (by decide +kernel) (forall_cons p_78_s0 forall_nil)

def r_79 : List (ℕ × ℕ × ℕ) := [(0x208208208, 3, 0), (0x3b, 3, 15), (0xfc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0xec0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3b000000, 25, 1), (0xfc0000000, 30, 0)]
def q_79 : List (ℕ × ℕ) := [(0xf3bef9ffb, 11), (0xf79e79f7b, 9), (0xfbbeb9ffb, 11), (0xff9ef9ffb, 11), (0xffb439ffb, 9), (0xffb6f9ffb, 11), (0xffbcf9df3, 10), (0xffbef997b, 10), (0xffbef9bfb, 11), (0xffbef9ff3, 11)]
def m_79 : List (List (ℕ × ℕ)) := [[(0x20000000000, 0), (0x300000003c0000003f0000003fc000003ff000000000000000000000000000000000000000000000000000000000000, 1)], [(0x20000000000, 0), (0x1c0003ffff0003ffffc003fffc0000000000, 0)], [(0x20000000000, 0), (0x3ffc00003fff00003ffe00000000000000000000000000000000000, 0)], [(0x800000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000000000000000000000000000000000000000000000000000, 1)], [(0x800000000000, 0), (0x3fff00003fffc0003ffff0003ffffc003ff000000000000, 0)], [(0x2000000000000, 0), (0x80000000000000000000, 0), (0x300000003c0000003f0000003fc00000000000000000000000000000000000000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0x80000000000000000000, 0), (0x1fffc0003ffff0003ff00000000000000000000, 0)], [(0x2000000000000, 0), (0x80000000000000000000, 0), (0x3ff000003ffc00003fff0000200000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x300000003c0000003f0000003c000000000000000000000000000000000000000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0x1fc0003ffff0003ff7fc003fc000000000000, 0)], [(0x2000000000000, 0), (0x7ff00003fe000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x1fc000038000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x3c000003ff000003e00000000000000000000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003f000000000000000000000000000000000000000000000000000000000000000000000, 1)], [(0x80000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0xc000003ff000003ffc00003fff0000300000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x200000000000000000000000000000000000000000000000000000, 0), (0x0, 1)], [(0x80000000000000000000, 0), (0x200000000000000000000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003c00000000000000000000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x0, 1)], [(0x80000000000000000000, 0), (0x1fc0003ffff0003ff00000000000000000000, 0)], [(0x80000000000000000000, 0), (0x1fff000037e000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003dfc000020000000000000000000000000000000000000000000000, 0)], [(0x300000003c0000003f00000038000000000000000000000000000000000000000000000000000000000000000000000, 1)], [(0x1ff7fc003fd7df000000000, 0)], [(0x1c0003ffff00020000000000000000000000, 0)], [(0x7fe00000000000000000000000000000000000, 0)], [(0x1fc00003fff0000380000000000000000000000000000000000000, 0)], [(0x7c000003ff000003e00000000000000000000000000000000000000000000000000000, 0)]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s0 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x20000000000, 0), (0x300000003c0000003f0000003fc000003ff000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s1 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x20000000000, 0), (0x1c0003ffff0003ffffc003fffc0000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s2 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x20000000000, 0), (0x3ffc00003fff00003ffe00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s3 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x800000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s4 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x800000000000, 0), (0x3fff00003fffc0003ffff0003ffffc003ff000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s5 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x80000000000000000000, 0), (0x300000003c0000003f0000003fc00000000000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s6 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x80000000000000000000, 0), (0x1fffc0003ffff0003ff00000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s7 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x80000000000000000000, 0), (0x3ff000003ffc00003fff0000200000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s8 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x300000003c0000003f0000003c000000000000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s9 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x1fc0003ffff0003ff7fc003fc000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s10 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x7ff00003fe000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s11 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x1fc000038000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s12 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x2000000000000, 0), (0x3c000003ff000003e00000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s13 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003f000000000000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s14 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0xc000003ff000003ffc00003fff0000300000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s15 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x200000000000000000000000000000000000000000000000000000, 0), (0x0, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s16 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x200000000000000000000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003c00000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s17 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x0, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s18 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x1fc0003ffff0003ff00000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s19 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x1fff000037e000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s20 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x80000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003dfc000020000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s21 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x300000003c0000003f00000038000000000000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s22 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x1ff7fc003fd7df000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s23 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x1c0003ffff00020000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s24 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x7fe00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s25 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x1fc00003fff0000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_79_s26 : chkG (r_79.map Prod.fst) q_79 0xffbef9ffb 12 [(0x7c000003ff000003e00000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_79 : Imp 0xffbef9ffb 13 :=
  imp_of_chkG_meta (req := r_79) (Q := q_79) (M := m_79) (F := 3)
    (by decide +kernel) (forall_cons p_3 (forall_cons p_63 (forall_cons p_67 (forall_cons p_69 (forall_cons p_70 (forall_cons p_57 (forall_cons p_74 (forall_cons p_62 (forall_cons p_77 (forall_cons p_78 forall_nil)))))))))) (by decide +kernel) (forall_cons p_79_s0 (forall_cons p_79_s1 (forall_cons p_79_s2 (forall_cons p_79_s3 (forall_cons p_79_s4 (forall_cons p_79_s5 (forall_cons p_79_s6 (forall_cons p_79_s7 (forall_cons p_79_s8 (forall_cons p_79_s9 (forall_cons p_79_s10 (forall_cons p_79_s11 (forall_cons p_79_s12 (forall_cons p_79_s13 (forall_cons p_79_s14 (forall_cons p_79_s15 (forall_cons p_79_s16 (forall_cons p_79_s17 (forall_cons p_79_s18 (forall_cons p_79_s19 (forall_cons p_79_s20 (forall_cons p_79_s21 (forall_cons p_79_s22 (forall_cons p_79_s23 (forall_cons p_79_s24 (forall_cons p_79_s25 (forall_cons p_79_s26 forall_nil)))))))))))))))))))))))))))

def r_80 : List (ℕ × ℕ × ℕ) := [(0x104000104, 2, 0), (0x3f, 2, 8), (0x208008208, 3, 0), (0xbc0, 7, 1), (0x82000082, 7, 6), (0x3f000000, 25, 1), (0xfc0000000, 30, 0), (0x41001041, 30, 32)]
def q_80 : List (ℕ × ℕ) := []
def m_80 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_80_s0 : chk (r_80.map Prod.fst) q_80 0xfff439bff 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_80 : Imp 0xfff439bff 10 :=
  imp_of_chk_meta (req := r_80) (Q := q_80) (M := m_80)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_80_s0 forall_nil)

def r_81 : List (ℕ × ℕ × ℕ) := [(0x104000104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x82000082, 7, 6), (0x410410410, 10, 6), (0x3f000000, 25, 1), (0xf80000000, 31, 1)]
def q_81 : List (ℕ × ℕ) := []
def m_81 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_81_s0 : chk (r_81.map Prod.fst) q_81 0xfbf439df7 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_81 : Imp 0xfbf439df7 8 :=
  imp_of_chk_meta (req := r_81) (Q := q_81) (M := m_81)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_81_s0 forall_nil)

def r_82 : List (ℕ × ℕ × ℕ) := [(0x104000104, 2, 0), (0x37, 2, 8), (0x9c0, 7, 1), (0x82000082, 7, 6), (0x3f000000, 25, 1), (0xfc0000000, 30, 0), (0x41001041, 30, 32)]
def q_82 : List (ℕ × ℕ) := []
def m_82 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_82_s0 : chk (r_82.map Prod.fst) q_82 0xfff4399f7 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_82 : Imp 0xfff4399f7 8 :=
  imp_of_chk_meta (req := r_82) (Q := q_82) (M := m_82)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_82_s0 forall_nil)

def r_83 : List (ℕ × ℕ × ℕ) := [(0x104000104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x82000082, 7, 6), (0x410410410, 10, 6), (0x3f000000, 25, 1), (0xfc0000000, 30, 0), (0x41001041, 30, 32)]
def q_83 : List (ℕ × ℕ) := [(0xfbf439df7, 8), (0xffb439df3, 7), (0xfff4399f7, 8)]
def m_83 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_83_s0 : chk (r_83.map Prod.fst) q_83 0xfff439df7 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_83 : Imp 0xfff439df7 10 :=
  imp_of_chk_meta (req := r_83) (Q := q_83) (M := m_83)
    (by decide +kernel) (forall_cons p_81 (forall_cons p_73 (forall_cons p_82 forall_nil))) (by decide +kernel) (forall_cons p_83_s0 forall_nil)

def r_84 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x2080082, 7, 6), (0x410410410, 10, 6), (0x5c0000, 18, 0), (0x1041041, 18, 22), (0x3f000000, 25, 1)]
def q_84 : List (ℕ × ℕ) := []
def m_84 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_84_s0 : chk (r_84.map Prod.fst) q_84 0xf3f5f9df7 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_84 : Imp 0xf3f5f9df7 9 :=
  imp_of_chk_meta (req := r_84) (Q := q_84) (M := m_84)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_84_s0 forall_nil)

def r_85 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0x5c0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_85 : List (ℕ × ℕ) := []
def m_85 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_85_s0 : chk (r_85.map Prod.fst) q_85 0xfff5f9977 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_85 : Imp 0xfff5f9977 9 :=
  imp_of_chk_meta (req := r_85) (Q := q_85) (M := m_85)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_85_s0 forall_nil)

def r_86 : List (ℕ × ℕ × ℕ) := [(0x9c0, 7, 1), (0x82080082, 7, 6), (0x5c0000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_86 : List (ℕ × ℕ) := []
def m_86 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_86_s0 : chk (r_86.map Prod.fst) q_86 0xfff5f99f3 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_86 : Imp 0xfff5f99f3 9 :=
  imp_of_chk_meta (req := r_86) (Q := q_86) (M := m_86)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_86_s0 forall_nil)

def r_87 : List (ℕ × ℕ × ℕ) := [(0xdc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0x5c0000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_87 : List (ℕ × ℕ) := [(0xfff5f99f3, 9)]
def m_87 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_87_s0 : chk (r_87.map Prod.fst) q_87 0xfff5f9df3 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_87 : Imp 0xfff5f9df3 10 :=
  imp_of_chk_meta (req := r_87) (Q := q_87) (M := m_87)
    (by decide +kernel) (forall_cons p_86 forall_nil) (by decide +kernel) (forall_cons p_87_s0 forall_nil)

def r_88 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xdc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0x5c0000, 18, 0), (0x41041041, 18, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_88 : List (ℕ × ℕ) := [(0xf3f5f9df7, 9), (0xfff439df7, 10), (0xfff5f9977, 9), (0xfff5f9df3, 10)]
def m_88 : List (List (ℕ × ℕ)) := [[(0x2000000000000, 0), (0x300000003c0000003f0000003fc000003fc000000000000000000000000000000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0x7ffc003fc000000000000, 0)], [(0x2000000000000, 0), (0x7ffc0003ffff0003f800000000000000000000, 0)], [(0x2000000000000, 0), (0x3000003ffc00003fff0000380000000000000000000000000000000000000, 0)], [(0x780000000000000000000, 1)], [(0x7ff000000000, 0)], [(0x7d800000000000, 0)], [(0x7fc00380000000000000, 0)], [(0x7fc0003ffff0003f800000000000000000000, 0)], [(0x700003f8000000000000000000000000000000000000, 0)], [(0x7c00003ff80000000000000000000000000000000000000000000, 0)], [(0x300000003c0000003f0000003fc000003ff000003f80000000000000000000000000000000000000000000000000000, 0)]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s0 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x2000000000000, 0), (0x300000003c0000003f0000003fc000003fc000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s1 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x2000000000000, 0), (0x7ffc003fc000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s2 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x2000000000000, 0), (0x7ffc0003ffff0003f800000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s3 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x2000000000000, 0), (0x3000003ffc00003fff0000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s4 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x780000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s5 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x7ff000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s6 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x7d800000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s7 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x7fc00380000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s8 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x7fc0003ffff0003f800000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s9 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x700003f8000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s10 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x7c00003ff80000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_88_s11 : chkG (r_88.map Prod.fst) q_88 0xfff5f9df7 11 [(0x300000003c0000003f0000003fc000003ff000003f80000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_88 : Imp 0xfff5f9df7 12 :=
  imp_of_chkG_meta (req := r_88) (Q := q_88) (M := m_88) (F := 2)
    (by decide +kernel) (forall_cons p_84 (forall_cons p_83 (forall_cons p_85 (forall_cons p_87 forall_nil)))) (by decide +kernel) (forall_cons p_88_s0 (forall_cons p_88_s1 (forall_cons p_88_s2 (forall_cons p_88_s3 (forall_cons p_88_s4 (forall_cons p_88_s5 (forall_cons p_88_s6 (forall_cons p_88_s7 (forall_cons p_88_s8 (forall_cons p_88_s9 (forall_cons p_88_s10 (forall_cons p_88_s11 forall_nil))))))))))))

def r_89 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x2080082, 7, 6), (0x208208200, 9, 6), (0x7c0000, 18, 0), (0x1041041, 18, 22), (0x104100100, 20, 22), (0x3f000000, 25, 1)]
def q_89 : List (ℕ × ℕ) := []
def m_89 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_89_s0 : chk (r_89.map Prod.fst) q_89 0xf3f7f9bf3 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_89 : Imp 0xf3f7f9bf3 9 :=
  imp_of_chk_meta (req := r_89) (Q := q_89) (M := m_89)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_89_s0 forall_nil)

def r_90 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x780000, 19, 1), (0x104100100, 20, 22), (0x3f000000, 25, 1), (0xf80000000, 31, 1)]
def q_90 : List (ℕ × ℕ) := []
def m_90 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_90_s0 : chk (r_90.map Prod.fst) q_90 0xfbf7b9bf3 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_90 : Imp 0xfbf7b9bf3 9 :=
  imp_of_chk_meta (req := r_90) (Q := q_90) (M := m_90)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_90_s0 forall_nil)

def r_91 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x80080082, 7, 6), (0x208208200, 9, 6), (0x7c0000, 18, 0), (0x41041041, 18, 22), (0x100100100, 20, 22), (0xfc0000000, 30, 0)]
def q_91 : List (ℕ × ℕ) := []
def m_91 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_91_s0 : chk (r_91.map Prod.fst) q_91 0xff97f9bf3 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_91 : Imp 0xff97f9bf3 9 :=
  imp_of_chk_meta (req := r_91) (Q := q_91) (M := m_91)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_91_s0 forall_nil)

def r_92 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82000082, 7, 6), (0x208008200, 9, 6), (0x3f000000, 25, 1), (0x104000100, 26, 24), (0xfc0000000, 30, 0), (0x41001041, 30, 32)]
def q_92 : List (ℕ × ℕ) := []
def m_92 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_92_s0 : chk (r_92.map Prod.fst) q_92 0xfff439bf3 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_92 : Imp 0xfff439bf3 8 :=
  imp_of_chk_meta (req := r_92) (Q := q_92) (M := m_92)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_92_s0 forall_nil)

def r_93 : List (ℕ × ℕ × ℕ) := [(0x7c0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x104100100, 20, 22), (0x208208000, 21, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_93 : List (ℕ × ℕ) := []
def m_93 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_93_s0 : chk (r_93.map Prod.fst) q_93 0xfff7f9973 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_93 : Imp 0xfff7f9973 9 :=
  imp_of_chk_meta (req := r_93) (Q := q_93) (M := m_93)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_93_s0 forall_nil)

def r_94 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x7c0000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_94 : List (ℕ × ℕ) := [(0xf3f7f9bf3, 9), (0xfbf7b9bf3, 9), (0xff97f9bf3, 9), (0xffb6f9bf3, 9), (0xfff439bf3, 8), (0xfff5f99f3, 9), (0xfff7f9973, 9)]
def m_94 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_94_s0 : chk (r_94.map Prod.fst) q_94 0xfff7f9bf3 10 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_94 : Imp 0xfff7f9bf3 11 :=
  imp_of_chk_meta (req := r_94) (Q := q_94) (M := m_94)
    (by decide +kernel) (forall_cons p_89 (forall_cons p_90 (forall_cons p_91 (forall_cons p_75 (forall_cons p_92 (forall_cons p_86 (forall_cons p_93 forall_nil))))))) (by decide +kernel) (forall_cons p_94_s0 forall_nil)

def r_95 : List (ℕ × ℕ × ℕ) := [(0xfc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0x410410410, 10, 6), (0x7c0000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_95 : List (ℕ × ℕ) := [(0xfff7f9bf3, 11)]
def m_95 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_95_s0 : chk (r_95.map Prod.fst) q_95 0xfff7f9ff3 11 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_95 : Imp 0xfff7f9ff3 12 :=
  imp_of_chk_meta (req := r_95) (Q := q_95) (M := m_95)
    (by decide +kernel) (forall_cons p_94 forall_nil) (by decide +kernel) (forall_cons p_95_s0 forall_nil)

def r_96 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0xf80000, 19, 1), (0x2080002, 19, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_96 : List (ℕ × ℕ) := []
def m_96 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_96_s0 : chk (r_96.map Prod.fst) q_96 0xf3ffb997f 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_96 : Imp 0xf3ffb997f 9 :=
  imp_of_chk_meta (req := r_96) (Q := q_96) (M := m_96)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_96_s0 forall_nil)

def r_97 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0xfc0000, 18, 0), (0x1041041, 18, 22), (0x2080002, 19, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1)]
def q_97 : List (ℕ × ℕ) := [(0xf3ffb997f, 9)]
def m_97 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_97_s0 : chk (r_97.map Prod.fst) q_97 0xf3fff997f 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_97 : Imp 0xf3fff997f 10 :=
  imp_of_chk_meta (req := r_97) (Q := q_97) (M := m_97)
    (by decide +kernel) (forall_cons p_96 forall_nil) (by decide +kernel) (forall_cons p_97_s0 forall_nil)

def r_98 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xd40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_98 : List (ℕ × ℕ) := []
def m_98 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_98_s0 : chk (r_98.map Prod.fst) q_98 0xf7dd79977 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_98 : Imp 0xf7dd79977 8 :=
  imp_of_chk_meta (req := r_98) (Q := q_98) (M := m_98)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_98_s0 forall_nil)

def r_99 : List (ℕ × ℕ × ℕ) := [(0xf40000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x208208000, 21, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_99 : List (ℕ × ℕ) := []
def m_99 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_99_s0 : chk (r_99.map Prod.fst) q_99 0xf7df79973 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_99 : Imp 0xf7df79973 8 :=
  imp_of_chk_meta (req := r_99) (Q := q_99) (M := m_99)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_99_s0 forall_nil)

def r_100 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0xf40000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3d000000, 26, 8), (0xf40000000, 30, 0)]
def q_100 : List (ℕ × ℕ) := [(0xf3df3997f, 7), (0xf79e7997b, 7), (0xf7dd79977, 8), (0xf7df79973, 8)]
def m_100 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_100_s0 : chk (r_100.map Prod.fst) q_100 0xf7df7997f 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_100 : Imp 0xf7df7997f 10 :=
  imp_of_chk_meta (req := r_100) (Q := q_100) (M := m_100)
    (by decide +kernel) (forall_cons p_6 (forall_cons p_59 (forall_cons p_98 (forall_cons p_99 forall_nil)))) (by decide +kernel) (forall_cons p_100_s0 forall_nil)

def r_101 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0xf80000, 19, 1), (0x82080002, 19, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xf80000000, 31, 1)]
def q_101 : List (ℕ × ℕ) := []
def m_101 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_101_s0 : chk (r_101.map Prod.fst) q_101 0xfbffb997f 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_101 : Imp 0xfbffb997f 10 :=
  imp_of_chk_meta (req := r_101) (Q := q_101) (M := m_101)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_101_s0 forall_nil)

def r_102 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0x7c0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_102 : List (ℕ × ℕ) := []
def m_102 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_102_s0 : chk (r_102.map Prod.fst) q_102 0xfff7f997f 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_102 : Imp 0xfff7f997f 10 :=
  imp_of_chk_meta (req := r_102) (Q := q_102) (M := m_102)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_102_s0 forall_nil)

def r_103 : List (ℕ × ℕ × ℕ) := [(0xdc0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_103 : List (ℕ × ℕ) := []
def m_103 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_103_s0 : chk (r_103.map Prod.fst) q_103 0xfffdf9973 7 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_103 : Imp 0xfffdf9973 8 :=
  imp_of_chk_meta (req := r_103) (Q := q_103) (M := m_103)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_103_s0 forall_nil)

def r_104 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x37, 2, 8), (0xdc0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_104 : List (ℕ × ℕ) := [(0xfffdf9973, 8)]
def m_104 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_104_s0 : chk (r_104.map Prod.fst) q_104 0xfffdf9977 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_104 : Imp 0xfffdf9977 10 :=
  imp_of_chk_meta (req := r_104) (Q := q_104) (M := m_104)
    (by decide +kernel) (forall_cons p_103 forall_nil) (by decide +kernel) (forall_cons p_104_s0 forall_nil)

def r_105 : List (ℕ × ℕ × ℕ) := [(0xdc0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_105 : List (ℕ × ℕ) := []
def m_105 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_105_s0 : chk (r_105.map Prod.fst) q_105 0xfffdf9973 8 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_105 : Imp 0xfffdf9973 9 :=
  imp_of_chk_meta (req := r_105) (Q := q_105) (M := m_105)
    (by decide +kernel) forall_nil (by decide +kernel) (forall_cons p_105_s0 forall_nil)

def r_106 : List (ℕ × ℕ × ℕ) := [(0xfc0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x104100100, 20, 22), (0x208208000, 21, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_106 : List (ℕ × ℕ) := [(0xfffdf9973, 9)]
def m_106 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_106_s0 : chk (r_106.map Prod.fst) q_106 0xfffff9973 9 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_106 : Imp 0xfffff9973 10 :=
  imp_of_chk_meta (req := r_106) (Q := q_106) (M := m_106)
    (by decide +kernel) (forall_cons p_105 forall_nil) (by decide +kernel) (forall_cons p_106_s0 forall_nil)

def r_107 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208008, 3, 0), (0xfc0000, 18, 0), (0x41041041, 18, 22), (0x82080002, 19, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_107 : List (ℕ × ℕ) := [(0xf3fff997f, 10), (0xf7df7997f, 10), (0xfbffb997f, 10), (0xffbef997b, 10), (0xfff7f997f, 10), (0xfffdf9977, 10), (0xfffff9973, 10)]
def m_107 : List (List (ℕ × ℕ)) := [[(0x300000003c0000003f0000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000, 1)], [(0x1fff000000000, 0)], [(0x700003fffc0003ffff0003ffffc003fe000000000000, 0)]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_107_s0 : chkG (r_107.map Prod.fst) q_107 0xfffff997f 11 [(0x300000003c0000003f0000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_107_s1 : chkG (r_107.map Prod.fst) q_107 0xfffff997f 11 [(0x1fff000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_107_s2 : chkG (r_107.map Prod.fst) q_107 0xfffff997f 11 [(0x700003fffc0003ffff0003ffffc003fe000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_107 : Imp 0xfffff997f 12 :=
  imp_of_chkG_meta (req := r_107) (Q := q_107) (M := m_107) (F := 1)
    (by decide +kernel) (forall_cons p_97 (forall_cons p_100 (forall_cons p_101 (forall_cons p_62 (forall_cons p_102 (forall_cons p_104 (forall_cons p_106 forall_nil))))))) (by decide +kernel) (forall_cons p_107_s0 (forall_cons p_107_s1 (forall_cons p_107_s2 forall_nil)))

def r_108 : List (ℕ × ℕ × ℕ) := [(0xbc0, 7, 1), (0x82080082, 7, 6), (0x208208200, 9, 6), (0xfc0000, 18, 0), (0x41041041, 18, 22), (0x104100100, 20, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_108 : List (ℕ × ℕ) := [(0xfff7f9bf3, 11)]
def m_108 : List (ℕ × ℕ × ℕ) := [(FF, FF, 1)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_108_s0 : chk (r_108.map Prod.fst) q_108 0xfffff9bf3 11 FF FF 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_108 : Imp 0xfffff9bf3 12 :=
  imp_of_chk_meta (req := r_108) (Q := q_108) (M := m_108)
    (by decide +kernel) (forall_cons p_94 forall_nil) (by decide +kernel) (forall_cons p_108_s0 forall_nil)

def r_109 : List (ℕ × ℕ × ℕ) := [(0x104100104, 2, 0), (0x3f, 2, 8), (0x208208208, 3, 0), (0xfc0, 7, 1), (0x82080082, 7, 6), (0x410410410, 10, 6), (0xfc0000, 18, 0), (0x41041041, 18, 22), (0x820820820, 23, 22), (0x3f000000, 25, 1), (0xfc0000000, 30, 0)]
def q_109 : List (ℕ × ℕ) := [(0xf3bef9ffb, 11), (0xf3df39f7f, 10), (0xf3f7f9fff, 12), (0xf3fdf9df7, 11), (0xf3fff9bff, 12), (0xf7d779f7f, 11), (0xf7df79b7f, 11), (0xf7df79f73, 11), (0xfbf7b9fff, 12), (0xfbffb9bff, 12), (0xff9df9df7, 11), (0xff9ff9bff, 12), (0xffb6f9ffb, 11), (0xffbef997b, 10), (0xffbef9ffb, 13), (0xfff439bff, 10), (0xfff439df7, 10), (0xfff5f9df7, 12), (0xfff7f9ff3, 12), (0xfffff997f, 12), (0xfffff9bf3, 12)]
def m_109 : List (List (ℕ × ℕ)) := [[(0x20000000000, 0), (0x800000000000000000000, 0), (0x1ff0000380000000000000000000000000000000000000, 1)], [(0x20000000000, 0), (0x800000000000000000000, 0), (0x1c0003ffff0003f000000000000000000000, 0)], [(0x20000000000, 0), (0x800000000000000000000, 0), (0x7fe00000000000000000000000000000000000, 0)], [(0x20000000000, 0), (0x800000000000000000000, 0), (0xc00003e000000000000000000000000000000000000000000000, 0)], [(0x20000000000, 0), (0x800000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ff0000000000000000000000000000000000000000000000000000, 0)], [(0x20000000000, 0), (0x1c0003ffff00020000000000000000000000, 1)], [(0x20000000000, 0), (0x1f7ffc003fffc0000000000, 0)], [(0x20000000000, 0), (0x7fe00000000000000000000000000000000000, 0)], [(0x20000000000, 0), (0x1ff0000380000000000000000000000000000000000000, 0)], [(0x20000000000, 0), (0x7c00003e000000000000000000000000000000000000000000000, 0)], [(0x20000000000, 0), (0x300000003c0000003f0000003fc000003ff000003f80000000000000000000000000000000000000000000000000000, 0)], [(0x800000000000, 0), (0x40003ffff0003ffffc003ff000000000000, 1)], [(0x800000000000, 0), (0x1f80000000000000000000000000000000000, 0)], [(0x800000000000, 0), (0x7ff00003fe000000000000000000000000000000000000, 0)], [(0x800000000000, 0), (0x1fc000038000000000000000000000000000000000000000000000, 0)], [(0x800000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003fe000000000000000000000000000000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1ff00003ffc00000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1000003ffc00003e000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x2000000000000000000000000000000000000000000000, 0), (0x0, 1)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x2000000000000000000000000000000000000000000000, 0), (0xc0000003f0000003fc000003ff000003ffc00003c000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x2000000000000000000000000000000000000000000000, 0), (0x30000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x7e000000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x1dc0003ffff0003f000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x5ff0000380000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000038000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000020000000000000000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1fff00003ffc00000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x7f800000000000000000000000000000000000, 1)], [(0x2000000000000, 0), (0xffc003fc000000000000, 0)], [(0x2000000000000, 0), (0x40003ffff0003f700000000000000000000, 0)], [(0x2000000000000, 0), (0x580000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x1ff0000380000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x6000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x1fc000038000000000000000000000000000000000000000000000, 0)], [(0x2000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 0)], [(0x80000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff00038000000000000000000000, 1)], [(0x80000000000000, 0), (0x7fffc00300000000000000, 0)], [(0x80000000000000000000, 0), (0x300000003c0000003f00000038000000000000000000000000000000000000000000000000000000000000000000000, 1)], [(0x80000000000000000000, 0), (0x1c0003ffff0003ff00000000000000000000, 0)], [(0x80000000000000000000, 0), (0x1e00000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x7e000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x1fff0000380000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x1fc000020000000000000000000000000000000000000000000000, 0)], [(0x80000000000000000000, 0), (0x7c000003ff000003e00000000000000000000000000000000000000000000000000000, 0)], [(0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003e000000000000000000000000000000000000000000000, 1)], [(0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1ff00003ffc00000000000000000000000000000000000, 0)], [(0x800000000000000000000, 0), (0x2000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000038000000000000000000000000000000000000000000000, 1)], [(0x800000000000000000000, 0), (0x2000000000000000000000000000000000000, 0), (0x7ff00003fc000000000000000000000000000000000000, 0)], [(0x800000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0x300000003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1)], [(0x800000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0x3f0000003fc000003ff000003ffc00003fff0000300000000000000000000000000000000000000, 0)], [(0x800000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000002000000000000000000000000000000000000000000000000000000, 1)], [(0x800000000000000000000, 0), (0x1ff000037ddc0003ffff0003f000000000000000000000, 0)], [(0x800000000000000000000, 0), (0x1ffc00003e000000000000000000000000000000000000000000000, 0)], [(0x20000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000, 1)], [(0x20000000000000000000000, 0), (0x700003fffc0003ffff00000000000000000000000000, 0)], [(0x80000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 1)], [(0x80000000000000000000000000000000000, 0), (0x1fc00003fff00003fff00000000000000000000000000000000000, 0)], [(0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003e000000000000000000000000000000000000000000000, 1)], [(0x200000000000000000000000000000000000, 0), (0x1ff00003ffc00000000000000000000000000000000000, 0)], [(0x2000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 1)], [(0x2000000000000000000000000000000000000, 0), (0x1ff00003fc000000000000000000000000000000000000, 0)], [(0x2000000000000000000000000000000000000, 0), (0x1fc00003e000000000000000000000000000000000000000000000, 0)], [(0x300000003c0000003f0000003fc000003f8000000000000000000000000000000000000000000000000000000000000, 1)], [(0x7dd40003ffff0001f77fc0037d7df000000000, 0)], [(0x70000380000000000000000000000000000000000000, 0)], [(0x1ff80000000000000000000000000000000000000000000, 0)], [(0x7000003ffc000020000000000000000000000000000000000000000000000, 0)]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s0 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x800000000000000000000, 0), (0x1ff0000380000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s1 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x800000000000000000000, 0), (0x1c0003ffff0003f000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s2 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x800000000000000000000, 0), (0x7fe00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s3 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x800000000000000000000, 0), (0xc00003e000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s4 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x800000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ff0000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s5 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x1c0003ffff00020000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s6 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x1f7ffc003fffc0000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s7 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x7fe00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s8 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x1ff0000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s9 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x7c00003e000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s10 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000, 0), (0x300000003c0000003f0000003fc000003ff000003f80000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s11 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000, 0), (0x40003ffff0003ffffc003ff000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s12 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000, 0), (0x1f80000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s13 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000, 0), (0x7ff00003fe000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s14 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000, 0), (0x1fc000038000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s15 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s16 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003fe000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s17 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1ff00003ffc00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s18 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1000003ffc00003e000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s19 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x2000000000000000000000000000000000000000000000, 0), (0x0, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s20 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x2000000000000000000000000000000000000000000000, 0), (0xc0000003f0000003fc000003ff000003ffc00003c000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s21 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x2000000000000000000000000000000000000000000000, 0), (0x30000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s22 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x7e000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s23 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x1dc0003ffff0003f000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s24 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x5ff0000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s25 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x800000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000038000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s26 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000020000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s27 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1fff00003ffc00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s28 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x7f800000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s29 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0xffc003fc000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s30 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x40003ffff0003f700000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s31 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x580000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s32 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x1ff0000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s33 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x6000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s34 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x1fc000038000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s35 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s36 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff00038000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s37 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000, 0), (0x7fffc00300000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s38 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x300000003c0000003f00000038000000000000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s39 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x1c0003ffff0003ff00000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s40 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x1e00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s41 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x7e000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s42 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x1fff0000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s43 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x1fc000020000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s44 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000, 0), (0x7c000003ff000003e00000000000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s45 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003e000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s46 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x200000000000000000000000000000000000, 0), (0x1ff00003ffc00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s47 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x2000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc000038000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s48 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x2000000000000000000000000000000000000, 0), (0x7ff00003fc000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s49 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0x300000003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s50 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x80000000000000000000000000000000000000, 0), (0x3f0000003fc000003ff000003ffc00003fff0000300000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s51 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000002000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s52 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x1ff000037ddc0003ffff0003f000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s53 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x800000000000000000000, 0), (0x1ffc00003e000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s54 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003ff80000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s55 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x20000000000000000000000, 0), (0x700003fffc0003ffff00000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s56 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s57 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x80000000000000000000000000000000000, 0), (0x1fc00003fff00003fff00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s58 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x200000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003ffc00003e000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s59 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x200000000000000000000000000000000000, 0), (0x1ff00003ffc00000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s60 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000000000000000000000000000, 0), (0x300000003c0000003f0000003fc000003ff000003e00000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s61 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000000000000000000000000000, 0), (0x1ff00003fc000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s62 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x2000000000000000000000000000000000000, 0), (0x1fc00003e000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s63 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x300000003c0000003f0000003fc000003f8000000000000000000000000000000000000000000000000000000000000, 1)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s64 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x7dd40003ffff0001f77fc0037d7df000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s65 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x70000380000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s66 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x1ff80000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem p_109_s67 : chkG (r_109.map Prod.fst) q_109 0xfffff9fff 14 [(0x7000003ffc000020000000000000000000000000000000000000000000000, 0)] = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem p_109 : Imp 0xfffff9fff 15 :=
  imp_of_chkG_meta (req := r_109) (Q := q_109) (M := m_109) (F := 4)
    (by decide +kernel) (forall_cons p_3 (forall_cons p_8 (forall_cons p_13 (forall_cons p_18 (forall_cons p_20 (forall_cons p_25 (forall_cons p_31 (forall_cons p_32 (forall_cons p_34 (forall_cons p_35 (forall_cons p_41 (forall_cons p_54 (forall_cons p_57 (forall_cons p_62 (forall_cons p_79 (forall_cons p_80 (forall_cons p_83 (forall_cons p_88 (forall_cons p_95 (forall_cons p_107 (forall_cons p_108 forall_nil))))))))))))))))))))) (by decide +kernel) (forall_cons p_109_s0 (forall_cons p_109_s1 (forall_cons p_109_s2 (forall_cons p_109_s3 (forall_cons p_109_s4 (forall_cons p_109_s5 (forall_cons p_109_s6 (forall_cons p_109_s7 (forall_cons p_109_s8 (forall_cons p_109_s9 (forall_cons p_109_s10 (forall_cons p_109_s11 (forall_cons p_109_s12 (forall_cons p_109_s13 (forall_cons p_109_s14 (forall_cons p_109_s15 (forall_cons p_109_s16 (forall_cons p_109_s17 (forall_cons p_109_s18 (forall_cons p_109_s19 (forall_cons p_109_s20 (forall_cons p_109_s21 (forall_cons p_109_s22 (forall_cons p_109_s23 (forall_cons p_109_s24 (forall_cons p_109_s25 (forall_cons p_109_s26 (forall_cons p_109_s27 (forall_cons p_109_s28 (forall_cons p_109_s29 (forall_cons p_109_s30 (forall_cons p_109_s31 (forall_cons p_109_s32 (forall_cons p_109_s33 (forall_cons p_109_s34 (forall_cons p_109_s35 (forall_cons p_109_s36 (forall_cons p_109_s37 (forall_cons p_109_s38 (forall_cons p_109_s39 (forall_cons p_109_s40 (forall_cons p_109_s41 (forall_cons p_109_s42 (forall_cons p_109_s43 (forall_cons p_109_s44 (forall_cons p_109_s45 (forall_cons p_109_s46 (forall_cons p_109_s47 (forall_cons p_109_s48 (forall_cons p_109_s49 (forall_cons p_109_s50 (forall_cons p_109_s51 (forall_cons p_109_s52 (forall_cons p_109_s53 (forall_cons p_109_s54 (forall_cons p_109_s55 (forall_cons p_109_s56 (forall_cons p_109_s57 (forall_cons p_109_s58 (forall_cons p_109_s59 (forall_cons p_109_s60 (forall_cons p_109_s61 (forall_cons p_109_s62 (forall_cons p_109_s63 (forall_cons p_109_s64 (forall_cons p_109_s65 (forall_cons p_109_s66 (forall_cons p_109_s67 forall_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem p_110 : Imp 0xfffffffff 16 :=
  imp_lift (ws := [(0x3f000, 13, 1)]) (by decide +kernel) p_109

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => T.testBit (6 * u.val + v.val)) C) :=
  no_rep 15 p_110

end PEqualNP.Outside.V_meta_124160__k16_aux


namespace PEqualNP.Outside.V_meta_124160__k16.Wit
open PEqualNP.CircuitLowerBounds

def witC : Circuit :=
  ⟨[
      ⟨GateOp.or, [5, 3]⟩,
      ⟨GateOp.and, [11, 3]⟩,
      ⟨GateOp.or, [9, 4]⟩,
      ⟨GateOp.or, [7, 6]⟩,
      ⟨GateOp.and, [12, 15]⟩,
      ⟨GateOp.or, [13, 8]⟩,
      ⟨GateOp.or, [17, 1]⟩,
      ⟨GateOp.or, [14, 2]⟩,
      ⟨GateOp.or, [19, 18]⟩,
      ⟨GateOp.or, [19, 10]⟩,
      ⟨GateOp.and, [21, 18]⟩,
      ⟨GateOp.or, [22, 7]⟩,
      ⟨GateOp.or, [23, 3]⟩,
      ⟨GateOp.or, [24, 0]⟩,
      ⟨GateOp.and, [20, 25]⟩,
      ⟨GateOp.or, [16, 26]⟩
    ], 27⟩

lemma legal : PEqualNP.MetaComplexity.Monotone2 witC := by
  simp [PEqualNP.MetaComplexity.Monotone2, witC]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witC := by
  decide +kernel

end PEqualNP.Outside.V_meta_124160__k16.Wit

open PEqualNP.Outside.V_meta_124160__k16.Wit in
theorem PEqualNP.Outside.V_meta_124160__k16 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3334235788 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3334235788 (6 * i.val + j.val)) C →
  16 ≤ C.size)
    ) := by
  refine ⟨⟨witC, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hMono _hRB hRep
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124160__k16_aux.no_smaller ⟨C, hMono, Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt), hRep⟩
