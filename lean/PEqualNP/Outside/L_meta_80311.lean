import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80311
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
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
lemma Live.t_zero {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : t = 0 := by
  induction h with
  | stop => rfl
  | bi _ _ _ ih => exact ih
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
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
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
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
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    ∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1 := by
  intro k t S ⟨hl, _⟩ hc
  cases hl with
  | stop => simp at hc
  | @bi k0 t d a b U hab hal hl => exact ⟨k0, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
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
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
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
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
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
def NN : Nat := 467
def AA : Nat := 0x3ff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffe000000000
def HX : Nat := 0x40000200001000008000040000200001000008000040000200000000000000
def HY : Nat := 0x400801002004008010020040080100200400801002004008010020000000000000000000000000000000000000000000000000000000000000000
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
  Bool.rec (motive := fun _ => Bool) false (
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length) (Nat.beq (cov d l v) l)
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
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
def segsX : List (ℕ × ℕ) := [(36, 57), (57, 78), (78, 99), (99, 120), (120, 141), (141, 162), (162, 183), (183, 204), (204, 225), (225, 246)]
def segsY : List (ℕ × ℕ) := [(246, 257), (257, 268), (268, 279), (279, 290), (290, 301), (301, 312), (312, 323), (323, 334), (334, 345), (345, 356), (356, 367), (367, 378), (378, 389), (389, 400), (400, 411), (411, 422), (422, 433), (433, 444), (444, 455), (455, 466)]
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
  · rintro a S1 k0 t0 rfl ht _ _
    have := hm.1.t_zero; omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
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
      obtain ⟨w, hw, hs1⟩ := hm.1.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    unfold tst
    rw [hcov]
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
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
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
  have hp := pair_false hp d'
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
  have : Std.Symm (fun a c : L_meta_80311.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_80311.X → L_meta_80311.X → Bool) → List L_meta_80311.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, _⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  obtain ⟨k0, d, a, b, S1, rfl, hb, hl⟩ := first_move k' t S hm (by omega)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
    subst hxs
    refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
    · intro e
      have : a.s = c.s := congrArg L_meta_80311.X.s e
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
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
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
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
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
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_80311.X → L_meta_80311.X → Bool) → List L_meta_80311.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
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
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_80311.X.s e))
end sound
def rawP : List ℕ := [0x3ff7feffc0000e000070000380001c0000e000070000380001c0000e0000700000000000300600c0180300600c0180300600c0180300600c0180300600c018000000000000000000000000000000000000000003ffffdffffe00000003f, 0x7feffdff80000000000070000380001c0000e000070000380001c0000e0000700003800000000000c0180300600c0180300600c0180300600c0180300600c0180300600000000000000000000000000000000fffff7ffff80000000000000000fc0, 0x1ffbff0000000000000000000180000c00006000030000180000c00006000030000180000c00000000000700e01c0380700e01c0380700e01c0380700e01c0380700e01c03800000000000000007ffffbffffdffffe00000000000000000000000003f000, 0x1ffbff7feffc000000000000000000000001e0000f0000780003c0001e0000f0000780003c0001e0000f00000000000080100200400801002004008010020040080100200400801002004000000000000fffff0000000000000000000000000000000000000000fc0000, 0x1ffbff7feffc0000000000000000000000000000000001e0000f0000780003c0001e0000f0000780003c0001e0000f0000000000001002004008010020040080100200400801002004008010020040080000001ffffe00000000000000000000000000000000000000000003f000000, 0x1ffbff7feffc00000000000000000000000000000000000000000001e0000f0000780003c0001e0000f0000780003c0001e0000f000000000000020040080100200400801002004008010020040080100200400801003ffffc00000000000000000000000000000000000000000000000fc0000000, 0xffc00000000ffc00000000000003ff000001ff8000000002209011048088240441202209011048088240441202209011048000000000081102204408811022044088110220440881102204408811022044080000000000fffff00000000000000000000000000000001ffffe041041041, 0x7fe00000000000ffc00000000ffc00000000ffc042220211101088808444042220211101088808444042220211100000000021042084108210420841082104208410821042084108210420841083ffffc000000000000000000001ffffe000000000000000000000082082082, 0x104104104, 0x7fe000003ff000000000007fe001ff800000000000007fe000485042428212141090a08485042428212141090a084850424282000000000004008010020040080100200400801002004008010020040080100200000000000000000000000000000000000007ffff80000000000208208208, 0x3ff000001ff800000000003ff0000000000000000000000000000908004840024200121000908004840024200121000908004840000000000002a0540a81502a0540a81502a0540a81502a0540a81502a0540a8150000000000000000000003ffffc00000fffff000003ffffc00000410410410, 0x1ff80000000000000000001ff800000000000007fe000003ff0000010104880824404122020910104880824404122020910104880824000000000140280500a0140280500a0140280500a0140280500a0140280500a0000001ffffe000007ffff80000000000000000000000000000000820820820]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 36 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0x3ff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffe0a0172611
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
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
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
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 558
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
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
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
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
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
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
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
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
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_80311.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_80311.X.s e)) hpb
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
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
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
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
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
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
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
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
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
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 15 && (List.range L).all (fun t => mFull (selT M t))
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
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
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
    obtain ⟨hop, _⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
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

noncomputable section fastcore2

def putFast (m : Nat) (isOr : Bool) (s1 s2 x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  st (Bool.rec (motive := fun _ => Nat) (Nat.land s1 s2) (Nat.lor s1 s2) isOr) (fun s =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (st x (fun x1 => st y (fun y1 => st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))
        false (Nat.beq s m))
      false (Nat.beq s 0))

def midF0 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (isOr : Bool) (s1 s2 x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z' =>
      kids (child f g) e n z' a.c c.c a.s c.s true true (putFast m isOr s1 s2 x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def midF2 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (oa oc isOr : Bool) (s1 s2 x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z' =>
      kids (child f g) e n z' a.c c.c a.s c.s oa oc (putFast m isOr s1 s2 x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def pairF0And (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s _ u =>
    X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (midF0 f m g e n z v a c false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.beq (Nat.xor (Nat.land u' s) u') 0))
        (Nat.beq (Nat.xor (Nat.land u s') u) 0)) cx) ax

def pairF0Or (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false
          (midF0 f m g e n z v a c true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.beq (Nat.land u' q) 0))
        (Nat.beq (Nat.land u q') 0)) cx) ax

def pairF1And (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s _ u =>
    X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (midF2 f m g e n z v a c false true false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.beq (Nat.xor (Nat.land u' s) u') 0))
        (midF2 f m g e n z v a c true (Nat.beq (Nat.xor (Nat.land u' s) u') 0) false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.beq (Nat.xor (Nat.land u s') u) 0)) cx) ax

def pairF1Or (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (midF2 f m g e n z v a c false true true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.beq (Nat.land u' q) 0))
        (midF2 f m g e n z v a c true (Nat.beq (Nat.land u' q) 0) true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.beq (Nat.land u q') 0)) cx) ax

def pairF2And (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s _ u =>
    X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      midF2 f m g e n z v a c (Nat.beq (Nat.xor (Nat.land u s') u) 0) (Nat.beq (Nat.xor (Nat.land u' s) u') 0) false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b)) cx) ax

def pairF2Or (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      midF2 f m g e n z v a c (Nat.beq (Nat.land u q') 0) (Nat.beq (Nat.land u' q) 0) true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b)) cx) ax

def pairF0 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (pairF0Or f m g e n z v ax cx) true (pairF0And f m g e n z v ax cx)

def pairF1 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (pairF1Or f m g e n z v ax cx) true (pairF1And f m g e n z v ax cx)

def pairF2 (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (pairF2Or f m g e n z v ax cx) true (pairF2And f m g e n z v ax cx)

def pairSel (d1 : Nat) (hAnd hOr hBoth : X → X → Bool) : X → X → Bool :=
  Bool.rec (motive := fun _ => X → X → Bool)
    (Bool.rec (motive := fun _ => X → X → Bool) hBoth hOr (Nat.beq d1 1))
    hAnd (Nat.beq d1 0)

def nodeFast (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs n1 =>
    Bool.rec (motive := fun _ => Bool) (go (pairF0 f m g e n1 z v) xs)
      (Bool.rec (motive := fun _ => Bool) (go (pairF1 f m g e n1 z v) xs)
        (go (pairF2 f m g e n1 z v) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wst d l v) v) (Nat.pred n)

def nodeFastD (d1 : Nat) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs n1 =>
    Bool.rec (motive := fun _ => Bool)
      (go (pairSel d1 (pairF0And f m g e n1 z v) (pairF0Or f m g e n1 z v) (pairF0 f m g e n1 z v)) xs)
      (Bool.rec (motive := fun _ => Bool)
        (go (pairSel d1 (pairF1And f m g e n1 z v) (pairF1Or f m g e n1 z v) (pairF1 f m g e n1 z v)) xs)
        (go (pairSel d1 (pairF2And f m g e n1 z v) (pairF2Or f m g e n1 z v) (pairF2 f m g e n1 z v)) xs)
        (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wst d l v) v) (Nat.pred n)

def mv0Fast (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          nodeFast (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (nodeFast (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (nodeFast (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length

def look0Fast (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv0Fast ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel

def look10Fast (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
        (nodeFast (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel

def topC0Fast (l m g K H ph k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv0Fast (look0Fast l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeFast (look10Fast l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def startv0Fast (l m g B K t p H ph : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC0Fast l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def chk0Fast (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv0Fast l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

end fastcore2

lemma putFast_eq (m : ℕ) (isOr : Bool) (s1 s2 x y : ℕ) (v : List W) :
    putFast m isOr s1 s2 x y v = put m (Bool.rec (motive := fun _ => ℕ) (Nat.land s1 s2) (Nat.lor s1 s2) isOr) x y v := rfl

private lemma nbeq0 {x : ℕ} (hx : x ≠ 0) : Nat.beq x 0 = false := by
  cases h : Nat.beq x 0
  · rfl
  · exact False.elim (hx (Nat.eq_of_beq_eq_true h))

lemma beq_lor_zero (a b : ℕ) :
    Nat.beq (Nat.lor a b) 0 = Bool.rec (motive := fun _ => Bool) false (Nat.beq b 0) (Nat.beq a 0) := by
  rw [bR, no]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb; rfl
  · subst ha; simp [nbeq0 hb]
  · subst hb; simp [nbeq0 ha]
  · have hab : (a ||| b) ≠ 0 := by
      intro h; apply ha; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) h; simp at hi; simp [hi.1]
    simp [nbeq0 ha, nbeq0 hab]

lemma beq_mul_zero (a b : ℕ) :
    Nat.beq (Nat.mul a b) 0 = Bool.rec (motive := fun _ => Bool) (Nat.beq b 0) true (Nat.beq a 0) := by
  have hm : Nat.mul a b = a * b := rfl
  rw [hm, bR]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb; rfl
  · subst ha; simp
  · subst hb; simp [nbeq0 ha]
  · simp [nbeq0 ha, nbeq0 hb, nbeq0 (mul_ne_zero ha hb)]

lemma pairF0_eq (f : ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) :
    pairF0 f m g e n z v = pair (f0 (mid f m g e n z v)) := by
  funext ax cx
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  unfold pairF0 pairF0And pairF0Or pair f0 mid midF0
  simp only [beq_lor_zero, putFast_eq]
  cases Nat.beq (Nat.xor (Nat.land u s') u) 0 <;>
    cases Nat.beq (Nat.xor (Nat.land u' s) u') 0 <;>
    cases Nat.beq (Nat.land u q') 0 <;>
    cases Nat.beq (Nat.land u' q) 0 <;> rfl

lemma pairF1_eq (f : ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) :
    pairF1 f m g e n z v = pair (f1 (mid f m g e n z v)) := by
  funext ax cx
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  unfold pairF1 pairF1And pairF1Or pair f1 mid midF2
  simp only [beq_mul_zero, putFast_eq]
  cases Nat.beq (Nat.xor (Nat.land u s') u) 0 <;>
    cases Nat.beq (Nat.xor (Nat.land u' s) u') 0 <;>
    cases Nat.beq (Nat.land u q') 0 <;>
    cases Nat.beq (Nat.land u' q) 0 <;> rfl

lemma pairF2_eq (f : ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) :
    pairF2 f m g e n z v = pair (f2 (mid f m g e n z v)) := by
  funext ax cx
  cases ax with | mk a s q u =>
  cases cx with | mk c s' q' u' =>
  unfold pairF2 pairF2And pairF2Or pair f2 mid midF2
  simp only [putFast_eq]

lemma nodeFast_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeFast f d l m g e n z v go = node f d l m g e n z v go := by
  unfold nodeFast node
  dsimp only
  rw [pairF0_eq, pairF1_eq, pairF2_eq]

lemma mv0Fast_eq (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    mv0Fast F l m g k t z v y = mv F l m g k t z v y := by
  unfold mv0Fast mv
  simp only [nodeFast_eq]

private lemma look0Fast_succ (l m g fuel k t z : ℕ) (v : List W) :
    look0Fast l m g (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv0Fast (look0Fast l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) := rfl

private lemma look0_succ (l m g fuel k t z : ℕ) (v : List W) :
    look l m g (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) := rfl

lemma look0Fast_eq (l m g fuel : ℕ) : look0Fast l m g fuel = look l m g fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k t z v
    rw [look0Fast_succ, look0_succ]
    have hfn : (fun y => mv0Fast (look0Fast l m g fuel) l m g k t z v y) =
        (fun y => mv (look l m g fuel) l m g k t z v y) := by
      funext y; rw [ih, mv0Fast_eq]
    rw [hfn]

private lemma look10Fast_succ (l m g K fuel k t z : ℕ) (v : List W) :
    look10Fast l m g K (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
          (nodeFast (look10Fast l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) := rfl

private lemma look10_succ (l m g K fuel k t z : ℕ) (v : List W) :
    look1 l m g K (fuel + 1) k t z v =
      Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
          (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) := rfl

lemma look10Fast_eq (l m g K fuel : ℕ) : look10Fast l m g K fuel = look1 l m g K fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext k t z v
    rw [look10Fast_succ, look10_succ]
    have hfn : (fun y => Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
          (nodeFast (look10Fast l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)) =
        (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
          (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS)) := by
      funext y; rw [ih, look0Fast_eq, mv0Fast_eq, nodeFast_eq]
    rw [hfn]

lemma chk0Fast_eq (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chk0Fast E Q Z K t H ph = chk E Q Z K t H ph := by
  unfold chk0Fast chk startv0Fast startv topC0Fast topC
  simp only [mv0Fast_eq, look0Fast_eq, look10Fast_eq, nodeFast_eq]

private lemma scan_or_false {p1 p2 : X → Bool} {xs : List X}
    (h1 : scan p1 xs = false) (h2 : scan p2 xs = false) :
    scan (fun x => Bool.rec (motive := fun _ => Bool) (p2 x) true (p1 x)) xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (scan p1 xs) true (p1 x) = false at h1
    change Bool.rec (motive := fun _ => Bool) (scan p2 xs) true (p2 x) = false at h2
    change Bool.rec (motive := fun _ => Bool) (scan _ xs) true (Bool.rec (motive := fun _ => Bool) (p2 x) true (p1 x)) = false
    cases hp1 : p1 x <;> rw [hp1] at h1
    · cases hp2 : p2 x <;> rw [hp2] at h2
      · exact ih h1 h2
      · simp at h2
    · simp at h1

private lemma pairsC_or_false {H : ℕ} {h1 h2 : X → X → Bool} {xs : List X}
    (p1 : pairsC H h1 xs = false) (p2 : pairsC H h2 xs = false) :
    pairsC H (fun a c => Bool.rec (motive := fun _ => Bool) (h2 a c) true (h1 a c)) xs = false := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    change Bool.rec (motive := fun _ => Bool) (pairsC H h1 r) true (scan _ r) = false at p1
    change Bool.rec (motive := fun _ => Bool) (pairsC H h2 r) true (scan _ r) = false at p2
    change Bool.rec (motive := fun _ => Bool) (pairsC H _ r) true (scan _ r) = false
    cases hs1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h1 a x) (hb H (Nat.add a.s x.s))) r <;> rw [hs1] at p1
    · cases hs2 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h2 a x) (hb H (Nat.add a.s x.s))) r <;> rw [hs2] at p2
      · have hsc : (fun x => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (h2 a x) true (h1 a x)) (hb H (Nat.add a.s x.s))) =
            (fun x => Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (h2 a x) (hb H (Nat.add a.s x.s))) true
              (Bool.rec (motive := fun _ => Bool) false (h1 a x) (hb H (Nat.add a.s x.s)))) := by
          funext x; cases hb H (Nat.add a.s x.s) <;> cases h1 a x <;> cases h2 a x <;> rfl
        rw [hsc, scan_or_false hs1 hs2, ih p1 p2]
      · simp at p2
    · simp at p1

structure CtxD where
  l : ℕ
  m : ℕ
  g : ℕ
  B : ℕ
  p : ℕ
  v : List W

def wBeq (x y : W) : Bool :=
  Nat.beq x.s y.s && Nat.beq x.a y.a && Nat.beq x.b y.b && Nat.beq x.c y.c && Nat.beq x.r y.r

private lemma wBeq_eq {x y : W} (h : wBeq x y = true) : x = y := by
  cases x; cases y
  simp only [wBeq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def listWBeq : List W → List W → Bool
  | [], [] => true
  | x :: xs, y :: ys => wBeq x y && listWBeq xs ys
  | _, _ => false

private lemma listWBeq_eq : ∀ {xs ys : List W}, listWBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listWBeq, Bool.and_eq_true] at h
    rw [wBeq_eq h.1, listWBeq_eq h.2]

def ctxBeq (a b : CtxD) : Bool :=
  Nat.beq a.l b.l && Nat.beq a.m b.m && Nat.beq a.g b.g && Nat.beq a.B b.B && Nat.beq a.p b.p && listWBeq a.v b.v

lemma ctxBeq_eq {a b : CtxD} (h : ctxBeq a b = true) : a = b := by
  cases a; cases b
  simp only [ctxBeq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hv⟩
  rw [listWBeq_eq hv]

def mkCtxD0 (E Q : List (ℕ × ℕ)) (Z K : ℕ) : CtxD :=
  ⟨lz Z, mz Z, pL (Q.map fun _ => 16), pL (Q.map fun e => 16 + (K - e.2)), pwr E Z, avl (PZ Q) (mz Z) (rawL E)⟩

noncomputable def chk0FastD (d : CtxD) (K t H ph : ℕ) : Bool :=
  anySub (pos t) d.l d.v 0 (fun r => startv0Fast d.l d.m d.g d.B K t d.p H ph r)

lemma chk0_of_chk0FastD {d : CtxD} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hd : ctxBeq d (mkCtxD0 E Q Z K) = true) (h : chk0FastD d K t H ph = false) :
    chk E Q Z K t H ph = false := by
  rw [← chk0Fast_eq]
  rw [ctxBeq_eq hd] at h
  unfold chk0FastD mkCtxD0 at h
  unfold chk0Fast
  simpa only [frc_eq, st_eq] using h


noncomputable section ordcore

def pairLeSym (a c maxA maxC : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (Nat.ble a maxC) (Nat.beq c maxA))
        true (Nat.ble (Nat.succ c) maxA))
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (Nat.ble c maxC) (Nat.beq a maxA))
        true (Nat.ble (Nat.succ a) maxA))
      (Nat.ble c a))
    true (Nat.beq maxA 0)

def pairsSOrd (B maxA maxC : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  pairs (fun a c => Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (h a c) (pairLeSym a.s c.s maxA maxC))
    (L_meta_80311.hb B (Nat.add a.s c.s))) (fs xs)

def midF0K (f : Nat → Nat → Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (isOr : Bool) (s1 s2 x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z' =>
      kids (child (f a.s c.s) g) e n z' a.c c.c a.s c.s true true (putFast m isOr s1 s2 x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def midF2K (f : Nat → Nat → Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (oa oc isOr : Bool) (s1 s2 x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z' =>
      kids (child (f a.s c.s) g) e n z' a.c c.c a.s c.s oa oc (putFast m isOr s1 s2 x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

def pairF0K (f : Nat → Nat → Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (midF0K f m g e n z v a c true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.beq (Nat.land u' q) 0)) (Nat.beq (Nat.land u q') 0)) cx) ax)
    true
    (X.rec (motive := fun _ => Bool) (fun a s _ u => X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (midF0K f m g e n z v a c false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.beq (Nat.xor (Nat.land u' s) u') 0)) (Nat.beq (Nat.xor (Nat.land u s') u) 0)) cx) ax)

def pairF1K (f : Nat → Nat → Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (midF2K f m g e n z v a c false true true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
          (Nat.beq (Nat.land u' q) 0))
        (midF2K f m g e n z v a c true (Nat.beq (Nat.land u' q) 0) true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.beq (Nat.land u q') 0)) cx) ax)
    true
    (X.rec (motive := fun _ => Bool) (fun a s _ u => X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (midF2K f m g e n z v a c false true false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
          (Nat.beq (Nat.xor (Nat.land u' s) u') 0))
        (midF2K f m g e n z v a c true (Nat.beq (Nat.xor (Nat.land u' s) u') 0) false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.beq (Nat.xor (Nat.land u s') u) 0)) cx) ax)

def pairF2K (f : Nat → Nat → Nat → List W → Bool) (m g e n z : Nat) (v : List W) (ax cx : X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      midF2K f m g e n z v a c (Nat.beq (Nat.land u q') 0) (Nat.beq (Nat.land u' q) 0)
        true s s' (Nat.land a.a c.a) (Nat.lor a.b c.b)) cx) ax)
    true
    (X.rec (motive := fun _ => Bool) (fun a s _ u => X.rec (motive := fun _ => Bool) (fun c s' _ u' =>
      midF2K f m g e n z v a c (Nat.beq (Nat.xor (Nat.land u s') u) 0) (Nat.beq (Nat.xor (Nat.land u' s) u') 0)
        false s s' (Nat.lor a.a c.a) (Nat.land a.b c.b)) cx) ax)

def nodeFastK (f : Nat → Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs n1 =>
    Bool.rec (motive := fun _ => Bool) (go (pairF0K f m g e n1 z v) xs)
      (Bool.rec (motive := fun _ => Bool) (go (pairF1K f m g e n1 z v) xs)
        (go (pairF2K f m g e n1 z v) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wst d l v) v) (Nat.pred n)

def hiOf (a c : Nat) : Nat := Bool.rec (motive := fun _ => Nat) c a (Nat.ble c a)
def loOf (a c : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a c (Nat.ble c a)

def look10Ord (l m g K B : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ _ => true)
    (fun _ ih k t maxA maxC z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
        (nodeFastK (fun a c => ih (Nat.sub k 1) t (hiOf a c) (loOf a c)) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (pairsSOrd B maxA maxC)))) true (Nat.ble v.length 1)) fuel

def topC0Ord (l m g K H B ph k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv0Fast (look0Fast l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeFastK (fun _ _ => look10Ord l m g K B K (Nat.sub k 1) t 0 0) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def startv0Ord (l m g B K t p H B_allow ph : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC0Ord l m g K H B_allow ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def chk0OrdD (d : CtxD) (K t H B_allow ph : Nat) : Bool :=
  anySub (pos t) d.l d.v 0 (fun r => startv0Ord d.l d.m d.g d.B K t d.p H B_allow ph r)

end ordcore

inductive LiveCap (R : ℕ → ℕ) (cap : ℕ → ℕ → Prop) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveCap R cap m T 0 0 {T}
  | bi {k t d a b U} : a ≠ b → (R a ≠ 0 → R b ≠ 0 → cap a b) →
      LiveCap R cap m T k t (insert (op d a b) U) →
      LiveCap R cap m T (k + 1) t (insert a (insert b U))

lemma LiveCap.toLive {R : ℕ → ℕ} {cap : ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ}
    (h : LiveCap R cap m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih

lemma LiveCap.ofLive {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (h : Live Z0 m T k t S) : LiveCap R (fun _ _ => True) m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (fun _ _ => trivial) ih

lemma LiveCap.monoR {R : ℕ → ℕ} {c1 c2 : ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ}
    (hm : ∀ a b, a ≠ b → R a ≠ 0 → R b ≠ 0 → c1 a b → c2 a b) (h : LiveCap R c1 m T k t S) : LiveCap R c2 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hc _ ih => exact .bi hab (fun ha hb => hm _ _ hab ha hb (hc ha hb)) ih

lemma LiveCap.mono {R : ℕ → ℕ} {c1 c2 : ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ}
    (hm : ∀ a b, c1 a b → c2 a b) (h : LiveCap R c1 m T k t S) : LiveCap R c2 m T k t S :=
  h.monoR fun a b _ _ _ => hm a b

lemma LiveCap.ofLiveR {R : ℕ → ℕ} {cap : ℕ → ℕ → Prop} {m T k t : ℕ} {S : Finset ℕ}
    (hR : ∀ d a b, Al R d a b → R a = 0 ∨ R b = 0)
    (h : Live R m T k t S) : LiveCap R cap m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih =>
    refine .bi hab (fun ha hb => ?_) ih
    rcases hR _ _ _ hal with h0 | h0
    · exact absurd h0 ha
    · exact absurd h0 hb

lemma front_max {R : ℕ → ℕ} {cap : ℕ → ℕ → Prop} {key : ℕ → ℕ → ℕ} {m T : ℕ}
    (hR1 : ∀ d a b, Al R d a b → R a = 0 ∨ R b = 0)
    (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    {k t : ℕ} {S : Finset ℕ} (hl : LiveCap R cap m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ cap a b ∧
      Bi Z0 d a b S S1 ∧
      LiveCap R (fun x y => cap x y ∧ key x y ≤ key a b) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @bi k t d0 a b U hab hc0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toLive.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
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
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · rcases ih hm' with hlR | ⟨k0, d, x, y, S1, rfl, hx, hy, hcap, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hc0 hW.1 hW.2, hb0, LiveCap.ofLiveR hR1 hlR⟩
      · by_cases hle : key x y ≤ key a b
        · have hl_cap : LiveCap R (fun u v => cap u v ∧ key u v ≤ key a b) m T (k0 + 1) t (insert (op d0 a b) U) := by
            rw [e1]
            exact .bi hxy (fun _ _ => ⟨hcap, hle⟩) (hl1.mono fun u v h => ⟨h.1, le_trans h.2 hle⟩)
          exact Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hc0 hW.1 hW.2, hb0, hl_cap⟩
        · set o := op d0 a b with ho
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
          refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hcap,
            ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
          · rw [eU]; ext z; simp only [Finset.mem_insert]
            constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
          · ext z; simp only [Finset.mem_insert]
            constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
          · refine .bi (d := d0) hab (fun ha' hb' => ⟨hc0 ha' hb', by omega⟩) ?_
            have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
              rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
            rw [this]; exact hl1
    · have hal : Al R d0 a b := hR2 _ _ _ (by by_contra hc; push Not at hc; exact hW hc)
      rcases ih hm' with hlR | ⟨k0, d, x, y, S1, rfl, hx, hy, hcap, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact Or.inl (.bi hab hal hlR)
      · set o := op d0 a b with ho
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
        refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hcap,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi (d := d0) hab (fun ha' hb' => absurd ⟨ha', hb'⟩ hW) ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1

lemma RZ_R1 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, Al (RZ E Z) d a b → RZ E Z a = 0 ∨ RZ E Z b = 0 := by
  intro d a b hal
  simp only [Al, RZ] at hal ⊢
  by_cases ha : a ∈ WZ E Z <;> by_cases hb : b ∈ WZ E Z <;> cases d <;> simp_all

def lexKey (a c : ℕ) : ℕ :=
  if c ≤ a then a * 2 ^ (2 * NN) + c else c * 2 ^ (2 * NN) + a

lemma hiOf_eq (a c : ℕ) : hiOf a c = if c ≤ a then a else c := by
  unfold hiOf; cases h : Nat.ble c a
  · have : ¬ c ≤ a := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; simp at h
    simp [this]
  · simp [Nat.le_of_ble_eq_true h]

lemma loOf_eq (a c : ℕ) : loOf a c = if c ≤ a then c else a := by
  unfold loOf; cases h : Nat.ble c a
  · have : ¬ c ≤ a := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; simp at h
    simp [this]
  · simp [Nat.le_of_ble_eq_true h]

lemma hiOf_comm (a c : ℕ) : hiOf a c = hiOf c a := by
  rw [hiOf_eq, hiOf_eq]; split_ifs <;> omega

lemma loOf_comm (a c : ℕ) : loOf a c = loOf c a := by
  rw [loOf_eq, loOf_eq]; split_ifs <;> omega

lemma lo_le_hi (a c : ℕ) : loOf a c ≤ hiOf a c := by
  rw [hiOf_eq, loOf_eq]; split_ifs <;> omega

lemma lexKey_eq_hi_lo (a c : ℕ) : lexKey a c = hiOf a c * 2 ^ (2 * NN) + loOf a c := by
  unfold lexKey; rw [hiOf_eq, loOf_eq]; split_ifs <;> rfl

lemma pairLeSym_of_lex {a c maxA maxC : ℕ}
    (ha : a < 2 ^ (2 * NN)) (hc : c < 2 ^ (2 * NN))
    (h : maxA = 0 ∨ (maxC ≤ maxA ∧ lexKey a c ≤ maxA * 2 ^ (2 * NN) + maxC)) :
    pairLeSym a c maxA maxC = true := by
  rcases h with rfl | ⟨hmc, hle⟩
  · rfl
  · unfold pairLeSym
    cases h0 : Nat.beq maxA 0
    · dsimp only
      unfold lexKey at hle
      cases hca : Nat.ble c a
      · have hnc : ¬ c ≤ a := fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hca; simp at hca
        simp only [hnc, if_false] at hle
        dsimp only
        cases hlt : Nat.ble (Nat.succ c) maxA
        · dsimp only
          have hge : maxA ≤ c := by by_contra h1; rw [Nat.ble_eq_true_of_le (by omega)] at hlt; simp at hlt
          have hcm : c = maxA := by
            by_contra hne
            have h1 : maxA + 1 ≤ c := by omega
            have h2 : (maxA + 1) * 2 ^ (2 * NN) ≤ c * 2 ^ (2 * NN) := Nat.mul_le_mul_right _ h1
            have : maxC < 2 ^ (2 * NN) := by omega
            have : (maxA + 1) * 2 ^ (2 * NN) = maxA * 2 ^ (2 * NN) + 2 ^ (2 * NN) := by ring
            omega
          subst hcm
          rw [Nat.beq_refl]; dsimp only
          exact Nat.ble_eq_true_of_le (by omega)
        · rfl
      · have hca' : c ≤ a := Nat.le_of_ble_eq_true hca
        simp only [hca', if_true] at hle
        dsimp only
        cases hlt : Nat.ble (Nat.succ a) maxA
        · dsimp only
          have hge : maxA ≤ a := by by_contra h1; rw [Nat.ble_eq_true_of_le (by omega)] at hlt; simp at hlt
          have ham : a = maxA := by
            by_contra hne
            have h1 : maxA + 1 ≤ a := by omega
            have h2 : (maxA + 1) * 2 ^ (2 * NN) ≤ a * 2 ^ (2 * NN) := Nat.mul_le_mul_right _ h1
            have : maxC < 2 ^ (2 * NN) := by omega
            have : (maxA + 1) * 2 ^ (2 * NN) = maxA * 2 ^ (2 * NN) + 2 ^ (2 * NN) := by ring
            omega
          subst ham
          rw [Nat.beq_refl]; dsimp only
          exact Nat.ble_eq_true_of_le (by omega)
        · rfl
    · rfl

lemma pairF0K_eq (f : ℕ → ℕ → ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) (ax cx : X) :
    pairF0K f m g e n z v ax cx = pairF0 (f ax.w.s cx.w.s) m g e n z v ax cx := by
  cases ax; cases cx; rfl

lemma pairF1K_eq (f : ℕ → ℕ → ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) (ax cx : X) :
    pairF1K f m g e n z v ax cx = pairF1 (f ax.w.s cx.w.s) m g e n z v ax cx := by
  cases ax; cases cx; rfl

lemma pairF2K_eq (f : ℕ → ℕ → ℕ → List W → Bool) (m g e n z : ℕ) (v : List W) (ax cx : X) :
    pairF2K f m g e n z v ax cx = pairF2 (f ax.w.s cx.w.s) m g e n z v ax cx := by
  cases ax; cases cx; rfl

lemma mkX_eq_map (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w t ih => exact congrArg (List.cons _) ih

lemma nodeFastK_to_node {f : ℕ → ℕ → ℕ → List W → Bool} (hfsym : ∀ x y, f x y = f y x)
    {d : Bool} {l m g e n z : ℕ} {v : List W} {a c : W}
    {go : (X → X → Bool) → List X → Bool}
    (hgo : ∀ h, go h (v.map (mkx d l (wst d l v))) = false →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨
      h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeFastK f d l m g e n z v go = false) :
    node (f a.s c.s) d l m g e n z v (fun h _ => h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)) = false ∨
    node (f a.s c.s) d l m g e n z v (fun h _ => h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)) = false := by
  rw [← nodeFast_eq, ← nodeFast_eq]
  unfold nodeFastK at hp; unfold nodeFast
  rw [mkX_eq_map] at hp ⊢
  dsimp only at hp ⊢
  cases hb1 : Nat.ble n e <;> rw [hb1] at hp
  · rcases hgo _ hp with h | h
    · left; simpa [pairF0K_eq, mkx] using h
    · right; simpa [pairF0K_eq, mkx, hfsym c.s a.s] using h
  · cases hb2 : Nat.ble (Nat.succ n) e <;> rw [hb2] at hp
    · rcases hgo _ hp with h | h
      · left; simpa [pairF1K_eq, mkx] using h
      · right; simpa [pairF1K_eq, mkx, hfsym c.s a.s] using h
    · rcases hgo _ hp with h | h
      · left; simpa [pairF2K_eq, mkx] using h
      · right; simpa [pairF2K_eq, mkx, hfsym c.s a.s] using h

lemma nodeFastK_bi {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
    {f : ℕ → ℕ → ℕ → List W → Bool} (hfsym : ∀ x y, f x y = f y x)
    {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_80311.X → L_meta_80311.X → Bool) → List L_meta_80311.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h, go h (v.map (mkx d l (wst d l v))) = false →
      ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨
      h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeFastK f d l m g e n z v go = false) :
    ∃ z' r, f x y z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨wc, hwc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases nodeFastK_to_node hfsym (fun h hh => hgo h hh wa wc hwa hwc rfl rfl) hp with h1 | h1
  · exact node_bi X hs hm hk hd hn hSe hb hl (fun _ _ hh a c ha hc hax hcy _ => by
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwc hcy]; exact Or.inl hh) h1
  · exact node_bi X hs hm hk hd hn hSe hb hl (fun _ _ hh a c ha hc hax hcy _ => by
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwc hcy]; exact Or.inr hh) h1

lemma pairsSOrd_any {B maxA maxC : ℕ} {h : X → X → Bool} {xs : List X}
    (hp : pairsSOrd B maxA maxC h xs = false) {a c : X}
    (ha : a ∈ fs xs) (hc : c ∈ fs xs) (hne : a ≠ c)
    (hB : L_meta_80311.hb B (a.s + c.s) = true) (hL : pairLeSym a.s c.s maxA maxC = true) :
    h a c = false ∨ h c a = false := by
  rcases pairs_any hp ha hc hne with h1 | h1
  · left
    change Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (h a c) (pairLeSym a.s c.s maxA maxC))
      (L_meta_80311.hb B (Nat.add a.s c.s)) = false at h1
    have hB' : L_meta_80311.hb B (Nat.add a.s c.s) = true := hB
    rw [hB', hL] at h1; exact h1
  · right
    change Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (h c a) (pairLeSym c.s a.s maxA maxC))
      (L_meta_80311.hb B (Nat.add c.s a.s)) = false at h1
    have hB' : L_meta_80311.hb B (Nat.add c.s a.s) = true := by change L_meta_80311.hb B (c.s + a.s) = true; rw [Nat.add_comm]; exact hB
    have hL' : pairLeSym c.s a.s maxA maxC = true := by
      unfold pairLeSym at hL ⊢
      cases h0 : Nat.beq maxA 0
      · rw [h0] at hL; dsimp only at hL ⊢
        cases h1' : Nat.ble a.s c.s <;> cases h2' : Nat.ble c.s a.s
        · have : ¬ a.s ≤ c.s := fun q => by rw [Nat.ble_eq_true_of_le q] at h1'; simp at h1'
          have : ¬ c.s ≤ a.s := fun q => by rw [Nat.ble_eq_true_of_le q] at h2'; simp at h2'
          omega
        · rw [h2'] at hL; exact hL
        · rw [h2'] at hL; exact hL
        · have e : a.s = c.s := le_antisymm (Nat.le_of_ble_eq_true h1') (Nat.le_of_ble_eq_true h2')
          rw [h2'] at hL; dsimp only at hL; rw [e] at hL ⊢; exact hL
      · rfl
    rw [hB', hL'] at h1; exact h1

lemma look10Ord_sound {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
    {R : ℕ → ℕ} (hR : RR R) (hR1 : ∀ d a b, Al R d a b → R a = 0 ∨ R b = 0)
    (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    (hRlt : ∀ x, R x ≠ 0 → x < 2 ^ (2 * NN)) {K B : ℕ} :
    ∀ (fuel k t maxA maxC z : ℕ) (v : List W) (S : Finset ℕ),
      look10Ord l m g K B fuel k t maxA maxC z v = false →
      StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k,
      LiveCap R (fun a c => L_meta_80311.hb B (a + c) = true ∧ (maxA = 0 ∨ (maxC ≤ maxA ∧ lexKey a c ≤ maxA * 2 ^ (2 * NN) + maxC))) m T k' t S →
      (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t maxA maxC z v S h; simp [look10Ord] at h
  | succ fuel ih =>
    intro k t maxA maxC z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv0Fast (look0Fast l m g K) l m g k t z v y) true
        (nodeFastK (fun a c => look10Ord l m g K B fuel (k - 1) t (hiOf a c) (loOf a c)) (pos t) l m g (k - t - y) v.length z v (pairsSOrd B maxA maxC)))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toLive, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      rw [mv0Fast_eq, look0Fast_eq] at hy2
      rcases front_max (key := lexKey) hR1 hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', ⟨hB_ab, hL_ab⟩, hb, hl1⟩
      · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen hy2 k' hk ⟨hlR, hmin.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
      · obtain ⟨k1, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hsub : k1 + 1 - 1 = k1 := by omega
        rw [hsub] at hy1
        have hfsym : ∀ x y, look10Ord l m g K B fuel k1 t (hiOf x y) (loOf x y) = look10Ord l m g K B fuel k1 t (hiOf y x) (loOf y x) := by
          intro x y; rw [hiOf_comm, loOf_comm]
        obtain ⟨z', r, hf, hst, hmem⟩ := nodeFastK_bi X hfsym hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb hl1.toLive hyk) hb hl1.toLive (fun hh hgo wa wc hwa hwc hwx hwy => by
          subst hwx; subst hwy
          exact pairsSOrd_any hgo (fs_mem (List.mem_map_of_mem hwa) (by change wa.r ≠ 0; rw [hcod wa hwa]; exact ha))
            (fs_mem (List.mem_map_of_mem hwc) (by change wc.r ≠ 0; rw [hcod wc hwc]; exact hb'))
            (fun e => hb.1 (congrArg L_meta_80311.X.s e)) hB_ab
            (pairLeSym_of_lex (hRlt _ ha) (hRlt _ hb') hL_ab)) hy1
        have hfr : R (op d a b) = 0 := by
          by_contra hne
          refine hmW k0 (by omega) (hl1.toLive.sol.mono le_rfl fun x hx => ?_)
          have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inl (Or.inl hne)
          · exact Or.inl (Or.inr hx')
        refine ih k1 t (hiOf a b) (loOf a b) z' r S1 hf hst (fun w hw => ?_) k0 (by omega)
          (hl1.mono fun x y hxy => ⟨hxy.1.1, Or.inr ⟨lo_le_hi a b, by rw [← lexKey_eq_hi_lo]; exact hxy.2⟩⟩) ?_
        · rcases hmem w hw with ⟨e1, e2⟩ | h
          · rw [e1, e2, hfr]
          · exact hcod w h
        · intro q hq hs'
          refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
          rintro x ((hx | hx) | hx)
          · exact Or.inr (Or.inl (Or.inl hx))
          · have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
            rcases hx' with rfl | hx'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inr hx'))
          · exact Or.inr (Or.inr hx)

lemma hb_FF (x : ℕ) : L_meta_80311.hb FF x = true := by
  have hlt : x % MM < MM := Nat.mod_lt x (by decide)
  have ht : (2 ^ MM - 1).testBit (x % MM) = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
  have h1 : (2 ^ MM - 1) >>> (x % MM) &&& 1 = 1 := by
    simpa [Nat.testBit, Nat.and_one_is_mod] using ht
  change Nat.beq (((2 ^ MM - 1) >>> (x % MM)) &&& 1) 1 = true
  rw [h1]; rfl


def projectedWires (E : List (ℕ × ℕ)) (Z : ℕ) : List ℕ :=
  (rawL E).map (fun w => w &&& mz Z)

lemma wires_ok {E : List (ℕ × ℕ)} {Z x : ℕ} : x ∈ projectedWires E Z ↔ x ∈ WZ E Z := by
  simp only [projectedWires, WZ, List.mem_map, Set.mem_setOf_eq]
  exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩

def pairHit0 (H a b : ℕ) : Bool := hb H ((a + b) % MM)

def pairScore0 (a b : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: rest => if pairHit0 t.1 a b then 0 else pairScore0 a b rest + 1

def mFullOrd (W : List ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool :=
  M.any (fun t => Nat.beq t.2.2 1) &&
  W.all (fun a => W.all (fun b => Nat.beq a b ||
    (let sc := pairScore0 a b M
     Nat.ble (Nat.succ sc) M.length &&
     (List.range M.length).all (fun i =>
       Nat.ble (Nat.succ i) sc ||
       hb (M.getD i (0, 0, 0)).2.1 ((a + b) % MM)))))

lemma mFullOrd_full (W : List ℕ) : mFullOrd W [(FF, FF, 1)] = true := by
  simp [mFullOrd, pairScore0, pairHit0, hb_FF]

private lemma pairScore0_lt {a b : ℕ} :
    ∀ {M : List (ℕ × ℕ × ℕ)}, pairScore0 a b M < M.length →
      pairHit0 (M.getD (pairScore0 a b M) (0, 0, 0)).1 a b = true
  | [], h => by simp at h
  | t :: rest, h => by
    unfold pairScore0 at h ⊢
    split_ifs at h ⊢ with ht
    · simpa using ht
    · simp only [List.length_cons] at h
      exact pairScore0_lt (Nat.lt_of_succ_lt_succ h)

private lemma getD_mem_of_lt {α : Type} (d : α) : ∀ {L : List α} {i : ℕ}, i < L.length → L.getD i d ∈ L
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp
  | x :: xs, i + 1, h => by
    simp only [List.length_cons] at h
    exact List.mem_cons_of_mem _ (getD_mem_of_lt d (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imp_of_ord {Q : List (ℕ × ℕ)} {Z L : ℕ} {d_ctx : CtxD}
    (hd : ctxBeq d_ctx (mkCtxD0 [] Q Z (L - 1)) = true)
    (hmz : mz Z < 2 ^ (2 * NN))
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp [] e.1 e.2)
    (M : List (ℕ × ℕ × ℕ)) (hMf : mFullOrd (projectedWires [] Z) M = true)
    (hchk : ∀ p ∈ M, chk0OrdD d_ctx (L - 1) 0 p.1 p.2.1 p.2.2 = false) : Imp [] Z L := by
  rw [ctxBeq_eq hd] at hchk
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0', hp1'⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have ht0 : t = 0 := hl.t_zero
  subst ht0
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := fun j hj => Nat.find_min hex (by omega)
  have hmS : Min Z0 (mz Z) (tz Z) k 0 S := ⟨hl, fun q' hq' hs => lower q' hq' (hs.mono le_rfl hCS)⟩
  have hbd0 : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h00, h10⟩ := hmS.proper hT (nb hp0') (nb hp1') hbd0
  have hSW : (S : Set ℕ) ⊆ WZ [] Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h00
      · exact absurd hx h10
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he; obtain ⟨⟨a, b⟩, c⟩ := hp2 e he; exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hRlt : ∀ x, RZ [] Z x ≠ 0 → x < 2 ^ (2 * NN) := by
    intro x hx
    have hxW : x ∈ WZ [] Z := by rw [RZ] at hx; split_ifs at hx with h <;> [exact h; exact absurd rfl hx]
    obtain ⟨w, _, rfl⟩ := hxW
    exact lt_of_le_of_lt Nat.and_le_right hmz
  simp only [mFullOrd, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hMf
  obtain ⟨⟨p0, hp0, hp1⟩, hM1⟩ := hMf
  have hmWS : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | RZ [] Z x ≠ 0} ∪ (S : Set ℕ))) := by
    intro q hq hs; rw [RZ_set] at hs
    refine lower q hq (hs.mono le_rfl ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inl (hSW hx)
    · exact Or.inr hx
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1; rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by rw [List.Nodup, List.pairwise_map]; exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx; obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h00 (e ▸ hx)) (fun e => h10 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z); rw [RZ, ite_eq_left this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := fun w hw => by obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj; rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj; have h3 := hproj _ e2; rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hmS (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]; intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos 0) (lz Z) v).testBit i = true := by
    intro i hli; right; rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs1]; rfl⟩
  have hsz := hmS.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) 0) = true := Nat.ble_eq_true_of_le (by change v.length ≤ L - 1 + 1 - 0; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC0Ord (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2.1 p.2.2 (L - 1) 0 (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM; have h2 := hchk p hpM
    unfold chk0OrdD mkCtxD0 at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv0Ord, hhas, hble] at h3
    exact child_sound X (fun h => rfl) hst hmS (by omega) h3
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' 0) (lz Z) (L - 1 + 1 - 0) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv0Fast (look0Fast (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1)) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) 0 (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v y) (Nat.beq p.2.2 1)) true
      (nodeFastK (fun _ _ => look10Ord (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.2.1 (L - 1) (L - 1 - 1) 0 0 0) (pos' 0) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1 - 0 - y) v.length (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hpM; have h := all p hpM
    change (Bool.rec (motive := fun _ => Bool) (tst (pos 0) _ _ v _) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0' : Nat.ble v.length 1 with
    | true => rw [h0'] at h; simp at h
    | false =>
      rw [h0', Bool.cond_false] at h
      refine ⟨?_, h⟩; by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0'; simp at h0'
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hst hmS (by omega)
  have un2 := fun p hpM => (hFy _).symm.trans (un p hpM).2
  have hmv : mv (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1)) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) 0 (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v y = false := by
    have := (or_false' X (un2 p0 hp0)).2; rw [bR, hp1, Bool.cond_true, mv0Fast_eq, look0Fast_eq] at this; exact this
  rcases front_max (key := fun x y => pairScore0 x y M) (RZ_R1 [] Z) (RZ_R2 [] Z) (LiveCap.ofLive hl) hmWS with hlR | ⟨k0, d, a, b, S1, hk0, ha, hb', _, hb, hl1⟩
  · exact mv_sound X (RZ_R [] Z) (look_sound X (RZ_R [] Z) (L - 1)) hst (fun w hw => Or.inr (hcod w hw)) (un p0 hp0).1 hmv k (by omega) ⟨hlR, hmS.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · have haW : a ∈ projectedWires [] Z := wires_ok.mpr (hSW hb.sub.1)
    have hbW : b ∈ projectedWires [] Z := wires_ok.mpr (hSW hb.sub.2.1)
    rcases hM1 a haW b hbW with heq | ⟨hsc_lt, hB_all⟩
    · exact absurd (Nat.eq_of_beq_eq_true heq) hb.1
    · set sc := pairScore0 a b M with hsc_def
      have hsc_lt' : sc < M.length := by have := Nat.le_of_ble_eq_true hsc_lt; omega
      set p := M.getD sc (0, 0, 0) with hp_def
      have hpM : p ∈ M := getD_mem_of_lt (0, 0, 0) hsc_lt'
      have hpb : L_meta_80311.hb p.1 ((a + b) % MM) = true := pairScore0_lt hsc_lt'
      rw [← hb_mod] at hpb
      have hB_xy : ∀ x y, x ∈ WZ [] Z → y ∈ WZ [] Z → x ≠ y → pairScore0 x y M ≤ sc →
          L_meta_80311.hb p.2.1 (x + y) = true := by
        intro x y hxW hyW hne hle
        rcases hM1 x (wires_ok.mpr hxW) y (wires_ok.mpr hyW) with heq' | ⟨_, hBall'⟩
        · exact absurd (Nat.eq_of_beq_eq_true heq') hne
        · rcases hBall' sc (List.mem_range.2 hsc_lt') with hlt' | hdir
          · have := Nat.le_of_ble_eq_true hlt'; omega
          · rwa [← hb_mod] at hdir
      obtain ⟨L0, hL0⟩ : ∃ j, L - 1 = j + 1 := ⟨L - 2, by omega⟩
      obtain ⟨wa, hwa, rfl⟩ := hrep.mem.1 hb.sub.1
      obtain ⟨wb, hwb, rfl⟩ := hrep.mem.1 hb.sub.2.1
      have hst' : StOk (PZ Q) (tz Z) (lz Z) (L0 + 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := hL0 ▸ hst
      have hm' : Min Z0 (mz Z) (tz Z) (k0 + 1) 0 S := hk0 ▸ hmS
      have hnd : nodeFastK (fun _ _ => look10Ord (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.2.1 (L - 1) L0 0 0 0) (pos' 0) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L0 + 1 - 0 - y) v.length (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v (fun h xs => pairsC p.1 h (fs xs)) = false := by
        have h1 := (or_false' X (un2 p hpM)).1
        have hsub' : L - 1 - 1 = L0 := by omega
        rw [hsub'] at h1; rw [← hL0]; exact h1
      obtain ⟨z', r, hf, hst1, hmem⟩ := nodeFastK_bi X (fun _ _ => rfl) hst' hm' (by omega) rfl rfl (NK.sizeB hcard hm' (by omega) hb hl1.toLive (hk0 ▸ hL0 ▸ hyk)) hb hl1.toLive (fun hh hp' u w hu hw hux hwy => by
        have hpw' := pairsC_false hp'
        have : Std.Symm (fun u w : L_meta_80311.X => L_meta_80311.hb p.1 (u.s + w.s) = true → (hh u w = false ∨ hh w u = false)) :=
          ⟨fun u w h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
        rw [hrep.inj hu hwa hux, hrep.inj hw hwb hwy]
        exact (hpw'.imp (S := fun u w => L_meta_80311.hb p.1 (u.s + w.s) = true → (hh u w = false ∨ hh w u = false)) fun h e => Or.inl (h e)).forall
          (fs_mem (List.mem_map_of_mem hwa) (by change wa.r ≠ 0; rw [hcod wa hwa]; exact ha))
          (fs_mem (List.mem_map_of_mem hwb) (by change wb.r ≠ 0; rw [hcod wb hwb]; exact hb'))
          (fun e => hb.1 (congrArg L_meta_80311.X.s e)) hpb) hnd
      have hfr : RZ [] Z (op d wa.s wb.s) = 0 := by
        by_contra hne
        refine hmWS k0 (by omega) (hl1.toLive.sol.mono le_rfl fun x hx => ?_)
        have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl (Or.inl hne)
        · exact Or.inl (Or.inr hx')
      refine look10Ord_sound X (RZ_R [] Z) (RZ_R1 [] Z) (RZ_R2 [] Z) hRlt (L - 1) L0 0 0 0 z' r S1 hf hst1 (fun w hw => ?_) k0 (by omega)
        (hl1.monoR fun x y hne hrx hry hxy => ⟨by
          have hxW : x ∈ WZ [] Z := by rw [RZ] at hrx; split_ifs at hrx with h <;> [exact h; exact absurd rfl hrx]
          have hyW : y ∈ WZ [] Z := by rw [RZ] at hry; split_ifs at hry with h <;> [exact h; exact absurd rfl hry]
          exact hB_xy x y hxW hyW hne hxy.2, Or.inl rfl⟩) ?_
      · rcases hmem w hw with ⟨e1, e2⟩ | h
        · rw [e1, e2, hfr]
        · exact hcod w h
      · intro q hq hs'
        refine hmWS (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
        rintro x ((hx | hx) | hx)
        · exact Or.inr (Or.inl (Or.inl hx))
        · have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr hx'))
        · exact Or.inr (Or.inr hx)


lemma Live.cov2 {m T a b k t : ℕ} {S : Finset ℕ} (ta : T.testBit a = true) (tb : T.testBit b = false)
    (h : Live R m T k t S) : ∃ w ∈ S, w.testBit a = true ∧ w.testBit b = false := by
  induction h with
  | stop => exact ⟨T, by simp, ta, tb⟩
  | @bi k t d x y U _ _ _ ih =>
    obtain ⟨w, hw, wa, wb⟩ := ih
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · by_cases hx : x.testBit a = true ∧ x.testBit b = false
      · exact ⟨x, by simp, hx.1, hx.2⟩
      · refine ⟨y, by simp, ?_⟩
        rw [op_bit] at wa wb
        cases d <;> cases hxa : x.testBit a <;> cases hxb : x.testBit b <;> cases hya : y.testBit a <;> cases hyb : y.testBit b <;> simp_all
    · exact ⟨w, by simp [hw], wa, wb⟩


def mapBits (is : List ℕ) (w : ℕ) : ℕ :=
  is.foldr (fun i r => Nat.bit (w.testBit i) r) 0
lemma mapBits_and (is : List ℕ) (a b : ℕ) : mapBits is (a &&& b) = mapBits is a &&& mapBits is b := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits, List.foldr_cons, Nat.land_bit, Nat.testBit_and] at ih ⊢
    rw [ih]
lemma mapBits_or (is : List ℕ) (a b : ℕ) : mapBits is (a ||| b) = mapBits is a ||| mapBits is b := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits, List.foldr_cons, Nat.lor_bit, Nat.testBit_or] at ih ⊢
    rw [ih]
lemma mapBits_zero (is : List ℕ) : mapBits is 0 = 0 := by
  induction is with
  | nil => simp [mapBits]
  | cons i is ih =>
    simp only [mapBits, List.foldr_cons, Nat.zero_testBit, Nat.bit_false] at ih ⊢
    omega
lemma mapBits_op (is : List ℕ) (d : Bool) (a b : ℕ) : mapBits is (op d a b) = op d (mapBits is a) (mapBits is b) := by
  cases d
  · exact mapBits_and is a b
  · exact mapBits_or is a b
def transferOK (is : List ℕ) (W W' : List ℕ) (z z' : ℕ) : Bool :=
  mapBits is (mz z) == mz z' && mapBits is (tz z) == tz z' &&
    W.all (fun w => W'.contains (mapBits is w))

inductive Gen (Z : ℕ) : ℕ → Prop
  | base {w : ℕ} : w ∈ WZ [] Z → Gen Z w
  | zero : Gen Z 0
  | top : Gen Z (mz Z)
  | bi {d : Bool} {a b : ℕ} : Gen Z a → Gen Z b → Gen Z (op d a b)

lemma mapBits_left_inv_Gen {Z : ℕ} {s sinv : List ℕ}
    (hm : mapBits sinv (mapBits s (mz Z)) = mz Z)
    (hw : ∀ w ∈ projectedWires [] Z, mapBits sinv (mapBits s w) = w)
    {x : ℕ} (hx : Gen Z x) : mapBits sinv (mapBits s x) = x := by
  induction hx with
  | base h => exact hw _ (wires_ok.mpr h)
  | zero => simp [mapBits_zero]
  | top => exact hm
  | bi _ _ iha ihb => rw [mapBits_op, mapBits_op, iha, ihb]

def symPairOK (s sinv : List ℕ) (W : List ℕ) (Z : ℕ) : Bool :=
  transferOK s W W Z Z && transferOK sinv W W Z Z &&
  (mapBits sinv (mapBits s (mz Z)) == mz Z) &&
  W.all (fun w => mapBits sinv (mapBits s w) == w)

lemma symPairOK_spec {Z : ℕ} {s sinv : List ℕ}
    (hok : symPairOK s sinv (projectedWires [] Z) Z = true) :
    transferOK s (projectedWires [] Z) (projectedWires [] Z) Z Z = true ∧
    (∀ x y, Gen Z x → Gen Z y → mapBits s x = mapBits s y → x = y) ∧
    (∀ x, Gen Z x → mapBits s x ∈ WZ [] Z → x ∈ WZ [] Z) := by
  simp only [symPairOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hs, hsinv⟩, hm⟩, hw⟩ := hok
  have hli : ∀ x, Gen Z x → mapBits sinv (mapBits s x) = x := fun x hx => mapBits_left_inv_Gen hm hw hx
  refine ⟨hs, fun x y hx hy he => by rw [← hli x hx, ← hli y hy, he], fun x hx hmem => ?_⟩
  simp only [transferOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hsinv
  have := wires_ok.mp (hsinv.2 _ (wires_ok.mpr hmem))
  rwa [hli x hx] at this

lemma transferLiveCap_aut {Z : ℕ} {s : List ℕ} {c1 c2 : ℕ → ℕ → Prop}
    (hok : transferOK s (projectedWires [] Z) (projectedWires [] Z) Z Z = true)
    (hinj : ∀ x y, Gen Z x → Gen Z y → mapBits s x = mapBits s y → x = y)
    (hpre : ∀ x, Gen Z x → mapBits s x ∈ WZ [] Z → x ∈ WZ [] Z)
    (hcap : ∀ x y, x ∈ WZ [] Z → y ∈ WZ [] Z → x ≠ y → c1 x y → c2 (mapBits s x) (mapBits s y))
    {k t : ℕ} {S : Finset ℕ} (hl : LiveCap (RZ [] Z) c1 (mz Z) (tz Z) k t S)
    (hgen : ∀ x ∈ S, Gen Z x) :
    LiveCap (RZ [] Z) c2 (mz Z) (tz Z) k t (S.image (mapBits s)) := by
  simp only [transferOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hok
  have ht := hok.1.2
  induction hl with
  | stop =>
    simpa [ht] using (LiveCap.stop (R := RZ [] Z) (cap := c2) (m := mz Z) (T := tz Z))
  | @bi k t d a b U hab hc hl ih =>
    have ha : Gen Z a := hgen a (by simp)
    have hb : Gen Z b := hgen b (by simp)
    have hU : ∀ x ∈ insert (op d a b) U, Gen Z x := by
      intro x hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact .bi ha hb
      · exact hgen x (by simp [hx])
    have hih := ih hU
    rw [Finset.image_insert, mapBits_op] at hih
    rw [Finset.image_insert, Finset.image_insert]
    have hne : mapBits s a ≠ mapBits s b := fun e => hab (hinj a b ha hb e)
    refine .bi hne (fun hra hrb => ?_) hih
    have hsaW : mapBits s a ∈ WZ [] Z := by
      rw [RZ] at hra; split_ifs at hra with h <;> [exact h; exact absurd rfl hra]
    have hsbW : mapBits s b ∈ WZ [] Z := by
      rw [RZ] at hrb; split_ifs at hrb with h <;> [exact h; exact absurd rfl hrb]
    have haW : a ∈ WZ [] Z := hpre a ha hsaW
    have hbW : b ∈ WZ [] Z := hpre b hb hsbW
    exact hcap a b haW hbW hab (hc (by rw [RZ, ite_eq_left haW]; decide) (by rw [RZ, ite_eq_left hbW]; decide))

def pairHitS (syms : List (List ℕ)) (H a b : ℕ) : Bool :=
  hb H ((a + b) % MM) || syms.any (fun s => hb H ((mapBits s a + mapBits s b) % MM))

def pairScoreAux (syms : List (List ℕ)) (a b : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: rest => if pairHitS syms t.1 a b then 0 else pairScoreAux syms a b rest + 1

def mFullGroupOrd (syms : List (List ℕ)) (W : List ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool :=
  M.any (fun t => Nat.beq t.2.2 1) &&
  W.all (fun a => W.all (fun b => Nat.beq a b ||
    (let sc := pairScoreAux syms a b M
     Nat.ble (Nat.succ sc) M.length &&
     (List.range M.length).all (fun i =>
       Nat.ble (Nat.succ i) sc ||
       (let B := (M.getD i (0, 0, 0)).2.1
        L_meta_80311.hb B ((a + b) % MM) && syms.all (fun s => L_meta_80311.hb B ((mapBits s a + mapBits s b) % MM)))))))

private lemma pairScoreAux_lt {syms : List (List ℕ)} {a b : ℕ} :
    ∀ {M : List (ℕ × ℕ × ℕ)}, pairScoreAux syms a b M < M.length →
      pairHitS syms (M.getD (pairScoreAux syms a b M) (0, 0, 0)).1 a b = true
  | [], h => by simp at h
  | t :: rest, h => by
    unfold pairScoreAux at h ⊢
    split_ifs at h ⊢ with ht
    · simpa using ht
    · simp only [List.length_cons] at h
      exact pairScoreAux_lt (Nat.lt_of_succ_lt_succ h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imp_of_group_ord {Q : List (ℕ × ℕ)} {Z L : ℕ} {d_ctx : CtxD}
    {syms : List (List ℕ)}
    (hd : ctxBeq d_ctx (mkCtxD0 [] Q Z (L - 1)) = true)
    (hmz : mz Z < 2 ^ (2 * NN))
    (hsyms : ∀ s ∈ syms, transferOK s (projectedWires [] Z) (projectedWires [] Z) Z Z = true ∧
      (∀ x y, Gen Z x → Gen Z y → mapBits s x = mapBits s y → x = y) ∧
      (∀ x, Gen Z x → mapBits s x ∈ WZ [] Z → x ∈ WZ [] Z))
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp [] e.1 e.2)
    (M : List (ℕ × ℕ × ℕ)) (hMf : mFullGroupOrd syms (projectedWires [] Z) M = true)
    (hchk : ∀ p ∈ M, chk0OrdD d_ctx (L - 1) 0 p.1 p.2.1 p.2.2 = false) : Imp [] Z L := by
  rw [ctxBeq_eq hd] at hchk
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0', hp1'⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have ht0 : t = 0 := hl.t_zero
  subst ht0
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := fun j hj => Nat.find_min hex (by omega)
  have hmS : Min Z0 (mz Z) (tz Z) k 0 S := ⟨hl, fun q' hq' hs => lower q' hq' (hs.mono le_rfl hCS)⟩
  have hbd0 : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h00, h10⟩ := hmS.proper hT (nb hp0') (nb hp1') hbd0
  have hSW : (S : Set ℕ) ⊆ WZ [] Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h00
      · exact absurd hx h10
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he; obtain ⟨⟨a, b⟩, c⟩ := hp2 e he; exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hRlt : ∀ x, RZ [] Z x ≠ 0 → x < 2 ^ (2 * NN) := by
    intro x hx
    have hxW : x ∈ WZ [] Z := by rw [RZ] at hx; split_ifs at hx with h <;> [exact h; exact absurd rfl hx]
    obtain ⟨w, _, rfl⟩ := hxW
    exact lt_of_le_of_lt Nat.and_le_right hmz
  simp only [mFullGroupOrd, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hMf
  obtain ⟨⟨p0, hp0, hp1⟩, hM1⟩ := hMf
  have rejectOne : ∀ (S0 : Finset ℕ), (S0 : Set ℕ) ⊆ WZ [] Z → Live Z0 (mz Z) (tz Z) k 0 S0 →
      (Live (RZ [] Z) (mz Z) (tz Z) k 0 S0 ∨
        ∃ k0 d a b S1 p, p ∈ M ∧ k = k0 + 1 ∧ RZ [] Z a ≠ 0 ∧ RZ [] Z b ≠ 0 ∧
          Bi Z0 d a b S0 S1 ∧ L_meta_80311.hb p.1 ((a + b) % MM) = true ∧
          LiveCap (RZ [] Z) (fun x y => L_meta_80311.hb p.2.1 (x + y) = true) (mz Z) (tz Z) k0 0 S1) → False := by
    intro S0 hSW0 hl0 hcase
    have hm : Min Z0 (mz Z) (tz Z) k 0 S0 := ⟨hl0, fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW0))⟩
    have hmW : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | RZ [] Z x ≠ 0} ∪ (S0 : Set ℕ))) := by
      intro q hq hs; rw [RZ_set] at hs
      refine lower q hq (hs.mono le_rfl ?_)
      rintro x ((hx | hx) | hx)
      · exact Or.inl hx
      · exact Or.inl (hSW0 hx)
      · exact Or.inr hx
    have hbd : ∀ x ∈ S0, x &&& mz Z = x := by intro x hx; obtain ⟨w, _, rfl⟩ := hSW0 hx; rw [Nat.and_assoc, Nat.and_self]
    obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0') (nb hp1') hbd
    have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S0)) := by
      intro e he q hq hs
      have h3 := (hproj e he).1; rw [tz_sub h3] at hs
      exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW0)))
    have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S0 := Or.inl rfl
    obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
    set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S0)) with hv
    have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
    have hnd : (v.map W.s).Nodup := by rw [List.Nodup, List.pairwise_map]; exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
    have hrep : Rep v S0 := by
      refine ⟨hnd, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [hv, List.mem_filter] at hw; simpa using hw.2
      · intro hx; obtain ⟨w, hw, rfl⟩ := hSW0 hx
        obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
        exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
    have hwok : ∀ w ∈ v, WOk (PZ Q) w := fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
    have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := fun w hw => by
      obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
      have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
      change 3 = RZ [] Z (x &&& mz Z); rw [RZ, ite_eq_left this]
    have hgood : ∀ w ∈ v, Good (lz Z) w.s := fun w hw => by obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
    have hPlen : (PZ Q).length = Q.length := by simp [PZ]
    have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
      intro j hj; rw [hPlen] at hj
      simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
      refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
      · obtain ⟨e1, e2⟩ := hPget j hj; have h3 := hproj _ e2; rw [e1, tz_sub h3.1]; exact h3
      · rw [pL_pk, List.length_map, hPlen]
        refine pk_congr fun j hj => ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S0 := by
      intro j hj q hq
      obtain ⟨e1, e2⟩ := hPget j hj
      have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
      rw [e1]; exact hno _ e2 q (by omega)
    have hle := cnt_le X hrep hwok hcl hm (by omega)
    have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S0 := by
      refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
      rw [sumc_eq hwok, pk16, pk_sub]; intro j hj; have := hle j hj; omega
    have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos 0) (lz Z) v).testBit i = true := by
      intro i hli; right; rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
      obtain ⟨w, hw, hs1⟩ := hl0.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs1]; rfl⟩
    have hsz := hm.size.1
    have hcard := hrep.card
    have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) 0) = true := Nat.ble_eq_true_of_le (by change v.length ≤ L - 1 + 1 - 0; omega)
    have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
    have all : ∀ p ∈ M, topC0Ord (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2.1 p.2.2 (L - 1) 0 (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
      intro p hpM; have h2 := hchk p hpM
      unfold chk0OrdD mkCtxD0 at h2
      have h3 := anySub_false (by simp) h2 v hsub hcov
      simp only [startv0Ord, hhas, hble] at h3
      exact child_sound X (fun h => rfl) hst hm (by omega) h3
    have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' 0) (lz Z) (L - 1 + 1 - 0) v (fun y =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv0Fast (look0Fast (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1)) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) 0 (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v y) (Nat.beq p.2.2 1)) true
        (nodeFastK (fun _ _ => look10Ord (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.2.1 (L - 1) (L - 1 - 1) 0 0 0) (pos' 0) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1 - 0 - y) v.length (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
      intro p hpM; have h := all p hpM
      change (Bool.rec (motive := fun _ => Bool) (tst (pos 0) _ _ v _) true (Nat.ble v.length 1) : Bool) = false at h
      rw [bR, pos_eq] at h
      cases h0' : Nat.ble v.length 1 with
      | true => rw [h0'] at h; simp at h
      | false =>
        rw [h0', Bool.cond_false] at h
        refine ⟨?_, h⟩; by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0'; simp at h0'
    obtain ⟨y, hFy, hyk⟩ := tst_sound X hst hm (by omega)
    have un2 := fun p hpM => (hFy _).symm.trans (un p hpM).2
    have hmv : mv (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1)) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) 0 (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v y = false := by
      have := (or_false' X (un2 p0 hp0)).2; rw [bR, hp1, Bool.cond_true, mv0Fast_eq, look0Fast_eq] at this; exact this
    rcases hcase with hlR | ⟨k0, d, a, b, S1, p, hpM, hk0, ha, hb', hb, hpb, hl1⟩
    · exact mv_sound X (RZ_R [] Z) (look_sound X (RZ_R [] Z) (L - 1)) hst (fun w hw => Or.inr (hcod w hw)) (un p0 hp0).1 hmv k (by omega) ⟨hlR, hm.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
    · rw [← hb_mod] at hpb
      obtain ⟨L0, hL0⟩ : ∃ j, L - 1 = j + 1 := ⟨L - 2, by omega⟩
      obtain ⟨wa, hwa, rfl⟩ := hrep.mem.1 hb.sub.1
      obtain ⟨wb, hwb, rfl⟩ := hrep.mem.1 hb.sub.2.1
      have hst' : StOk (PZ Q) (tz Z) (lz Z) (L0 + 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S0 := hL0 ▸ hst
      have hm' : Min Z0 (mz Z) (tz Z) (k0 + 1) 0 S0 := hk0 ▸ hm
      have hnd : nodeFastK (fun _ _ => look10Ord (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.2.1 (L - 1) L0 0 0 0) (pos' 0) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L0 + 1 - 0 - y) v.length (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v (fun h xs => pairsC p.1 h (fs xs)) = false := by
        have h1 := (or_false' X (un2 p hpM)).1
        have hsub' : L - 1 - 1 = L0 := by omega
        rw [hsub'] at h1; rw [← hL0]; exact h1
      obtain ⟨z', r, hf, hst1, hmem⟩ := nodeFastK_bi X (fun _ _ => rfl) hst' hm' (by omega) rfl rfl (NK.sizeB hcard hm' (by omega) hb hl1.toLive (hk0 ▸ hL0 ▸ hyk)) hb hl1.toLive (fun hh hp' u w hu hw hux hwy => by
        have hpw' := pairsC_false hp'
        have : Std.Symm (fun u w : L_meta_80311.X => L_meta_80311.hb p.1 (u.s + w.s) = true → (hh u w = false ∨ hh w u = false)) :=
          ⟨fun u w h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
        rw [hrep.inj hu hwa hux, hrep.inj hw hwb hwy]
        exact (hpw'.imp (S := fun u w => L_meta_80311.hb p.1 (u.s + w.s) = true → (hh u w = false ∨ hh w u = false)) fun h e => Or.inl (h e)).forall
          (fs_mem (List.mem_map_of_mem hwa) (by change wa.r ≠ 0; rw [hcod wa hwa]; exact ha))
          (fs_mem (List.mem_map_of_mem hwb) (by change wb.r ≠ 0; rw [hcod wb hwb]; exact hb'))
          (fun e => hb.1 (congrArg L_meta_80311.X.s e)) hpb) hnd
      have hfr : RZ [] Z (op d wa.s wb.s) = 0 := by
        by_contra hne
        refine hmW k0 (by omega) (hl1.toLive.sol.mono le_rfl fun x hx => ?_)
        have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl (Or.inl hne)
        · exact Or.inl (Or.inr hx')
      refine look10Ord_sound X (RZ_R [] Z) (RZ_R1 [] Z) (RZ_R2 [] Z) hRlt (L - 1) L0 0 0 0 z' r S1 hf hst1 (fun w hw => ?_) k0 (by omega)
        (hl1.mono fun x y hxy => ⟨hxy, Or.inl rfl⟩) ?_
      · rcases hmem w hw with ⟨e1, e2⟩ | h
        · rw [e1, e2, hfr]
        · exact hcod w h
      · intro q hq hs'
        refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
        rintro x ((hx | hx) | hx)
        · exact Or.inr (Or.inl (Or.inl hx))
        · have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr hx'))
        · exact Or.inr (Or.inr hx)
  have hmWS : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | RZ [] Z x ≠ 0} ∪ (S : Set ℕ))) := by
    intro q hq hs; rw [RZ_set] at hs
    refine lower q hq (hs.mono le_rfl ?_)
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inl (hSW hx)
    · exact Or.inr hx
  rcases front_max (key := fun x y => pairScoreAux syms x y M) (RZ_R1 [] Z) (RZ_R2 [] Z) (LiveCap.ofLive hl) hmWS with hlR | ⟨k0, d, a, b, S1, hk0, ha, hb', _, hb, hl1⟩
  · exact rejectOne S hSW hl (Or.inl hlR)
  · have haW : a ∈ projectedWires [] Z := wires_ok.mpr (hSW hb.sub.1)
    have hbW : b ∈ projectedWires [] Z := wires_ok.mpr (hSW hb.sub.2.1)
    rcases hM1 a haW b hbW with heq | ⟨hsc_lt, hB_all⟩
    · exact absurd (Nat.eq_of_beq_eq_true heq) hb.1
    · set sc := pairScoreAux syms a b M with hsc_def
      have hsc_lt' : sc < M.length := by have := Nat.le_of_ble_eq_true hsc_lt; omega
      set p := M.getD sc (0, 0, 0) with hp_def
      have hpM : p ∈ M := getD_mem_of_lt (0, 0, 0) hsc_lt'
      have hhit := pairScoreAux_lt hsc_lt'
      simp only [pairHitS, Bool.or_eq_true, List.any_eq_true] at hhit
      have hB_xy : ∀ x y, x ∈ WZ [] Z → y ∈ WZ [] Z → x ≠ y → pairScoreAux syms x y M ≤ sc →
          L_meta_80311.hb p.2.1 (x + y) = true ∧ ∀ s ∈ syms, L_meta_80311.hb p.2.1 (mapBits s x + mapBits s y) = true := by
        intro x y hxW hyW hne hle
        rcases hM1 x (wires_ok.mpr hxW) y (wires_ok.mpr hyW) with heq' | ⟨_, hBall'⟩
        · exact absurd (Nat.eq_of_beq_eq_true heq') hne
        · rcases hBall' sc (List.mem_range.2 hsc_lt') with hlt' | ⟨hdir, hsym'⟩
          · have := Nat.le_of_ble_eq_true hlt'; omega
          · rw [← hb_mod] at hdir
            exact ⟨hdir, fun s hs => by have := hsym' s hs; rwa [← hb_mod] at this⟩
      rcases hhit with hdirect | ⟨s, hsMem, hsym⟩
      · exact rejectOne S hSW hl (Or.inr ⟨k0, d, a, b, S1, p, hpM, hk0, ha, hb', hb, hdirect,
          hl1.monoR fun x y hne hrx hry hxy => by
            have hxW : x ∈ WZ [] Z := by rw [RZ] at hrx; split_ifs at hrx with h <;> [exact h; exact absurd rfl hrx]
            have hyW : y ∈ WZ [] Z := by rw [RZ] at hry; split_ifs at hry with h <;> [exact h; exact absurd rfl hry]
            exact (hB_xy x y hxW hyW hne hxy.2).1⟩)
      · obtain ⟨hsok, hsinj, hspre⟩ := hsyms s hsMem
        have hok := hsok
        simp only [transferOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hok
        have hgenS : ∀ x ∈ S, Gen Z x := fun x hx => .base (hSW hx)
        have hSW' : ((S.image (mapBits s)) : Set ℕ) ⊆ WZ [] Z := by
          intro x hx; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact wires_ok.mp (hok.2 y (wires_ok.mpr (hSW hy)))
        have hl' := (transferLiveCap_aut hsok hsinj hspre (c2 := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (LiveCap.ofLive hl) hgenS).toLive
        have hgen1 : ∀ x ∈ S1, Gen Z x := by
          intro x hx; have hx' := hb.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact .bi (hgenS a hb.sub.1) (hgenS b hb.sub.2.1)
          · exact hgenS x hx'
        have hl1' := transferLiveCap_aut hsok hsinj hspre
          (c2 := fun x y => L_meta_80311.hb p.2.1 (x + y) = true)
          (fun x y hxW hyW hne hxy => (hB_xy x y hxW hyW hne hxy.2).2 s hsMem)
          hl1 hgen1
        have hbi' : Bi Z0 d (mapBits s a) (mapBits s b) (S.image (mapBits s)) (S1.image (mapBits s)) := by
          obtain ⟨hne, U, e1, e2, _⟩ := hb
          refine ⟨fun e => hne (hsinj a b (hgenS a (by rw [e1]; simp)) (hgenS b (by rw [e1]; simp)) e),
            U.image (mapBits s), ?_, ?_, al0 _ _ _⟩
          · rw [e1, Finset.image_insert, Finset.image_insert]
          · rw [e2, Finset.image_insert, mapBits_op]
        have ha' : RZ [] Z (mapBits s a) ≠ 0 := by
          have hm' : mapBits s a ∈ WZ [] Z := wires_ok.mp (hok.2 a haW)
          rw [RZ, ite_eq_left hm']; decide
        have hb'' : RZ [] Z (mapBits s b) ≠ 0 := by
          have hm' : mapBits s b ∈ WZ [] Z := wires_ok.mp (hok.2 b hbW)
          rw [RZ, ite_eq_left hm']; decide
        exact rejectOne (S.image (mapBits s)) hSW' hl' (Or.inr ⟨k0, d, mapBits s a, mapBits s b, S1.image (mapBits s), p, hpM, hk0, ha', hb'', hbi', hsym, hl1'⟩)

section cert
lemma imp_ord_single {Q : List (ℕ × ℕ)} {Z L : ℕ} {d_ctx : CtxD}
    (hd : ctxBeq d_ctx (mkCtxD0 [] Q Z (L - 1)) = true)
    (hmz : mz Z < 2 ^ (2 * NN))
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp [] e.1 e.2)
    (hchk : chk0OrdD d_ctx (L - 1) 0 FF FF 1 = false) : Imp [] Z L :=
  imp_of_ord hd hmz hp hL hI [(FF, FF, 1)] (mFullOrd_full _) fun p hp' => by
    simp only [List.mem_singleton] at hp'; subst hp'; exact hchk

def ctx_257 : CtxD := ⟨0x3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc000000003fffe1ffff0ffff87fffc3fffe1ffff0ffff87fffc00000000000000000000,0x1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe000000001ffff0ffff87fffc3fffe1ffff0ffff87fffc3fffe000000000000000000003fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc000000003fffe1ffff0ffff87fffc3fffe1ffff0ffff87fffc00000000000efbefbec0,0x0,0x0,0,[⟨0x1fe3fc7f8ff000000000000000000000000000000000000000000001e0000f0000780003c0001e0000f0000780003c0000000000000000000000020040080100200400801002004008010020040080100200000000003fffe000000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x1fe00000000000000000001fe000000000000007f8000000000000010104080820404102020810104080820404102020800000000000000000000140280500a0140280500a0140280500a0140280500a014000000000000001ffff0000007fffc00000000000000000000000000000000820820800,0x0,0x0,0x0,3⟩,⟨0x3fc000001fe000000000003fc000000000000000000000000000090800484002420012100090800484002420012100000000000000000000000280500a0140280500a0140280500a0140280500a014028000000000000000000000000000003fffe000000ffff80000000000000000410410400,0x0,0x0,0x0,3⟩,⟨0x7f8000003fc000000000007f8001fe00000000000000000000485002428012140090a00485002428012140090a000000000000000000000004008010020040080100200400801002004008010020040000000000000000000000000000000000000000000007fffc00000000000208208200,0x0,0x0,0x0,3⟩,⟨0xff000000000ff000000000000003fc000001fe0000000002209011048088240441202209011048088240441200000000000000000000080100200400801002004008010020040080100200400800000000000000000000ffff80000000000000000000000000000000000000041041040,0x0,0x0,0x0,3⟩,⟨0x1fe3fc7f8ff00000000000000000000000000000000001e0000f0000780003c0001e0000f0000780003c00000000000000000000001002004008010020040080100200400801002004008010000000000000001ffff000000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0x7f800000000000ff000000000ff000000000000042200211001088008440042200211001088008440000000000000000000021042084108210420841082104208410821042084108210000000003fffe0000000000000000000001ffff0000000000000000000000082082080,0x0,0x0,0x0,3⟩,⟨0x1fe3fc7f8ff0000000000000000000000001e0000f0000780003c0001e0000f0000780003c000000000000000000000080100200400801002004008010020040080100200400800000000000000000000ffff80000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0x1fe3fc0000000000000000000180000c00006000030000180000c00006000030000000000000000000000700e01c0380700e01c0380700e01c0380700e01c0380700000000000000000000000007fffc3fffe1ffff000000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x7f8ff1fe00000000000070000380001c0000e000070000380001c0000e0000000000000000000000c0180300600c0180300600c0180300600c0180300600c0000000000000000000000000000000000000000ffff87fffc00000000000000000ec0,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_257 : Imp [] 257 12 := imp_ord_single (d_ctx := ctx_257) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_258 : CtxD := ⟨0x3f37e6fcdf9bf37e6fcdf9bf37e6fcdf9bf37e6000000007e6fcdf9bfff1dfff8efffc77ffe3bfff1dfff8e00000000003fff1dfff8e000000000,0x1f9bf37e6fcdf9bf37e6fcdf9bf37e6fcdf9bf3000000003f37e6fcdfff8efffc77ffe3bfff1dfff8efffc700000000001fff8efffc70000000003f37e6fcdf9bf37e6fcdf9bf37e6fcdf9bf37e6000000007e6fcdf9bfff1dfff8efffc77ffe3bfff1dfff8e00000000003fff1dfff8eefbefb03b,0x0,0x0,0,[⟨0x1f9bf37e6fcc00000000000000000000000000000000000000000001e0000f0000780003c0001e0000f000000000000001e0000f000000000000020040080100200400801002004008010020040000000000400801003fff1c00000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x1f980000000000000000001f980000000000000000000003f30000010100880804404022020110100880804000000000010100880804000000000140280500a0140280500a0140280500a014028000000000280500a0000001fff8e000007ffe380000000000000000000000000000000820820020,0x0,0x0,0x0,3⟩,⟨0x3f3000001f9800000000003f30000000000000000000000000000908004840024200121000908004840000000000000908004840000000000002204408811022044088110220440881102204400000000044088110000000000000000000003fff1c0000000000000003fff1c00000410410010,0x0,0x0,0x0,3⟩,⟨0x7e6000003f3000000000007e6001f9800000000000007e6000485042428212141090a084850424282000000000004850424282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208208008,0x0,0x0,0x0,3⟩,⟨0xfcc00000000fcc00000000000003f3000000000000000002208011040088200441002208011040000000000002208011040000000000081102204408811022044088110220440881102000000001022044080000000000fffc700000000000000000000000000000001fff8e041041001,0x0,0x0,0x0,3⟩,⟨0x1f9bf37e6fcc0000000000000000000000000000000001e0000f0000780003c0001e0000f000000000000001e0000f0000000000001002004008010020040080100200400801002000000000020040080000001fff8e00000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0x7e600000000000fcc0000000000000000000fcc042020210101080808404042020210100000000000042020210100000000021042084108210420841082104208410821042000000000420841083fff1c000000000000000000001fff8e000000000000000000000082082002,0x0,0x0,0x0,3⟩,⟨0x1f9bf37e6fcc000000000000000000000001e0000f0000780003c0001e0000f000000000000001e0000f00000000000080100200400801002004008010020040080100000000001002004000000000000fffc70000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0x1f9bf30000000000000000000180000c00006000030000180000c00000000000000180000c00000000000700e01c0380700e01c0380700e01c0380700e0000000000e01c03800000000000000007ffe3bfff1dfff8e00000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x3f37e6fcc0000e000070000380001c0000e00007000000000000000e0000700000000000300600c0180300600c0180300600c018030060000000000600c018000000000000000000000000000000000000000003fff1dfff8e00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_258 : Imp [] 258 11 := imp_ord_single (d_ctx := ctx_258) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_260 : CtxD := ⟨0x38f71ee3dc7b8f71ee3dc7b8f71ee3dc7800000e3dc7b8f71ee3dc7bffcfdffe7efff3f0000000000000000fff3f7ff9fbffcfdffe7e000000000,0x1c7b8f71ee3dc7b8f71ee3dc7b8f71ee3c0000071ee3dc7b8f71ee3dffe7efff3f7ff9f80000000000000007ff9fbffcfdffe7efff3f00000000038f71ee3dc7b8f71ee3dc7b8f71ee3dc7800000e3dc7b8f71ee3dc7bffcfdffe7efff3f0000000000000000fff3f7ff9fbffcfdffe7eefbec0efb,0x0,0x0,0,[⟨0x1c7b8f71ee3c00000000000000000000000000000000000000000001e0000f0000780000000000000000000780003c0001e0000f000000000000020040080100200400801002004008010000000080100200400801003ffcfc00000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x1c780000000000000000001c78000000000000071e0000038f00000101048808244041200000000000000004041220209101048808240000000001002004008010020040080100200400800000004008010020040080000001ffe7e000000000000000000000000000000000000000000820800820,0x0,0x0,0x0,3⟩,⟨0x38f000001c78000000000038f0000000000000000000000000000908004840024200000000000000000024200121000908004840000000000000a0140280500a0140280500a014028050000000280500a0140280500000000000000000000000000000000fff3f000003ffcfc00000410400410,0x0,0x0,0x0,3⟩,⟨0x71e0000038f0000000000071e000000000000000000071e0004840424202121010000000000000000121010908084840424202000000000004008010020040080100200400801002000000010020040080100200000000000000000000000000000000000007ff9f80000000000208200208,0x0,0x0,0x0,3⟩,⟨0xe3c00000000e3c0000000000000000000001c78000000002201011008088040000000000000000088040440202201011008000000000081102204408811022044088110220440800000204408811022044080000000000fff3f00000000000000000000000000000001ffe7e041040041,0x0,0x0,0x0,3⟩,⟨0x1c7b8f71ee3c0000000000000000000000000000000001e0000f0000780000000000000000000780003c0001e0000f0000000000001002004008010020040080100200400800000004008010020040080000001ffe7e00000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0x71e00000000000e3c00000000e3c00000000e3c042220211101088800000000000000001088808444042220211100000000020040080100200400801002004008010000000080100200400801003ffcfc00000000000000000000000000000000000000000000000082080082,0x0,0x0,0x0,3⟩,⟨0x1c7b8f71ee3c000000000000000000000001e0000f0000780000000000000000000780003c0001e0000f00000000000080100200400801002004008010020040000000200400801002004000000000000fff3f0000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0x71ee3dc780000000000070000380001c00000000000000000001c0000e0000700003800000000000c0180300600c0180300600c018030060000000300600c0180300600000000000000000000000000000000fff3f7ff9f80000000000000000ec0,0x0,0x0,0x0,3⟩,⟨0x38f71ee3c0000e000070000380000000000000000000380001c0000e0000700000000000300600c0180300600c0180300600c0180000000c0180300600c018000000000000000000000000000000000000000003ffcfdffe7e00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_260 : Imp [] 260 11 := imp_ord_single (d_ctx := ctx_260) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_264 : CtxD := ⟨0x37f6fedfdbfb7f6fedfdbf8000000000037f6fedfdbfb7f6fedfdbfbfc3fdfe1fe000007f87fbfc3fdfe1feff0ff7f87fbfc3fdfe1fe000000000,0x1bfb7f6fedfdbfb7f6fedfc00000000001bfb7f6fedfdbfb7f6fedfdfe1feff0ff000003fc3fdfe1feff0ff7f87fbfc3fdfe1feff0ff00000000037f6fedfdbfb7f6fedfdbf8000000000037f6fedfdbfb7f6fedfdbfbfc3fdfe1fe000007f87fbfc3fdfe1feff0ff7f87fbfc3fdfe1feefb03befb,0x0,0x0,0,[⟨0x1bfb7f6fedfc00000000000000000000000000000000000000000001e0000f0000000003c0001e0000f0000780003c0001e0000f000000000000020040080100200400801000000000000020040080100200400801003fc3fc00000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x1bf8000000000000000000000000000000000006fe0000037f0000010004880024000002000910004880024400122000910004880024000000000140280500a0140280500a000000000000140280500a0140280500a0000001fe1fe000007f87f80000000000000000000000000000000820020820,0x0,0x0,0x0,3⟩,⟨0x37f000001bf800000000000000000000000000000000000000000900004800000000120000900004800024000120000900004800000000000002a0540a81502a0540a8150000000000002a0540a81502a0540a8150000000000000000000003fc3fc00000ff0ff000003fc3fc00000410010410,0x0,0x0,0x0,3⟩,⟨0x6fe0000037f00000000000000001bf800000000000006fe0004810424082000000902084810424082120410902084810424082000000000004008010020040080100200000000000004008010020040080100200000000000000000000000000000000000007f87f80000000000208008208,0x0,0x0,0x0,3⟩,⟨0xdfc00000000dfc000000000000037f000001bf80000000022090110480000004412022090110480882404412022090110480000000000010020040080100200400800000000000010020040080100200400800000000000000000000000000000000000000000000001fe1fe041001041,0x0,0x0,0x0,3⟩,⟨0x1bfb7f6fedfc0000000000000000000000000000000001e0000f0000000003c0001e0000f0000780003c0001e0000f0000000000001002004008010020040080000000000001002004008010020040080000001fe1fe00000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0x6fe0000000000000000000000dfc00000000dfc040220201100000008044040220201101008808044040220201100000000021042084108210420841080000000000021042084108210420841083fc3fc000000000000000000001fe1fe000000000000000000000082002082,0x0,0x0,0x0,3⟩,⟨0x1bfb7f0000000000000000000180000c00000000030000180000c00006000030000180000c00000000000700e01c0380700e01c038000000000000700e01c0380700e01c03800000000000000007f87fbfc3fdfe1fe00000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x6fedfdbf8000000000007000038000000000e000070000380001c0000e0000700003800000000000c0180300600c018030060000000000000c0180300600c0180300600000000000000000000000000000000ff0ff7f87f80000000000000000ec0,0x0,0x0,0x0,3⟩,⟨0x37f6fedfc0000e000070000000001c0000e000070000380001c0000e0000700000000000300600c0180300600c018000000000000300600c0180300600c018000000000000000000000000000000000000000003fc3fdfe1fe00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_264 : Imp [] 264 12 := imp_ord_single (d_ctx := ctx_264) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_272 : CtxD := ⟨0x2ff5febfd7f800000000002ff5febfd7faff5febfd7faff5febfd7fbc3ffc00000f0fff787ffbc3ffde1ffef0fff787ffbc3ffde1ffe000000000,0x17faff5febfc000000000017faff5febfd7faff5febfd7faff5febfde1ffe00000787ffbc3ffde1ffef0fff787ffbc3ffde1ffef0fff0000000002ff5febfd7f800000000002ff5febfd7faff5febfd7faff5febfd7fbc3ffc00000f0fff787ffbc3ffde1ffef0fff787ffbc3ffde1ffeec0efbefb,0x0,0x0,0,[⟨0x17faff5febfc00000000000000000000000000000000000000000001e000000000780003c0001e0000f0000780003c0001e0000f000000000000020040080100000000000002004008010020040080100200400801003c3ffc00000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x17f800000000000000000017f800000000000005fe000002ff000001010480000040412202091010488082440412202091010488082400000000004008010020000000000000400801002004008010020040080100200000000000000000787ff80000000000000000000000000000000800820820,0x0,0x0,0x0,3⟩,⟨0x2ff00000000000000000002ff0000000000000000000000000000808000000020200101000808004040020200101000808004040000000000002a0540a8150000000000002a0540a81502a0540a81502a0540a8150000000000000000000003c3ffc00000f0fff000003c3ffc00000400410410,0x0,0x0,0x0,3⟩,⟨0x5fe00000000000000000005fe0017f800000000000005fe000405040000010141080a08405042028210141080a08405042028200000000000400801002000000000000040080100200400801002004008010020000000000000000000000000000000000000787ff80000000000200208208,0x0,0x0,0x0,3⟩,⟨0xbfc0000000000000000000000002ff0000017f8000000002009000000080240401202009010048080240401202009010048000000000081102204408000000000008110220440881102204408811022044080000000000f0fff00000000000000000000000000000001e1ffe040041041,0x0,0x0,0x0,3⟩,⟨0x17faff5febfc000000000000000000000001e000000000780003c0001e0000f0000780003c0001e0000f00000000000080100200400000000000008010020040080100200400801002004000000000000f0fff0000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0xbfc00000000bfc00000000bfc002220000000088800444002220011100088800444002220011100000000021042084108000000000002104208410821042084108210420841083c3ffc000000000000000000001e1ffe000000000000000000000080082082,0x0,0x0,0x0,3⟩,⟨0x17faff0000000000000000000180000000006000030000180000c00006000030000180000c00000000000700e01c038000000000000700e01c0380700e01c0380700e01c0380000000000000000787ffbc3ffde1ffe00000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x5febfd7f80000000000070000000001c0000e000070000380001c0000e0000700003800000000000c018030060000000000000c0180300600c0180300600c0180300600000000000000000000000000000000f0fff787ff80000000000000000ec0,0x0,0x0,0x0,3⟩,⟨0x2ff5febfc0000e000000000380001c0000e000070000380001c0000e0000700000000000300600c018000000000000300600c0180300600c0180300600c018000000000000000000000000000000000000000003c3ffde1ffe00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_272 : Imp [] 272 12 := imp_ord_single (d_ctx := ctx_272) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_288 : CtxD := ⟨0x1ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff8000001fffe0ffff07fff83fffc1fffe0ffff07fff83fffc1fffe000000000,0xff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fc000000ffff07fff83fffc1fffe0ffff07fff83fffc1fffe0ffff000000000000000000001ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff8000001fffe0ffff07fff83fffc1fffe0ffff07fff83fffc1fffe03befbefb,0x0,0x0,0,[⟨0xff9ff3fe7fc000000000000000000000000000000000000000f0000780003c0001e0000f0000780003c0001e0000f00000000000000000000000100200400801002004008010020040080100200400800000001fffe00000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0xff800000000001ff000000000000000000000000000000000084000420002100010800084000420002100010800084000000000000000000000002a0540a81502a0540a81502a0540a81502a0540a81500000000000000000000003fffc000000ffff0000003fffc00000010410410,0x0,0x0,0x0,3⟩,⟨0x1ff000000000003fe000ff800000000000003fe000000000428202141010a08085040428202141010a0808504042820000000000000000000000400801002004008010020040080100200400801002000000000000000000000000000000000000007fff80000000000008208208,0x0,0x0,0x0,3⟩,⟨0x3fe000000000007fc000000007fc000000007fc000000211101088808444042220211101088808444042220211100000000000000000000010020040080100200400801002004008010020040080000000000000000000000000001fffe000000000000000000000002082082,0x0,0x0,0x0,3⟩,⟨0x7fc00000000000001ff000000ff80000000000000010480082400412002090010480082400412002090010480000000000000000000008110220440881102204408811022044088110220440800000000000ffff000000000000000000000000000000001fffe001041041,0x0,0x0,0x0,3⟩,⟨0xff9ff3fe7fc00000000000000000000000000000f0000780003c0001e0000f0000780003c0001e0000f000000000000000000000008010020040080100200400801002004008010020040000000000000ffff0000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0xff800000000000003fe000001ff000000000000082400412002090010480082400412002090010480082400000000000000000000140280500a0140280500a0140280500a0140280500a00000001fffe0000007fff80000000000000000000000000000000020820820,0x0,0x0,0x0,3⟩,⟨0xff9ff0000000000000000000000000c00006000030000180000c00006000030000180000c0000000000000000000000700e01c0380700e01c0380700e01c0380700e01c038000000000000000007fff83fffc1fffe00000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x3fe7fcff80000000000000000380001c0000e000070000380001c0000e000070000380000000000000000000000c0180300600c0180300600c0180300600c01803006000000000000000000000000000000000ffff07fff80000000000000000ec0,0x0,0x0,0x0,3⟩,⟨0x1ff3fe7fc00000000070000380001c0000e000070000380001c0000e000070000000000000000000000300600c0180300600c0180300600c0180300600c0180000000000000000000000000000000000000000003fffc1fffe00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_288 : Imp [] 288 12 := imp_ord_single (d_ctx := ctx_288) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_320 : CtxD := ⟨0x37e6fcdf80037e6fcdf80037e6fcdf9bf37e000df9bf0006fcdf9bf3bbeddddf6e00000777dbbbbeddddf6eeefb7777dbbbbedc00000000000000,0x1bf37e6fc001bf37e6fc001bf37e6fcdf9bf0006fcdf80037e6fcdf9ddf6eeefb7000003bbeddddf6eeefb7777dbbbbeddddf6e0000000000000037e6fcdf80037e6fcdf80037e6fcdf9bf37e000df9bf0006fcdf9bf3bbeddddf6e00000777dbbbbeddddf6eeefb7777dbbbbedc00000ebaebaeba,0x0,0x0,0,[⟨0x1bf37e6fc00000000000000000000000000000000000000000000001c0000e000000000380001c0000e000070000380001c00000000000000000020040080000200400800002004008010020000080100000400801003bbedc00000000000000000000000000000000000000000000000e80000000,0x0,0x0,0x0,3⟩,⟨0x1bf00000000000000000001bf000000000000006fc0000037e00000101048808240000020209101048808244041220209101048000000000000001402805000014028050000140280500a0140000500a0000280500a0000001ddf6e00000777db80000000000000000000000000000000820820820,0x0,0x0,0x0,3⟩,⟨0x37e000001bf0000000000037e0000000000000000000000000000908004840000000121000908004840024200121000908000000000000000002a0540a80002a0540a80002a0540a81502a0000a8150000540a8150000000000000000000003bbedc00000eefb7000003bbedc00000410410410,0x0,0x0,0x0,3⟩,⟨0x6fc0000037e000000000006fc001bf000000000000006fc000485042428200000090a08485042428212141090a08485040000000000000000400801000004008010000040080100200400001002000008010020000000000000000000000000000000000000777db80000000000208208208,0x0,0x0,0x0,3⟩,⟨0x1bf37e6fc0000000000000000000000000000000000001c0000e000000000380001c0000e000070000380001c000000000000000001002004000010020040000100200400801000004008000020040080000001ddf6e00000000000000000000000000000000000000000003a000000,0x0,0x0,0x0,3⟩,⟨0x6fc00000000000df800000000df800000000df8042220211100000008444042220211101088808444042220000000000000021042084000210420840002104208410821000084108000420841083bbedc000000000000000000001ddf6e000000000000000000000082082082,0x0,0x0,0x0,3⟩,⟨0x1bf37e6fcdf8000000000000000000000001e0000f0000000003c0001e0000f0000780003c0001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80000,0x0,0x0,0x0,3⟩,⟨0x1bf0000000000000000000000100000800000000020000100000800004000020000100000000000000000700e01c0000700e01c0000700e01c0380700001c0380000e01c0380000000000000000777dbbbbeddddf6e00000000000000000000000003a000,0x0,0x0,0x0,3⟩,⟨0x6fcdf8000000000000006000030000000000c00006000030000180000c0000600000000000000000c0180300000c0180300000c0180300600c000030060000180300600000000000000000000000000000000eefb7777db80000000000000000e80,0x0,0x0,0x0,3⟩,⟨0x37e6fcdf80000e000070000000001c0000e000070000380001c0000e0000000000000000200400800002004008000020040080100200000801000004008010000000000000000000000000000000000000000003bbedc0000000000003a,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_320 : Imp [] 320 11 := imp_ord_single (d_ctx := ctx_320) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_384 : CtxD := ⟨0x1ef3de7bcf79ef3de000f79ef3de7bc001ef3de7bc001ef3de7bc00000001fbddcfdeee7ef773f7bb800000fdeee7ef773f7bb9fbddc000000000,0xf79ef3de7bcf79ef0007bcf79ef3de000f79ef3de000f79ef3de00000000fdeee7ef773f7bb9fbddc000007ef773f7bb9fbddcfdeee0000000001ef3de7bcf79ef3de000f79ef3de7bc001ef3de7bc001ef3de7bc00000001fbddcfdeee7ef773f7bb800000fdeee7ef773f7bb9fbddce79e79e79,0x0,0x0,0,[⟨0xf79ef3de7bc0000000000000000000000000000000000000000000000000f0000780003c0001e000000000780003c0001e0000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40000000,0x0,0x0,0x0,3⟩,⟨0xf780000000000000000000f7800000000000003de000001ef0000000000080824404122020910104800000404122020910104880824000000000140280500a0140280000a0140280500001402805000014028050000000001fbddc000007ef7700000000000000000000000000000000820820820,0x0,0x0,0x0,3⟩,⟨0x1ef000000f7800000000001ef0000000000000000000000000000000004840024200121000908000000024200121000908004840000000000002a0540a81502a0540001502a0540a80002a0540a80002a0540a8000000000000000000000003f7bb800000fdeee000003f7bb800000410410410,0x0,0x0,0x0,3⟩,⟨0x3de000001ef000000000003de000f7800000000000003de000000002428212141090a08485040000012141090a084850424282000000000004008010020040080000200400801000004008010000040080100000000000000000000000000000000000000007ef7700000000000208208208,0x0,0x0,0x0,3⟩,⟨0x7bc000000007bc00000000000001ef000000f78000000000000011048088240441202209000000088240441202209011048000000000081102204408811020004088110220400081102204000811022040000000000000fdeee00000000000000000000000000000001fbddc041041041,0x0,0x0,0x0,3⟩,⟨0xf79ef0007bc000000000000000000000000000000000000000d000068000340001a00000000068000340001a0000d0000000000001002004008010020000080100200400001002004000010020040000000001fbddc000000000000000000000000000000000000000000039000000,0x0,0x0,0x0,3⟩,⟨0xf79ef3de00000000000000000000000000000000e000070000380001c00000000070000380001c0000e00000000000080100200400801000004008010020000080100200000801002000000000000000fdeee0000000000000000000000000000000000000000e40000,0x0,0x0,0x0,3⟩,⟨0xf79ef0000000000000000000000000c00006000030000180000000006000030000180000c00000000000600c0180300600c0000300600c0180000600c0180000600c01800000000000000000007ef773f7bb800000000000000000000000000000039000,0x0,0x0,0x0,3⟩,⟨0x3de000f78000000000000000028000140000a00005000000000140000a0000500002800000000000c0180300600c0180000600c0180300000c0180300000c0180300000000000000000000000000000000000fdeee7ef7700000000000000000e40,0x0,0x0,0x0,3⟩,⟨0x1ef3de0000000000006000030000180000c00000000030000180000c0000600000000000300600c018030060000180300600c0000300600c0000300600c000000000000000000000000000000000000000000003f7bb9fbddc000000039,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_384 : Imp [] 384 11 := imp_ord_single (d_ctx := ctx_384) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_768 : CtxD := ⟨0x3fb7f6001fdbfb000fedfdbfb7f6001fd8007f6fedfdbfb7f6001fdb6f5f5b7afadbd7d6debeb6f5f5b7afadbd7d0000036f5f5b7afa000000000,0x1fdbfb000fedfd8007f6fedfdbfb000fec003fb7f6fedfdbfb000fedb7afadbd7d6debeb6f5f5b7afadbd7d6debe800001b7afadbd7d0000000003fb7f6001fdbfb000fedfdbfb7f6001fd8007f6fedfdbfb7f6001fdb6f5f5b7afadbd7d6debeb6f5f5b7afadbd7d0000036f5f5b7afacf3cf3cf3,0x0,0x0,0,[⟨0x1fdbfb000fec00000000000000000000000000000000000000000001a0000d000068000340001a0000d000068000000001a0000d0000000000000200400001002000008010020040000100000400801002004000010036f5f400000000000000000000000000000000000000000000000cc0000000,0x0,0x0,0x0,3⟩,⟨0x1fd80000000000000000001fd800000000000007f6000003fb0000010104880824404122020910104880824404120000010104880824000000000140280000a0140000500a0140280000a0000280500a0140280000a0000001b7afa000006debe80000000000000000000000000000000820820820,0x0,0x0,0x0,3⟩,⟨0x3fb000001fd800000000003fb0000000000000000000000000000908004840024200121000908004840024200000000908004840000000000002a0540001502a0000a81502a054000150000540a81502a0540001500000000000000000000036f5f400000dbd7d0000036f5f400000410410410,0x0,0x0,0x0,3⟩,⟨0xfec00000000fec00000000000003fb000001fd8000000002209011048088240441202209011048088240000002209011048000000000081102000408810002044088110200040800102204408811020004080000000000dbd7d00000000000000000000000000000001b7afa041041041,0x0,0x0,0x0,3⟩,⟨0x1fd8007f6fec000000000000000000000000000000000160000b0000580002c000160000b00005800000000160000b0000000000001002000008010000040080100200000800002004008010020000080000001b7afa000000000000000000000000000000000000000000033000000,0x0,0x0,0x0,3⟩,⟨0x7f600000000000fec00000000fec00000000fec0422202111010888084440422202111010888000000422202111000000000210420001082100008410821042000108000420841082104200010836f5f4000000000000000000001b7afa000000000000000000000082082082,0x0,0x0,0x0,3⟩,⟨0x1fdbfb000fec000000000000000000000001a0000d000068000340001a0000d000068000000001a0000d00000000000080100000400800002004008010000040000100200400801000004000000000000dbd7d0000000000000000000000000000000000000000cc0000,0x0,0x0,0x0,3⟩,⟨0x3fb0000000000000000000080000400002000010000080000400002000000000080000400000000000700e0000380700001c0380700e0000380000e01c0380700e00003800000000000000006debeb6f5f5b7afa000000000000000000000000033000,0x0,0x0,0x0,3⟩,⟨0x7f6fedfd80000000000070000380001c0000e000070000380001c0000000007000038000000000008010000040080000200400801000004000010020040080100000400000000000000000000000000000000dbd7d0000000000000000000000cc0,0x0,0x0,0x0,3⟩,⟨0x3fb000fec0000a00005000028000140000a00005000028000000000a000050000000000030060000180300000c018030060000180000600c018030060000180000000000000000000000000000000000000000036f5f5b7afa000000033,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_768 : Imp [] 768 12 := imp_ord_single (d_ctx := ctx_768) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_1280 : CtxD := ⟨0x3d5000f55ea8007aaf55eabd5000f55eabd57aaf55eabd57aaf55eaadeffd6f7feb7bff5bdff8000016f7fe000005bdff8000016f7fe000000000,0x1ea8007aaf54003d57aaf55ea8007aaf55eabd57aaf55eabd57aaf556f7feb7bff5bdffadeffc00000b7bff000002deffc00000b7bff0000000003d5000f55ea8007aaf55eabd5000f55eabd57aaf55eabd57aaf55eaadeffd6f7feb7bff5bdff8000016f7fe000005bdff8000016f7feaebaebaeb,0x0,0x0,0,[⟨0x1ea8007aaf540000000000000000000000000000000000000000000160000b0000580002c000000000b0000000002c000000000b000000000000020000080100000400801002000008010020040080100200400801002deffc00000000000000000000000000000000000000000000000ac0000000,0x0,0x0,0x0,3⟩,⟨0x1ea80000000000000000001ea800000000000007aa000003d50000010104880824404122020900000080824000002020900000080824000000000140000500a0000280500a0140000500a0140280500a0140280500a00000016f7fe000005bdff80000000000000000000000000000000820820820,0x0,0x0,0x0,3⟩,⟨0x7aa000003d5000000000007aa001ea800000000000007aa000485042428212141090a08000002428200000090a080000024282000000000004000010020000080100200400001002004008010020040080100200000000000000000000000000000000000005bdff80000000000208208208,0x0,0x0,0x0,3⟩,⟨0xf5400000000f5400000000000003d5000001ea8000000002209011048088240441200000011048000000441200000011048000000000081000204408001022044088100020440881102204408811022044080000000000b7bff000000000000000000000000000000016f7fe041041041,0x0,0x0,0x0,3⟩,⟨0x3d57aaf540000000000000000000000000000000000e000070000380001c00000000070000000001c000000000700000000000010000040080000200400801000004008010020040080100200400800000016f7fe00000000000000000000000000000000000000000002b000000,0x0,0x0,0x0,3⟩,⟨0x7aa00000000000f5400000000f5400000000f54042220211101088808444000000211100000008444000000211100000000021000084108000420841082100008410821042084108210420841082deffc0000000000000000000016f7fe000000000000000000000082082082,0x0,0x0,0x0,3⟩,⟨0x1ea8007aaf5400000000000000000000000160000b0000580002c000000000b0000000002c000000000b00000000000080000200400001002004008000020040080100200400801002004000000000000b7bff0000000000000000000000000000000000000000ac0000,0x0,0x0,0x0,3⟩,⟨0x1eabd50000000000000000000180000c00006000030000000000c00000000030000000000c0000000000050000140280000a014028050000140280500a0140280500a01402800000000000000005bdff8000016f7fe00000000000000000000000002b000,0x0,0x0,0x0,3⟩,⟨0x7aaf55ea80000000000070000380001c0000e00000000038000000000e00000000038000000000004000010020000080100200400001002004008010020040080100200000000000000000000000000000000000005bdff80000000000000000ac0,0x0,0x0,0x0,3⟩,⟨0x3d57aaf540000e000070000380001c00000000070000000001c000000000700000000000100000400800002004008010000040080100200400801002004008000000000000000000000000000000000000000000000016f7fe00000002b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_1280 : Imp [] 1280 10 := imp_ord_single (d_ctx := ctx_1280) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_2304 : CtxD := ⟨0x57eafd5fabf57eafd5f80057eafd5fabf57e0015fabf000afd5f9fdf6c000007f7db000001fdf6cfefb67f7db3fbed9fdf6cfefb6000000000,0x2bf57eafd5fabf57eafc002bf57eafd5fabf000afd5f80057eafcfefb6000003fbed800000fefb67f7db3fbed9fdf6cfefb67f7db00000000000057eafd5fabf57eafd5f80057eafd5fabf57e0015fabf000afd5f9fdf6c000007f7db000001fdf6cfefb67f7db3fbed9fdf6cfefb66db6db6db,0x0,0x0,0,[⟨0x2bf57eafc00000000000000000000000000000000000000000000e00000000038000000000e000070000380001c0000e00007000000000000000040080100200400801000004008010020040000100200000801001fdf6c000000000000000000000000000000000000000000000006c0000000,0x0,0x0,0x0,3⟩,⟨0x2bf0000015f800000000002bf000000000000000000000000000090800000002420000000090800484002420012100090800484000000000000000540a81502a0540a8150000540a81502a0540001502a0000a8150000000000000000000001fdf6c000007f7db000001fdf6c00000410410410,0x0,0x0,0x0,3⟩,⟨0x57e000002bf0000000000057e0015f8000000000000057e000485040000012141000000485042428212141090a084850424282000000000000008010020040080100200000801002004008000020040000100200000000000000000000000000000000000003fbed80000000000208208208,0x0,0x0,0x0,3⟩,⟨0xafc00000000afc00000000000002bf0000015f80000000022090000000882400000022090110480882404412022090110480000000000001022044088110220440800102204408811020004088100020440800000000007f7db00000000000000000000000000000000fefb6041041041,0x0,0x0,0x0,3⟩,⟨0x15fabf57eafc0000000000000000000000000000000001e00000000078000000001e0000f0000780003c0001e0000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000,0x0,0x0,0x0,3⟩,⟨0x57e00000000000afc00000000afc00000000afc042220000001088800000042220211101088808444042220211100000000000042084108210420841080004208410821042000108210000841081fdf6c000000000000000000000fefb6000000000000000000000082082082,0x0,0x0,0x0,3⟩,⟨0x2bf57eafc000000000000000000000000e00000000038000000000e000070000380001c0000e00007000000000000001002004008010020040000100200400801000004008000020040000000000007f7db00000000000000000000000000000000000000006c0000,0x0,0x0,0x0,3⟩,⟨0x15fabf0000000000000000000180000000006000000000180000c00006000030000180000c00000000000000600c0180300600c0180000600c018030060000180300000c0180000000000000000000001fdf6cfefb600000000000000000000000001b000,0x0,0x0,0x0,3⟩,⟨0xafd5f80000000000030000000000c00000000030000180000c00006000030000180000000000000180300600c018030060000180300600c0180000600c00003006000000000000000000000000000000007f7db3fbed800000000000000006c0,0x0,0x0,0x0,3⟩,⟨0x57eafc00006000000000180000000006000030000180000c000060000300000000000000600c0180300600c0180000600c018030060000180300000c018000000000000000000000000000000000000000001fdf6cfefb600000001b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_2304 : Imp [] 2304 11 := imp_ord_single (d_ctx := ctx_2304) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_268 : CtxD := ⟨0x30f61ec3d87b0f61ec3d8780000000000000000c3d87b0f61ec3d87bfc0fdfe07e000000000000000000000ff03f7f81fbfc0fdfe07e000000000,0x187b0f61ec3d87b0f61ec3c000000000000000061ec3d87b0f61ec3dfe07eff03f0000000000000000000007f81fbfc0fdfe07eff03f00000000030f61ec3d87b0f61ec3d8780000000000000000c3d87b0f61ec3d87bfc0fdfe07e000000000000000000000ff03f7f81fbfc0fdfe07eefb000efb,0x0,0x0,0,[⟨0x187b0f61ec3c00000000000000000000000000000000000000000001e0000f0000000000000000000000000780003c0001e0000f000000000000020040080100200400801000000000000000000080100200400801003fc0fc00000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x18780000000000000000000000000000000000061e0000030f00000100048800240000000000000000000004001220009100048800240000000001002004008010020040080000000000000000004008010020040080000001fe07e000000000000000000000000000000000000000000820000820,0x0,0x0,0x0,3⟩,⟨0x30f00000187800000000000000000000000000000000000000000900004800000000000000000000000024000120000900004800000000000000a0140280500a01402805000000000000000000280500a0140280500000000000000000000000000000000ff03f000003fc0fc00000410000410,0x0,0x0,0x0,3⟩,⟨0x61e0000030f00000000000000000000000000000000061e0004800424002000000000000000000000120010900084800424002000000000004008010020040080100200000000000000000010020040080100200000000000000000000000000000000000007f81f80000000000208000208,0x0,0x0,0x0,3⟩,⟨0xc3c00000000c3c00000000000000000000018780000000022010110080000000000000000000000880404402022010110080000000000010020040080100200400800000000000000000040080100200400800000000000000000000000000000000000000000000001fe07e041000041,0x0,0x0,0x0,3⟩,⟨0x187b0f61ec3c0000000000000000000000000000000001e0000f0000000000000000000000000780003c0001e0000f0000000000001002004008010020040080000000000000000004008010020040080000001fe07e00000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0x61e0000000000000000000000c3c00000000c3c040220201100000000000000000000001008808044040220201100000000020040080100200400801000000000000000000080100200400801003fc0fc00000000000000000000000000000000000000000000000082000082,0x0,0x0,0x0,3⟩,⟨0x61ec3d8780000000000070000380000000000000000000000001c0000e0000700003800000000000c0180300600c01803006000000000000000000300600c0180300600000000000000000000000000000000ff03f7f81f80000000000000000ec0,0x0,0x0,0x0,3⟩,⟨0x30f61ec3c0000e000070000000000000000000000000380001c0000e0000700000000000300600c0180300600c018000000000000000000c0180300600c018000000000000000000000000000000000000000003fc0fdfe07e00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_268 : Imp [] 268 9 := imp_ord_single (d_ctx := ctx_268) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_772 : CtxD := ⟨0x38b716001c5b8b000e2dc5b8b716001c5800000e2dc5b8b716001c5b6f4f5b7a7adbd3d0000000000000000dbd3d0000036f4f5b7a7a000000000,0x1c5b8b000e2dc5800716e2dc5b8b000e2c00000716e2dc5b8b000e2db7a7adbd3d6de9e80000000000000006de9e800001b7a7adbd3d00000000038b716001c5b8b000e2dc5b8b716001c5800000e2dc5b8b716001c5b6f4f5b7a7adbd3d0000000000000000dbd3d0000036f4f5b7a7acf3cc0cf3,0x0,0x0,0,[⟨0x1c5b8b000e2c00000000000000000000000000000000000000000001a0000d000068000000000000000000068000000001a0000d0000000000000200400001002000008010020040000100000000801002004000010036f4f400000000000000000000000000000000000000000000000cc0000000,0x0,0x0,0x0,3⟩,⟨0x1c580000000000000000001c5800000000000007160000038b00000101048808244041200000000000000004041200000101048808240000000001002000008010000040080100200000800000004008010020000080000001b7a7a000000000000000000000000000000000000000000820800820,0x0,0x0,0x0,3⟩,⟨0x38b000001c58000000000038b0000000000000000000000000000908004840024200000000000000000024200000000908004840000000000000a0140000500a0000280500a014000050000000280500a0140000500000000000000000000000000000000dbd3d0000036f4f400000410400410,0x0,0x0,0x0,3⟩,⟨0xe2c00000000e2c0000000000000000000001c58000000002201011008088040000000000000000088040000002201011008000000000081102000408810002044088110200040800000204408811020004080000000000dbd3d00000000000000000000000000000001b7a7a041040041,0x0,0x0,0x0,3⟩,⟨0x1c5800716e2c000000000000000000000000000000000160000b00005800000000000000000005800000000160000b0000000000001002000008010000040080100200000800000004008010020000080000001b7a7a000000000000000000000000000000000000000000033000000,0x0,0x0,0x0,3⟩,⟨0x71600000000000e2c00000000e2c00000000e2c0422202111010888000000000000000010888000000422202111000000000200400001002000008010020040000100000000801002004000010036f4f400000000000000000000000000000000000000000000000082080082,0x0,0x0,0x0,3⟩,⟨0x1c5b8b000e2c000000000000000000000001a0000d000068000000000000000000068000000001a0000d00000000000080100000400800002004008010000040000000200400801000004000000000000dbd3d0000000000000000000000000000000000000000cc0000,0x0,0x0,0x0,3⟩,⟨0x716e2dc580000000000070000380001c00000000000000000001c0000000007000038000000000008010000040080000200400801000004000000020040080100000400000000000000000000000000000000dbd3d0000000000000000000000cc0,0x0,0x0,0x0,3⟩,⟨0x38b000e2c0000a00005000028000000000000000000028000000000a000050000000000030060000180300000c018030060000180000000c018030060000180000000000000000000000000000000000000000036f4f5b7a7a000000033,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_772 : Imp [] 772 9 := imp_ord_single (d_ctx := ctx_772) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_1281 : CtxD := ⟨0x3d4000f51ea0007a8f51ea3d4000f51ea3d47a8f51ea3d4000000002defe16f7f0b7bf85bdfc0000016f7f0000005bdfc00000000000000000000,0x1ea0007a8f50003d47a8f51ea0007a8f51ea3d47a8f51ea0000000016f7f0b7bf85bdfc2defe000000b7bf8000002defe000000000000000000003d4000f51ea0007a8f51ea3d4000f51ea3d47a8f51ea3d4000000002defe16f7f0b7bf85bdfc0000016f7f0000005bdfc00000000000aebaebac0,0x0,0x0,0,[⟨0x1ea0007a8f500000000000000000000000000000000000000000000160000b0000580002c000000000b0000000002c0000000000000000000000020000080100000400801002000008010020040080100200000000002defe000000000000000000000000000000000000000000000000ac0000000,0x0,0x0,0x0,3⟩,⟨0x1ea00000000000000000001ea000000000000007a8000000000000010104080820404102020800000080820000002020800000000000000000000140000500a0000280500a0140000500a0140280500a0140000000000000016f7f0000005bdfc00000000000000000000000000000000820820800,0x0,0x0,0x0,3⟩,⟨0x7a8000003d4000000000007a8001ea00000000000000000000485002428012140090a00000002428000000090a000000000000000000000004000010020000080100200400001002004008010020040000000000000000000000000000000000000000000005bdfc00000000000208208200,0x0,0x0,0x0,3⟩,⟨0xf5000000000f5000000000000003d4000001ea0000000002209011048088240441200000011048000000441200000000000000000000080000200400001002004008000020040080100200400800000000000000000000b7bf80000000000000000000000000000000000000041041040,0x0,0x0,0x0,3⟩,⟨0x3d47a8f500000000000000000000000000000000000e000070000380001c00000000070000000001c000000000000000000000010000040080000200400801000004008010020040080100000000000000016f7f000000000000000000000000000000000000000000002b000000,0x0,0x0,0x0,3⟩,⟨0x7a800000000000f5000000000f5000000000000042200211001088008440000000211000000008440000000000000000000021000084108000420841082100008410821042084108210000000002defe00000000000000000000016f7f0000000000000000000000082082080,0x0,0x0,0x0,3⟩,⟨0x1ea0007a8f5000000000000000000000000160000b0000580002c000000000b0000000002c000000000000000000000080000200400001002004008000020040080100200400800000000000000000000b7bf80000000000000000000000000000000000000000ac0000,0x0,0x0,0x0,3⟩,⟨0x1ea3d40000000000000000000180000c00006000030000000000c0000000003000000000000000000000050000140280000a014028050000140280500a0140280500000000000000000000000005bdfc0000016f7f000000000000000000000000002b000,0x0,0x0,0x0,3⟩,⟨0x7a8f51ea00000000000070000380001c0000e00000000038000000000e00000000000000000000004000010020000080100200400001002004008010020040000000000000000000000000000000000000000000005bdfc00000000000000000ac0,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_1281 : Imp [] 1281 9 := imp_ord_single (d_ctx := ctx_1281) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_1288 : CtxD := ⟨0x355000d55aa8006aad55aa800000000003556aad55aab556aad55aaadc3fd6e1fe000005b87f8000016e1fe000005b87f8000016e1fe000000000,0x1aa8006aad54003556aad5400000000001aab556aad55aab556aad556e1feb70ff000002dc3fc00000b70ff000002dc3fc00000b70ff000000000355000d55aa8006aad55aa800000000003556aad55aab556aad55aaadc3fd6e1fe000005b87f8000016e1fe000005b87f8000016e1feaeb02baeb,0x0,0x0,0,[⟨0x1aa8006aad540000000000000000000000000000000000000000000160000b0000000002c000000000b0000000002c000000000b000000000000020000080100000400801000000000000020040080100200400801002dc3fc00000000000000000000000000000000000000000000000ac0000000,0x0,0x0,0x0,3⟩,⟨0x1aa8000000000000000000000000000000000006aa000003550000010004880024000002000900000080024000002000900000080024000000000140000500a0000280500a000000000000140280500a0140280500a00000016e1fe000005b87f80000000000000000000000000000000820020820,0x0,0x0,0x0,3⟩,⟨0x6aa0000035500000000000000001aa800000000000006aa0004810424082000000902080000024082000000902080000024082000000000004000010020000080100200000000000004008010020040080100200000000000000000000000000000000000005b87f80000000000208008208,0x0,0x0,0x0,3⟩,⟨0xd5400000000d540000000000000355000001aa800000000220901104800000044120000001104800000044120000001104800000000000100000400800002004008000000000000100200400801002004008000000000000000000000000000000000000000000000016e1fe041001041,0x0,0x0,0x0,3⟩,⟨0x3556aad540000000000000000000000000000000000e000070000000001c00000000070000000001c000000000700000000000010000040080000200400800000000000010020040080100200400800000016e1fe00000000000000000000000000000000000000000002b000000,0x0,0x0,0x0,3⟩,⟨0x6aa0000000000000000000000d5400000000d54040220201100000008044000000201100000008044000000201100000000021000084108000420841080000000000021042084108210420841082dc3fc0000000000000000000016e1fe000000000000000000000082002082,0x0,0x0,0x0,3⟩,⟨0x1aab550000000000000000000180000c00000000030000000000c00000000030000000000c0000000000050000140280000a014028000000000000500a0140280500a01402800000000000000005b87f8000016e1fe00000000000000000000000002b000,0x0,0x0,0x0,3⟩,⟨0x6aad55aa8000000000007000038000000000e00000000038000000000e00000000038000000000004000010020000080100200000000000004008010020040080100200000000000000000000000000000000000005b87f80000000000000000ac0,0x0,0x0,0x0,3⟩,⟨0x3556aad540000e000070000000001c00000000070000000001c000000000700000000000100000400800002004008000000000000100200400801002004008000000000000000000000000000000000000000000000016e1fe00000002b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_1288 : Imp [] 1288 9 := imp_ord_single (d_ctx := ctx_1288) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_1296 : CtxD := ⟨0x2d5000b556a800000000002d5000b556aad55aab556aad55aab556aac2ffc00000b0bff585ff800001617fe00000585ff800001617fe000000000,0x16a8005aab54000000000016a8005aab556aad55aab556aad55aab55617fe00000585ffac2ffc00000b0bff000002c2ffc00000b0bff0000000002d5000b556a800000000002d5000b556aad55aab556aad55aab556aac2ffc00000b0bff585ff800001617fe00000585ff800001617feac0aebaeb,0x0,0x0,0,[⟨0x16a8005aab54000000000000000000000000000000000000000000016000000000580002c000000000b0000000002c000000000b000000000000020000080100000000000002000008010020040080100200400801002c2ffc00000000000000000000000000000000000000000000000ac0000000,0x0,0x0,0x0,3⟩,⟨0x16a800000000000000000016a800000000000005aa000002d5000001010480000040412202090000008082400000202090000008082400000000004000010020000000000000400001002004008010020040080100200000000000000000585ff80000000000000000000000000000000800820820,0x0,0x0,0x0,3⟩,⟨0x5aa00000000000000000005aa0016a800000000000005aa000405040000010141080a08000002028200000080a08000002028200000000000400001002000000000000040000100200400801002004008010020000000000000000000000000000000000000585ff80000000000200208208,0x0,0x0,0x0,3⟩,⟨0xb540000000000000000000000002d50000016a8000000002009000000080240401200000010048000000401200000010048000000000081000204408000000000008100020440881102204408811022044080000000000b0bff00000000000000000000000000000001617fe040041041,0x0,0x0,0x0,3⟩,⟨0x16a8005aab540000000000000000000000016000000000580002c000000000b0000000002c000000000b00000000000080000200400000000000008000020040080100200400801002004000000000000b0bff0000000000000000000000000000000000000000ac0000,0x0,0x0,0x0,3⟩,⟨0xb5400000000b5400000000b54002220000000088800444000000011100000000444000000011100000000021000084108000000000002100008410821042084108210420841082c2ffc000000000000000000001617fe000000000000000000000080082082,0x0,0x0,0x0,3⟩,⟨0x16aad50000000000000000000180000000006000030000000000c00000000030000000000c00000000000500001402800000000000050000140280500a0140280500a0140280000000000000000585ff800001617fe00000000000000000000000002b000,0x0,0x0,0x0,3⟩,⟨0x5aab556a80000000000070000000001c0000e00000000038000000000e0000000003800000000000400001002000000000000040000100200400801002004008010020000000000000000000000000000000000000585ff80000000000000000ac0,0x0,0x0,0x0,3⟩,⟨0x2d55aab540000e000000000380001c00000000070000000001c00000000070000000000010000040080000000000001000004008010020040080100200400800000000000000000000000000000000000000000000001617fe00000002b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_1296 : Imp [] 1296 9 := imp_ord_single (d_ctx := ctx_1296) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_1312 : CtxD := ⟨0x3aa754ea9d5000754ea9d53aa754ea9d53aa754ea8000000f7fe07bff03dff8000000f7fe0000003dff8000000f7fe000000000,0x1d53aa754ea8003aa754ea9d53aa754ea9d53aa7540000007bff03dff81effc0000007bff0000001effc0000007bff000000000000000000000003aa754ea9d5000754ea9d53aa754ea9d53aa754ea8000000f7fe07bff03dff8000000f7fe0000003dff8000000f7fe02baebaeb,0x0,0x0,0,[⟨0x1d53aa75400000000000000000000000000000000000000070000380001c00000000070000000001c000000000700000000000000000000000000200400801000004008010020040080100200400800000000f7fe00000000000000000000000000000000000000000002b000000,0x0,0x0,0x0,3⟩,⟨0x1d5000000000003aa000ea800000000000003aa000000000428202141010a08000000428200000010a0800000042820000000000000000000000000801002004000010020040080100200400801002000000000000000000000000000000000000003dff80000000000008208208,0x0,0x0,0x0,3⟩,⟨0x3aa000000000007540000000075400000000754000000211101088808444000000211100000008444000000211100000000000000000000000020040080100000400801002004008010020040080000000000000000000000000000f7fe000000000000000000000002082082,0x0,0x0,0x0,3⟩,⟨0x75400000000000001d5000000ea800000000000000104800824004120000000104800000004120000000104800000000000000000000000102204408810002044088110220440881102204408000000000007bff000000000000000000000000000000000f7fe001041041,0x0,0x0,0x0,3⟩,⟨0xea8003aa75400000000000000000000000000000b0000580002c000000000b0000000002c000000000b0000000000000000000000000100200400800002004008010020040080100200400000000000007bff0000000000000000000000000000000000000000ac0000,0x0,0x0,0x0,3⟩,⟨0xea800000000000003aa000001d5000000000000082400412002090000000082400000002090000000082400000000000000000000000280500a0140000500a0140280500a0140280500a00000000f7fe0000003dff80000000000000000000000000000000020820820,0x0,0x0,0x0,3⟩,⟨0xea9d50000000000000000000000000c00006000030000000000c00000000030000000000c0000000000000000000000000a014028050000140280500a0140280500a014028000000000000000003dff8000000f7fe00000000000000000000000002b000,0x0,0x0,0x0,3⟩,⟨0x3aa754ea80000000000000000380001c0000e00000000038000000000e000000000380000000000000000000000000801002004000010020040080100200400801002000000000000000000000000000000000000003dff80000000000000000ac0,0x0,0x0,0x0,3⟩,⟨0x1d53aa75400000000070000380001c00000000070000000001c000000000700000000000000000000000002004008010000040080100200400801002004008000000000000000000000000000000000000000000000000f7fe00000002b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_1312 : Imp [] 1312 9 := imp_ord_single (d_ctx := ctx_1312) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_336 : CtxD := ⟨0x27e4fc9f8000000000000027e4fc9f93f27e0009f93f0004fc9f93f383edc0000000000707dbb83eddc1f6ee0fb7707dbb83edc00000000000000,0x13f27e4fc000000000000013f27e4fc9f93f0004fc9f80027e4fc9f9c1f6e0000000000383eddc1f6ee0fb7707dbb83eddc1f6e0000000000000027e4fc9f8000000000000027e4fc9f93f27e0009f93f0004fc9f93f383edc0000000000707dbb83eddc1f6ee0fb7707dbb83edc00000e80ebaeba,0x0,0x0,0,[⟨0x13f27e4fc00000000000000000000000000000000000000000000001c00000000000000380001c0000e000070000380001c0000000000000000002004008000000000000000200400801002000008010000040080100383edc00000000000000000000000000000000000000000000000e80000000,0x0,0x0,0x0,3⟩,⟨0x13f000000000000000000013f000000000000004fc0000027e000001010480000000000202091010488082440412202091010480000000000000004008010000000000000000400801002004000010020000080100200000000000000000707db80000000000000000000000000000000800820820,0x0,0x0,0x0,3⟩,⟨0x27e000000000000000000027e0000000000000000000000000000808000000000000101000808004040020200101000808000000000000000002a0540a8000000000000002a0540a81502a0000a8150000540a815000000000000000000000383edc00000e0fb700000383edc00000400410410,0x0,0x0,0x0,3⟩,⟨0x4fc00000000000000000004fc0013f000000000000004fc000405040000000000080a08405042028210141080a08405040000000000000000400801000000000000000040080100200400001002000008010020000000000000000000000000000000000000707db80000000000200208208,0x0,0x0,0x0,3⟩,⟨0x13f27e4fc9f8000000000000000000000001e000000000000003c0001e0000f0000780003c0001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80000,0x0,0x0,0x0,3⟩,⟨0x9f8000000009f8000000009f800222000000000000044400222001110008880044400222000000000000002104208400000000000000210420841082100008410800042084108383edc000000000000000000001c1f6e000000000000000000000080082082,0x0,0x0,0x0,3⟩,⟨0x13f0000000000000000000000100000000000000020000100000800004000020000100000000000000000700e01c000000000000000700e01c0380700001c0380000e01c0380000000000000000707dbb83eddc1f6e00000000000000000000000003a000,0x0,0x0,0x0,3⟩,⟨0x4fc9f8000000000000006000000000000000c00006000030000180000c0000600000000000000000c018030000000000000000c0180300600c000030060000180300600000000000000000000000000000000e0fb7707db80000000000000000e80,0x0,0x0,0x0,3⟩,⟨0x27e4fc9f80000e000000000000001c0000e000070000380001c0000e000000000000000020040080000000000000002004008010020000080100000400801000000000000000000000000000000000000000000383edc0000000000003a,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_336 : Imp [] 336 9 := imp_ord_single (d_ctx := ctx_336) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_352 : CtxD := ⟨0x17e2fc5f80017e2fc5f8bf17e0005f8bf0002fc5f8bf0000001df6e00000077db83bedc1df6e0efb7077db83bedc00000000000000,0xbf17e2fc000bf17e2fc5f8bf0002fc5f80017e2fc5f8000000efb70000003bedc1df6e0efb7077db83bedc1df6e000000000000000000000000017e2fc5f80017e2fc5f8bf17e0005f8bf0002fc5f8bf0000001df6e00000077db83bedc1df6e0efb7077db83bedc0000003aebaeba,0x0,0x0,0,[⟨0xbf17e2fc000000000000000000000000000000000000000000e000000000380001c0000e000070000380001c0000000000000000000000000000100200400001002004008010000040080000200400800000001df6e00000000000000000000000000000000000000000003a000000,0x0,0x0,0x0,3⟩,⟨0xbf0000000000017e000000000000000000000000000000000084000000002100010800084000420002100010800000000000000000000000000002a0540a80002a0540a81502a0000a8150000540a81500000000000000000000003bedc000000efb70000003bedc00000010410410,0x0,0x0,0x0,3⟩,⟨0x17e000000000002fc000bf000000000000002fc000000000428200000010a08085040428202141010a08085040000000000000000000000000004008010000040080100200400001002000008010020000000000000000000000000000000000000077db80000000000008208208,0x0,0x0,0x0,3⟩,⟨0x2fc000000000005f8000000005f8000000005f8000000211100000008444042220211101088808444042220000000000000000000000000010020040000100200400801000004008000020040080000000000000000000000000001df6e000000000000000000000002082082,0x0,0x0,0x0,3⟩,⟨0xbf17e2fc5f800000000000000000000000000000f0000000003c0001e0000f0000780003c0001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80000,0x0,0x0,0x0,3⟩,⟨0xbf000000000000002fc0000017e00000000000008240000000209001048008240041200209001048000000000000000000000000014028050000140280500a0140000500a0000280500a00000001df6e00000077db80000000000000000000000000000000020820820,0x0,0x0,0x0,3⟩,⟨0xbf000000000000000000000000000080000000002000010000080000400002000010000000000000000000000000000700e01c0000700e01c0380700001c0380000e01c0380000000000000000077db83bedc1df6e00000000000000000000000003a000,0x0,0x0,0x0,3⟩,⟨0x2fc5f8000000000000000000030000000000c00006000030000180000c000060000000000000000000000000000c0180300000c0180300600c0000300600001803006000000000000000000000000000000000efb7077db80000000000000000e80,0x0,0x0,0x0,3⟩,⟨0x17e2fc5f800000000070000000001c0000e000070000380001c0000e00000000000000000000000000020040080000200400801002000008010000040080100000000000000000000000000000000000000000003bedc0000000000003a,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_352 : Imp [] 352 9 := imp_ord_single (d_ctx := ctx_352) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_896 : CtxD := ⟨0x1eb3d6000f59eb000000f59eb3d6000000003d67ac001eb3d600000000001b38d8d9c6c6ce363671b000000d9c6c000003671b1b38d8000000000,0xf59eb0007acf58000007acf59eb000000001eb3d6000f59eb00000000000d9c6c6ce363671b1b38d8000006ce36000001b38d8d9c6c0000000001eb3d6000f59eb000000f59eb3d6000000003d67ac001eb3d600000000001b38d8d9c6c6ce363671b000000d9c6c000003671b1b38d8c71c71c71,0x0,0x0,0,[⟨0xf59eb0007ac0000000000000000000000000000000000000000000000000d000068000340001a00000000068000000001a0000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000,0x0,0x0,0x0,3⟩,⟨0xf580000000000000000000f5800000000000003d6000001eb0000000000080824404122020910104800000404120000010104880824000000000140280000a0140000000a0140280000000002805000014028000000000001b38d8000006ce3600000000000000000000000000000000820820820,0x0,0x0,0x0,3⟩,⟨0x1eb000000f5800000000001eb0000000000000000000000000000000004840024200121000908000000024200000000908004840000000000002a0540001502a0000001502a054000000000540a80002a054000000000000000000000000003671b000000d9c6c000003671b000000410410410,0x0,0x0,0x0,3⟩,⟨0x7ac000000007ac00000000000001eb000000f58000000000000011048088240441202209000000088240000002209011048000000000081102000408810000004088110200000000102204000811020000000000000000d9c6c00000000000000000000000000000001b38d8041041041,0x0,0x0,0x0,3⟩,⟨0xf58000007ac00000000000000000000000000000000000000090000480002400012000000000480000000012000090000000000001002000008010000000080100200000000002004000010020000000000001b38d8000000000000000000000000000000000000000000031000000,0x0,0x0,0x0,3⟩,⟨0xf59eb00000000000000000000000000000000000c00006000030000180000000006000000000180000c00000000000080100000400800000004008010000000000100200000801000000000000000000d9c6c0000000000000000000000000000000000000000c40000,0x0,0x0,0x0,3⟩,⟨0x1eb0000000000000000000000000400002000010000080000000002000000000080000400000000000600c000030060000000300600c0000000000c0180000600c00000000000000000000006ce363671b000000000000000000000000000000031000,0x0,0x0,0x0,3⟩,⟨0x3d6000f58000000000000000028000140000a00005000000000140000000005000028000000000008010000040080000000400801000000000010020000080100000000000000000000000000000000000000d9c6c0000000000000000000000c40,0x0,0x0,0x0,3⟩,⟨0x1eb000000000000000400002000010000080000000002000000000080000400000000000300600001803000000018030060000000000600c00003006000000000000000000000000000000000000000000000003671b1b38d8000000031,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_896 : Imp [] 896 9 := imp_ord_single (d_ctx := ctx_896) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_2816 : CtxD := ⟨0x5760015dabb000aed5d8005760015d8005760015dabb0000015d96d564000005b5590000016d564b6ab25b5590000016d564b6ab2000000000,0x2bb000aed5d800576aec002bb000aec002bb000aed5d800000aecb6ab2000002daac800000b6ab25b5592daac800000b6ab25b5590000000000005760015dabb000aed5d8005760015d8005760015dabb0000015d96d564000005b5590000016d564b6ab25b5590000016d564b6ab24d34d34d3,0x0,0x0,0,[⟨0x2bb000aec00000000000000000000000000000000000000000000a00000000028000000000a00005000028000000000a000050000000000000000400001002000008010000040000100000400001002000000010016d564000000000000000000000000000000000000000000000004c0000000,0x0,0x0,0x0,3⟩,⟨0x2bb0000015d800000000002bb000000000000000000000000000090800000002420000000090800484002420000000090800484000000000000000540001502a0000a815000054000150000540001502a0000001500000000000000000000016d564000005b5590000016d56400000410410410,0x0,0x0,0x0,3⟩,⟨0xaec00000000aec00000000000002bb0000015d80000000022090000000882400000022090110480882400000022090110480000000000001020004088100020440800102000408001020004088100000040800000000005b55900000000000000000000000000000000b6ab2041041041,0x0,0x0,0x0,3⟩,⟨0x15d800576aec000000000000000000000000000000000160000000005800000000160000b00005800000000160000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000,0x0,0x0,0x0,3⟩,⟨0x57600000000000aec00000000aec00000000aec0422200000010888000000422202111010888000000422202111000000000000420001082100008410800042000108000420001082100000010816d564000000000000000000000b6ab2000000000000000000000082082082,0x0,0x0,0x0,3⟩,⟨0x2bb000aec000000000000000000000000a00000000028000000000a00005000028000000000a00005000000000000001000004008000020040000100000400001000004008000000040000000000005b55900000000000000000000000000000000000000004c0000,0x0,0x0,0x0,3⟩,⟨0x2bb000000000000000000008000000000200000000008000040000200000000008000040000000000000060000180300000c01800006000018000060000180300000001800000000000000000000016d564b6ab2000000000000000000000000013000,0x0,0x0,0x0,3⟩,⟨0xaed5d80000000000030000000000c00000000030000180000c00000000030000180000000000000100000400800002004000010000040000100000400800000004000000000000000000000000000000005b55900000000000000000000004c0,0x0,0x0,0x0,3⟩,⟨0xaec00002000000000080000000002000010000080000000002000010000000000000060000180300000c0180000600001800006000018030000000180000000000000000000000000000000000000000016d564b6ab2000000013,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_2816 : Imp [] 2816 9 := imp_ord_single (d_ctx := ctx_2816) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_274 : CtxD := ⟨0x2f35e6bcd79800000000002f35e6bcd79af35e6000000005e6bcd79bc3f1c00000f0fc7787e3bc3f1de1f8e00000000003c3f1de1f8e000000000,0x179af35e6bcc0000000000179af35e6bcd79af3000000002f35e6bcde1f8e00000787e3bc3f1de1f8ef0fc700000000001e1f8ef0fc70000000002f35e6bcd79800000000002f35e6bcd79af35e6000000005e6bcd79bc3f1c00000f0fc7787e3bc3f1de1f8e00000000003c3f1de1f8eec0efb03b,0x0,0x0,0,[⟨0x179af35e6bcc00000000000000000000000000000000000000000001e000000000780003c0001e0000f000000000000001e0000f000000000000020040080100000000000002004008010020040000000000400801003c3f1c00000000000000000000000000000000000000000000000ec0000000,0x0,0x0,0x0,3⟩,⟨0x179800000000000000000017980000000000000000000002f3000001010080000040402202011010088080400000000001010088080400000000004008010020000000000000400801002004008000000000080100200000000000000000787e380000000000000000000000000000000800820020,0x0,0x0,0x0,3⟩,⟨0x2f300000000000000000002f30000000000000000000000000000808000000020200101000808004040000000000000808004040000000000002204408811000000000000220440881102204400000000044088110000000000000000000003c3f1c0000000000000003c3f1c00000400410010,0x0,0x0,0x0,3⟩,⟨0x5e600000000000000000005e600179800000000000005e6000405040000010141080a084050420282000000000004050420282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200208008,0x0,0x0,0x0,3⟩,⟨0xbcc0000000000000000000000002f3000000000000000002008000000080200401002008010040000000000002008010040000000000081102204408000000000008110220440881102000000001022044080000000000f0fc700000000000000000000000000000001e1f8e040041001,0x0,0x0,0x0,3⟩,⟨0x179af35e6bcc000000000000000000000001e000000000780003c0001e0000f000000000000001e0000f00000000000080100200400000000000008010020040080100000000001002004000000000000f0fc70000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0xbcc0000000000000000000bcc002020000000080800404002020010100000000000002020010100000000021042084108000000000002104208410821042000000000420841083c3f1c000000000000000000001e1f8e000000000000000000000080082002,0x0,0x0,0x0,3⟩,⟨0x179af30000000000000000000180000000006000030000180000c00000000000000180000c00000000000700e01c038000000000000700e01c0380700e0000000000e01c0380000000000000000787e3bc3f1de1f8e00000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x2f35e6bcc0000e000000000380001c0000e00007000000000000000e0000700000000000300600c018000000000000300600c018030060000000000600c018000000000000000000000000000000000000000003c3f1de1f8e00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_274 : Imp [] 274 9 := imp_ord_single (d_ctx := ctx_274) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_290 : CtxD := ⟨0x1f33e67ccf99f33e67ccf99f33e6000000003e67ccf98000001ff8e0ffc707fe383ff1c1ff8e000000000003ff1c1ff8e000000000,0xf99f33e67ccf99f33e67ccf99f3000000001f33e67cc000000ffc707fe383ff1c1ff8e0ffc7000000000001ff8e0ffc7000000000000000000001f33e67ccf99f33e67ccf99f33e6000000003e67ccf98000001ff8e0ffc707fe383ff1c1ff8e000000000003ff1c1ff8e03befb03b,0x0,0x0,0,[⟨0xf99f33e67cc000000000000000000000000000000000000000f0000780003c0001e0000f000000000000001e0000f00000000000000000000000100200400801002004008010020000000000200400800000001ff8e00000000000000000000000000000000000000000003b000000,0x0,0x0,0x0,3⟩,⟨0xf9800000000001f300000000000000000000000000000000008400042000210001080008400000000000001080008400000000000000000000000220440881102204408811022044000000000440881100000000000000000000003ff1c00000000000000003ff1c00000010410010,0x0,0x0,0x0,3⟩,⟨0x1f3000000000003e6000f9800000000000003e6000000000428202141010a080850404282000000000000850404282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208008,0x0,0x0,0x0,3⟩,⟨0x3e6000000000007cc00000000000000000007cc000000210101080808404042020210100000000000042020210100000000000000000000010020040080100200400801002000000000020040080000000000000000000000000001ff8e000000000000000000000002082002,0x0,0x0,0x0,3⟩,⟨0x7cc00000000000001f30000000000000000000000010400082000410002080010400000000000002080010400000000000000000000008110220440881102204408811020000000010220440800000000000ffc7000000000000000000000000000000001ff8e001041001,0x0,0x0,0x0,3⟩,⟨0xf99f33e67cc00000000000000000000000000000f0000780003c0001e0000f000000000000001e0000f000000000000000000000008010020040080100200400801000000000010020040000000000000ffc70000000000000000000000000000000000000000ec0000,0x0,0x0,0x0,3⟩,⟨0xf980000000000000000000001f3000000000000080400402002010010080080400000000000010080080400000000000000000000140280500a0140280500a014028000000000280500a00000001ff8e0000007fe380000000000000000000000000000000020820020,0x0,0x0,0x0,3⟩,⟨0xf99f30000000000000000000000000c00006000030000180000c00000000000000180000c0000000000000000000000700e01c0380700e01c0380700e0000000000e01c038000000000000000007fe383ff1c1ff8e00000000000000000000000003b000,0x0,0x0,0x0,3⟩,⟨0x1f33e67cc00000000070000380001c0000e00007000000000000000e000070000000000000000000000300600c0180300600c018030060000000000600c0180000000000000000000000000000000000000000003ff1c1ff8e00000003b,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_290 : Imp [] 290 9 := imp_ord_single (d_ctx := ctx_290) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_784 : CtxD := ⟨0x2fb5f60017d800000000002fb5f60017d8005f6bed7dafb5f60017db435f400000d0d7d686beb435f5a1afad0d7d000003435f5a1afa000000000,0x17dafb000bec000000000017dafb000bec002fb5f6bed7dafb000beda1afa00000686beb435f5a1afad0d7d686be800001a1afad0d7d0000000002fb5f60017d800000000002fb5f60017d8005f6bed7dafb5f60017db435f400000d0d7d686beb435f5a1afad0d7d000003435f5a1afacc0cf3cf3,0x0,0x0,0,[⟨0x17dafb000bec00000000000000000000000000000000000000000001a00000000068000340001a0000d000068000000001a0000d000000000000020040000100000000000002004000010000040080100200400001003435f400000000000000000000000000000000000000000000000cc0000000,0x0,0x0,0x0,3⟩,⟨0x17d800000000000000000017d800000000000005f6000002fb000001010480000040412202091010488082440412000001010488082400000000004008000020000000000000400800002000008010020040080000200000000000000000686be80000000000000000000000000000000800820820,0x0,0x0,0x0,3⟩,⟨0x2fb00000000000000000002fb0000000000000000000000000000808000000020200101000808004040020200000000808004040000000000002a054000150000000000002a054000150000540a81502a054000150000000000000000000003435f400000d0d7d000003435f400000400410410,0x0,0x0,0x0,3⟩,⟨0xbec0000000000000000000000002fb0000017d8000000002009000000080240401202009010048080240000002009010048000000000081102000408000000000008110200040800102204408811020004080000000000d0d7d00000000000000000000000000000001a1afa040041041,0x0,0x0,0x0,3⟩,⟨0x17dafb000bec000000000000000000000001a00000000068000340001a0000d000068000000001a0000d00000000000080100000400000000000008010000040000100200400801000004000000000000d0d7d0000000000000000000000000000000000000000cc0000,0x0,0x0,0x0,3⟩,⟨0xbec00000000bec00000000bec002220000000088800444002220011100088800000002220011100000000021042000108000000000002104200010800042084108210420001083435f4000000000000000000001a1afa000000000000000000000080082082,0x0,0x0,0x0,3⟩,⟨0x2fb0000000000000000000080000000002000010000080000400002000000000080000400000000000700e000038000000000000700e0000380000e01c0380700e0000380000000000000000686beb435f5a1afa000000000000000000000000033000,0x0,0x0,0x0,3⟩,⟨0x5f6bed7d80000000000070000000001c0000e000070000380001c0000000007000038000000000008010000040000000000000801000004000010020040080100000400000000000000000000000000000000d0d7d0000000000000000000000cc0,0x0,0x0,0x0,3⟩,⟨0x2fb000bec0000a00000000028000140000a00005000028000000000a0000500000000000300600001800000000000030060000180000600c01803006000018000000000000000000000000000000000000000003435f5a1afa000000033,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_784 : Imp [] 784 10 := imp_ord_single (d_ctx := ctx_784) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def ctx_800 : CtxD := ⟨0x1fb0007ecfd9fb3f6000fd8003f67ecfd9fb3f6000fd80000017afa0bd7d05ebe82f5f417afa0bd7d0000002f5f417afa000000000,0xfd8003f67ecfd9fb0007ec001fb3f67ecfd9fb0007ec000000bd7d05ebe82f5f417afa0bd7d05ebe80000017afa0bd7d000000000000000000001fb0007ecfd9fb3f6000fd8003f67ecfd9fb3f6000fd80000017afa0bd7d05ebe82f5f417afa0bd7d0000002f5f417afa033cf3cf3,0x0,0x0,0,[⟨0xfd8003f67ec000000000000000000000000000000000000000b0000580002c000160000b00005800000000160000b000000000000000000000001000004008010020000080000200400801002000008000000017afa000000000000000000000000000000000000000000033000000,0x0,0x0,0x0,3⟩,⟨0xfd800000000001fb000000000000000000000000000000000084000420002100010800084000420000000010800084000000000000000000000002a0000a81502a054000150000540a81502a0540001500000000000000000000002f5f4000000bd7d0000002f5f400000010410410,0x0,0x0,0x0,3⟩,⟨0x3f6000000000007ec000000007ec000000007ec0000002111010888084440422202111010888000000422202111000000000000000000000100000400801002000008000020040080100200000800000000000000000000000000017afa000000000000000000000002082082,0x0,0x0,0x0,3⟩,⟨0x7ec00000000000001fb000000fd80000000000000010480082400412002090010480082400000002090010480000000000000000000008100020440881102000408001022044088110200040800000000000bd7d0000000000000000000000000000000017afa001041041,0x0,0x0,0x0,3⟩,⟨0xfd9fb0007ec00000000000000000000000000000d000068000340001a0000d000068000000001a0000d000000000000000000000008000020040080100000400001002004008010000040000000000000bd7d0000000000000000000000000000000000000000cc0000,0x0,0x0,0x0,3⟩,⟨0xfd800000000000003f6000001fb000000000000082400412002090010480082400412000000010480082400000000000000000000140000500a0140280000a0000280500a0140280000a000000017afa0000005ebe80000000000000000000000000000000020820820,0x0,0x0,0x0,3⟩,⟨0x1fb000000000000000000000000040000200001000008000040000200000000008000040000000000000000000000700001c0380700e0000380000e01c0380700e000038000000000000000005ebe82f5f417afa000000000000000000000000033000,0x0,0x0,0x0,3⟩,⟨0x3f67ecfd80000000000000000380001c0000e000070000380001c00000000070000380000000000000000000000800002004008010000040000100200400801000004000000000000000000000000000000000bd7d0000000000000000000000cc0,0x0,0x0,0x0,3⟩,⟨0x1fb0007ec0000000005000028000140000a00005000028000000000a000050000000000000000000000300000c018030060000180000600c018030060000180000000000000000000000000000000000000000002f5f417afa000000033,0x0,0x0,0x0,3⟩]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_800 : Imp [] 800 10 := imp_ord_single (d_ctx := ctx_800) (Q := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by simp) (by decide +kernel)
def Qcore : List (ℕ × ℕ) := [(257, 12), (258, 11), (260, 11), (264, 12), (272, 12), (288, 12), (320, 11), (384, 11), (768, 12), (1280, 10), (2304, 11), (268, 9), (772, 9), (1281, 9), (1288, 9), (1296, 9), (1312, 9), (336, 9), (352, 9), (896, 9), (2816, 9), (274, 9), (290, 9), (784, 10), (800, 10)]
lemma Qcore_ok : ∀ e ∈ Qcore, Imp [] e.1 e.2 := by
  intro e he
  simp only [Qcore, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact imp_257
  · exact imp_258
  · exact imp_260
  · exact imp_264
  · exact imp_272
  · exact imp_288
  · exact imp_320
  · exact imp_384
  · exact imp_768
  · exact imp_1280
  · exact imp_2304
  · exact imp_268
  · exact imp_772
  · exact imp_1281
  · exact imp_1288
  · exact imp_1296
  · exact imp_1312
  · exact imp_336
  · exact imp_352
  · exact imp_896
  · exact imp_2816
  · exact imp_274
  · exact imp_290
  · exact imp_784
  · exact imp_800
def ctx_core : CtxD := ⟨0x3ff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffe000000000,0x1ffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff0000000003ff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffeefbefbefb,0x10842108421084210842108421084210,0x139d294a5294a5294a4a7194a318ca51,0,[⟨0x1ffbff7feffc00000000000000000000000000000000000000000001e0000f0000780003c0001e0000f0000780003c0001e0000f000000000000020040080100200400801002004008010020040080100200400801003ffffc00000000000000000000000000000000000000000000000ec0000000,0x1004000040100000000000002000000,0x0,0x1004000040100000000000002000000,3⟩,⟨0x1ff80000000000000000001ff800000000000007fe000003ff0000010104880824404122020910104880824404122020910104880824000000000140280500a0140280500a0140280500a0140280500a0140280500a0000001ffffe000007ffff80000000000000000000000000000000820820820,0x10000000000004000000000000,0x0,0x10000000000004000000000000,3⟩,⟨0x3ff000001ff800000000003ff0000000000000000000000000000908004840024200121000908004840024200121000908004840000000000002a0540a81502a0540a81502a0540a81502a0540a81502a0540a8150000000000000000000003ffffc00000fffff000003ffffc00000410410410,0x108420000200000000000,0x0,0x108420000200000000000,3⟩,⟨0x7fe000003ff000000000007fe001ff800000000000007fe000485042428212141090a08485042428212141090a084850424282000000000004008010020040080100200400801002004008010020040080100200000000000000000000000000000000000007ffff80000000000208208208,0x1080010800000001000010000000000,0x0,0x1080010800000001000010000000000,3⟩,⟨0xffc00000000ffc00000000000003ff000001ff8000000002209011048088240441202209011048088240441202209011048000000000081102204408811022044088110220440881102204408811022044080000000000fffff00000000000000000000000000000001ffffe041041041,0x42000000000000040000000,0x0,0x42000000000000040000000,3⟩,⟨0x1ffbff7feffc0000000000000000000000000000000001e0000f0000780003c0001e0000f0000780003c0001e0000f0000000000001002004008010020040080100200400801002004008010020040080000001ffffe00000000000000000000000000000000000000000003b000000,0x80200002008000000000000100000,0x0,0x80200002008000000000000100000,3⟩,⟨0x7fe00000000000ffc00000000ffc00000000ffc042220211101088808444042220211101088808444042220211100000000021042084108210420841082104208410821042084108210420841083ffffc000000000000000000001ffffe000000000000000000000082082082,0x800000000000000800000000,0x0,0x800000000000000800000000,3⟩,⟨0x1ffbff7feffc000000000000000000000001e0000f0000780003c0001e0000f0000780003c0001e0000f00000000000080100200400801002004008010020040080100200400801002004000000000000fffff0000000000000000000000000000000000000000ec0000,0x400080000000008000,0x0,0x400080000000008000,3⟩,⟨0x1ffbff0000000000000000000180000c00006000030000180000c00006000030000180000c00000000000700e01c0380700e01c0380700e01c0380700e01c0380700e01c03800000000000000007ffffbffffdffffe00000000000000000000000003b000,0x1080000000000400,0x0,0x1080000000000400,3⟩,⟨0x7feffdff80000000000070000380001c0000e000070000380001c0000e0000700003800000000000c0180300600c0180300600c0180300600c0180300600c0180300600000000000000000000000000000000fffff7ffff80000000000000000ec0,0x4200000000000000000000000020,0x0,0x4200000000000000000000000020,3⟩,⟨0x3ff7feffc0000e000070000380001c0000e000070000380001c0000e0000700000000000300600c0180300600c0180300600c0180300600c0180300600c018000000000000000000000000000000000000000003ffffdffffe00000003b,0x20000000000000001,0x0,0x20000000000000001,3⟩]⟩
def Mcore : List (ℕ × ℕ × ℕ) := [(0x4000000000000000044000041000000000001000024000000000000000000000000000000000000000000008004000000004000, 0x4000000000000000044000041000000000001000024000000000000000000000000000000000000000000008004000000004000, 1), (0x24000080020010000000000000000000200100000000008004120090000000080000000000000000000004000000000000120002400000000000000001000024, 0x24000080020010000000000004000000200100000044008045120090000001080024000000000000000004000000000000120002400000008004000003004024, 0), (0x24000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000, 0x24000000000024000080020010000000000004000000200100000044008045120090000001090024000000000000000004000000000000120002400000008004000027404024, 0), (0x10000000000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000, 0x24000000000024000080020010000000010004000110200104000044008045120090000001090024000000000000400004000000000000120002400000018004000027404024, 0), (0x10000000000000000000000000000000000000000000000100000000000000000000000000000000000000000, 0x24000000000024000080020010000000010004000110200104010044008045120090000001090024000000000004400004100000000000120002400000018004000027404024, 0), (0x20000000000000000000, 0x24000000000024000080020010000000010004020110200104010044008045120090000001090024000000000004400004100000000000120002400020018004000027404024, 0), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2400000000002400008002001000000001000402011020010401004400c045120090000001090024000000000004400004100000000004120002400020018004000027404024, 0), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2400000000002400008002001000000001000402011020010401004410c045120090000001090024000000000004400004100000000004120006400020018004000027404024, 0), (0x4000000000000000000000000000000000000000000000000000000000000000000000, 0x2400000000002400008002001000000001000402011020010401004410c045120090004001090024000000000004400004100000000004120006400020018004100027404024, 0), (0x8000100000000000000000000000000000000000000000000000000000000000000001000001000000000000040000, 0x2400000000002400008002001000000001000422011020810411004410c045120090004001090024000000000004400004100000000004120047500021018005100027444024, 0)]
def symBits : List ℕ := [0,5,934,3,4,1,6,11,934,9,10,7,12,17,934,15,16,13,18,23,934,21,22,19,30,35,934,33,34,31,24,29,934,27,28,25,934,39,38,37,40,42,41,43,44,48,46,47,45,53,56,54,55,49,51,52,50,934,60,59,58,61,63,62,64,65,69,67,68,66,74,77,75,76,70,72,73,71,934,81,80,79,82,84,83,85,86,90,88,89,87,95,98,96,97,91,93,94,92,934,102,101,100,103,105,104,106,107,111,109,110,108,116,119,117,118,112,114,115,113,934,165,164,163,166,168,167,169,170,174,172,173,171,179,182,180,181,175,177,178,176,934,144,143,142,145,147,146,148,149,153,151,152,150,158,161,159,160,154,156,157,155,934,123,122,121,124,126,125,127,128,132,130,131,129,137,140,138,139,133,135,136,134,934,186,185,184,187,189,188,190,191,195,193,194,192,200,203,201,202,196,198,199,197,934,228,227,226,229,231,230,232,233,237,235,236,234,242,245,243,244,238,240,241,239,934,207,206,205,208,210,209,211,212,216,214,215,213,221,224,222,223,217,219,220,218,934,269,270,271,272,275,274,273,276,278,277,934,258,259,260,261,264,263,262,265,267,266,934,247,248,249,250,253,252,251,254,256,255,934,280,281,282,283,286,285,284,287,289,288,934,302,303,304,305,308,307,306,309,311,310,934,291,292,293,294,297,296,295,298,300,299,934,313,314,315,316,319,318,317,320,322,321,934,324,325,326,327,330,329,328,331,333,332,934,368,369,370,371,374,373,372,375,377,376,934,346,347,348,349,352,351,350,353,355,354,934,357,358,359,360,363,362,361,364,366,365,934,335,336,337,338,341,340,339,342,344,343,934,423,424,425,426,429,428,427,430,432,431,934,456,457,458,459,462,461,460,463,465,464,934,434,435,436,437,440,439,438,441,443,442,934,445,446,447,448,451,450,449,452,454,453,934,379,380,381,382,385,384,383,386,388,387,934,401,402,403,404,407,406,405,408,410,409,934,412,413,414,415,418,417,416,419,421,420,934,390,391,392,393,396,395,394,397,399,398,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,934,506,505,504,507,509,508,510,511,515,513,514,512,520,523,521,522,516,518,519,517,934,527,526,525,528,530,529,531,532,536,534,535,533,541,544,542,543,537,539,540,538,934,548,547,546,549,551,550,552,553,557,555,556,554,562,565,563,564,558,560,561,559,934,569,568,567,570,572,571,573,574,578,576,577,575,583,586,584,585,579,581,582,580,934,632,631,630,633,635,634,636,637,641,639,640,638,646,649,647,648,642,644,645,643,934,611,610,609,612,614,613,615,616,620,618,619,617,625,628,626,627,621,623,624,622,934,590,589,588,591,593,592,594,595,599,597,598,596,604,607,605,606,600,602,603,601,934,653,652,651,654,656,655,657,658,662,660,661,659,667,670,668,669,663,665,666,664,934,695,694,693,696,698,697,699,700,704,702,703,701,709,712,710,711,705,707,708,706,934,674,673,672,675,677,676,678,679,683,681,682,680,688,691,689,690,684,686,687,685,934,736,737,738,739,742,741,740,743,745,744,934,725,726,727,728,731,730,729,732,734,733,934,714,715,716,717,720,719,718,721,723,722,934,747,748,749,750,753,752,751,754,756,755,934,769,770,771,772,775,774,773,776,778,777,934,758,759,760,761,764,763,762,765,767,766,934,780,781,782,783,786,785,784,787,789,788,934,791,792,793,794,797,796,795,798,800,799,934,835,836,837,838,841,840,839,842,844,843,934,813,814,815,816,819,818,817,820,822,821,934,824,825,826,827,830,829,828,831,833,832,934,802,803,804,805,808,807,806,809,811,810,934,890,891,892,893,896,895,894,897,899,898,934,923,924,925,926,929,928,927,930,932,931,934,901,902,903,904,907,906,905,908,910,909,934,912,913,914,915,918,917,916,919,921,920,934,846,847,848,849,852,851,850,853,855,854,934,868,869,870,871,874,873,872,875,877,876,934,879,880,881,882,885,884,883,886,888,887,934,857,858,859,860,863,862,861,864,866,865,934]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sym_ok : symPairOK symBits symBits (projectedWires [] 256) 256 = true := by decide +kernel
def coreSyms : List (List ℕ) := [symBits]
lemma coreSyms_ok : ∀ s ∈ coreSyms, transferOK s (projectedWires [] 256) (projectedWires [] 256) 256 256 = true ∧
    (∀ x y, Gen 256 x → Gen 256 y → mapBits s x = mapBits s y → x = y) ∧
    (∀ x, Gen 256 x → mapBits s x ∈ WZ [] 256 → x ∈ WZ [] 256) := by
  intro s hs; simp only [coreSyms, List.mem_singleton] at hs; rw [hs]; exact symPairOK_spec sym_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mcore_full : mFullGroupOrd coreSyms (projectedWires [] 256) Mcore = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s0 : chk0OrdD ctx_core 13 0 0x4000000000000000044000041000000000001000024000000000000000000000000000000000000000000008004000000004000 0x4000000000000000044000041000000000001000024000000000000000000000000000000000000000000008004000000004000 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s1 : chk0OrdD ctx_core 13 0 0x24000080020010000000000000000000200100000000008004120090000000080000000000000000000004000000000000120002400000000000000001000024 0x24000080020010000000000004000000200100000044008045120090000001080024000000000000000004000000000000120002400000008004000003004024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s2 : chk0OrdD ctx_core 13 0 0x24000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000 0x24000000000024000080020010000000000004000000200100000044008045120090000001090024000000000000000004000000000000120002400000008004000027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s3 : chk0OrdD ctx_core 13 0 0x10000000000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000 0x24000000000024000080020010000000010004000110200104000044008045120090000001090024000000000000400004000000000000120002400000018004000027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s4 : chk0OrdD ctx_core 13 0 0x10000000000000000000000000000000000000000000000100000000000000000000000000000000000000000 0x24000000000024000080020010000000010004000110200104010044008045120090000001090024000000000004400004100000000000120002400000018004000027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s5 : chk0OrdD ctx_core 13 0 0x20000000000000000000 0x24000000000024000080020010000000010004020110200104010044008045120090000001090024000000000004400004100000000000120002400020018004000027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s6 : chk0OrdD ctx_core 13 0 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2400000000002400008002001000000001000402011020010401004400c045120090000001090024000000000004400004100000000004120002400020018004000027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s7 : chk0OrdD ctx_core 13 0 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2400000000002400008002001000000001000402011020010401004410c045120090000001090024000000000004400004100000000004120006400020018004000027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s8 : chk0OrdD ctx_core 13 0 0x4000000000000000000000000000000000000000000000000000000000000000000000 0x2400000000002400008002001000000001000402011020010401004410c045120090004001090024000000000004400004100000000004120006400020018004100027404024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core_s9 : chk0OrdD ctx_core 13 0 0x8000100000000000000000000000000000000000000000000000000000000000000001000001000000000000040000 0x2400000000002400008002001000000001000422011020810411004410c045120090004001090024000000000004400004100000000004120047500021018005100027444024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp_core : Imp [] 256 14 := imp_of_group_ord (d_ctx := ctx_core) (Q := Qcore) (syms := coreSyms) (by decide +kernel) (by decide +kernel) coreSyms_ok (by decide +kernel) (by decide) Qcore_ok Mcore Mcore_full (by
  intro p hp
  simp only [Mcore, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact imp_core_s0
  · exact imp_core_s1
  · exact imp_core_s2
  · exact imp_core_s3
  · exact imp_core_s4
  · exact imp_core_s5
  · exact imp_core_s6
  · exact imp_core_s7
  · exact imp_core_s8
  · exact imp_core_s9
)

def targetA (u : Fin 6) (v : Fin 6) : Bool := Nat.testBit 2685871633 (6 * u.val + v.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mz0_lt : mz 0 < 2 ^ (2 * NN) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bit_agree : (List.range (2 * NN)).all (fun k =>
    !(mz 0).testBit k ||
    (List.range 36).any (fun p =>
      ((tz 0).testBit k == Nat.testBit 2685871633 p) &&
      rawP.all (fun w => w.testBit k == w.testBit p))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma init_oneEach : ∀ (u : Fin 6) (v : Fin 6),
    rawP.map (fun w => w.testBit (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by decide +kernel

lemma circuit_to_sol (D : PEqualNP.CircuitLowerBounds.Circuit)
    (hD : PEqualNP.MetaComplexity.Monotone2 D) (hsz : D.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents targetA D) :
    Sol Z0 (mz 0) (tz 0) 14 (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx; simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx; simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hD' : ∀ g ∈ gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2 := by
    intro g hg; obtain ⟨hop, hlen⟩ := hD g hg
    refine ⟨?_, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    tauto
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1]
    cases hk : (mz 0).testBit k with
    | false =>
      simp only [Bool.and_false]
      have : (tz 0).testBit k = false := by simp [tz, hk]
      exact this.symm
    | true =>
      simp only [Bool.and_true]
      have hklt : k < 2 * NN := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le mz0_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [this] at hk; simp at hk
      have hag := List.all_eq_true.1 bit_agree k (List.mem_range.2 hklt)
      simp only [hk, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hag
      obtain ⟨p, hp_lt, ht_eq, hw_eq⟩ := hag
      let u : Fin 6 := ⟨p / 6, by omega⟩
      let v : Fin 6 := ⟨p % 6, by omega⟩
      have hp_eq : 6 * u.val + v.val = p := by change 6 * (p / 6) + p % 6 = p; omega
      have hmap : init.map (fun x => x.testBit k) = PEqualNP.Represents.oneEach u v := by
        rw [← init_oneEach u v, hp_eq]
        simp only [init, List.map_map, Function.comp_def]
        refine List.map_congr_left fun w hw => ?_
        rw [Nat.testBit_and, hk, Bool.and_true, hw_eq w hw]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD', hmap]
      have hr := hrep u v
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (PEqualNP.Represents.oneEach u v)).getD out false = targetA u v at hr
      rw [hr, targetA, hp_eq, ← ht_eq]
  have hsol := ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
  exact hsol.mono hsz subset_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mcore_sub_m0 : mz 256 &&& mz 0 = mz 256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fw_uniq_0 : rawP.all (fun x => !(x.testBit 20 && !x.testBit 19) || (x == rawP.getD 8 0)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fw_kill_0 : (rawP.getD 8 0 &&& mz 0) &&& mz 256 = 0 := by decide +kernel
def forcedWires : List ℕ := [rawP.getD 8 0 &&& mz 0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma forcedWires_nodup : forcedWires.Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no_sol_0 : ¬ Sol Z0 (mz 0) (tz 0) 14 (C (mz 0) (WZ [] 0)) := by
  intro hsol
  classical
  have hex : ∃ q, Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := ⟨14, hsol⟩
  have hqB : Nat.find hex ≤ 14 := Nat.find_min' hex hsol
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have ht0 : t = 0 := hl.t_zero
  subst ht0
  have hCS : C (mz 0) (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0) := by rintro x (hx | hx); exacts [hS hx, Or.inr hx]
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz 0) (tz 0) k 0 S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hbd : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx; rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (by decide +kernel) (by decide +kernel) hbd
  have hSW : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx; rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hfw_0 : rawP.getD 8 0 &&& mz 0 ∈ S := by
    have hm_y : (mz 0).testBit 20 = true := by decide +kernel
    have hm_n : (mz 0).testBit 19 = true := by decide +kernel
    obtain ⟨w, hwS, wy, wn⟩ := hl.cov2 (a := 20) (b := 19) (by decide +kernel) (by decide +kernel)
    obtain ⟨x, hxraw, rfl⟩ := hSW hwS
    simp only [rawL, List.map_nil, List.append_nil] at hxraw
    rw [Nat.testBit_and, hm_y, Bool.and_true] at wy
    rw [Nat.testBit_and, hm_n, Bool.and_true] at wn
    have hxeq := List.all_eq_true.1 fw_uniq_0 x hxraw
    simp only [wy, wn, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hxeq
    rwa [← hxeq]
  have hsubF : forcedWires.toFinset ⊆ S.filter (Cst (mz 256)) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    simp only [forcedWires, List.mem_singleton] at hx; rw [hx]
    exact Finset.mem_filter.2 ⟨hfw_0, Or.inl fw_kill_0⟩
  have hcardF : 1 ≤ (S.filter (Cst (mz 256))).card := by
    have h1 := Finset.card_le_card hsubF
    rw [List.toFinset_card_of_nodup forcedWires_nodup] at h1
    exact h1
  have hTc0 : tz 0 &&& mz 256 ≠ 0 := by rw [tz_sub mcore_sub_m0]; decide +kernel
  have hTc1 : tz 0 &&& mz 256 ≠ mz 256 := by rw [tz_sub mcore_sub_m0]; decide +kernel
  obtain ⟨q, hq, hsolC⟩ := hm.const mcore_sub_m0 hTc0 hTc1
  rw [tz_sub mcore_sub_m0] at hsolC
  exact imp_core q (by omega) (hsolC.mono le_rfl (C_mono (Im_WZ mcore_sub_m0 hSW)))
end cert
end PEqualNP.Outside.L_meta_80311

theorem PEqualNP.Outside.L_meta_80311 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2685871633 (6 * i.val + j.val)) C)) := by
  rintro ⟨D, hD, _, hsz, hrep⟩
  exact PEqualNP.Outside.L_meta_80311.no_sol_0 (PEqualNP.Outside.L_meta_80311.circuit_to_sol D hD hsz hrep)
