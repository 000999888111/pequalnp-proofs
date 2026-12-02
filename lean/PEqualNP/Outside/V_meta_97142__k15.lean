import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97142__k15_aux
def bigNat_0 : Nat := 0x55d5ddbff575d76aebaeddbff6dabb76bff76bff5ffb76bff5ffb5ffb6ffbffddffeeeebffddffeeeebbaeeabffdddfff6eebadddd75bbffedbb7500000000000000000000000000000000
def bigNat_1 : Nat := 0x40022001111400220011114451154002220009114522228a440012448a00000000000000000000000000000000
def bigNat_2 : Nat := 0xaa2a22400a8a2895145122400925448940089400a00489400a004a004900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def bigNat_3 : Nat := 0x4040180010417620ba0c18006d88306bff068005ffb06bff40035ffb6ffad6c02b622e056c56b602e0b82e2836c440db22e0a5c4570b84ae4b97500000000000000000000000000000000040401a20104032201a041a40248010224602a4012290224552011219290bffc000000e00001ffe00e0380e080000000000e001c00703800003871aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def bigNat_4 : Nat := 0x10101c000405d068082edc0006da387080070bff4003708005ffb40036ff8494564a0e22c94024a2e2388e228494893a5042b8c49c158935a18b150000000000000000000000000000000010101c145400d04808069c1864901830991301974c92309920cba4cc246700001ffe0e03ffc00000e0380e02000001fff00038c01c0183ffe18304cccccccccccccccccccccccccccccccc
def bigNat_5 : Nat := 0x4015c0000570170ae02e1dbff0c28076000760005ff8760005ff85ff86000a58972ce040a58972ce40112ee82e581c5160e43a09c87501adcc1370000000000000000000000000000000004015c01294301502602a0c95b0c28056161741624b58561624b584b6865a00001ffee0000001ffee00000ee83ffc1c0000e03a01c07403ffec0370f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def bigNat_6 : Nat := 0x55c000000575c00aeb801dbff602bb0000076bff000076bff00005ffb0002ea9c5544402ea9c5544043ba4482ea9c062a0ee9081dd2011b6cdb8200000000000000000000000000000000055c0002491554008aa80152ab602ab002a156aab151074aab151055730aa3ffdc0000003ffdc0000003ba0003ffdc00000ee8001dd0003ffedb800ff00ff00ff00ff00ff00ff00ff00ff00
def bigNat_7 : Nat := 0x55d5ddbff000000aebaec0000002bb76bff00000000076bff5ffb000000031311898888bd31de98eee8208003731ddbcc6082011dd75ba470022000000000000000000000000000000000050c4cc87e000000aeb2cc00cc002ba668fa000f00780668fc47e3078003c000000000003ffddffeeee8000003ffdddfff6000001dd75b800000000ffff0000ffff0000ffff0000ffff0000
def bigNat_8 : Nat := 0x55d5ddbff575d760000000000002bb76bff76bff5ffb00000000000000003dc1dee0eeeb1c118e0888a0008037c1ddbf06eebadc104022780100400000000000000000000000000000000045515538e575966000000030c002b374b3c66b3c59e300330198019800cc3ffddffeeee800000000000000003ffdddfff6eebadc00000000000000ffffffff00000000ffffffff00000000
def bigNat_9 : Nat := 0x55d5ddbff575d76aebaeddbff6d8000000000000000000000000000000003e01df00eeebe01df00eeebbaeeab80111c0048000010000038008000000000000000000000000000000000000159599bf0565d76acbaed9bf06d800003c0003c01e00003c01e001e000f03ffddffeeeebffddffeeeebbaeea800000000000000000000000000000ffffffffffffffff0000000000000000
def bigNat_10 : Nat := 0x55d5ddbff575d76aebaeddbff6dabb76bff76bff5ffb76bff5ffb5ffb6ffbffddffeeeebffddffeeeebbaeeabffdddfff6eebadddd75bbffedbb7500000357053707771115135715375777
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

lemma Steps.sol {m T q u S} (h : Steps m T q u S) : Sol Z0 m T q S := by
  induction h with
  | done h => exact .done h
  | un ha _ ih => exact .un ha ih
  | bi ha hb _ ih => exact .bi ha hb (al0 _ _ _) ih

def NoShort (m T k t : ℕ) (S : Set ℕ) : Prop :=
  ∀ q u, u ≤ t → q < k → q + t ≤ k + u → ¬ Steps m T q u S

lemma NoShort.of_sol {m T k t : ℕ} {S : Set ℕ} (h : ∀ q < k, ¬ Sol Z0 m T q S) : NoShort m T k t S :=
  fun q _ _ hq _ hs => h q hq hs.sol

lemma NoShort.mono {m T k t : ℕ} {S S' : Set ℕ} (h : NoShort m T k t S') (hs : S ⊆ S') : NoShort m T k t S :=
  fun q u hu hq hqt st => h q u hu hq hqt (st.widen hs)
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Live.steps {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Steps m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (ih.widen ?_)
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
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ NoShort m T k t (C m S)
lemma Un.steps {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hqt hs => hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hqt hs => hm (q + 1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k t le_rfl (by omega) (by omega)
  refine hl.steps.widen fun x hx => ?_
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
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht'
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (t2 + 1) (by omega) (by omega) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.steps.widen fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht']; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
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
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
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
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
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
        apply hm (k0 + 1 + 1 + 1) (t0 + 2) (by omega) (by omega) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.steps.widen fun x hx => ?_))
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
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hu, hq, hs⟩ := h.projectCount (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q u hu (by omega) (by omega) hs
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
    (hm : NoShort m T (k + 1) t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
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
    (hm : NoShort m T (k + 1) (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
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
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : NoShort m T k 0 (C m (S : Set ℕ)))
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
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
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
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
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
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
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
def NN : Nat := 600
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def flag2 (d : Bool) (l o : Nat) (w : W) : Nat :=
  Bool.rec (motive := fun _ => Nat) (flag false l o w)
    (Bool.rec (motive := fun _ => Nat) (flag false l o w) (flag true l o w)
      (Nat.beq (Nat.land (sp false l w.s) o) 0)) d
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (d : Bool) (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag2 d l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def fhit (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e _ ih => Bool.rec (motive := fun _ => List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (anyE (fhit f t))) m
def clq4 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (clq3 (fhit f t))) m
def clq5 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (clq4 (fhit f t))) m
def clq6 (m : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (clq5 (fhit f t))) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (d : Bool) (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag2 d l o w)) v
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
def pos (t : Nat) : Bool := match t with | 0 => false | _+1 => true
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def frz (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun w _ ih => ⟨w.s, w.a, w.b, w.c, 3⟩ :: ih) v
def max0 (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih (Bool.rec (motive := fun _ => Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def midO (thr : Nat) (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (mid f m g e n z v a c da dc s x y) false (Nat.ble s thr)
def nodeO (thr : Nat) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (midO thr f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | n+1 => h n
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tstCore (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (F 0)
            (Bool.rec (motive := fun _ => Bool) (F 0) false (flk d l (wst d l v) v clq6))
            (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
          (Bool.rec (motive := fun _ => Bool) (F 0) false (flk d l (wst d l v) v clq5))
          (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e))
        (Bool.rec (motive := fun _ => Bool) (F 0) false (flk d l (wst d l v) v clq4))
        (Nat.beq (Nat.succ (Nat.succ n)) e))
      (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk d l (wst d l v) v star)) false (bip d l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (tstCore d l e v F) (Nat.beq (cov d l v) l)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v' v') (Bool.rec (motive := fun _ => List W) (frz v) v (pos s)))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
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
lemma flag2_pol {r : List W} {S : Finset ℕ} {d : Bool} {l : ℕ} (hr : Rep r S) {w : W} (hw : w ∈ r) :
    ∃ u p, flag2 d l (wst d l r) w = u + AA ∧
      (∀ i, u.testBit i = true → l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = p) := by
  cases d
  · refine ⟨Nat.land (sp false l w.s) (wst false l r), true, rfl, fun i hi => ?_⟩
    obtain ⟨q1, q2⟩ := uq_of hr hw (d := false) hi
    refine ⟨q1, q2, ?_⟩
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    have hs := hi.1.2; revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  · change ∃ u p, (Bool.rec (motive := fun _ => ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
        (Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0) : ℕ) = u + AA ∧ _
    cases h0 : Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0
    · refine ⟨Nat.land (sp false l w.s) (wst true l r), true, rfl, fun i hi => ?_⟩
      have hi2 := hi
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
      obtain ⟨q1, q2⟩ := uq_of hr hw (d := true) (by
        simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]
        exact ⟨⟨hi2.1.1, sepb_weak _ hi2.1.2⟩, hi2.2⟩)
      refine ⟨q1, q2, ?_⟩
      have hs := hi2.1.2; revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
    · refine ⟨Nat.land (sp true l w.s) (wst true l r), false, rfl, fun i hi => ?_⟩
      obtain ⟨q1, q2⟩ := uq_of hr hw (d := true) hi
      refine ⟨q1, q2, ?_⟩
      have hz : Nat.land (sp false l w.s) (wst true l r) = 0 := Nat.eq_of_beq_eq_true h0
      by_contra hwt
      have hwt' : w.s.testBit i = true := by cases h : w.s.testBit i <;> simp_all
      have hi2 := hi
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
      have hsp : (Nat.land (sp false l w.s) (wst true l r)).testBit i = true := by
        simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]
        refine ⟨⟨hi2.1.1, ?_⟩, hi2.2⟩
        have hs := hi2.1.2; revert hs; simp only [sepb, cond_true, cond_false, hwt']; cases w.s.testBit (NN + i) <;> simp
      rw [hz] at hsp; simp at hsp
def segsX : List (ℕ × ℕ) := [(127, 129), (129, 131), (131, 135), (135, 138), (138, 142), (142, 145), (145, 148), (148, 162), (162, 166), (166, 169), (169, 171), (171, 175), (175, 177), (177, 181), (181, 185), (185, 189), (189, 192), (192, 194), (194, 198), (198, 200), (200, 204), (204, 208), (208, 211), (211, 225), (225, 229), (229, 233), (233, 246), (246, 248), (248, 250), (250, 252), (252, 256), (256, 260), (260, 262), (262, 266), (266, 270), (270, 272), (272, 276), (276, 280), (280, 284), (284, 297), (297, 301), (301, 314), (314, 316), (316, 320), (320, 324), (324, 328), (328, 341), (341, 345), (345, 358)]
def segsY : List (ℕ × ℕ) := [(358, 368), (368, 371), (371, 374), (374, 385), (385, 387), (387, 390), (390, 401), (401, 403), (403, 414), (414, 416), (416, 419), (419, 423), (423, 426), (426, 437), (437, 439), (439, 450), (450, 452), (452, 455), (455, 459), (459, 470), (470, 472), (472, 475), (475, 479), (479, 482), (482, 486), (486, 488), (488, 490), (490, 493), (493, 496), (496, 499), (499, 510), (510, 513), (513, 517), (517, 520), (520, 524), (524, 526), (526, 530), (530, 532), (532, 536), (536, 538), (538, 540), (540, 543), (543, 547), (547, 549), (549, 553), (553, 555), (555, 559), (559, 561), (561, 563), (563, 574), (574, 577), (577, 581), (581, 585), (585, 587), (587, 589), (589, 593), (593, 595), (595, 597), (597, 599)]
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
    (h : hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨ua, pa, efa, hua⟩ := flag2_pol hr.rep ha
  obtain ⟨ub, pb, efb, hub⟩ := flag2_pol hr.rep hb
  rw [efa, efb] at h
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hAa : ∀ i, ua.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hua i hi).1).2
  have hAb : ∀ i, ub.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i (hub i hi).1).2
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok hAa hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok hAb hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok hAa hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok hAb hs2 y2
  obtain ⟨l1, u1, p1⟩ := hua i1 a3
  obtain ⟨l2, u2, p2⟩ := hub i2 b3
  obtain ⟨l3, u3, p3⟩ := hua j1 c3
  obtain ⟨l4, u4, p4⟩ := hub j2 d3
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
lemma bip_aux {d : Bool} {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag2 d l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag2 d l o w) (flag2 d l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag2 d l o b) (flag2 d l o a) = true → col b.s ≠ col a.s) → bip d l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip d l o v) (flag2 d l o w) cs [flag2 d l o w] [] [] = false
    refine join_false (F := flag2 d l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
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
lemma flk_eq (d : Bool) (l o : ℕ) (v : List W) : ∀ k, flk d l o v k = k (v.map (flag2 d l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk d l o v (fun r => k (flag2 d l o w :: r)) = _
    rw [ih]; rfl
lemma fhit_eq (F : W → ℕ) (f : ℕ) (t : List W) : fhit f (t.map F) = (t.filter (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)) : List ℕ) = _
    rw [List.filter_cons]
    cases hit f (F x) <;> simp [ih]
lemma anyE_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 0)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : anyE (v.map F) = false := by
  refine anyE_false ?_
  rw [List.pairwise_map]
  refine hp.imp_of_mem fun {a b} ha hb h => ?_
  cases hh : hit (F a) (F b)
  · rfl
  · exfalso; have := h hh; have := hc a ha; have := hc b hb; omega
lemma clq_step {g : List ℕ → Bool} {c : ℕ}
    (hg : ∀ {F : W → ℕ} {col : ℕ → ℕ} {v : List W}, (∀ w ∈ v, col w.s ≤ c) →
      v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s) → g (v.map F) = false)
    {F : W → ℕ} {col : ℕ → ℕ} : ∀ {v : List W}, (∀ w ∈ v, col w.s ≤ c + 1) →
    v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s) →
    List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (g (fhit f t))) (v.map F) = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w t ih =>
    intro hc hp
    rw [List.pairwise_cons] at hp
    change (Bool.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (g (fhit f t))) (t.map F))
      true (g (fhit (F w) (t.map F))) : Bool) = false
    rw [bR, fhit_eq]
    have hsub : g ((t.filter (fun q => hit (F w) (F q))).map F) = false := by
      let col' : ℕ → ℕ := fun x => if col x < col w.s then col x else col x - 1
      refine hg (col := col') ?_ ?_
      · intro u hu
        rw [List.mem_filter] at hu
        have h0 := hc w (by simp)
        have h1 := hc u (by simp [hu.1])
        have h2 := hp.1 u hu.1 hu.2
        dsimp only [col']; split_ifs <;> omega
      · refine (hp.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab hh => ?_
        rw [List.mem_filter] at ha hb
        have h1 := hp.1 a ha.1 ha.2
        have h2 := hp.1 b hb.1 hb.2
        have h3 := hab hh
        dsimp only [col']; split_ifs <;> omega
    rw [hsub, Bool.cond_false]
    exact ih (fun u hu => hc u (by simp [hu])) hp.2
lemma clq3_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 1)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq3 (v.map F) = false :=
  clq_step (c := 0) (fun h1 h2 => anyE_col h1 h2) hc hp
lemma clq4_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 2)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq4 (v.map F) = false :=
  clq_step (c := 1) (fun h1 h2 => clq3_col h1 h2) hc hp
lemma clq5_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 3)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq5 (v.map F) = false :=
  clq_step (c := 2) (fun h1 h2 => clq4_col h1 h2) hc hp
lemma clq6_col {F : W → ℕ} {col : ℕ → ℕ} {v : List W} (hc : ∀ w ∈ v, col w.s ≤ 4)
    (hp : v.Pairwise (fun a b => hit (F a) (F b) = true → col a.s ≠ col b.s)) : clq6 (v.map F) = false :=
  clq_step (c := 3) (fun h1 h2 => clq5_col h1 h2) hc hp
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk (pos' t) l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag2 (pos' t) l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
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
lemma tstCore_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip (pos' t) l (wst (pos' t) l v) v [] then false else
        (bif flk (pos' t) l (wst (pos' t) l v) v star then F 0 else F 1)) else
      (bif Nat.beq (v.length + 2) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq4 then false else F 0) else
      (bif Nat.beq (v.length + 3) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq5 then false else F 0) else
      (bif Nat.beq (v.length + 4) (k + 1 - t) then (bif flk (pos' t) l (wst (pos' t) l v) v clq6 then false else F 0) else F 0)))) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) (F 0)
              (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq6))
              (Nat.beq (v.length + 4) (k + 1 - t)))
            (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq5))
            (Nat.beq (v.length + 3) (k + 1 - t)))
          (Bool.rec (motive := fun _ => Bool) (F 0) false (flk (pos' t) l (wst (pos' t) l v) v clq4))
          (Nat.beq (v.length + 2) (k + 1 - t)))
        (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk (pos' t) l (wst (pos' t) l v) v star)) false
          (bip (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR, bR, bR, bR, bR, bR, bR]
  have hchr : ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k' + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      v.Pairwise (fun a b => hit (flag2 (pos' t) l (wst (pos' t) l v) a) (flag2 (pos' t) l (wst (pos' t) l v) b) = true → f a.s ≠ f b.s) := by
    obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h]))
    have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
    exact ⟨x, f, q1, q2, hnd.imp_of_mem fun {a b} ha hb hab hh =>
      q3 a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) hab (hit_ht X hs ha hb hh)⟩
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip (pos' t) l (wst (pos' t) l v) v [] = false := by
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
      cases h3 : flk (pos' t) l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
    | false =>
      cases h3 : Nat.beq (v.length + 2) (k + 1 - t) with
      | true =>
        have h3' := Nat.eq_of_beq_eq_true h3
        obtain ⟨x, f, q1, q2, q3⟩ := hchr
        have hcl : flk (pos' t) l (wst (pos' t) l v) v clq4 = false := by
          rw [flk_eq]
          exact clq4_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
        exact ⟨0, fun F => by rw [e, h1, h2, h3, hcl]; rfl, Or.inl rfl⟩
      | false =>
        cases h4 : Nat.beq (v.length + 3) (k + 1 - t) with
        | true =>
          have h4' := Nat.eq_of_beq_eq_true h4
          obtain ⟨x, f, q1, q2, q3⟩ := hchr
          have hcl : flk (pos' t) l (wst (pos' t) l v) v clq5 = false := by
            rw [flk_eq]
            exact clq5_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
          exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, hcl]; rfl, Or.inl rfl⟩
        | false =>
          cases h5 : Nat.beq (v.length + 4) (k + 1 - t) with
          | true =>
            have h5' := Nat.eq_of_beq_eq_true h5
            obtain ⟨x, f, q1, q2, q3⟩ := hchr
            have hcl : flk (pos' t) l (wst (pos' t) l v) v clq6 = false := by
              rw [flk_eq]
              exact clq6_col (col := f) (fun w hw => by have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega) q3
            exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5, hcl]; rfl, Or.inl rfl⟩
          | false => exact ⟨0, fun F => by rw [e, h1, h2, h3, h4, h5]; rfl, Or.inl rfl⟩
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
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
  simpa only [tst, hcov] using tstCore_sound X hs hm hk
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
  have : Std.Symm (fun a c : V_meta_97142__k15_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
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
lemma frz_map_s (v : List W) : (frz v).map W.s = v.map W.s := by
  induction v with
  | nil => rfl
  | cons w v ih => change w.s :: (frz v).map W.s = _; rw [ih]; rfl
lemma frz_len (v : List W) : (frz v).length = v.length := by
  have := congrArg List.length (frz_map_s v); simpa using this
lemma frz_mem {v : List W} {w : W} (hw : w ∈ frz v) : ∃ w0 ∈ v, w = ⟨w0.s, w0.a, w0.b, w0.c, 3⟩ := by
  induction v with
  | nil => simp [frz] at hw
  | cons u v ih =>
    change w ∈ (⟨u.s, u.a, u.b, u.c, 3⟩ :: frz v) at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨w0, h1, h2⟩ := ih hw; exact ⟨w0, by simp [h1], h2⟩
lemma frz_cnt (v : List W) (j : ℕ) : cnt (frz v) j = cnt v j := by
  induction v with
  | nil => rfl
  | cons w v ih => change fl ⟨w.s, w.a, w.b, w.c, 3⟩ j + cnt (frz v) j = _; rw [ih]; rfl
lemma frz_rep {v : List W} {S : Finset ℕ} (h : Rep v S) : Rep (frz v) S := by
  refine ⟨?_, ?_⟩ <;> rw [frz_map_s]; exact h.1; exact h.2
lemma frz_wok {P : List ℕ} {v : List W} (h : ∀ w ∈ v, WOk P w) : ∀ w ∈ frz v, WOk P w := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
  have h0 := h w0 hw0; exact ⟨h0.pa, h0.pb, h0.ec, h0.ca, h0.cb⟩
lemma frz_good {l : ℕ} {v : List W} (h : ∀ w ∈ v, Good l w.s) : ∀ w ∈ frz v, Good l w.s := by
  intro w hw; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw; exact h w0 hw0
lemma max0_le {v : List W} {thr : ℕ} (h : ∀ w ∈ v, w.r = 0 → w.s ≤ thr) : max0 v ≤ thr := by
  induction v with
  | nil => simp [max0]
  | cons w v ih =>
    change (Bool.rec (motive := fun _ => ℕ) (max0 v) (Bool.rec (motive := fun _ => ℕ) w.s (max0 v) (Nat.ble w.s (max0 v))) (Nat.beq w.r 0) : ℕ) ≤ thr
    have ih' := ih fun u hu => h u (by simp [hu])
    cases hr : Nat.beq w.r 0 with
    | false => exact ih'
    | true =>
      have hw := h w (by simp) (Nat.eq_of_beq_eq_true hr)
      cases Nat.ble w.s (max0 v) <;> simpa using (by omega : _)
lemma max0_mem_le {v : List W} {w : W} (hw : w ∈ v) (hr : w.r = 0) : w.s ≤ max0 v := by
  induction v with
  | nil => simp at hw
  | cons u v ih =>
    change w.s ≤ Bool.rec (motive := fun _ => ℕ) (max0 v) (Bool.rec (motive := fun _ => ℕ) u.s (max0 v) (Nat.ble u.s (max0 v))) (Nat.beq u.r 0)
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hr, Nat.beq_refl]
      cases hb : Nat.ble w.s (max0 v)
      · exact le_rfl
      · exact Nat.le_of_ble_eq_true hb
    · have ih' := ih hw
      cases Nat.beq u.r 0
      · exact ih'
      · cases hb : Nat.ble u.s (max0 v)
        · have : max0 v < u.s := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at hb; simp at hb
          change w.s ≤ u.s; omega
        · exact ih'
lemma max0_zero {v : List W} (h : ∀ w ∈ v, w.r ≠ 0) : max0 v = 0 :=
  Nat.eq_zero_of_le_zero (max0_le fun w hw hr => absurd hr (h w hw))
lemma nodeO_eq (thr : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO thr f d l m g e n z v go = go (pair (modeF n e (midO thr f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma midO_eq {thr : ℕ} {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc s x y : ℕ} (hlt : thr < s) :
    midO thr f m g e n z v a c da dc s x y = mid f m g e n z v a c da dc s x y := by
  have hb : Nat.ble s thr = false := Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega
  unfold midO; rw [hb]
lemma modeF_midO {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {a c : W} {da dc s x y : ℕ}
    (hlt : thr < s) (h : modeF n e (midO thr f m g e n' z v) a c da dc s x y = false) :
    modeF n e (mid f m g e n' z v) a c da dc s x y = false := by
  unfold modeF at h ⊢
  cases b1 : Nat.ble n e <;> cases b2 : Nat.ble (Nat.succ n) e <;> simp only [b1, b2, Bool.cond_false, Bool.cond_true, f0, f1, f2, bR] at h ⊢
  · cases b3 : Nat.beq (Nat.lor da dc) 0 <;> simp only [b3, Bool.cond_false, Bool.cond_true] at h ⊢; rwa [midO_eq hlt] at h
  · cases b3 : Nat.beq (Nat.lor da dc) 0 <;> simp only [b3, Bool.cond_false, Bool.cond_true] at h ⊢; rwa [midO_eq hlt] at h
  · cases b3 : Nat.beq (Nat.mul da dc) 0 <;> simp only [b3, Bool.cond_false, Bool.cond_true] at h ⊢; rwa [midO_eq hlt] at h
  · rwa [midO_eq hlt] at h
lemma pair_midO {thr n e : ℕ} {f : ℕ → List W → Bool} {m g n' z : ℕ} {v : List W} {d d' : Bool} {l o : ℕ} {a c : W}
    (hlt : thr < (opW d' a c).s) (hp : pair (modeF n e (midO thr f m g e n' z v)) (mkx d l o a) (mkx d l o c) = false) :
    modeF n e (mid f m g e n' z v) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false :=
  modeF_midO hlt (pair_false hp d')
lemma frontR {R0 R1 : ℕ → ℕ} {m T : ℕ} (hR1 : ∀ d a b, (R1 a = 0 ∨ R1 b = 0) → Al R1 d a b) {k t : ℕ} {S : Finset ℕ}
    (hl : Live R0 m T k t S) (hm : NoShort m T k t (C m ({x | R1 x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R1 m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R1 a ≠ 0 ∧ R1 b ≠ 0 ∧ Bi R0 d a b S S1 ∧ Live R0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R1 (a ^^^ m) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z; by_cases hz : z = a ^^^ m
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R1 x ≠ 0} with hQ
    have hb0 : Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R1 a ≠ 0 ∧ R1 b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R1 d0 a b := hR1 _ _ _ (by by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R1 (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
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
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z; by_cases hz : z = o
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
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
inductive LiveGt (R : ℕ → ℕ) (thr m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveGt R thr m T 0 0 {T}
  | un {k t a : ℕ} {U : Finset ℕ} : LiveGt R thr m T k t (insert (a ^^^ m) U) → LiveGt R thr m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → ((R a = 0 ∨ R b = 0) ∨ thr < op d a b) →
      LiveGt R thr m T k t (insert (op d a b) U) → LiveGt R thr m T (k + 1) t (insert a (insert b U))
lemma LiveGt.toZ0 {R : ℕ → ℕ} {thr m T k t : ℕ} {S : Finset ℕ} (h : LiveGt R thr m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveGt.mono {R : ℕ → ℕ} {t1 t2 m T k t : ℕ} {S : Finset ℕ} (h : LiveGt R t2 m T k t S) (hle : t1 ≤ t2) : LiveGt R t1 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi _ _ d _ _ _ hab hg _ ih => exact .bi (d := d) hab (hg.imp id fun hh => by omega) ih
lemma Live.toGt {R : ℕ → ℕ} (hR : RR R) {thr m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveGt R thr m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi k t d a b U hab hal _ ih =>
    refine .bi hab (Or.inl ?_) ih
    by_contra hc; push Not at hc; exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : NoShort m T k t (C m S)) : LiveGt R 0 m T k t S := by
  induction hl with
  | stop => exact .stop
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    exact .un (ih (hu.min hl hm).2)
  | @bi k t d a b U hab hal hl ih =>
    have hb : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have h0 : op d a b ≠ 0 := fun e => hb.fresh hl hm (by rw [e]; simp [C])
    exact .bi hab (Or.inr (by omega)) (ih (hb.min hl hm).2)
lemma frontGt {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {thr m T : ℕ}
    {k t : ℕ} {S : Finset ℕ} (hl : LiveGt R thr m T k t S)
    (hm : NoShort m T k t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ thr < op d a b ∧
      Bi Z0 d a b S S1 ∧ LiveGt R (op d a b) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.toZ0.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this; rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z; by_cases hz : z = a ^^^ m
        · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hgt,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hgt0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg; apply hm k t (by omega) (by omega) (by omega)
      refine hl.toZ0.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hqt hs
      refine hm (q + 1) u hu (by omega) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · have hlt0 : thr < op d0 a b := hgt0.resolve_left (by push Not; exact hW)
      rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlt0, hb0, h.toGt hR⟩
      · have hne_o : op d x y ≠ op d0 a b := by
          intro e
          have hb1 : Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V) := ⟨hxy, V, e1, rfl, hal'⟩
          exact hb1.fresh hl1.toZ0 (hm'.mono (C_mono Set.subset_union_right)) (sub_C _ _ (by rw [e]; simp))
        rcases lt_or_gt_of_ne hne_o with hlt | hgt
        · set o := op d0 a b with ho
          have nx : x ≠ o := fun e => hx (e ▸ hfR)
          have ny : y ≠ o := fun e => hy (e ▸ hfR)
          have hmV : o ∈ V := by
            have : o ∈ insert x (insert y V) := by rw [← e1]; simp
            simp at this; rcases this with h | h | h
            · exact absurd h.symm nx
            · exact absurd h.symm ny
            · exact h
          have eU : U = insert x (insert y (V.erase o)) := by
            ext z; by_cases hz : z = o
            · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
            · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
              simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
              exact this
          refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1,
            ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
          · rw [eU]; ext z; simp only [Finset.mem_insert]
            constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
          · ext z; simp only [Finset.mem_insert]
            constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
          · refine .bi (d := d0) hab (Or.inr hlt) ?_
            have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
              rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
            rw [this]; exact hl1
        · refine Or.inr ⟨k0 + 1, d0, a, b, insert (op d0 a b) U, rfl, hW.1, hW.2, hlt0, hb0, ?_⟩
          rw [e1]
          exact .bi (d := d) hxy (Or.inr hgt) (hl1.mono (le_of_lt hgt))
    · have hW' : R a = 0 ∨ R b = 0 := by by_contra hc; push Not at hc; exact hW hc
      have hal : Al R d0 a b := hR2 _ _ _ hW'
      rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hgt1, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
      · exact Or.inl (.bi hab hal h)
      · set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this; rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z; by_cases hz : z = o
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hgt1,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi (d := d0) hab (Or.inl hW') ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
lemma StOk.frz {k z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) : StOk P T l k z (frz v) S := by
  obtain ⟨b, h1, h2, h3⟩ := hs.bud
  refine ⟨frz_rep hs.rep, frz_wok hs.wok, frz_good hs.good, b, h1, h2, ?_⟩
  rw [h3]; exact pk_congr fun j _ => by rw [frz_cnt]
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 (bif pos' s then v else frz v) (bif pos' s then v else frz v) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => (fun v' => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v' v')
      (Bool.rec (motive := fun _ => List W) (frz v) v (pos s)))) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    dsimp only [prd] at h
    cases hp : pos' s <;> simp only [hp, cond_true, cond_false] at h ⊢ <;> exact h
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
    {go : (V_meta_97142__k15_aux.X → V_meta_97142__k15_aux.X → Bool) → List V_meta_97142__k15_aux.X → Bool}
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
lemma gate_soundO {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hlt : thr < (opW d' a c).s)
    (hp : pair (modeF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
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
  have hp := pair_midO hlt hp
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu; unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢; apply Nat.eq_of_testBit_eq; intro i; have := hu i; rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢; apply Nat.eq_of_testBit_eq; intro i; have := hu i; rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this; rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3; have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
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
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4; have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2; have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3; have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1; have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma nodeO_bi {thr : ℕ} {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (V_meta_97142__k15_aux.X → V_meta_97142__k15_aux.X → Bool) → List V_meta_97142__k15_aux.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO thr f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s, op_comm]; exact hlt) h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound {R : ℕ → ℕ} (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ {R' : ℕ → ℕ}, RR R' → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R' v → ∀ k' ≤ k, ¬ Min R' m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {R' : ℕ → ℕ} {v r : List W} {o : ℕ}, Cod R' v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {R' : ℕ → ℕ} {v r : List W} {a : W}, Cod R' v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R' r := by
    intro R' v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  have hnoBi : ∀ {k0 : ℕ} {d : Bool} {a b : ℕ} {S1 : Finset ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → False := by
    intro k0 d a b S1 hk' hb hl
    subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg V_meta_97142__k15_aux.X.s e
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
    exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · exact hnoBi rfl hb hl
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    cases t0 with
    | zero =>
      classical
      let R1 : ℕ → ℕ := fun x => if x ∈ S then 3 else 0
      have hR1 : RR R1 := by
        intro d' x y hx hy hal
        have hx' : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hy' : y ∈ S := by by_contra h'; simp [R1, h'] at hy
        simp only [Al, R1, if_pos hx', if_pos hy'] at hal
        cases d' <;> simp at hal
      have hR1_2 : ∀ d' x y, (R1 x = 0 ∨ R1 y = 0) → Al R1 d' x y := by
        intro d' x y hxy; unfold Al; rcases hxy with h | h <;> rw [h] <;> cases d' <;> simp
      have hmW1 : NoShort m T (k0 + 1) 0 (C m ({x | R1 x ≠ 0} ∪ (S1 : Set ℕ))) := by
        intro q u hu' hq hqt hsol
        refine hm.2 (q + 1) (u + 1) (by omega) (by omega) (by omega) (.un (a := a) (sub_C _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
        rintro x ((hx | hx) | hx)
        · have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
          exact Or.inr (Or.inl hxS)
        · have hsub := hu.sub.2 hx; simp only [Finset.mem_insert] at hsub
          rcases hsub with rfl | hsub
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsub)
        · exact Or.inr (Or.inr hx)
      rcases frontR hR1_2 hl1 hmW1 with hl1' | ⟨k1, d', x, y, S1', hk1, hx, hy', ⟨hxy, V, e1, rfl, hal'⟩, hl'⟩
      · cases hl1' with
        | @bi _ _ d1 u1 u2 U1 hu12 hal1 hl2' =>
          have hfa : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
          have hor : u1 ∉ S ∨ u2 ∉ S := by
            by_contra hc; push Not at hc
            exact hR1 d1 u1 u2 (by simp [R1, hc.1]) (by simp [R1, hc.2]) hal1
          have hu1_in : u1 ∈ insert (a ^^^ m) S := hu.sub.2 (by simp)
          have hu2_in : u2 ∈ insert (a ^^^ m) S := hu.sub.2 (by simp)
          have hb1_raw : Bi R1 d1 u1 u2 (insert u1 (insert u2 U1)) (insert (op d1 u1 u2) U1) := ⟨hu12, U1, rfl, rfl, hal1⟩
          obtain ⟨c1, hb1⟩ : ∃ c1, Bi R1 d1 (a ^^^ m) c1 (insert u1 (insert u2 U1)) (insert (op d1 u1 u2) U1) := by
            rcases hor with h1 | h2
            · have eu : u1 = a ^^^ m := by simp [h1] at hu1_in; exact hu1_in
              exact ⟨u2, eu ▸ hb1_raw⟩
            · have eu : u2 = a ^^^ m := by simp [h2] at hu2_in; exact hu2_in
              exact ⟨u1, eu ▸ hb1_raw.symm⟩
          have hsF := hs.frz
          obtain ⟨wa, hwa, rfl⟩ := hsF.rep.mem.1 hu.sub.1
          have h2 := hN 0 rfl
          simp only [pos', Bool.cond_false] at h2
          obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hsF hm (by omega) (frz_len v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
          have hm1 : Min R1 m T (k0 + 1) 0 (insert u1 (insert u2 U1)) := ⟨hb1.live hl2', (hu.min hl1 hm.2).2⟩
          have hf1 := cv_ok X hst1 (hb1.live hl2') hf1
          obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
          have hf1 := (hF1 _).symm.trans hf1
          beta_reduce at hf1
          rw [Bool.cond_eq_ite] at hf1
          split_ifs at hf1 with hf2
          rw [Bool.not_eq_true] at hf2
          have hcodF : Cod R1 (frz v) := by
            intro w hw; right; obtain ⟨w0, hw0, rfl⟩ := frz_mem hw
            have hws : w0.s ∈ S := hs.rep.mem.2 ⟨w0, hw0, rfl⟩
            simp [R1, hws]
          obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl2' hy1) hb1 hl2' (fun h xs hp a c ha hc hax hcy hxs => by
            subst hxs
            exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb1.1 (by rw [← hcy, ← e]; rfl)))) hf2
          exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl2' hm1.2)
      · have hfS : a ^^^ m ∉ S := fun h => hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
        obtain ⟨U, eS, eS1⟩ := hu
        have hfU : a ^^^ m ∉ U := fun h => hfS (by rw [eS]; simp [h])
        have hxS : x ∈ S := by by_contra h'; simp [R1, h'] at hx
        have hyS : y ∈ S := by by_contra h'; simp [R1, h'] at hy'
        have nx : x ≠ a ^^^ m := fun e => hfS (e ▸ hxS)
        have ny : y ≠ a ^^^ m := fun e => hfS (e ▸ hyS)
        have hmV : a ^^^ m ∈ V := by
          have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1, eS1]; simp
          simp at this; rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
          ext z; by_cases hz : z = a ^^^ m
          · subst hz; simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [← eS1, e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        have hbC : Bi R d' x y S (insert a (insert (op d' x y) (V.erase (a ^^^ m)))) := by
          refine ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal'⟩
          · rw [eS, eU]; ext z; simp only [Finset.mem_insert]; tauto
          · ext z; simp only [Finset.mem_insert]; tauto
        have hlC : Live R m T (k1 + 1) 1 (insert a (insert (op d' x y) (V.erase (a ^^^ m)))) := by
          refine .un ?_
          have : insert (a ^^^ m) (insert (op d' x y) (V.erase (a ^^^ m))) = insert (op d' x y) V := by
            rw [Finset.insert_comm, Finset.insert_erase hmV]
          rw [this]; exact hl'
        exact hnoBi (by omega) hbC hlC
    | succ t0' =>
      obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
      have h2 := hN (t0' + 1) rfl
      simp only [pos', Nat.succ_pos, decide_true, Bool.cond_true] at h2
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
      exact hF hR _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    simp only [pos', Nat.succ_pos, decide_true, Bool.cond_true] at h2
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
    exact hF hR _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound : ∀ (fuel : ℕ) {R : ℕ → ℕ}, RR R → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro R _ k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro R hR k t z v S h hs hcod k' hk hm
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
      exact mv_sound X hR (fun hR' => ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveGt R (max0 v) m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ), k' = k0 + 1 → R a ≠ 0 → R b ≠ 0 → max0 v < op d a b →
      Bi Z0 d a b S S1 → Live Z0 m T k0 t S1 →
      ∃ z' r, f (k - 1) t z' r = false ∧ StOk P T l (k - 1) z' r S1 ∧ ∀ w ∈ r, (w.s = op d a b ∧ w.r = 0) ∨ w ∈ v) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
  rcases frontGt hR hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlt, hb, hl1⟩
  · exact mv_sound X hR (fun hR' => look_sound X K hR') hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    have hmaxr : max0 r ≤ op d a b := max0_le fun w hw hr0 => by
      rcases hmem w hw with ⟨e1, _⟩ | hwv
      · omega
      · have hle : w.s ≤ max0 v := max0_mem_le hwv hr0
        omega
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu' hq hqt hs'
      refine hmW (q + 1) u hu' (by omega) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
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
theorem look1_sound {R : ℕ → ℕ} (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveGt R (max0 v) m T k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (max0 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1 => ?_
      subst hk'
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hcard := hs.rep.card
      exact nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs => by
        subst hxs
        have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
        have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
        exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (fun e => hb.1 (by rw [← hax, ← hcy]; exact congrArg V_meta_97142__k15_aux.X.s e))) hy1
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 128 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_10
def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i bad =>
  let a := rawP.getD i 0
  let b := Nat.shiftRight a NN
  let bad0 := bif Z.testBit i then (a ||| b) &&& FULL else 0
  let bad1 := bif Z.testBit (8+i) then (a &&& b &&& FULL) ^^^ FULL else 0
  bad ||| bad0 ||| bad1) 0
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
def MM : ℕ := 214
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
    (hmax0 : max0 v = 0)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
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
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  have hlgt : LiveGt R (max0 v) m T k' t S := by rw [hmax0]; exact hl.toGt0 hmin.2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro k0 d a b S1 hk' ha hb' _ hbi hl1
    subst hk'
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcard := hs.rep.card
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a + b) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    exact node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (fun h xs hp wa wc hwa hwc hax hcy hxs => by
      subst hxs
      have har : wa.r ≠ 0 := by rw [hcod wa hwa, hax]; exact ha
      have hcr : wc.r ≠ 0 := by rw [hcod wc hwc, hcy]; exact hb'
      have hpw := pairsC_false hp
      have : Std.Symm (fun u w : V_meta_97142__k15_aux.X => hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) :=
        ⟨fun u w h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
      exact (hpw.imp (S := fun u w => hb p.1 (u.s + w.s) = true → (h u w = false ∨ h w u = false)) fun h e => Or.inl (h e)).forall
        (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
        (fun e => hbi.1 (by rw [← hax, ← hcy]; exact congrArg V_meta_97142__k15_aux.X.s e)) (by change hb p.1 (wa.s + wc.s) = true; rw [hax, hcy]; exact hpb)) (or_false' X (un2 p hpM)).1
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
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, (NoShort.of_sol hmin).mono hCS⟩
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
  obtain ⟨M, hMf, hchk⟩ := hb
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
  have hmax0 : max0 v = 0 := max0_zero fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); simp [mkW]
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
  intro q u _ hq _ hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.sol.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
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
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, (NoShort.of_sol fun q' hq' => Nat.find_min hex (by omega)).mono hCS⟩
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
  have hmax0 : max0 v = 0 := max0_zero fun w hw => by obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); simp [mkW]
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
  intro q u _ hq _ hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.sol.mono le_rfl ?_)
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
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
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
def selected : List (ℕ × ℕ) := [(1, 10), (2, 10), (4, 10), (8, 10), (16, 10), (32, 10), (64, 11), (68, 8), (72, 8), (80, 8), (96, 8), (512, 9), (513, 8), (1024, 10), (1025, 8), (1040, 8), (1088, 8), (1104, 7), (2048, 10), (2049, 8), (2080, 8), (2112, 8), (2144, 7), (4096, 10), (4097, 8), (4100, 8), (4160, 8), (4164, 7), (8192, 10), (8193, 8), (8200, 8), (8256, 8), (8264, 7), (16384, 10), (16385, 8), (16386, 8), (16388, 8), (16392, 8), (16400, 8), (16416, 8), (3, 5), (5, 5), (6, 6), (9, 5), (10, 6), (12, 6), (17, 5), (18, 6), (33, 5), (34, 6), (48, 6), (65, 5), (66, 5), (256, 5), (320, 5), (516, 5), (520, 5), (528, 5), (544, 5), (576, 5), (1026, 6), (1032, 6), (1042, 5), (1056, 6), (1072, 5), (1096, 5), (1120, 5), (1536, 5), (2050, 6), (2052, 6), (2064, 6), (2082, 5), (2096, 5), (2116, 5), (2128, 5), (2560, 5), (3072, 5), (4098, 6), (4102, 5), (4104, 6), (4108, 5), (4128, 6), (4168, 5), (4192, 5), (4608, 5), (5120, 5), (6144, 5), (8194, 6), (8196, 6), (8202, 5), (8204, 5), (8208, 6), (8260, 5), (8272, 5), (8704, 5), (9216, 5), (10240, 5), (12288, 5), (16640, 5), (16896, 5), (17408, 5), (18432, 5), (20480, 5), (24576, 5)]

lemma cutEmptySound : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2 := by simp

def cutLevel3 : List (ℕ × ℕ) := [(1104, 7), (2144, 7), (4164, 7), (8264, 7), (1042, 5), (1072, 5), (1096, 5), (1120, 5), (2082, 5), (2096, 5), (2116, 5), (2128, 5), (4102, 5), (4108, 5), (4168, 5), (4192, 5), (8202, 5), (8204, 5), (8260, 5), (8272, 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cutLevel3Check : cutLevel3.all (fun e => okE [] (pr ([]) e.1) e) = true := by
  decide +kernel

lemma cutLevel3Sound : ∀ e ∈ cutLevel3, Imp [] e.1 e.2 :=
  okAll cutLevel3Check (cutEmptySound)

def cutLevel2 : List (ℕ × ℕ) := [(68, 8), (72, 8), (80, 8), (96, 8), (513, 8), (1025, 8), (1040, 8), (1088, 8), (2049, 8), (2080, 8), (2112, 8), (4097, 8), (4100, 8), (4160, 8), (8193, 8), (8200, 8), (8256, 8), (16385, 8), (16386, 8), (16388, 8), (16392, 8), (16400, 8), (16416, 8), (3, 5), (5, 5), (6, 6), (9, 5), (10, 6), (12, 6), (17, 5), (18, 6), (33, 5), (34, 6), (48, 6), (65, 5), (66, 5), (320, 5), (516, 5), (520, 5), (528, 5), (544, 5), (576, 5), (1026, 6), (1032, 6), (1056, 6), (1536, 5), (2050, 6), (2052, 6), (2064, 6), (2560, 5), (3072, 5), (4098, 6), (4104, 6), (4128, 6), (4608, 5), (5120, 5), (6144, 5), (8194, 6), (8196, 6), (8208, 6), (8704, 5), (9216, 5), (10240, 5), (12288, 5), (16640, 5), (16896, 5), (17408, 5), (18432, 5), (20480, 5), (24576, 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cutLevel2Check : cutLevel2.all (fun e => okE [] (pr (cutLevel3) e.1) e) = true := by
  decide +kernel

lemma cutLevel2Sound : ∀ e ∈ cutLevel2, Imp [] e.1 e.2 :=
  okAll cutLevel2Check (cutLevel3Sound)

def cutLevel1 : List (ℕ × ℕ) := [(1, 10), (2, 10), (4, 10), (8, 10), (16, 10), (32, 10), (64, 11), (512, 9), (1024, 10), (2048, 10), (4096, 10), (8192, 10), (16384, 10), (256, 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cutLevel1Check : cutLevel1.all (fun e => okE [] (pr (cutLevel3 ++ cutLevel2) e.1) e) = true := by
  decide +kernel

lemma cutLevel1Sound : ∀ e ∈ cutLevel1, Imp [] e.1 e.2 :=
  okAll cutLevel1Check (apI (cutLevel3Sound) cutLevel2Sound)

lemma selected_sound : ∀ e ∈ selected, Imp [] e.1 e.2 := by
  intro e he
  have incl : ∀ x ∈ selected, x ∈ cutLevel3 ++ cutLevel2 ++ cutLevel1 := by decide +kernel
  exact (apI (apI (cutLevel3Sound) cutLevel2Sound) cutLevel1Sound) e (incl e he)

def OneNotBelow (a b : ℕ) : Prop :=
  ∀ i, a.testBit i = true → b.testBit i = true

def OneNotBand (lo hi lower upper a : ℕ) : Prop :=
  (a.testBit lo = true → OneNotBelow lower a) ∧
  (a.testBit hi = false → OneNotBelow a upper)

private lemma oneNotBelow_antisymm {a b : ℕ} (ha : OneNotBelow a b)
    (hb : OneNotBelow b a) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := ha i
  have h2 := hb i
  cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

private lemma oneNotBelow_op {m a b : ℕ} (ha : OneNotBelow a m)
    (hb : OneNotBelow b m) (d : Bool) : OneNotBelow (op d a b) m := by
  intro i h
  cases d
  · simp only [op_bit, Bool.cond_false, Bool.and_eq_true] at h
    exact ha i h.1
  · simp only [op_bit, Bool.cond_true, Bool.or_eq_true] at h
    exact h.elim (ha i) (hb i)

private lemma oneNotBand_op {lo hi lower upper a b : ℕ}
    (ha : OneNotBand lo hi lower upper a) (hb : OneNotBand lo hi lower upper b)
    (d : Bool) : OneNotBand lo hi lower upper (op d a b) := by
  cases d
  · constructor
    · intro h i hli
      simp only [op_bit, Bool.cond_false, Bool.and_eq_true] at h ⊢
      exact ⟨ha.1 h.1 i hli, hb.1 h.2 i hli⟩
    · intro h i hwi
      simp only [op_bit, Bool.cond_false, Bool.and_eq_true] at hwi
      simp only [op_bit, Bool.cond_false] at h
      cases ha' : a.testBit hi
      · exact ha.2 ha' i hwi.1
      · have hb' : b.testBit hi = false := by simpa [ha'] using h
        exact hb.2 hb' i hwi.2
  · constructor
    · intro h i hli
      simp only [op_bit, Bool.cond_true, Bool.or_eq_true] at h ⊢
      exact h.imp (fun h' => ha.1 h' i hli) (fun h' => hb.1 h' i hli)
    · intro h i hwi
      simp only [op_bit, Bool.cond_true, Bool.or_eq_false_iff] at h
      simp only [op_bit, Bool.cond_true, Bool.or_eq_true] at hwi
      exact hwi.elim (ha.2 h.1 i) (hb.2 h.2 i)

private lemma oneNotBelow_xor {a m : ℕ} (ha : OneNotBelow a m) :
    OneNotBelow (a ^^^ m) m := by
  intro i h
  rw [Nat.testBit_xor] at h
  cases hm : m.testBit i
  · cases ha' : a.testBit i
    · simp [ha', hm] at h
    · exact hm.symm.trans (ha i ha')
  · rfl

lemma Live.binary_closed {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S)
    (ht : t = 0) {P : ℕ → Prop} (hc : ∀ d a b, P a → P b → P (op d a b))
    (hs : ∀ a ∈ S, P a) : P T := by
  induction h with
  | stop => exact hs T (by simp)
  | un => omega
  | @bi k t d a b U hab hal h ih =>
    apply ih ht
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc d a b (hs a (by simp)) (hs b (by simp))
    · exact hs x (by simp [hx])

lemma Live.one_not_output {m T k t lo hi : ℕ} {S : Finset ℕ}
    (h : Live R m T k t S) (ht : t = 1)
    (hlo : T.testBit lo = true) (hhi : T.testBit hi = false)
    (hs : ∀ a ∈ S, OneNotBelow a m ∧ OneNotBand lo hi m 0 a) :
    ∃ j < k, ∃ U : Finset ℕ, U ⊆ S ∧ Live Z0 m (T ^^^ m) j 0 U := by
  induction h with
  | stop => omega
  | @un k t a V h ih =>
    have hz : t = 0 := by omega
    let n := a ^^^ m
    have hn : OneNotBelow n m := oneNotBelow_xor (hs a (by simp)).1
    have hband : OneNotBand lo hi n n T := h.binary_closed hz
      (fun d a b ha hb => oneNotBand_op ha hb d) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨fun _ _ hh => hh, fun _ _ hh => hh⟩
        · have hx' := (hs x (by simp [hx])).2
          exact ⟨fun hl i hp => hx'.1 hl i (hn i hp),
            fun hh i hp => by simpa using hx'.2 hh i hp⟩)
    have eq : T = n := oneNotBelow_antisymm (hband.2 hhi) (hband.1 hlo)
    have ex : T ^^^ m = a := by rw [eq]; simp [n]
    refine ⟨0, by omega, {a}, by simp, ?_⟩
    rw [ex]; exact Live.stop
  | @bi k t d a b V hab hal h ih =>
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    obtain ⟨j, hj, U, hU, hu⟩ := ih ht (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hV
      · exact ⟨oneNotBelow_op ha.1 hb.1 d, oneNotBand_op ha.2 hb.2 d⟩
      · exact hs x (by simp [hV]))
    by_cases hop : op d a b ∈ U
    · refine ⟨j + 1, by omega, insert a (insert b (U.erase (op d a b))), ?_,
        .bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hop])⟩
      intro x hx
      simp only [Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have he := Finset.mem_erase.mp hx
        exact Or.inr (Or.inr ((Finset.mem_insert.mp (hU he.2)).resolve_left he.1))
    · refine ⟨j, by omega, U, ?_, hu⟩
      intro x hx
      have hx' := (Finset.mem_insert.mp (hU hx)).resolve_left (fun e => hop (e ▸ hx))
      simp [hx']

lemma Sol.complement_target {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    Sol R m (T ^^^ m) (q + 1) S := by
  induction h with
  | done h => exact .un h (.done (by simp))
  | un ha _ ih => exact .un ha ih
  | bi ha hb hal _ ih => exact .bi ha hb hal ih

lemma Live.not_count_le {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : t ≤ k := by
  induction h <;> omega
set_option maxRecDepth 100000 in
lemma root_one_not_basis : (rawL []).all (fun w =>
    !((w &&& mz 0).testBit 0) && (w &&& mz 0).testBit 127) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma root_one_not_hi : (mz 0).testBit 127 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma root_one_not_falls : (tz 0).testBit 0 = true ∧ (tz 0).testBit 127 = false := by decide +kernel

set_option maxRecDepth 100000 in
lemma root_one_not_endpoints {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0)) :
    ∀ a ∈ S, OneNotBelow a (mz 0) ∧ OneNotBand 0 127 (mz 0) 0 a := by
  intro a ha
  rcases hS (show a ∈ (S : Set ℕ) from ha) with h | h
  · obtain ⟨w, hw, rfl⟩ := h
    have he := List.all_eq_true.mp root_one_not_basis w hw
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
    refine ⟨?_, by simp [OneNotBand, he.1, he.2]⟩
    intro i hi
    simp only [Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi.2
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with he | he
    · rw [he]
      exact ⟨fun _ hp => by simp at hp, ⟨fun hp => by simp at hp, fun _ _ hp => hp⟩⟩
    · rw [he]
      exact ⟨fun _ hp => hp,
        ⟨fun _ _ hp => hp, fun hp => by rw [root_one_not_hi] at hp; cases hp⟩⟩

lemma root_one_not {k : ℕ} {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) k 1 S)
    (hm : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))) :
    ∃ j < k, ∃ U : Finset ℕ, (U : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧
      Live Z0 (mz 0) (tz 0 ^^^ mz 0) j 0 U ∧
      ∀ q < j, ¬ Sol Z0 (mz 0) (tz 0 ^^^ mz 0) q (C (mz 0) (WZ [] 0)) := by
  obtain ⟨j, hj, U, hUS, hu⟩ := hl.one_not_output rfl root_one_not_falls.1 root_one_not_falls.2
    (root_one_not_endpoints hS)
  refine ⟨j, hj, U, fun _ hx => hS (hUS hx), hu, ?_⟩
  intro q hq hs
  exact hm (q + 1) (by omega) (by simpa using hs.complement_target)

theorem impWithoutOne {Q : List (ℕ × ℕ)} {L : ℕ} (hp : pOk 0 Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp [] e.1 e.2)
    (hone : ∀ j, j + 1 < L → ∀ U : Finset ℕ, (U : Set ℕ) ⊆ C (mz 0) (WZ [] 0) →
      Live Z0 (mz 0) (tz 0 ^^^ mz 0) j 0 U →
      (∀ q < j, ¬ Sol Z0 (mz 0) (tz 0 ^^^ mz 0) q (C (mz 0) (WZ [] 0))) → False)
    (hb : ∀ t < L, t ≠ 1 → ∃ M : List (ℕ × ℕ), mFull M = true ∧
      ∀ p ∈ M, chk [] Q 0 (L - 1) t p.1 p.2 = false) : Imp [] 0 L := by
  intro q hq hs
  classical
  have hex : ∃ r, Sol Z0 (mz 0) (tz 0) r (C (mz 0) (WZ [] 0)) := ⟨q, hs⟩
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hkL : k < L := lt_of_le_of_lt hk (lt_of_le_of_lt (Nat.find_min' hex hs) hq)
  have hm : ∀ r < k, ¬ Sol Z0 (mz 0) (tz 0) r (C (mz 0) (WZ [] 0)) :=
    fun r hr => Nat.find_min hex (lt_of_lt_of_le hr hk)
  by_cases ht : t = 1
  · subst t
    obtain ⟨j, hj, U, hU, hLive, hMin⟩ := root_one_not hS hl hm
    exact hone j (by omega) U hU hLive hMin
  · exact imp_of_live (Or.inl rfl) hp hL hI hkL hS hl hm
      (Or.inr (hb t (lt_of_le_of_lt hl.not_count_le hkL) ht))
def onePinSources : List (ℕ × ℕ) := [(1, 10), (2, 10), (4, 10), (8, 10), (16, 10), (32, 10), (64, 11), (68, 8), (72, 8), (80, 8), (96, 8), (512, 9), (513, 8), (1024, 10), (1025, 8), (1040, 8), (1088, 8), (1104, 7), (2048, 10), (2049, 8), (2080, 8), (2112, 8), (2144, 7), (4096, 10), (4097, 8), (4100, 8), (4160, 8), (4164, 7), (8192, 10), (8193, 8), (8200, 8), (8256, 8), (8264, 7), (16384, 10), (16385, 8), (16386, 8), (16388, 8), (16392, 8), (16400, 8), (16416, 8)]
def allDualRawSeven : List ℕ := rawP.map (fun w => (w &&& mz 0) ^^^ mz 0)
def allSignedPins : List (ℕ × ℕ) := onePinSources.map (fun e => (e.1,e.2-1))
noncomputable def allPinV := avl (PZ allSignedPins) (mz 0) allDualRawSeven
def allPinG := pL (allSignedPins.map fun _ => 16)
def allPinB := pL (allSignedPins.map fun e => 16 + (13 - e.2))
noncomputable def allPinsPh (H ph : ℕ) : Bool :=
  frc allPinV (fun v => st (lz 0) fun l => st (mz 0) fun m =>
      st allPinG fun g => st allPinB fun B => startv l m g B 13 0 0 H ph v)
def firstRaw (i : ℕ) : ℕ := rawP.getD i 0 &&& mz 0

def firstRawWires (i : ℕ) : List ℕ :=
  (rawL []).map (fun a => a &&& mz 0) ++ [0, mz 0, firstRaw i ^^^ mz 0]

lemma firstRaw_mem {i a : ℕ} (h : a ∈ insert (firstRaw i ^^^ mz 0) (C (mz 0) (WZ [] 0))) :
    a ∈ firstRawWires i := by
  simp only [firstRawWires, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inr h))
  · rcases h with ⟨w, hw, rfl⟩ | h
    · exact Or.inl ⟨w, hw, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      exact Or.inr (h.imp_right Or.inl)

def rootFallingEdges : List (ℕ × ℕ) := [(2,3),(1,3),(9,13),(5,13),(6,22),(5,37),(12,76)]

set_option maxRecDepth 100000 in
lemma firstRaw_index {a : ℕ} (ha : a ∈ WZ [] 0) : ∃ i < 7, a = firstRaw i := by
  obtain ⟨w, hw, rfl⟩ := ha
  simp only [rawL, rawP, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩
  · exact ⟨1, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩
  · exact ⟨2, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩
  · exact ⟨3, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩
  · exact ⟨4, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩
  · exact ⟨5, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩
  · exact ⟨6, by decide, congrArg (fun w : ℕ => w &&& mz 0) rfl⟩

def binaryEdgeOK (e : ℕ × ℕ) (a : ℕ) : Bool :=
  !(a.testBit e.2) || a.testBit e.1

lemma binary_no_edge {R : ℕ → ℕ} {m T k : ℕ} {S : Finset ℕ} {e : ℕ × ℕ}
    (hT : T.testBit e.2 = true ∧ T.testBit e.1 = false)
    (hS : ∀ a ∈ S, binaryEdgeOK e a = true) : ¬ Live R m T k 0 S := by
  intro hl
  have H := hl.binary_closed rfl (P := fun w => w.testBit e.2 = true → w.testBit e.1 = true)
    (fun d a b ha hb => by
      cases d <;> simp only [op_bit, Bool.cond_false, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true]
      · intro v
        exact ⟨ha v.1, hb v.2⟩
      · exact fun v => v.imp ha hb)
    (by
      intro a ha hbit
      simpa [binaryEdgeOK, hbit] using hS a ha)
  have := H hT.1
  simp [hT.2] at this

set_option maxRecDepth 100000 in
lemma raw_edge_cert : (List.range 7).all (fun i => (List.range 7).all (fun j =>
    rootFallingEdges.any (fun e =>
      ((tz 0 ^^^ mz 0).testBit e.2 && !((tz 0 ^^^ mz 0).testBit e.1)) &&
      (firstRawWires i).all (fun a => decide (a = firstRaw j) || binaryEdgeOK e a)))) = true := by
  decide +kernel

lemma binary_needs_all_inputs {i k : ℕ} (hi : i < 7) {U : Finset ℕ}
    (hU : (U : Set ℕ) ⊆ insert (firstRaw i ^^^ mz 0) (C (mz 0) (WZ [] 0)))
    (hl : Live Z0 (mz 0) (tz 0 ^^^ mz 0) k 0 U) :
    ∀ j < 7, firstRaw j ∈ U := by
  intro j hj
  by_contra hmiss
  have hc := List.all_eq_true.mp (List.all_eq_true.mp raw_edge_cert i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at he
  apply binary_no_edge (e := e) he.1 _ hl
  intro a ha
  have v := he.2 a (firstRaw_mem (hU ha))
  have hne : a ≠ firstRaw j := fun eq => hmiss (eq ▸ ha)
  simpa [hne] using v

def rawBasis : Finset ℕ := ((List.range 7).map firstRaw).toFinset

set_option maxRecDepth 100000 in
lemma raw_basis_cert : (List.range 7).all (fun i => (firstRawWires i).all (fun a =>
    decide (a &&& mz 0 = a) &&
    (((List.range 7).any (fun j => a == firstRaw j)) ||
     (a == (firstRaw i ^^^ mz 0) || (a == 0 || a == mz 0))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma complement_nondegenerate :
    ((tz 0 ^^^ mz 0) &&& mz 0 = (tz 0 ^^^ mz 0)) ∧
    (tz 0 ^^^ mz 0 ≠ 0) ∧ (tz 0 ^^^ mz 0 ≠ mz 0) := by decide +kernel

def dualImage (m : ℕ) (S : Set ℕ) : Set ℕ := (fun x => x ^^^ m) '' S

lemma dualBoundOp {m a b : ℕ} (d : Bool) (ha : OneNotBelow a m) (hb : OneNotBelow b m) :
    OneNotBelow (op d a b) m := by
  intro i h
  cases d
  · simp only [op_bit, Bool.cond_false, Bool.and_eq_true] at h
    exact ha i h.1
  · simp only [op_bit, Bool.cond_true, Bool.or_eq_true] at h
    exact h.elim (ha i) (hb i)

lemma dualBoundXor {m a : ℕ} (ha : OneNotBelow a m) : OneNotBelow (a ^^^ m) m := by
  intro i hi
  rw [Nat.testBit_xor] at hi
  have := ha i
  cases h1 : a.testBit i <;> cases h2 : m.testBit i <;> simp_all

lemma dualOp {m a b : ℕ} (d : Bool) (ha : OneNotBelow a m) (hb : OneNotBelow b m) :
    op d a b ^^^ m = op (!d) (a ^^^ m) (b ^^^ m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := ha i
  have h2 := hb i
  simp only [op_bit, Nat.testBit_xor]
  cases d <;> cases hx : a.testBit i <;> cases hy : b.testBit i <;> cases hm : m.testBit i <;> simp_all

lemma Sol.dual {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S)
    (hs : ∀ a ∈ S, OneNotBelow a m) : Sol Z0 m (T ^^^ m) q (dualImage m S) := by
  induction h with
  | done ht => exact .done ⟨_, ht, rfl⟩
  | @un q S a ha _ ih =>
    have hh := ih (by
      intro w hw
      rcases hw with rfl | hw
      · exact dualBoundXor (hs a ha)
      · exact hs w hw)
    refine .un (a := a ^^^ m) ⟨_, ha, rfl⟩ (hh.mono le_rfl ?_)
    rintro z ⟨w, hw, rfl⟩
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, rfl⟩
  | @bi q S d a b ha hb hal _ ih =>
    have hh := ih (by
      intro w hw
      rcases hw with rfl | hw
      · exact dualBoundOp d (hs a ha) (hs b hb)
      · exact hs w hw)
    refine .bi (d := !d) (a := a ^^^ m) (b := b ^^^ m) ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      (al0 _ _ _) (hh.mono le_rfl ?_)
    rintro z ⟨w, hw, rfl⟩
    rcases hw with rfl | hw
    · exact Or.inl (dualOp d (hs a ha) (hs b hb))
    · exact Or.inr ⟨w, hw, rfl⟩

lemma Live.dual {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S)
    (hs : ∀ a ∈ S, OneNotBelow a m) :
    Live Z0 m (T ^^^ m) k t (S.image fun a => a ^^^ m) := by
  induction h with
  | stop => simpa using (Live.stop (R := Z0) (m := m) (T := T ^^^ m))
  | @un k t a V _ ih =>
    simp only [Finset.image_insert]
    apply Live.un
    simpa only [Finset.image_insert] using ih (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact dualBoundXor (hs a (by simp))
      · exact hs x (by simp [hx]))
  | @bi k t d a b V hn hal _ ih =>
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    simp only [Finset.image_insert]
    refine .bi (d := !d) (fun he => hn (by simpa using congrArg (fun w => w ^^^ m) he)) (al0 _ _ _) ?_
    simpa only [Finset.image_insert, dualOp d ha hb] using ih (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact dualBoundOp d ha hb
      · exact hs x (by simp [hx]))
def dualInputs (i : Nat) : List Nat :=
  (rawP.map fun w => (w &&& mz 0) ^^^ mz 0) ++ (if i < 7 then [rawP.getD i 0 &&& mz 0] else [])

def searchSource (i : ℕ) : Finset ℕ :=
  let raw := ((List.range 7).map firstRaw).toFinset
  if i < 7 then insert (firstRaw i ^^^ mz 0) raw else raw
noncomputable def dualStart (i : ℕ) : List W := avl [] (mz 0) (dualInputs i)
def dualBasis (i : ℕ) : Finset ℕ := (searchSource i).image fun a => a ^^^ mz 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dualBaseChecks : (List.range 8).all (fun i =>
    (decide ((dualStart i).map W.s).Nodup &&
      decide (((dualStart i).map W.s).toFinset = dualBasis i)) &&
    (decide ((dualStart i).length ≤ 13) &&
      (decide (∀ a ∈ searchSource i, a &&& mz 0 = a) &&
        (dualStart i).all (fun w => decide (w.r = 3) &&
          (segsX.all (segGood w.s 0) && segsY.all (segGood w.s NN)))))) = true := by
  decide +kernel

lemma dualBoundOfAnd {a m : ℕ} (h : a &&& m = a) : OneNotBelow a m := by
  intro j hj
  simpa [Nat.testBit_and, hj] using congrArg (fun n : ℕ => n.testBit j) h

lemma dualSourceBound {i : ℕ} (hi : i < 8) : ∀ a ∈ searchSource i, OneNotBelow a (mz 0) := by
  have h := List.all_eq_true.mp dualBaseChecks i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro a ha
  exact dualBoundOfAnd (h.2.2.1 a ha)

noncomputable def dualRank (i a : ℕ) : ℕ := if a ∈ dualBasis i then 3 else 0

lemma dualRankRR (i : ℕ) : RR (dualRank i) := by
  intro d a b ha hb hab
  by_cases ha' : a ∈ dualBasis i <;> by_cases hb' : b ∈ dualBasis i <;>
    cases d <;> simp [dualRank, ha', hb', Al] at *

lemma dualRankAllows (i : ℕ) : ∀ d a b, (dualRank i a = 0 ∨ dualRank i b = 0) → Al (dualRank i) d a b := by
  intro d a b h
  rcases h with h | h <;> simp [Al, h]

lemma searchSource_plain : searchSource 7 = rawBasis := rfl

set_option maxRecDepth 100000 in
lemma rootPlainBasis {j : ℕ} {U : Finset ℕ} (hU : (U : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0 ^^^ mz 0) j 0 U)
    (hmin : ∀ q < j, ¬ Sol Z0 (mz 0) (tz 0 ^^^ mz 0) q (C (mz 0) (WZ [] 0))) :
    U = rawBasis := by
  have hMin : Min Z0 (mz 0) (tz 0 ^^^ mz 0) j 0 U := by
    refine ⟨hl, ?_⟩
    apply NoShort.of_sol
    intro q hq sol
    apply hmin q hq (sol.mono le_rfl ?_)
    rintro w (hw | hw)
    · exact hU hw
    · exact Or.inr hw
  have cert := List.all_eq_true.mp (List.all_eq_true.mp raw_basis_cert 0 (by decide))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
  have prop := hMin.proper complement_nondegenerate.1 complement_nondegenerate.2.1
    complement_nondegenerate.2.2 (fun a ha => (cert a (firstRaw_mem (Or.inr (hU ha)))).1)
  apply Finset.Subset.antisymm
  · intro a ha
    rcases hU ha with h | h
    · obtain ⟨r, hr, rfl⟩ := firstRaw_index h
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact (prop.1 ha).elim
      · exact (prop.2 ha).elim
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact binary_needs_all_inputs (i := 0) (by decide) (fun _ h => Or.inr (hU h)) hl r (List.mem_range.mp hr)

lemma rawSearchSubset : ((searchSource 7 : Finset ℕ) : Set ℕ) ⊆ WZ [] 0 := by
  intro a ha
  rw [searchSource_plain] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hlen : i < rawP.length := by simpa [rawP] using List.mem_range.mp hi
  refine ⟨rawP.getD i 0, ?_, rfl⟩
  have hw : rawP.getD i 0 ∈ rawP := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simpa [rawL] using hw

set_option maxRecDepth 100000 in
theorem pinLowerTransport {Z d q : ℕ} (hz : mz Z &&& mz 0 = mz Z) (hbound : Imp [] Z d)
    (hq : q < d - 1) :
    ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (Im (mz Z) (dualBasis 7))) := by
  intro hs
  have hbase : ∀ a ∈ C (mz Z) (Im (mz Z) (dualBasis 7)), OneNotBelow a (mz Z) := by
    intro a ha
    rcases ha with ⟨w, hw, rfl⟩ | h
    · intro i hbit
      simp only [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact hbit.2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact fun _ hn => by simp at hn
      · exact fun _ hn => hn
  have hsub : dualImage (mz Z) (C (mz Z) (Im (mz Z) (dualBasis 7))) ⊆ C (mz Z) (WZ [] Z) := by
    rintro a ⟨w, (hw | hw), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      change (((x ^^^ mz 0) &&& mz Z) ^^^ mz Z) ∈ C (mz Z) (WZ [] Z)
      rw [and_neg hz, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact Or.inl (Im_WZ hz rawSearchSubset ⟨x, hx, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Nat.zero_xor _))
      · exact Or.inr (Or.inl (Nat.xor_self _))
  have original := ((hs.dual hbase).complement_target).mono le_rfl hsub
  exact hbound (q+1) (by omega) (by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using original)

lemma dualPinnedCl (Q : List (ℕ × ℕ))
    (bounds : ∀ e ∈ Q, mz e.1 &&& mz 0 = mz e.1 ∧ Imp [] e.1 (e.2 + 1)) :
    Cl (PZ Q) (tz 0) 13 (fun j => 13 - (Q.getD j (0, 13)).2) (dualBasis 7) := by
  intro j hj q hq
  have hj' : j < Q.length := by simpa [PZ] using hj
  have hpin : (PZ Q).getD j 0 = mz (Q.getD j (0,13)).1 ∧ Q.getD j (0,13) ∈ Q := by
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
  obtain ⟨hz, hd⟩ := bounds _ hpin.2
  rw [hpin.1, tz_sub hz]
  change q + (13 - (Q.getD j (0,13)).2) < 13 at hq
  apply pinLowerTransport hz hd
  change q < ((Q.getD j (0,13)).2 + 1) - 1
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allPinStatic : Rep allPinV (dualBasis 7) ∧ allPinV.length ≤ 14 ∧
    (allPinV.all (fun w => decide (w.r = 3) && (segsX.all (segGood w.s 0) && segsY.all (segGood w.s NN)))) = true ∧
    allPinB - sumc allPinV = pk (PZ allSignedPins).length (fun j => 16 + (13 - (allSignedPins.getD j (0,13)).2) - cnt allPinV j) := by
  unfold Rep
  decide +kernel

set_option maxRecDepth 100000 in
lemma allPinCtx : Ctx (PZ allSignedPins) (lz 0) (mz 0) allPinG (tz 0) := by
  refine ⟨lz_lg 0, ?_, ?_⟩
  · intro j hj
    change j < 40 at hj
    interval_cases j <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
lemma allPinSubset : ∀ e ∈ allSignedPins, mz e.1 &&& mz 0 = mz e.1 := by decide +kernel

lemma allPinState (bounds : ∀ e ∈ allSignedPins, Imp [] e.1 (e.2 + 1)) :
    StOk (PZ allSignedPins) (tz 0) (lz 0) 13 (allPinB - sumc allPinV) allPinV (dualBasis 7) ∧
      ∀ w ∈ allPinV, w.r = dualRank 7 w.s := by
  obtain ⟨hr, _, hwires, hbudget⟩ := allPinStatic
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwires
  refine ⟨⟨hr, ?_, ?_, fun j => 13 - (allSignedPins.getD j (0,13)).2, fun j _ => le_trans (Nat.sub_le 13 _) (by decide),
      dualPinnedCl allSignedPins (fun e he => ⟨allPinSubset e he, bounds e he⟩), hbudget⟩, ?_⟩
  · intro w hw
    obtain ⟨_, _, rfl⟩ := (avl_spec (PZ allSignedPins) (mz 0) allDualRawSeven).2.1 w hw
    exact mkW_ok _ _
  · intro w hw
    have hh := (hwires w hw).2
    constructor
    · rintro a b ⟨s, hs, h1,h2,h3,h4⟩ _ _
      simpa using segGood_eq (hh.1 s hs) h1 h2 h3 h4
    · rintro a b ⟨s, hs, h1,h2,h3,h4⟩ _ _
      exact segGood_eq (hh.2 s hs) h1 h2 h3 h4
  · intro w hw
    have hm : w.s ∈ dualBasis 7 := hr.mem.2 ⟨w, hw, rfl⟩
    simpa [dualRank, hm] using (hwires w hw).1

set_option maxRecDepth 100000 in
lemma allPinsReject (bounds : ∀ e ∈ allSignedPins, Imp [] e.1 (e.2 + 1)) {j : ℕ} (hj : j ≤ 13)
    {M : List (ℕ × ℕ)} (hM : mFull M = true)
    (checks : ∀ p ∈ M, allPinsPh p.1 p.2 = false)
    (hl : Live Z0 (mz 0) (tz 0) j 0 (dualBasis 7))
    (hm : ∀ q < j, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (dualBasis 7))) : False := by
  obtain ⟨hst, hr⟩ := allPinState bounds
  have hmin : Min Z0 (mz 0) (tz 0) j 0 (dualBasis 7) := ⟨hl, NoShort.of_sol hm⟩
  apply topC_sound allPinCtx (dualRankRR 7) (dualRankAllows 7) hM (K := 13)
    (v := allPinV) _ hst hr (max0_zero (fun w hw => by
      have h := hr w hw
      have mem := hst.rep.mem.2 ⟨w,hw,rfl⟩
      simp [h,dualRank,mem])) hj hl
  · apply NoShort.of_sol
    intro q hq sol
    apply hm q hq (sol.mono le_rfl ?_)
    rintro a ((ha | ha) | h)
    · apply Or.inl
      change a ∈ dualBasis 7
      by_contra hn
      exact ha (by simp [dualRank, hn])
    · exact Or.inl ha
    · exact Or.inr h
  · intro p hp
    have hv := checks p hp
    have hlen : Nat.ble allPinV.length (Nat.sub (Nat.succ 13) 0) = true :=
      Nat.ble_eq_true_of_le allPinStatic.2.1
    have hhas : hasP 0 allPinV = true := hasP_ok (Or.inl rfl)
    simp only [allPinsPh, frc_eq, st_eq, startv, hhas, hlen] at hv
    exact child_sound allPinCtx (f := fun z r => topC (lz 0) (mz 0) allPinG 13 p.1 p.2 13 0 z r)
      (fun _ => rfl) hst hmin hj hv

set_option maxRecDepth 100000 in
theorem allPinsOriginal13 (bounds : ∀ e ∈ allSignedPins, Imp [] e.1 (e.2 + 1)) {j : ℕ} (hj : j ≤ 13)
    {M : List (ℕ × ℕ)} (hM : mFull M = true)
    (checks : ∀ p ∈ M, allPinsPh p.1 p.2 = false)
    (hl : Live Z0 (mz 0) (tz 0 ^^^ mz 0) j 0 (searchSource 7))
    (hmin : ∀ q < j, ¬ Sol Z0 (mz 0) (tz 0 ^^^ mz 0) q (C (mz 0) (searchSource 7))) : False := by
  apply allPinsReject bounds hj hM checks
  · simpa only [dualBasis, Nat.xor_self, Nat.xor_assoc, Nat.xor_zero] using hl.dual (dualSourceBound (by decide))
  · intro q hq hs
    have bnd : ∀ a ∈ C (mz 0) (dualBasis 7), OneNotBelow a (mz 0) := by
      intro a ha
      rcases ha with h | h
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact dualBoundXor (dualSourceBound (i := 7) (by decide) w hw)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl
        · exact fun _ hn => by simp at hn
        · exact fun _ hn => hn
    apply hmin q hq ((hs.dual bnd).mono le_rfl ?_)
    rintro a ⟨w, (hw | hw), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      apply Or.inl
      change (v ^^^ mz 0 ^^^ mz 0) ∈ searchSource 7
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hv
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Nat.zero_xor _))
      · exact Or.inr (Or.inl (Nat.xor_self _))

theorem allPinsOneCover (bounds : ∀ e ∈ allSignedPins, Imp [] e.1 (e.2 + 1))
    {M : List (ℕ × ℕ)} (hmasks : mFull M = true)
    (cert : ∀ p ∈ M, allPinsPh p.1 p.2 = false) :
    ∀ j, j + 1 < 15 → ∀ U : Finset ℕ, (U : Set ℕ) ⊆ C (mz 0) (WZ [] 0) →
      Live Z0 (mz 0) (tz 0 ^^^ mz 0) j 0 U →
      (∀ q < j, ¬ Sol Z0 (mz 0) (tz 0 ^^^ mz 0) q (C (mz 0) (WZ [] 0))) → False := by
  intro j hj U hU hl hmin
  have hu := rootPlainBasis hU hl hmin
  rw [← searchSource_plain] at hu
  subst U
  apply allPinsOriginal13 bounds (by omega) hmasks cert hl
  intro q hq sol
  apply hmin q hq (sol.mono le_rfl ?_)
  rintro w (hw | hw)
  · exact hU hw
  · exact Or.inr hw

set_option maxRecDepth 100000 in
lemma allOriginalPinMembership : ∀ e ∈ allSignedPins, (e.1,e.2+1) ∈ selected := by decide +kernel

lemma allOriginalPinBounds (hs : ∀ e ∈ selected, Imp [] e.1 e.2) :
    ∀ e ∈ allSignedPins, Imp [] e.1 (e.2 + 1) :=
  fun e he => hs (e.1, e.2+1) (allOriginalPinMembership e he)

lemma singleNotFromPins {M : List (ℕ × ℕ)} (hmasks : mFull M = true)
    (checks : ∀ p ∈ M, allPinsPh p.1 p.2 = false)
    (hbank : ∀ e ∈ selected, Imp [] e.1 e.2)
    {k : ℕ} {S : Finset ℕ} (hk : k ≤ 14) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hm : ∀ q < k, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0))) :
    ¬ Live Z0 (mz 0) (tz 0) k 1 S := by
  intro hl
  obtain ⟨j, hj, U, hU, live, hmin⟩ := root_one_not hS hl hm
  exact allPinsOneCover (allOriginalPinBounds hbank) hmasks checks j (by omega) U hU live hmin
noncomputable def oneDualCut (H : ℕ) (F : ℕ → List W → Bool) : Bool :=
  frc allPinV (fun v => st (lz 0) fun l => st (mz 0) fun m =>
    st allPinG fun g => st allPinB fun B =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (child (fun z r => Bool.rec (motive := fun _ => Bool)
          (tst false l 14 r (fun y => Bool.rec (motive := fun _ => Bool) false true
            (node F false l m g (13-y) r.length z r (fun h xs => pairsC H h (fs xs)))))
          true (Nat.ble r.length 1)) g (fun h => h v) (B-sumc v)) (Nat.ble v.length 14))
      (hasP 0 v))

noncomputable def oneDualTail : ℕ → List W → Bool := look1 (lz 0) (mz 0) allPinG 13 13 12 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma oneDualCut_eq (H : ℕ) : allPinsPh H 0 = oneDualCut H oneDualTail := by
  unfold allPinsPh oneDualCut
  simp only [frc_eq, st_eq]
  rfl

set_option maxRecDepth 100000 in
lemma noDualUn : allPinsPh 0 1 = false := by decide +kernel
def oneW0 : W := ⟨0x51d1dc3ff471c008e00e1c3ff0023870000703ff0000700001ff800000001291dd48cc0ba918948ec0b02c083c9199f244c0b081980503b50902000000000000000000000000000000000051d1dc1df471d448ea0e9c1bf492ba749b9741bf4dd2749ba0dfa4de246f0001dffeee0bffdc000ee0b82e0a3ffdddfff6e0bac1dd0583ffed830455555555555555555555555555555555,0x0,0x4000002000001000000800000401000000000000001,0x4000002000001000000800000401000000000000001,0x3⟩
def oneW1 : W := ⟨0x45c5c1bff1700702e38001bff00083063ff060001ff8063ff00001ff80003b6989b4e0c9369ddb4c0c8320c83b6954c5a6ac0219416032ca4c30600000000000000000000000000000000045c5c1aba1750722e3a841a7924aa34626e46a6813694626d53411339298bffdc000e0e8001dffee0e83a0e8bffddc0006ee821dc17438000c387133333333333333333333333333333333,0x1080000000000000,0x80000000000000000000000000000000000000000020,0x80000000000000000000000000001080000000000020,0x3⟩
def oneW2 : W := ⟨0x15c01dbff005c0600b80c00006183b00bff00bff000300bff000300030ffb5a548d20eab5a548d20aeaa800291a5c1ae960a80d41500ba5221a8050000000000000000000000000000000015c01dad6145c2688b84d12a46183b20a9e02a9d14a320a9d14a314930a5bffdc0000eebffdc0000eebba0028001c1fff60e80dc1d01b80001b8050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0x2108420000000000000000,0x1000000000008020000000000000000000000800000400,0x1000000000008020000000002108420000000800000400,0x3⟩
def oneW3 : W := ⟨0x15ddbff0001760002ec00000d80076bff000005ffb000005ffb00006ff91541aaaaae91541aaaaea800aa291541d9d56002a5c0055aa49200355000000000000000000000000000000000015dd9b64209762412ec89540d8107695e201544aeb021544aeb0a8865580001ffeeee80001ffeeee800eea80001dfff6003adc0075b80000037500ff00ff00ff00ff00ff00ff00ff00ff,0x4210840000000000000000000000,0x20000010040000000000000000000000000010000008000,0x20000010040000000004210840000000000010000008000,0x3⟩
def oneW4 : W := ⟨0x575d76000001dbff6d8000000076bff5ffb0000000005ffb6ff8eccc76666602cc016600039a6ea88cc004330e69acc000001b8ed997500000000000000000000000000000000051111381575d76000821db336d8011030576b0f587b103031818587b6c3bffddffeeee800000000003baeea8000000000eebadc000003ffedbb750000ffff0000ffff0000ffff0000ffff,0x8421080000000000000000000000000000,0x400000000000000000000000002008000000200000100000,0x400000000000008421080000002008000000200000100000,0x3⟩
def oneW5 : W := ⟨0xaebaeddbff6dabb76bff76bff5ffb76bff5ffb5ffb6ff83fc01fe0000ffcc7fe6661bae6a8ffccc7ff26ebadddd75b9ffedbb750000000000000000000000000000000050c4cc87f010410aebaedd8ff6dabb768ff768ff47fb768ff47fb47fb63f800000000003ffddffeeeebbaeeabffdddfff6eebadddd75bbffedbb7500000000ffffffffffffffffffffffff,0x0,0x8000000010800008400004210002100000004210842000000,0x8000000010800008400004210002100000004210842000000,0x0⟩
def oneW6 : W := ⟨0xaebaeddbff6d8000000000000000076bff5ffb5ffb6ff823c011e0000e3cc71e6661bae6a883c0040f0000001cd359987ecbb3500000000000000000000000000000000108488871000410aebaedd8f36d808020c3100c30618768cf467b467b633800000000003ffddffeeeebbaeea8000000000000001dd75bbffedbb7500000000ffffffff00000000ffffffff,0x10842100000000000000000000000000000000000,0x8000000000000000000004010000000000004000002000000,0x8000000010842100000004010000000000004000002000000,0x3⟩
def oneW7 : W := ⟨0x2bb76bff76bff5ffb76bff5ffb5ffb6ff81fc00fe00001fc00fe00000000007fccc3ff26ebadcdd75b87fe5bb750000000000000000000000000000000040404400f010000020000400f002bb7683f7683f41fb7683f41fb41fb60f80000000000000000000000000003ffdddfff6eebadddd75bbffedbb750000000000000000ffffffffffffffff,0x8421084200000000000000000000000000000000000000000,0x10800008400004200002100000004210840000000,0x8421084210800008400004200002100000004210840000000,0x3⟩
def oneW8 : W := ⟨0x76bff5ffb5ffb6ff803c001e000003c001e000000000003c0000f0000000cd359807e4bb3500000000000000000000000000000000000000001000000020000400300008020031000300187680f407b407b60380000000000000000000000000000000000000000001dd75bbffedbb75000000000000000000000000ffffffff,0x8421084210842100000000000000000000000000000000000,0x4000000000000004000000000000,0x8421084210842100000004000000000000004000000000000,0x0⟩
def oneW9 : W := ⟨0x575d76000001dbff6dabb76bff76bff5ffb76bff5ffb5ffb6ff8ffcc7fe66603fc01fe00039a6ea8ffccc7ff2eebadcdd75b9ffedbb750000000000000000000000000000000045515538f575d76020821db3f6dabb76b3f76b3f59fb76b3f59fb59fb6cfbffddffeeee800000000003baeeabffdddfff6eebadddd75bbffedbb750000ffff0000ffffffffffffffffffff,0x0,0x400000010800008400004200002108000004210840100000,0x400000010800008400004200002108000004210840100000,0x0⟩
def oneW10 : W := ⟨0x76bff5ffb0000000005ffb6ff80cc006600000cc006600000000000cc000330669acc00000038e5997500000000000000000000000000000000000000001010000000000400300001100057680f407b100030018407b60380000000000000000000000000000000000000eebadc000003ffedbb7500000000000000000000ffff0000ffff,0x8421084200000008421080000000000000000000000000000,0x2000000000200000000000,0x8421084200000008421080000002000000000200000000000,0x0⟩
def oneW11 : W := ⟨0x575d76aebaeddbff6d8000000076bff5ffb76bff5ffb5ffb6ff8efcc77e6660efcc77e6663baeea88fc0043f0e69acdcd3599bfedbb7500000000000000000000000000000000159599bf1575d76aebaeddbf36d809123c776bcf5e7b76bcf5e7b5e7b6f3bffddffeeeebffddffeeeebbaeea8000000000eebadddd75bbffedbb750000ffffffffffff0000ffffffffffff,0x0,0x8400000000000000000004010002008000004200002100000,0x8400000000000000000004010002008000004200002100000,0x0⟩
def oneW12 : W := ⟨0x1dbff6d800000000000000000000000005ffb6ff820c0106000020c010600019a66a880c00403000000000000180ec993500000000000000000000000000000000000000001000410000821d8336d80000001100030018100030018407b60380000000000000000000003baeea8000000000000000000003ffedbb75000000000000ffff000000000000ffff,0x10842108421080000000000000000000000000000,0x0,0x10842108421080000000000000000000000000000,0x0⟩
def oneW13 : W := ⟨0x15ddbff0001760002ec00000dabb76bff76bff5ffb76bff5ffb5ffb6ff91fc1afeaae91fc1afeaea800aa297fcddbff66ebadcdd75ba7fe5bb75000000000000000000000000000000004055dd9bf4309762612ecc95f0dabb7697f7697f4bfb7697f4bfb4bfb65f80001ffeeee80001ffeeee800eeabffdddfff6eebadddd75bbffedbb7500ff00ff00ff00ffffffffffffffffff,0x0,0x20000010840008400004200002100000004210840008000,0x20000010840008400004200002100000004210840008000,0x0⟩
def oneW14 : W := ⟨0x76bff000005ffb000005ffb00006ff815400aa000015400aa00000000001540c1d52002a5c0055a849200355000000000000000000000000000000000000440060000000000000004000107681e2001440eb0201440eb0088605800000000000000000000000000000001dfff6003adc0075b800000375000000000000000000ff00ff00ff00ff,0x8421084200000000000004210840000000000000000000000,0x10000000000000000000000000000010000000000,0x8421084210000000000004210840000000000010000000000,0x0⟩
def oneW15 : W := ⟨0x15ddbff000176aebaeddbff6d80076bff000005ffb76bff5ffb5ffb6ff937c1bbeaae9f7cdfbeeee9baeea997c1dddf6002a5dcd75bbcfecbb75000000000000000000000000000000001095dd9f7420d76aebaedd9f76d818769df301d74efb769df4efb4efb67780001ffeeeebffddffeeeebbaeea80001dfff6003adddd75bbffedbb7500ff00ffffffffff00ff00ffffffffff,0x0,0x8020000010040000000004010000000000004010002008000,0x8020000010040000000004010000000000004010002008000,0x0⟩
def oneW16 : W := ⟨0x2ec00000d80000000000000000000005ffb00006ff8014000a0000014020a262000a22801400005000000000158801200315000000000000000000000000000000000004888300000102412ec88500d8000204200040020802044426b02086118000000000000001ffeeee800eea80000000000000000075b8000003750000000000ff00ff0000000000ff00ff,0x10842100000004210840000000000000000000000,0x0,0x10842100000004210840000000000000000000000,0x0⟩
def oneW17 : W := ⟨0x15ddbff575d760002eddbff6d80076bff76bff5ffb000005ffb5ffb6ff9fdcdfeeeee93dc1beeaeab9aeea99dc1ddf76e6badc0055abf9ed9b75000000000000000000000000000000000515ddbb7575d76241aeddb776d81176b5f76b5f5afb123575afb5afb6d7bffddffeeee80001ffeeeebbaeea80001dfff6eebadc0075bbffedbb7500ffffff00ffffff00ffffff00ffffff,0x0,0x420000010040000000000000002008000000210000108000,0x420000010040000000000000002008000000210000108000,0x0⟩
def oneW18 : W := ⟨0x17600000000000d80000000000005ffb00000000000006ff80440222226004400220000002a28044000110000a4c000000082001550000000000000000000000000000000000111118042097600002089100d8001010420104486b001000808080864180001ffeeee80000000000000eea8000000000003adc00000000000375000000ff000000ff000000ff000000ff,0x8421084210840000000000000000000000,0x0,0x8421084210840000000000000000000000,0x0⟩
def oneW19 : W := ⟨0x15c01dbff005c0600b80c000061abb76bff76bff5ffb76bff5ffb5ffb6ffb5fd48fe0eab5fd48fe0aeaa800297fdcdbff66ebadcdd75ba7fe5bb750000000000000000000000000000000055c05dadf155c268ab84d52af61abb76abf76abf55fb76abf55fb55fb6afbffdc0000eebffdc0000eebba002bffdddfff6eebadddd75bbffedbb750f0f0f0f0f0f0f0fffffffffffffffff,0x0,0x1000010800008420004200002100000004210840000400,0x1000010800008420004200002100000004210840000400,0x0⟩
def oneW20 : W := ⟨0x3b00bff00bff000300bff000300030ff81a400d200001a400d200000000001a4c02e920a80d41500b85221a8050000000000000000000000000000000000400400600000000000000040003b2081e0281d00a32081d00a3009300580000000000000000000000000000001c1fff60e80dc1d01b80001b80500000000000000000f0f0f0f0f0f0f0f,0x8421084200000000000000000002108420000000000000000,0x8000000000000000000000000800000000,0x8421084200000008000000000002108420000000800000000,0x0⟩
def oneW21 : W := ⟨0x15c01dbff005c06aebaeddbff6d83b00bff00bff000376bff5ffb5ffb6ffb7bd49de0eabfbdcfde6eebbae6a99bdc1eef60a80d5dd35bbd7edbb350000000000000000000000000000000015c49daf7145c36aebaeddaf76d83b22adf12adf16bb76adf56fb56fb6b7bffdc0000eebffddffeeeebbaeea8001c1fff60e80dddd75bbffedbb750f0f0f0fffffffff0f0f0f0fffffffff,0x0,0x8001000000000008020004010000000000004000802000400,0x8001000000000008020004010000000000004000802000400,0x0⟩
def oneW22 : W := ⟨0xb80c0000618000000000000000000bff000300030ff80240012000042440120260a800280240000900000000500980220a8050000000000000000000000000000000010800885000040088b84d10a061808000820008104002088d04230413021800000000003ffdc0000eebba00280000000000000001d01b80001b805000000000f0f0f0f000000000f0f0f0f,0x10842100000000000002108420000000000000000,0x0,0x10842100000000000002108420000000000000000,0x0⟩
def oneW23 : W := ⟨0x15c01dbff575d7600b80ddbff6d83b00bff76bff5ffb00bff00035ffb6ffbfedcff66eeb7ed49f60aebba6ea99edc1efb6ee9adc1500bbfaedb9750000000000000000000000000000000015d11dbd7575d7688b86ddbb76d83b30b9f76b9f5cfb30b9f1cbb5cfb6e7bffddffeeeebffdc0000eebbaeea8001c1fff6eebadc1d01bbffedbb750f0fffff0f0fffff0f0fffff0f0fffff,0x0,0x401000000000008020000000002008000000200800100400,0x401000000000008020000000002008000000200800100400,0x0⟩
def oneW24 : W := ⟨0x5c060000000000618000000000bff000300000000000030ff848440420620084004200028800280840002100280c40000001021880500000000000000000000000000000000050011280145c260008011220618010020402a0d10230020110001013081bffdc0000ee800000000003ba00280000000000e80dc0000000001b80500000f0f00000f0f00000f0f00000f0f,0x8421080000002108420000000000000000,0x0,0x8421080000002108420000000000000000,0x0⟩
def oneW25 : W := ⟨0x15d5ddbff005d7600baec00006d83b76bff00bff5ffb00bff5ffb00036ffb5f55afaaeeb5f55afaaeeaa8aa291f5ddbfd60aaadc1555ba5b21ab550000000000000000000000000000000015d5ddbf6565d76acbaed9bf46d83b76bde22bdd5eeb22bdd5eeb1e9b6f5bffddffeeeebffddffeeeebbaeea8001ddfff60ebadc1d75b80001bb750fff0fff0fff0fff0fff0fff0fff0fff,0x0,0x21000010040008020000000000000000000010800008400,0x21000010040008020000000000000000000010800008400,0x0⟩
def oneW26 : W := ⟨0x1dbff00000600000c00000180000bff00000000300000000300000ff910408820aa910408820aa8000029104018c160000540000aa402000050000000000000000000000000000000000001d89600082600104c0004018102081e0001400a30001400a30080005800000000ee800000000ee800002800001fff60000dc0001b800000005000f000f000f000f000f000f000f000f,0x4210842108420000000000000000,0x0,0x4210842108420000000000000000,0x0⟩
def oneW27 : W := ⟨0x45c5c1bff1700702e38001bff002bb76bff76bff5ffb76bff5ffb5ffb6ffbbfd89fee0c93fdddfec0c8320c83ffddcfff6eebadddd75baffedbb750000000000000000000000000000000045c5c5abf1750722e3a845a7f24abb76a7f76a7f53fb76a7f53fb53fb69fbffdc000e0e8001dffee0e83a0e8bffdddfff6eebadddd75bbffedbb753333333333333333ffffffffffffffff,0x0,0x80010800008400004200002100000004210840000020,0x80010800008400004200002100000004210840000020,0x0⟩
def oneW28 : W := ⟨0x83063ff060001ff8063ff00001ff8000016800b4000016800b400000000003684405a22c02184160304a4430600000000000000000000000000000000040404000a0100000200000009002a34602e4682801694602d4141013920880000000000000000000000000003ffddc0006ee821dc17438000c387100000000000000003333333333333333,0x8421084200000000000000000000000001080000000000000,0x0,0x8421084200000000000000000000000001080000000000000,0x0⟩
def oneW29 : W := ⟨0x45c5c1bff170070aebaeddbff6d883063ff060001ff876bff5ffb5ffb6ffbb7d89bee0c9f7ddfbee6e9baeeabb7d54c5f6ac0219cd75bbcfecbb750000000000000000000000000000000055c5c9afb175472aebaeddafb6daab462ef56aeb177976aef577b577b6bbbffdc000e0ebffddffeeeebbaeeabffddc0006ee821ddd75bbffedbb7533333333ffffffff33333333ffffffff,0x0,0x8000080000000000000004010000000000004000002000020,0x8000080000000000000004010000000000004000002000020,0x0⟩
def oneW30 : W := ⟨0x2e38001bff0000000000000000000063ff00001ff8000022801140000228c51440403204808280040a0000001412010824c3020000000000000000000000000000000000084808300000102e3a84187124800020420004002084604d42410239210800000000000001dffee0e83a0e88000000000000001c17438000c387100000000333333330000000033333333,0x10842100000000000000000001080000000000000,0x0,0x10842100000000000000000001080000000000000,0x0⟩
def oneW31 : W := ⟨0x45c5c1bff575d762e3801dbff6d883063ff76bff5ffb063ff00005ffb6ffbfedcff6e6e93edddf6c0cbba6eabbed54c7b6ee9add416033faedb9750000000000000000000000000000000045d5d1bbb575d762e3aa5db7b6daa35636f76b6f5b7b5636f5b595b7b6dbbffddffeeee8001dffee0ebbaeeabffddc0006eebaddc1743bffedbb753333ffff3333ffff3333ffff3333ffff,0x0,0x400080000000000000000000002008000000200000100020,0x400080000000000000000000002008000000200000100020,0x0⟩
def oneW32 : W := ⟨0x1700700000001bff0000000000060001ff80000000001ff80000a488124604024801240000120c80848004120a40208000000884c1060000000000000000000000000000000000501012801750720008001a31248010020446a0810690020110001039280bffdc000e0e8000000000003a0e88000000000ee821c000000000c387100003333000033330000333300003333,0x8421080000000000001080000000000000,0x0,0x8421080000000000001080000000000000,0x0⟩
def oneW33 : W := ⟨0x45d5ddbff1701762e3aec1bff0d88376bff060005ffb063ff5ffb1ff86ffbb7d9bbeeae937ddfbeeee832aeabb7d5dddf6ac2a5d4175bacb6c33750000000000000000000000000000000045d5ddbbe5759762e3aec9b7d2dab376b7e66b7c5beb4637d5beb1bb96ddbffddffeeee8001dffeeee83aeeabffdddfff6eebaddc175b8000c3b7533ff33ff33ff33ff33ff33ff33ff33ff,0x0,0x20080010040000000000000000000000000010000008020,0x20080010040000000000000000000000000010000008020,0x0⟩
def oneW34 : W := ⟨0x5c1bff000070000000000000000063ff000001ff80000000000000000114008a0a0c914018a0808800080114014850600021800402248000040000000000000000000000000000000000005c18b20200722412840850048004604e000400269020444241020821080000000e0e80001ffee0e8000e880001c000600021c0074380000007100330033003300330033003300330033,0x4210840000001080000000000000,0x0,0x4210840000001080000000000000,0x0⟩
def oneW35 : W := ⟨0x55c5ddbff175c762eb80c1bff618bb06bff06bff1ffb06bff00031ffb0ffbfedc9f6eeeb7edddf6caeaba0cabbedd5efb6ae82dd5560bada6db8650000000000000000000000000000000055c5ddafe175c76aebacd1afd65abb66afe46afd17eb66afd57e317bb2bdbffdc000eeebffddffeeeebba0eabffdddfff6ee82dddd75b8000db8753f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f,0x0,0x1080000000008020000000000000000000000800000420,0x1080000000008020000000000000000000000800000420,0x0⟩
def oneW36 : W := ⟨0x5c001bff000000003800000000003003ff000000000003ff00000000000312108900089121489000c8200001121408486080010010032420020000000000000000000000000000000000005c001a921450220838041220208230020e02a0810210020d10011011080bffdc00000e8001c00000e83a0008001c000060e801c0100380000380103030303030303030303030303030303,0x2108421080000000000000,0x0,0x2108421080000000000000,0x0⟩
def oneW37 : W := ⟨0x51d1dc3ff471c008e00e1c3ff002bb76bff76bff5ffb76bff5ffb5ffb6ff93fdddfecc0bbfd89feec0b02c083ffdddfff6eebadddd75bbffedbb750000000000000000000000000000000051d1dc1df471d448ea0e9c1bf492bb769bf769bf4dfb769bf4dfb4dfb66f8001dffeee0bffdc000ee0b82e0a3ffdddfff6eebadddd75bbffedbb755555555555555555ffffffffffffffff,0x0,0x4010802008401004200802100401004210840000001,0x4010802008401004200802100401004210840000001,0x0⟩
def oneW38 : W := ⟨0x23870000703ff0000700001ff800000000090004800000900048000000000049088324040b080980500350102000000000000000000000000000000000040404400f010000020000400f002ba748397403f41d27483a01fa41e240f00000000000000000000000000003ffdddfff6e0bac1dd0583ffed830400000000000000005555555555555555,0x8421084200000000000000000000000000000000000000000,0x0,0x8421084200000000000000000000000000000000000000000,0x0⟩
def oneW39 : W := ⟨0x51d1dc3ff471c00aebaeddbff6da3870000703ff000076bff5ffb5ffb6ff92bddd5ecc0bebdcf5eee6bbae6abcbd99f2f4c0b081dd359bb7edbb350000000000000000000000000000000051d5dc9ff471d54aebaedd9ff6daba769fb741ff4fda769ff4ffb4ffb67f8001dffeee0bffddffeeeebbaeeabffdddfff6e0bac1dd75bbffedbb7555555555ffffffff55555555ffffffff,0x0,0x8000004000002000001004010800000401004000002000001,0x8000004000002000001004010800000401004000002000001,0x0⟩
def oneW40 : W := ⟨0x8e00e1c3ff0000000000000000000700001ff80000000021001080000a108108640102c08081000404000000188050185080200000000000000000000000000000000001080880510004008ea0e9c0b349008000811008304107488a047a4462423000000000003ffdc000ee0b82e0a0000000000000001dd0583ffed830400000000555555550000000055555555,0x10842100000000000000000000000000000000000,0x0,0x10842100000000000000000000000000000000000,0x0⟩
def oneW41 : W := ⟨0x51d1dc3ff575d768e00e1dbff6da387000076bff5ffb700001ff85ffb6ff9edddf6eee6badd896eec0b9aeeabcdd99f374e6bacd980503bded9b750000000000000000000000000000000055d1dd3df575d768ea8e9dbbf6dabb74bbd76bbf5dfb74bbb1dfa5dfb6efbffddffeeeebffdc000ee0bbaeeabffdddfff6eebadddd0583ffedbb755555ffff5555ffff5555ffff5555ffff,0x0,0x400004000002000001000000802008401000200000100001,0x400004000002000001000000802008401000200000100001,0x0⟩
def oneW42 : W := ⟨0x471c00000001c3ff0000000000703ff000000000000000000000280c540440028001400003024080880004200c09080000001b009000000000000000000000000000000000000011110181471d44000021c13349000101017410f485210102081848624430001dffeee080000000000382e0a0000000000e0bac0000003ffed830400005555000055550000555500005555,0x8421080000000000000000000000000000,0x0,0x8421080000000000000000000000000000,0x0⟩
def oneW43 : W := ⟨0x51d5ddbff471d768e02edc3ff0da3876bff703ff5ffb700005ffb00006ff93d5dfeaeeebbd59beaeeab02eaabdd59dff56c0badd9855abfd2903550000000000000000000000000000000051d5dd9ff471d76aeb2edc9ff4daba769ff741ff4ffb769fe4ffb4fea67f8001dffeeeebffddffeeeeb82eeabffdddfff6e0badddd75bbffed837555ff55ff55ff55ff55ff55ff55ff55ff,0x0,0x20004010042000001000000800000401000010000008001,0x20004010042000001000000800000401000010000008001,0x0⟩
def oneW44 : W := ⟨0x11dc3ff0000000000e000000000070000000000000000001ff800000001010180888090100808ac0800800101019904400200000050201000200000000000000000000000000000000000011dc1964209440400e8811409010749182011448c20011008ea088044500001ffeee080000000ee0800e0a00001dfff6003ac00005800000030400550055005500550055005500550055,0x4210840000000000000000000000,0x0,0x4210840000000000000000000000,0x0⟩
def oneW45 : W := ⟨0x55d1ddbff475c068eb8edc3ff61a3b70bff70bff000370bff1ffb00030ffb7b5dddaceabfb5c9daeeebaac0abdb5d9fed6cab0d59d05bbf729aa050000000000000000000000000000000055d1ddbdf575d668eb8edd3bf69abb74bbf76bbf5df374bbf1dfb5df34efbffddffeeeebffdc000eeebbae0abffdddfff6eebadddd05bbffedbb055f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f,0x0,0x1004000002008021000000800000401000000800000401,0x1004000002008021000000800000401000000800000401,0x0⟩
def oneW46 : W := ⟨0x11c01c3ff001c0000000000000003800000003ff00000000000000000000108148400c0b0810840080a00000108181a204008080100002100100000000000000000000000000000000000011c01c0d6041c0488a04900a44103a208980009d04822089804a204820250001c0000e0bffdc0000e0b820020001c1fff60080c01d01800001800405050505050505050505050505050505,0x2108420000000000000000,0x0,0x2108420000000000000000,0x0⟩
def oneW47 : W := ⟨0x55d5ddbff571c70ae38e1dbff002bb763ff763ff1ff8763ff1ff81ff80003bf9ddfceccbbf9ddfceccb32cc83ff9ddf7e6ecb299d96533ff4d32600000000000000000000000000000000055d5ddbff575d76aebaeddbff6dabb76bff76bff5ffb76bff5ffb5ffb6ffbffddffeeeebffddffeeeebbaeeabffdddfff6eebadddd75bbffedbb7577777777777777777777777777777777,0x0,0x84000002000001000000800000401000000000000021,0x84000002000001000000800000401000000000000021,0x0⟩
def oneW48 : W := ⟨0x41c1c03ff0700000e000003ff0000000000000000000000000000000000012018900c0092018900c00802008380110c004800001000002800800000000000000000000000000000000000041c1c009a0710400e20800039002a24402844028014044028014001200080001c000e008001c000e008020083ffddc0006e08201c10400000c000011111111111111111111111111111111,0x1080000000000000,0x0,0x1080000000000000,0x0⟩
def dualRows : List (ℕ × List W) := [
(0x94e739ce5294e7294a949ca52a4e52a5274a4a52942339ce73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW5,oneW6,oneW7]),
(0x94a5294a3294a519ce949ca73a4e73a5274a4a739c6539ce73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7,oneW8]),
(0x9ca739ce529529394a7394a54a4e5295274a4a52942719ce73,[oneW0,oneW1,oneW2,oneW3,oneW9,oneW4,oneW6,oneW7]),
(0x94a5294a339d29394a528ce74a4e539d274a4e539c6729ce73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7,oneW10]),
(0x94a94a52739ce729ce7394a92a4e5495274a4a54a4a319ce73,[oneW0,oneW1,oneW2,oneW3,oneW11,oneW4,oneW6,oneW7]),
(0x9ce94a527294a5194a528ce93a4e749d274a4e74a4a529ce73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW12,oneW7]),
(0x9ce539ce5294a9394a949ca539ca52a5274a4a52942738ce73,[oneW0,oneW1,oneW2,oneW13,oneW3,oneW4,oneW6,oneW7]),
(0x94a5294a329ce939ce949ca5294673a5274a4e729c67394e73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7,oneW14]),
(0x95254a52729ca72a52949ca729ca94a5274a4a92a4a338ce73,[oneW0,oneW1,oneW2,oneW15,oneW3,oneW4,oneW6,oneW7]),
(0x9d274a527294a51a52949ca5294694a5274a4e93a4a5394e73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW16,oneW7]),
(0xa4a54a5272a4a939ce7394e739ca5495274a5252a4a718ce73,[oneW0,oneW1,oneW2,oneW17,oneW3,oneW4,oneW6,oneW7]),
(0xa4e74a5273a4e9394a528ca52946749d274a5273a4a7294e73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW18,oneW6,oneW7]),
(0x9ce729ce529529394a549ca54a4e529ce54a4a52942739c673,[oneW0,oneW1,oneW19,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0x94a5294a339d29394e749ce74a4e5294a34a4e73946739ca73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7,oneW20]),
(0x95292a52739ce72952549ca92a4e739ce54a4a9494a339c673,[oneW0,oneW1,oneW21,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0x9d293a527294a519d2749ce93a4e5294a34a4e949ca539ca73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW22,oneW7]),
(0xa4a92a5274a529394e5395294a4e5394e54a525494a719c673,[oneW0,oneW1,oneW23,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa4e93a5274a529394a528d294a4e5294a34a52749ca729ca73,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW24,oneW6,oneW7]),
(0xa5252a5272a4a93952549ce739ca739ce54a529294a738c673,[oneW0,oneW1,oneW25,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa5273a5273a4e939d2749ca529465294a34a52939ca7394a73,[oneW0,oneW1,oneW2,oneW3,oneW26,oneW4,oneW6,oneW7]),
(0x9ce7394e529529394a949ca54a4e52a52739ca52942739ce33,[oneW0,oneW27,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0x94a5294a339d2939ce949ce74a4e73a527294e739c6739ce53,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7,oneW28]),
(0x95294952739ce72a52949ca92a4e94a52739ca94a4a339ce33,[oneW0,oneW29,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0x9d2949d27294a51a52949ce93a4e94a527294e94a4a539ce53,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW30,oneW7]),
(0xa4a9495274a52939ce7395294a4e54952739d254a4a719ce33,[oneW0,oneW31,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa4e949d274a529394a528d294a4e749d27295274a4a729ce53,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW32,oneW6,oneW7]),
(0xa525495272a4a93a52949ce739ca94a52739d292a4a738ce33,[oneW0,oneW33,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa52749d273a4e93a52949ca5294694a527295293a4a7394e53,[oneW0,oneW1,oneW2,oneW3,oneW34,oneW4,oneW6,oneW7]),
(0xa529295274a5293952549d294a4e739ce539d29494a739c633,[oneW35,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa52939d274a52939d2749d294a4e5294a32952949ca739ca53,[oneW0,oneW1,oneW2,oneW36,oneW3,oneW4,oneW6,oneW7]),
(0x9ce739ca529525394a929ca5494e52a4a72a4a52942739ce71,[oneW37,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0x94a5294a339d2739ce939ce749ce73a4e73a4e739c6739ce72,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7,oneW38]),
(0x9ce739ce54a5273a52939d2949ce94a4e73a5294a4a739ce72,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW38]),
(0x95294a4a739ce52a52929ca9294e94a4a72a4a94a4a339ce71,[oneW39,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0x9d294a4e7294a51a52939ce939ce94a4e73a4e94a4a539ce72,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW40,oneW7]),
(0xa4a94a4a74a52539ce729529494e5494a72a5254a4a719ce71,[oneW41,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa4e94a4e74a527394a528d2949ce749ce73a5274a4a729ce72,[oneW0,oneW1,oneW2,oneW3,oneW4,oneW42,oneW6,oneW7]),
(0xa5254a4a72a4a53a52929ce7394a94a4a72a5292a4a738ce71,[oneW43,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa5274a4e73a4e73a52939ca5294694a4e73a5293a4a7394e72,[oneW0,oneW1,oneW2,oneW3,oneW44,oneW4,oneW6,oneW7]),
(0xa5292a4a74a5253952529d29494e739ca52a529494a739c671,[oneW45,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa5293a4e74a52739d2739d2949ce5294a33a52949ca739ca72,[oneW0,oneW1,oneW2,oneW46,oneW3,oneW4,oneW6,oneW7]),
(0xa529494a74a5253a52929d29494e94a4a729d294a4a739ce31,[oneW47,oneW0,oneW1,oneW2,oneW3,oneW4,oneW6,oneW7]),
(0xa52949ce74a5273a52939d2949ce94a4e7295294a4a739ce52,[oneW0,oneW1,oneW48,oneW2,oneW3,oneW4,oneW6,oneW7])]
def oneAt (F : ℕ → List W → Bool) (i : ℕ) : Bool :=
  let p := dualRows.getD i (0,[])
  F p.1 p.2
private def oneWireEq (u v : W) : Decidable (u=v) := by
  cases u with
  | mk s a b c r =>
    cases v with
    | mk s' a' b' c' r' =>
      exact decidable_of_iff (s=s' ∧ a=a' ∧ b=b' ∧ c=c' ∧ r=r') (by simp)

noncomputable def oneFiltered (F : ℕ → List W → Bool) (z : ℕ) (v : List W) : Bool :=
  letI : DecidableEq W := oneWireEq
  if (z,v) ∈ dualRows then false else F z v
lemma oneFilterEq {F : ℕ → List W → Bool} (h : ∀ i < dualRows.length, oneAt F i = false) : F = oneFiltered F := by
  funext z v
  unfold oneFiltered
  split
  next hm =>
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    have hf := h i hi
    simpa only [oneAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,eq] using hf
  next => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oneCutCovered : oneDualCut FF (oneFiltered oneDualTail) = false := by decide +kernel
def dualCheckMasks : List (ℕ × ℕ) := [(FF,0),(0,1)]

set_option maxRecDepth 100000 in
lemma dualCheckMasksFull : mFull dualCheckMasks = true := by decide +kernel

lemma dualChecksOfRows (h : ∀ i < dualRows.length, oneAt oneDualTail i = false) :
    ∀ p ∈ dualCheckMasks, allPinsPh p.1 p.2 = false := by
  intro p hp
  simp only [dualCheckMasks,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · rw [oneDualCut_eq]
    exact (congrArg (oneDualCut FF) (oneFilterEq h)).trans oneCutCovered
  · exact noDualUn

def okOtherCounts (T : List (ℕ × ℕ)) (M : List (ℕ × ℕ × ℕ)) : Bool :=
  pOk 0 (pr T 0) && (List.range 15).all (fun t => Nat.beq t 1 || mFull (selT M t))

lemma impRunWithOne (M : List (ℕ × ℕ × ℕ)) (bank : ∀ e ∈ selected, Imp [] e.1 e.2)
    (rows : ∀ i < dualRows.length, oneAt oneDualTail i = false)
    (coverage : okOtherCounts selected M = true) (checks : M.all (okS selected 0 14) = true) :
    Imp [] 0 15 := by
  simp only [okOtherCounts, Bool.and_eq_true, List.all_eq_true, List.mem_range] at coverage
  apply impWithoutOne coverage.1 (by decide) (fun e he => bank e (List.mem_of_mem_filter he))
    (allPinsOneCover (allOriginalPinBounds bank) dualCheckMasksFull (dualChecksOfRows rows))
  intro t ht hn
  have cv := coverage.2 t ht
  simp only [Bool.or_eq_true, Nat.beq_eq] at cv
  refine ⟨selT M t, cv.resolve_left hn, ?_⟩
  intro p hp
  simp only [selT, List.mem_map, List.mem_filter] at hp
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hp
  have h1 := List.all_eq_true.1 checks q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]
  exact h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf0 : oneAt oneDualTail 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf1 : oneAt oneDualTail 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf2 : oneAt oneDualTail 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf3 : oneAt oneDualTail 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf4 : oneAt oneDualTail 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf5 : oneAt oneDualTail 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf6 : oneAt oneDualTail 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf7 : oneAt oneDualTail 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf8 : oneAt oneDualTail 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf9 : oneAt oneDualTail 9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf10 : oneAt oneDualTail 10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf11 : oneAt oneDualTail 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf12 : oneAt oneDualTail 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf13 : oneAt oneDualTail 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf14 : oneAt oneDualTail 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf15 : oneAt oneDualTail 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf16 : oneAt oneDualTail 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf17 : oneAt oneDualTail 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf18 : oneAt oneDualTail 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf19 : oneAt oneDualTail 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf20 : oneAt oneDualTail 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf21 : oneAt oneDualTail 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf22 : oneAt oneDualTail 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf23 : oneAt oneDualTail 23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf24 : oneAt oneDualTail 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf25 : oneAt oneDualTail 25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf26 : oneAt oneDualTail 26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf27 : oneAt oneDualTail 27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf28 : oneAt oneDualTail 28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf29 : oneAt oneDualTail 29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf30 : oneAt oneDualTail 30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf31 : oneAt oneDualTail 31 = false := by decide +kernel
private noncomputable def thinPair (n : Bool) (F : ℕ → List W → Bool) : X → X → Bool :=
  let p := dualRows.getD 32 (0,[])
  let z := p.1
  let v := p.2
  pair (f2 (if n then mid F (mz 0) allPinG 12 6 z v
    else midO (max0 v) F (mz 0) allPinG 12 6 z v))

private noncomputable def thinX :=
  let v := (dualRows.getD 32 (0,[])).2
  mkX false (lz 0) (wst false (lz 0) v) v

private noncomputable def thinAll (hn hs : X → X → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false true (pairsN hn thinX)) true (pairsS hs thinX)

private noncomputable def thinStep (fn fs : ℕ → List W → Bool) (z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst false (lz 0) 13 v (fun y => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false true
        (node fn false (lz 0) (mz 0) allPinG (12-y) v.length z v pairsN)) true
      (nodeO (max0 v) fs false (lz 0) (mz 0) allPinG (12-y) v.length z v pairsS))) true
    (Nat.ble v.length 1)

private noncomputable def thinN : ℕ → List W → Bool := look (lz 0) (mz 0) allPinG 13 11 0
private noncomputable def thinS : ℕ → List W → Bool := look1 (lz 0) (mz 0) allPinG 13 12 11 0

set_option maxRecDepth 100000 in
private theorem thinStep_eq (fn fs : ℕ → List W → Bool) :
    thinStep fn fs (dualRows.getD 32 (0,[])).1 (dualRows.getD 32 (0,[])).2 = thinAll (thinPair true fn) (thinPair false fs) := by rfl

set_option maxRecDepth 100000 in
private theorem thinStart (z : ℕ) (v : List W) : oneDualTail z v = thinStep thinN thinS z v := by rfl

private noncomputable def thinPairs : List X → List (X × X)
  | [] => []
  | a :: r => r.map (fun b => (a,b)) ++ thinPairs r

private noncomputable def thinCross (xs ys : List X) : List (X × X) :=
  xs.flatMap (fun a => ys.map (fun b => (a,b)))

private theorem thinScan {f : X → Bool} {xs : List X}
    (h : ∀ a ∈ xs, f a = false) : scan f xs = false := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    change Bool.rec (motive := fun _ => Bool) (scan f r) true (f a) = false
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem thinScanPairs {f : X → X → Bool} {xs : List X}
    (h : ∀ p ∈ thinPairs xs, f p.1 p.2 = false) : pairs f xs = false := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    change Bool.rec (motive := fun _ => Bool) (pairs f r) true (scan (f a) r) = false
    have hs : scan (f a) r = false := thinScan fun b hb =>
      h (a,b) (List.mem_append_left _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
    rw [hs, ih (fun p hp => h p (List.mem_append_right _ hp))]

private noncomputable def thinEntries : List (Bool × X × X) :=
  let s := fs thinX
  let n := fr thinX
  (thinPairs s).map (fun p => (false,p)) ++
    ((thinPairs n ++ thinCross n s).map (fun p => (true,p)))

private noncomputable def thinEval (hn hs : X → X → Bool) (p : Bool × X × X) : Bool :=
  (if p.1 then hn else hs) p.2.1 p.2.2

private theorem thinAllOfEntries {hn hs : X → X → Bool}
    (h : ∀ p ∈ thinEntries, thinEval hn hs p = false) : thinAll hn hs = false := by
  have s : pairsS hs thinX = false := thinScanPairs (xs := fs thinX) (fun p hp =>
    h (false,p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  have nh : ∀ p ∈ thinPairs (fr thinX) ++ thinCross (fr thinX) (fs thinX), hn p.1 p.2 = false :=
    fun p hp => h (true,p) (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have n1 := thinScanPairs (xs := fr thinX) (fun p hp => nh p (List.mem_append_left _ hp))
  have nc : scan (fun a => scan (hn a) (fs thinX)) (fr thinX) = false := by
    apply thinScan
    intro a ha
    apply thinScan
    intro b hb
    exact nh (a,b) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩))
  simp only [thinAll, s, pairsN, n1, nc]

private noncomputable def thinIndex (i : ℕ) : Bool :=
  match thinEntries[i]? with
  | none => false
  | some p => thinEval (thinPair true thinN) (thinPair false thinS) p

private theorem thinAt (f : ℕ → List W → Bool) (i : ℕ) :
    oneAt f i = f (dualRows.getD i (0,[])).1 (dualRows.getD i (0,[])).2 := rfl

set_option maxRecDepth 100000 in
private theorem thinClose (h : ∀ i < 21, thinIndex i = false) : oneAt oneDualTail 32 = false := by
  let p := dualRows.getD 32 (0,[])
  have ha : thinAll (thinPair true thinN) (thinPair false thinS) = false := by
    apply thinAllOfEntries (hn := thinPair true thinN) (hs := thinPair false thinS)
    intro x hx
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hx
    have len : thinEntries.length = 21 := by decide +kernel
    have hz := h i (len ▸ hi)
    simpa only [thinIndex,List.getElem?_eq_getElem hi,eq] using hz
  calc
    oneAt oneDualTail 32 = oneDualTail p.1 p.2 := thinAt oneDualTail 32
    _ = thinStep thinN thinS p.1 p.2 := thinStart p.1 p.2
    _ = thinAll (thinPair true thinN) (thinPair false thinS) := thinStep_eq thinN thinS
    _ = false := ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf0 : thinIndex 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf1 : thinIndex 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf2 : thinIndex 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf3 : thinIndex 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf4 : thinIndex 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf5 : thinIndex 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf6 : thinIndex 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf7 : thinIndex 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf8 : thinIndex 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf9 : thinIndex 9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf10 : thinIndex 10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf11 : thinIndex 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf12 : thinIndex 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf13 : thinIndex 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf14 : thinIndex 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf15 : thinIndex 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf16 : thinIndex 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf17 : thinIndex 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf18 : thinIndex 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf19 : thinIndex 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def thinLeaf20 : thinIndex 20 = false := by decide +kernel

def oneLeaf32 : oneAt oneDualTail 32 = false := by
  apply thinClose
  intro i hi
  interval_cases i
  · exact thinLeaf0
  · exact thinLeaf1
  · exact thinLeaf2
  · exact thinLeaf3
  · exact thinLeaf4
  · exact thinLeaf5
  · exact thinLeaf6
  · exact thinLeaf7
  · exact thinLeaf8
  · exact thinLeaf9
  · exact thinLeaf10
  · exact thinLeaf11
  · exact thinLeaf12
  · exact thinLeaf13
  · exact thinLeaf14
  · exact thinLeaf15
  · exact thinLeaf16
  · exact thinLeaf17
  · exact thinLeaf18
  · exact thinLeaf19
  · exact thinLeaf20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf33 : oneAt oneDualTail 33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf34 : oneAt oneDualTail 34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf35 : oneAt oneDualTail 35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf36 : oneAt oneDualTail 36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf37 : oneAt oneDualTail 37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf38 : oneAt oneDualTail 38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf39 : oneAt oneDualTail 39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf40 : oneAt oneDualTail 40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf41 : oneAt oneDualTail 41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def oneLeaf42 : oneAt oneDualTail 42 = false := by decide +kernel
lemma dualRowsClosed : ∀ i < dualRows.length, oneAt oneDualTail i = false := by
  intro i hi
  change i < 43 at hi
  interval_cases i
  · exact oneLeaf0
  · exact oneLeaf1
  · exact oneLeaf2
  · exact oneLeaf3
  · exact oneLeaf4
  · exact oneLeaf5
  · exact oneLeaf6
  · exact oneLeaf7
  · exact oneLeaf8
  · exact oneLeaf9
  · exact oneLeaf10
  · exact oneLeaf11
  · exact oneLeaf12
  · exact oneLeaf13
  · exact oneLeaf14
  · exact oneLeaf15
  · exact oneLeaf16
  · exact oneLeaf17
  · exact oneLeaf18
  · exact oneLeaf19
  · exact oneLeaf20
  · exact oneLeaf21
  · exact oneLeaf22
  · exact oneLeaf23
  · exact oneLeaf24
  · exact oneLeaf25
  · exact oneLeaf26
  · exact oneLeaf27
  · exact oneLeaf28
  · exact oneLeaf29
  · exact oneLeaf30
  · exact oneLeaf31
  · exact oneLeaf32
  · exact oneLeaf33
  · exact oneLeaf34
  · exact oneLeaf35
  · exact oneLeaf36
  · exact oneLeaf37
  · exact oneLeaf38
  · exact oneLeaf39
  · exact oneLeaf40
  · exact oneLeaf41
  · exact oneLeaf42

lemma impRunClosedOne (M : List (ℕ × ℕ × ℕ)) (bank : ∀ e ∈ selected, Imp [] e.1 e.2)
    (coverage : okOtherCounts selected M = true) (checks : M.all (okS selected 0 14) = true) :
    Imp [] 0 15 := impRunWithOne M bank dualRowsClosed coverage checks

def rootPiece0 : List (ℕ × ℕ × ℕ) := [(0, FF, 1), (7, FF, 1), (8, FF, 1), (9, FF, 1), (10, FF, 1), (11, FF, 1), (12, FF, 1), (13, FF, 1), (14, FF, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece0Ok : rootPiece0.all (okS selected 0 14) = true := by decide +kernel
def rootPiece24 : List (ℕ × ℕ × ℕ) := [(2, 0x0, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece24Ok : rootPiece24.all (okS selected 0 14) = true := by decide +kernel
def rootPiece25 : List (ℕ × ℕ × ℕ) := [(2, 0x3ffbbbbbefffffbeeffffbbefefffbfbfffffbbfeffffbfbffefff, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece25Ok : rootPiece25.all (okS selected 0 14) = true := by decide +kernel
def rootPiece26 : List (ℕ × ℕ × ℕ) := [(2, 0x1000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece26Ok : rootPiece26.all (okS selected 0 14) = true := by decide +kernel
def rootPiece27 : List (ℕ × ℕ × ℕ) := [(2, 0x4000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece27Ok : rootPiece27.all (okS selected 0 14) = true := by decide +kernel
def rootPiece28 : List (ℕ × ℕ × ℕ) := [(2, 0x400000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece28Ok : rootPiece28.all (okS selected 0 14) = true := by decide +kernel
def rootPiece29 : List (ℕ × ℕ × ℕ) := [(2, 0x10000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece29Ok : rootPiece29.all (okS selected 0 14) = true := by decide +kernel
def rootPiece30 : List (ℕ × ℕ × ℕ) := [(2, 0x4000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece30Ok : rootPiece30.all (okS selected 0 14) = true := by decide +kernel
def rootPiece31 : List (ℕ × ℕ × ℕ) := [(2, 0x40000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece31Ok : rootPiece31.all (okS selected 0 14) = true := by decide +kernel
def rootPiece32 : List (ℕ × ℕ × ℕ) := [(2, 0x40000000000000000000000, 0)]
noncomputable def pairCutTop (F : ℕ → ℕ → ℕ → List W → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def pairCutStart (F : ℕ → ℕ → ℕ → List W → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => pairCutTop F l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def pairCut (F : ℕ → ℕ → ℕ → List W → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => pairCutStart F l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
noncomputable def originalBinContinuation : ℕ → ℕ → ℕ → List W → Bool :=
  look1 (lz 0) (mz 0) (pL (selected.map (fun _ => 16))) 14 14
lemma undoPairCut (t H : ℕ) :
    chk [] selected 0 14 t H 0 = pairCut originalBinContinuation [] selected 0 14 t H 0 := by
  simp only [chk, pairCut, frc_eq, st_eq, pairCutStart, startv, topC, pairCutTop, originalBinContinuation]


def stepProjectLimit := pL (selected.map fun _ => 16)

noncomputable def nextPairSearch (kind : Bool) : ℕ → ℕ → ℕ → List W → Bool :=
  bif kind then look1 (lz 0) (mz 0) stepProjectLimit 14 13
  else look (lz 0) (mz 0) stepProjectLimit 14

noncomputable def afterPairStep (F : Bool → ℕ → ℕ → ℕ → List W → Bool)
    (k t z : ℕ) (v : List W) : Bool :=
  let l := lz 0
  let m := mz 0
  let g := stepProjectLimit
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (mv (F false) l m g k t z v y) true
      (nodeO (max0 v) (F true (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)

lemma originalBinStep : originalBinContinuation = afterPairStep nextPairSearch := by
  funext k t z v
  rfl


noncomputable def inspectPair (H : ℕ) (F : Bool → ℕ → ℕ → ℕ → List W → Bool) : Bool :=
  pairCut (afterPairStep F) [] selected 0 14 2 H 0
lemma inspectPairEq (H : ℕ) : chk [] selected 0 14 2 H 0 = inspectPair H nextPairSearch := by
  rw [undoPairCut, originalBinStep]
  rfl

def pairNumber11 : ℕ := 0x210000000000084000000000420000000042000000080000040108000000000000000000000010800008400004200002100000004210840000000
def pairNumber12 : ℕ := 0x80200000000001080000040108000004000000000421000000000008000000000000000000004010000000000004000002000000
def pairNumber13 : ℕ := 0x40100420080000000000421084210842100000000000842108421000000042000000000000000000000000000000008421080000002108420000000000000000
def pairNumber14 : ℕ := 0x42000000004010800000000000000002000020000010000000000000210800000020000010040000000000000000000000000010000008000
def pairNumber15 : ℕ := 0x2008000000000042000000080010000000401000000000100020080010040100000080000000000000000000000000000000000000000020
def pairNumber16 : ℕ := 0x8001004000802100000004000002000001000000800000401000000000000001
def pairNumber17 : ℕ := 0x40100020080000000000421084210842100000000000842108421000000000000000000000000000000000000000008421080000002108420000000000000000
def pairNumber18 : ℕ := 0x40108020084000000000421084210842108000000000842108421084210800000000000000000000000000000000008421080000002108421080000000000000
def pairNumber19 : ℕ := 0x42100021080000000000421084210842108421084210842108421000000000000000000000000000000000000000008421084210842108420000000000000000
def pairNumber20 : ℕ := 0x840100021084210842108421084210842100000000000842108421000000000000000000000000000000000010842108421080000002108420000000000000000
def pairNumber21 : ℕ := 0x842108420080000000000421084210842100000000000842108421000000000000000000000000008421084200000008421080000002108420000000000000000
def pairNumber22 : ℕ := 0x802000021084210842108400000000000108421084210000000000000000000000000000000000000000000010842100000004210840000000000000000000000
def pairNumber23 : ℕ := 0x210840100000000010040000421004200000100400000200800008401084200842100401004000002008021000000802008401000200800100401
def pairNumber24 : ℕ := 0x210842108000000010042000421084210000100401000200800100420084210042100401080000000008020000000002008000000200800100420
def pairNumber25 : ℕ := 0x40000000000010000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000
def pairNumber26 : ℕ := 0x210842100000004010840000421004200002100420000210800000400084210842000421000010040008020000000002008000000210800108400
def pairNumber27 : ℕ := 0x1000000000100000000000000000400000000000000000000000000000000000000000000000000000000000000
def pairNumber28 : ℕ := 0x210840100000080210040000421084200040108400004200800000421084200042008401000000000008020004010002008000004200802100400
def pairNumber29 : ℕ := 0x210840100000084010040000421004200042100400080200840108400084200042000401000010800008420004200002108000004210840100400
def pairNumber30 : ℕ := 0x42000021000000000000421084210842108421084210000000000000000000000000000000000000000000000000008421084210840000000000000000000000
def pairNumber31 : ℕ := 0x800100021084210842108020000000000100000000000842108421000000000000000000000000000000000010842100000000000002108420000000000000000
def widePairW0 : W := ⟨bigNat_9,pairNumber11,0x842108400000000000000000000000000000000000000000000000000000000000000000000000008421084200000000000000000000000000000000000000000,0x842108400000210000000000084000000000420000000042000000080000040108000000000000008421084210800008400004200002100000004210840000000,0x3⟩
def widePairW1 : W := ⟨bigNat_8,pairNumber12,0x800000021084210842108000000000000000000000000000000000000000000000000000000000000000000010842100000000000000000000000000000000000,0x800000021084210842108000080200000000001080000040108000004000000000421000000000008000000010842100000004010000000000004000002000000,0x3⟩
def widePairW2 : W := ⟨0x55d5ddbff574176aebaeddbff6dabb76bff768005ffb76bff5ffb5ffb6ffbf7d9fbeeaebf7ddfbeeee9baeeabf7dddfdf6ee3a5ddd75bbefecbb750000000000000000000000000000000054d5cdb7f534172aebaecdbdf2cabb76bff76bf25ff976bff5ffb5ff96febffc1ffee0e3ffddffeeee838ee8bffdddfff6ee3a1ddd75bbffec3b71fffffafafffffafafffffafafffffafa,0x0,pairNumber13,pairNumber13,0x0⟩
def widePairW3 : W := ⟨bigNat_7,0x200800000000000000000000401004000000100400000200000000400084000000000400000000000000000000000002008000000200000100000,0x40000020000000000000421084210842000000000000000000000000000000000000000000000000000000000000008421080000000000000000000000000000,0x40000020000200800000421084210842000401004000000100400000200000000400084000000000400000000000008421080000002008000000200000100000,0x3⟩
def widePairW4 : W := ⟨bigNat_6,pairNumber14,0x2000001000000000000400000000000108421084210000000000000000000000000000000000000000000000000000000004210840000000000000000000000,0x2000001000000042000400004010800108421084210002000020000010000000000000210800000020000010040000000004210840000000000010000008000,0x3⟩
def widePairW5 : W := ⟨bigNat_5,0x10040100000000010040000020000200000000000000000800000000000200042000001000000000008020000000000000000000000800000400,0x100000080000000000020000000000100000000000842108421000000000000000000000000000000000000000000000000000002108420000000000000000,0x100000080010040100020000010040100020000200842108421000000800000000000200042000001000000000008020000000002108420000000800000400,0x3⟩
def widePairW6 : W := ⟨bigNat_4,pairNumber15,0x8000004000000000001000000000008000000000800000000084210800000000000000000000000000000000000000000000000000001080000000000000,0x8000004000002008001000000042008000080010800000401084210800100020080010040100000080000000000000000000000000001080000000000020,0x3⟩
def widePairW7 : W := ⟨bigNat_3,pairNumber16,0x400000000000000000000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000000000042008001004000802100000004000002000001000000800000401000000000000001,0x3⟩
def widePairW8 : W := ⟨0x55d5ddbff570170aebaeddbff0c2bb76bff760005ff876bff5ffb5ff86003b799fbce8cbf79dfbceee932ee83f79ddfde6ec3a19dd75bbefcc33700000000000000000000000000000000050d5cc97f430150aeb2ecc9df0c2ba769fb741f24fd8769fe4ffb4fe867e00001ffee003ffddffeeee800ee83ffdddfff6e03a01dd75bbffec0370fffff0f0fffff0f0fffff0f0fffff0f0,0x0,pairNumber17,pairNumber17,0x0⟩
def widePairW9 : W := ⟨0x4040180010017020ba0c18000c08306bff060005ff806bff40035ff8600296802b420c056856b402e0302e00368440da22c0a184570b84ac43170000000000000000000000000000000000004008200000102012040840040000204200040020802044420102082100000000000000001ffe00e0000e0000000000000000000703800000070aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0,pairNumber16,0x0,pairNumber16,0x0⟩
def widePairW10 : W := ⟨0x55d5ddbff575d76aebaeddbff6dabb76bff76bff5ffb76bff5ffb5ffb6ffbffddffeeeebffddffeeeebbaeeabffdddfff6eebadddd75bbffedbb750000000000000000000000000000000050d5dc97f430d54aeb2edc9df4d2ba769fb741f74fda769fe4ffb4fea67f00001ffeee03ffddffeeeeb80eea3ffdddfff6e03ac1dd75bbffed8374fffffcfcfffffcfcfffffcfcfffffcfc,0x0,pairNumber18,pairNumber18,0x0⟩
def widePairW11 : W := ⟨0x10101c0004001008082edc0000c23870800700004000708005ffb4000600001016080802c1002082e2100e2004108938404038009c1589258003100000000000000000000000000000000010100c145400100808068c1860801830991301924c90309920cba4cc046600001ffe0003ffc00000e0000e00000001fff00038001c0183ffe00300ccccc0c0ccccc0c0ccccc0c0ccccc0c0,pairNumber15,0x1000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2008001000000042000000080010800000401000000000100020080010040100000080000000000000000000000000000000000000000020,0x0⟩
def widePairW12 : W := ⟨0x55d5ddbff575d70aebaeddbff6c2bb76bff76bff5ff876bff5ffb5ffb6003ff9dffceccbff9dffceeebbaee83ff9ddffe6eeba99dd75bbffcdbb700000000000000000000000000000000055d5ccb7f575550aebaeddbff6c2bb76bfb76bfb5fd876bff5ffb5ffb6fe3ffddffee003ffddffeeeebbaee83ffdddfff6eeba01dd75bbffedbb70fffffff0fffffff0fffffff0fffffff0,0x0,pairNumber19,pairNumber19,0x0⟩
def widePairW13 : W := ⟨0x55c000000570000aeb801dbff002bb0000076000000076bff00005ff80002a2985144002e29c5144041324482e29c060a0ec1001dd2011a6cc30200000000000000000000000000000000050c0000490100008aa000408b002aa000a1540a20510748aa0510456002a000000000003ffdc0000000000003ffdc00000e00001dd0003ffec0000ff00f000ff00f000ff00f000ff00f000,pairNumber14,0x400000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x42000400004010800100000000000002000020000010000000000000210800000020000010040000000000000000000000000010000008000,0x0⟩
def widePairW14 : W := ⟨0x55d5ddbff575d76aebaeddbff0c2bb76bff76bff5ffb76bff5ffb5ff86003ff9dffceeebff9dffceeeb32ee83ff9ddffe6eebadddd75bbffcd33700000000000000000000000000000000055d5ddbff575976aeb2eccbdf0c2bb76bff76bfe5ffb76bfe5ffb5fe86fe3ffddffeeeebffddffeeee800ee83ffdddfff6eebadddd75bbffec0370fffffffffffff0f0fffffffffffff0f0,0x0,pairNumber20,pairNumber20,0x0⟩
def widePairW15 : W := ⟨0x55d5ddbff5701700000000000002bb76bff760005ff8000000000000000039419ea0e8cb14118a08888000803741ddbd06ec3a18104022680000400000000000000000000000000000000040514410e430140000000010c002b2749386413049c0001300980098004c00001ffee00000000000000000003ffdddfff6e03a0000000000000000fffff0f000000000fffff0f000000000,pairNumber12,0x20080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20080000000000000080200000000001080000040108000004000000000421000000000008000000000000000000004010000000000004000002000000,0x0⟩
def widePairW16 : W := ⟨0x55d5ddbff575d76aebaeddbff6dabb76bff760005ff876bff5ffb5ff86003f79dfbceeebf79dfbceeebbaeeabf79ddfde6ec3a19dd75bbefcc33700000000000000000000000000000000055d5ddbff575d76aebaeddbff6daba76bfb743f25fd876bfe5ffb5fe86fe3ffddffeeeebffddffeeeebbaeeabffdddfff6e03a01dd75bbffec0370fffffffffffffffffffff0f0fffff0f0,0x0,pairNumber21,pairNumber21,0x0⟩
def widePairW17 : W := ⟨0x55d5ddbff570170aebaeddbff0c0000000000000000000000000000000003a019f00e8cbe01df00eee932ee8380111c0048000010000038008000000000000000000000000000000000000109588970420150acb2ec89d00c000001c0001c00e00001c00e000e0007000001ffee003ffddffeeee800ee8000000000000000000000000000000fffff0f0fffff0f00000000000000000,pairNumber11,0x40100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x40100000000210000000000084000000000420000000042000000080000040108000000000000000000000010800008400004200002100000004210840000000,0x0⟩
def widePairW18 : W := ⟨0x55d5ddbff575d7620ba0c18006dabb76bff76bff5ffb06bff40035ffb6ffbdeddef6eeeb5ed5ef68aeab82e2b7edddbfb6eebadc5570ba7ae5b97500000000000000000000000000000000455555bae575976201a041b4c24ab376b7e66b7c5beb023755b811b992dcbffddffeeee80001ffe00e0380e0bffdddfff6eebadc00703800003871ffffffffaaaaaaaaffffffffaaaaaaaa,0x1000000000000000000000000000000000000000000000000000000000000,0x800000421084210842108000000000000000000000000000000000000000042000000000000000000000000010842100000000000000000000000000000000000,0x800000421084210842108000000000000000000000000000000000000000042000001000000000000000000010842100000000000000000000000000000000000,0x0⟩
def widePairW19 : W := ⟨0x55d5ddbff575d768082edc0006dabb76bff76bff5ffb708005ffb40036ffbdd5deeaeeebdd51aeaaeab88ea2b7d5ddbf56eebadc9c55ab7da18b550000000000000000000000000000000055515d3cf575d66808069c38e492bb74bbd76bbf5df330bb21dba5dc24ef3ffddffeeeebffc00000e0380e023ffdddfff6eebadc1c0183ffe18304ffffffffccccccccffffffffcccccccc,0x80000000000000000000000000020000000000000000000000000000000000000000000000000000000000000,0x800008021084210842108001000000000008000000000800000000084210800000000000000000000000000010842100000000000000000001080000000000000,0x800008021084210842108001000000000008000080000800000000084210800000020000000000000000000010842100000000000000000001080000000000000,0x0⟩
def widePairW20 : W := ⟨0x55d5ddbff575d76aeb801dbff602bb76bff76bff5ffb76bff00005ffb0003fe9dff4eeebfe9ddf4c8cbba4c83fe9ddffa6eebadddd6033fecdb8600000000000000000000000000000000055d1553cf575d668aa80153af602bb74bbd76bbf5df374bbb1d905df30ee3ffddffeeeebffdc0000003ba0003ffdddfff6eebadddd0003ffedb800ffffffffff00ff00ffffffffff00ff00,0x0,pairNumber22,pairNumber22,0x0⟩
def widePairW21 : W := ⟨0x55d5ddbff575d76aebaeddbff6d88306bff068005ffb06bff40035ffb6ffbf6ddfb6eeebf6ddfb6eeebbaeeabb6d55cdb6ae0a5d4570bbcaecb97500000000000000000000000000000000159599bf0565d76acbaed9bf06d801023c602bc01e29023c55e011e192f0bffddffeeeebffddffeeeebbaeea80000000000e001c00703800003871ffffffffffffffffaaaaaaaaaaaaaaaa,0x8000000000000000000000000000000000000000000000000000000000000000,0x842108400000000000000000000000000000000000000000000000000000042000000000000000008421084200000000000000000000000000000000000000000,0x842108400000000000000000000000000000000000000000000000000000042008000000000000008421084200000000000000000000000000000000000000000,0x0⟩
def widePairW22 : W := ⟨0x55d5ddbff575d76aebaeddbff6da387080070bff4003708005ffb40036ffbe95df4aeeebe95df4aeeebbaeeabc9599fa54c2b8c59c158bb5a98b150000000000000000000000000000000015959dbf5565d76acbaeddbf66d81830bd1303d75e9230bd21eba5ec24f73ffddffeeeebffddffeeeebbaeea800001fff00038c01c0183ffe18304ffffffffffffffffcccccccccccccccc,0x100000000000000000000000000000000000000000000000000000000000000000,0x842108400004000000000001000000000008000000000800000000084210800000000000000000008421084200000000000000000000000001080000000000000,0x842108400004000000000001000000000008000000000800000000084210800100000000000000008421084200000000000000000000000001080000000000000,0x0⟩
def widePairW23 : W := ⟨0x55d5ddbff575d76aebaeddbff6dabb0000076bff000076bff00005ffb0003ea9df54eeebea9df54eeebbaeeabea9d1e2a4ee9081dd2013b6cdb8200000000000000000000000000000000055d599bf9575d76aebaeddbfb6daab003e156beb1f1074beb1f105f730fa3ffddffeeeebffddffeeeebbaeeabffdc00000ee8001dd0003ffedb800ffffffffffffffffff00ff00ff00ff00,0x4000000000000000000002000000000000000000000000000000000000000010000000000000000000000000000010000000000,0x842108401000000000000400000000000108421084210000000000000000000000000000000000008421084200000000000004210840000000000000000000000,0x842108401000000000000400004000000108421084210002000000000000000000000000000000008421084210000000000004210840000000000010000000000,0x0⟩
def widePairW24 : W := ⟨0x55d5ddbff575d76aebaeddbff6dabb76bff76bff5ffb00000000000000003fc1dfe0eeebfc1dfe0eeebbaeeabfc1ddff06eebadd104023f80900400000000000000000000000000000000055d5ddbfe575d76acbaed9bfc6dab374bfc66bfc5fe3003f01f801f800fc3ffddffeeeebffddffeeeebbaeeabffdddfff6eebadc00000000000000ffffffffffffffffffffffff00000000,0x80000000000000000000040000000000000000000000000000000000000000000000000000004000000000000004000000000000,0x842108421084210842108000000000000000000000000000000000000000000000000000000000008421084210842100000000000000000000000000000000000,0x842108421084210842108000080000000000000000000040000000000000000000000000000000008421084210842100000004000000000000004000000000000,0x0⟩
def widePairW25 : W := ⟨0x55d5ddbff575d760000000000000000000000000000000000000000000003c01de00eeeb0011800888a00080300111800480000000000200000000000000000000000000000000000000000511113805659660000000300000000030000300180000300180018000c03ffddffeeee80000000000000000000000000000000000000000000000ffffffff000000000000000000000000,0x210000000000084200000000421080000042108000084000040108421000000000008000000010800008400004210002100000004210842000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000210000000000084200000000421080000042108000084000040108421000000000008000000010800008400004210002100000004210842000000,0x0⟩
def widePairW26 : W := ⟨0x4415c1800104176aebaec18006da8376bff068005ffb76bff5ffb5ffb6ffad7c12bea2e0d7cd6bee6e0b8ae2a77c5c1df22e2a5dcd75b84fe4bb75000000000000000000000000000000004404c1a28104032261a841a4824a814626602a6013294626553411319298bffc000000e00001ffee0e0380e0bffc1c00000e001dc0743800003871fafaaaaafafaaaaafafaaaaafafaaaaa,0x4000002000000000000000000000000000000000000000000000000000,0x400000000000000020000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000000000,0x400000000000000020000000000000000000000000000000000000042000000004000002000000000000000000000000000000000000000000000000000,0x0⟩
def widePairW27 : W := ⟨0x4015c0000000000ae02e000000028076000000000000760005ff800000000010100880008109608e4000080026101c1040002001c8750005000200000000000000000000000000000000004004c00280000002602800048002804606000060030046060434003000180000000000000001ffee000000003ffc1c0000000001c0740000000000f0f00000f0f00000f0f00000f0f00000,0x210840100000000010040000421004200000100400000200800000400084200042000401000000000008020000000002008000000200800100400,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x210840100020000010040000421004200000100400000200800000400084200042000401000000000008020000000002008000000200800100400,0x0⟩
def widePairW28 : W := ⟨0x4000000000002002000000000800600000000000006000400000000000000000000000001600000000000020004000000000040700000000000000000000000000000000000000000000004000200000002002000040000000204000040020002040420002000100000000000000001ffe000000000000000000000000000700000000000a0a00000a0a00000a0a00000a0a00000,pairNumber23,0x0,pairNumber23,0x0⟩
def widePairW29 : W := ⟨0x5015dc000405d06ae82edc0006dab87680070bff4003768005ffb40036ff8494564a8e22c94964aee2388e22a6949d3a5042b8c5dc758935a18b15000000000000000000000000000000005014dc16d400d04a682e9c1ce49298769f1301f74f92769f24ffa4fc247f00001ffe0e03ffc1ffeee0380e023ffc1dfff00038c1dc7583ffe18304fcfcccccfcfcccccfcfcccccfcfccccc,0x40000000000000000000400000000000000000080000040000000000000000000000000000000000000000000000000000,0x8000004000000000021000000000008000000000800000000084210800000000000000000000000000000000000000000000000000001080000000000000,0x8000004000000000021000000040008000000000800000400084210800000000080000040000000000000000000000000000000000001080000000000000,0x0⟩
def widePairW30 : W := ⟨0x10000000000008002e000000020070000000000000700005ff800000000010100800008100208240000800041008104000200088150005000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c00000c0c00000c0c00000c0c00000,pairNumber24,0x0,pairNumber24,0x0⟩
def widePairW31 : W := ⟨0x55d5c0000575c00aebae1dbff602bb7600076bff000076bff5ff85ffb0002eb9d55cc402eb9d75ce443bac482eb9dc72e0eeb081dd7511b7cdba200000000000000000000000000000000055c4c0269155400aeaa8152eb602ab462e156aeb171076aeb575057730ba3ffdc0000003ffddffee003ba0003ffddc0000ee8001dd7403ffedb800fff0ff00fff0ff00fff0ff00fff0ff00,pairNumber25,0x2000001000000000000420000000000108421084210000000000000000000000000000000000000000000000000000000004210840000000000000000000000,0x2000001000000040000420000010000108421084210000000000000000000000000000200000000000000000000000000004210840000000000000000000000,0x0⟩
def widePairW32 : W := ⟨0x400000000000000ae000000000028000000000000000760000000000000000000000000080084004000000002600000000000001c82000040000000000000000000000000000000000000040000000800000002000000080028000020000200100440200100010000800000000000000000000000000003ffc000000000001c0000000000000f0000000f0000000f0000000f0000000,pairNumber26,0x0,pairNumber26,0x0⟩
def widePairW33 : W := ⟨0x55d5ddbff575d76ae02e00000002bb76bff76bff5ffb760005ff800000003dd1dee8eeeb9d19ee8ec8a0088037d1ddbf46eebaddd875227d010240000000000000000000000000000000004555d53ae575966260280034c002b376b7c66b7c5be3463705bc01b800dc3ffddffeeee80001ffee000000003ffdddfff6eebaddc0740000000000fffffffff0f00000fffffffff0f00000,pairNumber27,0x800000021084210842108020000000000000000000000000000000000000000000000000000000000000000010842100000000000000000000000000000000000,0x800000021084210842108020000000000000001000000000100000000000000000400000000000000000000010842100000000000000000000000000000000000,0x0⟩
def widePairW34 : W := ⟨0x4015c0000000000000000000000280760000000000000000000000000000000010008000000100080000000026001c1000002000004000000000000000000000000000000000000000000040004000800000000000000080028044020000200100000200100010000800000000000000000000000000003ffc1c000000000000000000000000f0f0000000000000f0f0000000000000,pairNumber28,0x0,pairNumber28,0x0⟩
def widePairW35 : W := ⟨0x55d5ddbff575d76aebaeddbff6da8076000000000000760005ff800000003e11df08eeebe11df08eeebbaeeabe111dd044802001c8750385080200000000000000000000000000000000005595d9bf8565d76aebaed9bf86da80463e0003e01f00463e05f401f000f83ffddffeeeebffddffeeeebbaeeabffc1c0000000001c0740000000000fffffffffffffffff0f00000f0f00000,0x210000000000000000000000420000000000000000000000000000000000000000000000000000000008000000000002000000000200800000000,0x842108400000000000000020000000000000000000000000000000000000000000000000000000008421084200000000000000000000000000000000000000000,0x842108400000210000000020000000000000420000000000000000000000000000000000000000008421084200000008000000000002000000000200800000000,0x0⟩
def widePairW36 : W := ⟨0x4015c0000000000ae02e00000000000000000000000000000000000000000000100080008009600e40000800200010000000000100000000000000000000000000000000000000000000000004800200000002402800040000000004000040020000040020002000100000000000000001ffee00000000000000000000000000000000000000f0f00000f0f000000000000000000000,pairNumber29,0x0,pairNumber29,0x0⟩
def widePairW37 : W := ⟨0x4415c1800574176aebaeddbff6da8376bff768005ffb76bff5ffb5ffb6ffaf7c97bee2e0f7cd7bee6e1baeeaaf7c5c5df2ee3a5dcd75b9efecbb75000000000000000000000000000000004415c1b29534172261aa4db5b2ca815636776b625b79563675b595b796dabffc1ffee0e00001ffee0e038ee8bffc1c0000ee3a1dc0743bffec3b71fafafafafafafafafafafafafafafafa,0x2000000000000000000000000000000000000000000000000000,0x100400080000000000020000000000100000000000842108421000000042000000000000000000000000000000000000000000002108420000000000000000,0x100400080000000000020000000000100000000000842108421000000042000000000000002000000000000000000000000000002108420000000000000000,0x0⟩
def widePairW38 : W := ⟨0x5015dc000575d76ae82eddbff6dab87680076bff5ffb768005ffb5ffb6ff8edcd76eee62edc976eee239aeeaaedc9d7b70e6bacddc7589bded9b75000000000000000000000000000000005015dc16d430d54a682e9c9df4d298769f1741f74fda769f24ffa4fea67f00001ffeee03ffc1ffeee0380eea3ffc1dfff0e03ac1dc7583ffed8374fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc,0x40000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000,0x108000084000000000021000000000108000000000842108421084210800000000000000000000000000000000000000000000002108421080000000000000,0x108000084000000000021000000040108000000000842108421084210800000000000000040000000000000000000000000000002108421080000000000000,0x0⟩
def widePairW39 : W := ⟨0x55c401800575d76aeba0ddbff6dabb06bff76bff5ffb76bff40035ffb6ffafedc7f666e2fedd7f642e3ba6eaafedc46fb2ee9adddd70b9feedb9750000000000000000000000000000000055c401a69155432aaba055aeb64aab022e756aeb173976aef5711577b2babffdc00000e3ffddffe00e3ba0e0bffdc00000ee801ddd703bffedb871ffaaffaaffaaffaaffaaffaaffaaffaa,0x800000000000000000000000000000000000000000000000000000,0x2000401000000000000400000000000108421084210000000000000000042000000000000000000000000000000000000004210840000000000000000000000,0x2000401000000000000400000000000108421084210000000000000000042000000000000800000000000000000000000004210840000000000000000000000,0x0⟩
def widePairW40 : W := ⟨0x55d01c000575d06aebaeddbff6dabb7080076bff400376bff5ffb5ffb6ffaebdd75e4e22ebdc75e6e63bae6aaebdc97af0eeb8c5dd3599b7edbb350000000000000000000000000000000055d01c34d555d048aa869d3af692bb30bb176bbf5d9274bbb1dba5df34ef3ffddffe0e03ffdc0000e03bae023ffdc1fff0eeb8c1dd0183ffedbb04ffccffccffccffccffccffccffccffcc,0x2000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000,0x2008001004000000000401000000000108421084210800000000084210800000000000000000000000000000000000000004210840000001080000000000000,0x2008001004000002000401000000000108421084210800000000084210800000000000010000000000000000000000000004210840000001080000000000000,0x0⟩
def widePairW41 : W := ⟨0x55d5c0000575d70aebae1dbff6c2bb7600076bff5ff876bff5ff85ffb6002ef9d77ce442ef9d77ce443baee82ef9dc73e0eeba89dd7511bfcdbb700000000000000000000000000000000055d5c0369575550aeaaa1dbfb6c2ab563e176beb5f5876beb5f585f7b6fa3ffddffee003ffddffee003baee83ffddc0000eeba01dd7403ffedbb70fff0fff0fff0fff0fff0fff0fff0fff0,pairNumber25,0x2100001080000000000420000000000108421084210842108421000000000000000000000000000000000000000000000004210842108420000000000000000,0x2100001080000040000420000010000108421084210842108421000000000000000000200000000000000000000000000004210842108420000000000000000,0x0⟩
def widePairW42 : W := ⟨0x55d5ddbff104176aebaec18006dabb76bff068005ffb76bff5ffb5ffb6ffbd7d1abeaaebd7ddebeeee8b8ae2b77dddbdf62e2a5ddd75ba4fe4bb750000000000000000000000000000000054c4cda7e104032aebacc1acc24abb66afe02af017a966afd57e317992bcbffc000000e3ffddffeeee8380e0bffdddfff60e001ddd75b800003871ffffaaaaffffaaaaffffaaaaffffaaaa,0x4000000000000000000000000000000000000000000000000000000000,0x40000420000000000000421084210842000000000000000000000000000042000000000000000000000000000000008421080000000000000000000000000000,0x40000420000000000000421084210842000000000000000000000000000042000000004000000000000000000000008421080000000000000000000000000000,0x0⟩
def widePairW43 : W := ⟨0x55d5ddbff405d06aebaedc0006dabb76bff70bff400376bff5ffb40036ffb5b55eda8eabdb5dedaeeeba8e22b7b5ddbed64ab8d5dd75bb77a1ab150000000000000000000000000000000050d4dc97f400d04aeb2edc1ce492ba769fb301f74f92769fe4ffb4fc247f00001ffe0e03ffddffeeeeb80e023ffdddfff60038c1dd75bbffe18304ffffccccffffccccffffccccffffcccc,0x400000000000000000080000000000000000000000000000000000000000000000000000000000,0x40008020004000000000421084210842008000000000800000000084210800000000000000000000000000000000008421080000000000001080000000000000,0x40008020004000000000421084210842008000000000800000400084210800000000080000000000000000000000008421080000000000001080000000000000,0x0⟩
def widePairW44 : W := ⟨0x55d5ddbff575c00aebaeddbff602bb76bff76bff000076bff5ffb5ffb0003fb9dddccc8bfb9dfdceeebbac483fb9ddfee6eeb091dd75bbf7cdba200000000000000000000000000000000055c4cca7f155400aebacd52ef602bb66afb56afb179076aff57f357f30be3ffdc0000003ffddffeeeebba0003ffdddfff6ee8001dd75bbffedb800ffffff00ffffff00ffffff00ffffff00,0x0,pairNumber30,pairNumber30,0x0⟩
def widePairW45 : W := ⟨0x55d5ddbff575d76ae02e1dbff0c2bb76bff76bff5ffb760005ff85ff86003fd9dfeceeebbd99fecec8b12ee83fd9ddff66eebaddd87523fdcd1370000000000000000000000000000000004555d53af5759762602a0cb5f0c2b376b7d76b7e5bfb563725bd85be86de3ffddffeeee80001ffee00000ee83ffdddfff6eebaddc07403ffec0370fffffffff0f0f0f0fffffffff0f0f0f0,0x0,pairNumber31,pairNumber31,0x0⟩
def widePairW46 : W := ⟨0x55c000000575c000000000000002bb0000076bff000000000000000000002c81c440440208100400002000002681c02200ee908010000030010000000000000000000000000000000000004540002081550000000000208002a30022046a28110000220110011000883ffdc000000000000000000000003ffdc00000ee800000000000000000ff00ff0000000000ff00ff0000000000,0x42000000084210800000001080000042108020004010000000421000210800008020000010040000000004010000000000004010002008000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000042000000084210800000001080000042108020004010000000421000210800008020000010040000000004010000000000004010002008000,0x0⟩
def widePairW47 : W := ⟨0x55d5ddbff575d76aebaec0000002bb76bff76bff5ffb76bff5ffb00000003df1def8eeebdf1def8eeea2088037f1ddbfc6eebadddd75ba7f0122400000000000000000000000000000000055d5ddbfe575966aeb2cc03cc002bb76bfe66bfc5fe366bfc5fe31f800fc3ffddffeeeebffddffeeee8000003ffdddfff6eebadddd75b800000000ffffffffffff0000ffffffffffff0000,pairNumber27,0x840000021084210842108421084210842000000000000000000000000000000000000000000000000000000010842108421080000000000000000000000000000,0x840000021084210842108421084210842000001000000000100000000000000000400000000000000000000010842108421080000000000000000000000000000,0x0⟩
def widePairW48 : W := ⟨0x55d5ddbff575d76aebaeddbff6da8076000760005ff8760005ff85ff86003e59df2ceeebe59df2ceeebbaeeabe591dd164e43a09c87503adcc1370000000000000000000000000000000005595d9bf9575d76aebaeddbfb6da80563e1743e25f58563e25f585f686fa3ffddffeeeebffddffeeeebbaeeabffc1c0000e03a01c07403ffec0370fffffffffffffffff0f0f0f0f0f0f0f0,0x10000000000000000000000020000000000000000000000000000000000000000000000000000000008000000000000000000000000800000000,0x842108400080000000000020000000000100000000000842108421000000000000000000000000008421084200000000000000000002108420000000000000000,0x842108400080010000000020000000000100020000000842108421000000000000000000000000008421084200000008000000000002108420000000800000000,0x0⟩
def widePairW49 : W := ⟨0x55c000000575c00aeb801dbff600000000000000000000000000000000002e01c5004402e01c5004043ba4482801004000800001000001800800000000000000000000000000000000000015800024014540088a80112a0600000028000280140000280140014000a03ffdc0000003ffdc0000003ba000000000000000000000000000000000ff00ff00ff00ff000000000000000000,0x210042000000084010800000420000000042000020080010040108000000210800000020000010840008400004200002100000004210840008000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000210042000000084010800000420000000042000020080010040108000000210800000020000010840008400004200002100000004210840008000,0x0⟩
def widePairW50 : W := ⟨0x55d5ddbff575d76aebaeddbff6dabb76bff00000000076bff5ffb00000003f31df98eeebf31df98eeebbaeeabf31ddfcc6882011dd75bbc70822000000000000000000000000000000000055d5ddbfe565d76aebaed9bfc6daba66bfa003f01f8066bfc5fe31f800fc3ffddffeeeebffddffeeeebbaeeabffdddfff6000001dd75b800000000ffffffffffffffffffff0000ffff0000,0x200000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000002000000000200000000000,0x842108420000000000000421084210842000000000000000000000000000000000000000000000008421084200000008421080000000000000000000000000000,0x842108420000200000000421084210842000400000000000000000000000000000000000000000008421084200000008421080000002000000000200000000000,0x0⟩
def widePairKeys : List (Bool × ℕ × ℕ × ℕ × List W) := [
(false,12,2,0xbd2f4bd697a5eb5ad6d5b52949ce739ce74bd6b5b56b6a4e739ce73bded7b56d7b56d6ad6b6b56b6a4e93a4e74a52738c631852949ce318c613a52749ca729ca72,[widePairW0,widePairW1,widePairW2,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbd2f4bda97a5eb5ad6d5b52949ce739ce74bd6b5b56b6a4e739ce73bded7b5af7ad6d5ad2b6ad695a4e93a4a74a52538c6308529494e318c212a52749ca729ca71,[widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7,widePairW9]),
(false,12,2,0xbd6f5bdab7adeb5ad6d5b56b5a5294a5295bd6b5b56b6ad294a5294bded7b5af7ad6d5ad2b6ad695a4e93a4a74a525394a518d29494e5294632a52749ca729ca71,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7,widePairW9]),
(false,12,2,0xbd2f4ade97a56b5ad6b5ad2949ce739ce74ad6b5ad6b5a4e739ce73ad695a5f16bd6b7a5ab5bd2d6a4e939d274a52938c63185294a4e318c612952749ca729ca53,[widePairW10,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbd2f4b5e97a5ab5ad695a52939ce739ca54b56b5a56b49ce739ca72b5ab6adf15bd6979dab4bced5a4e9395274a52938c63185294a4e318c6139d2749ca729ca33,[widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW11,widePairW7]),
(false,12,2,0xbd6f5b5eb7adab5ad695a56b4a5294a4e75b56b5a56b4a5294a4e93b5ab6adf15bd6979dab4bced5a4e9395274a529394a528d294a4e5294a339d2749ca729ca33,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW11,widePairW7]),
(false,12,2,0xbd2b4bde95a5eb5ad2b5b52949ce739ce74ace73a4e74a4e739ce73bded6b5f17bd6d7ada95b56d7a4e73a5273a4e938c63184a52946318c614a52739ca7294a73,[widePairW0,widePairW1,widePairW12,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbd2d4bde96a5eb5ace95b4e949ca7294e73b5294ad295a4e539ce53bded5b5f17bd6d7ada74ad6d7a4e53a5272a4a938c63184e739ca318c614a52729ca728ca73,[widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW13,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbd6d5bdeb6adeb5ace95b52b5a4e939d294b5294ad295ad274a5274bded5b5f17bd6d7ada74ad6d7a4e53a5272a4a9394a528ce739ca5294a34a52729ca728ca73,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW13,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xad2f4bde95a56739ce93a52949ce739ce74bd6b4ad6b6a4e739ce73bdad7b5f17bd2b6adab6bd6d79ce93a527294a518c63184e93a4e318c614a4e749ca529ca73,[widePairW0,widePairW14,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xb52f4bde769da94a52b4ad29494e539ce74bd6b3a56b6a4a7294e73bd6d7b5f17bce95adab6bd6d794e93a52739ce728c63184a92a4e318c614a4a749ca329ca73,[widePairW0,widePairW1,widePairW8,widePairW15,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xb56f5bde96a5a94a52b4ad6b59d274a5295bd6b3a56b6ace939d294bd6d7b5f17bce95adab6bd6d794e93a52739ce7294a528ca92a4e5294a34a4a749ca329ca73,[widePairW0,widePairW1,widePairW15,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xad2b4ad697a5e94ad6d5b52949ce739ce74bd295b56b6a4e739ce73b5ed7b5b16b56d7adab6bd6d79465194a339d2938c63184e74a4e318c614a4e53946729ca73,[widePairW16,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xb4ed3b5a97a5e73ad6d5b529494a739ce74bce75b56b6a4a539ce73aded7b5715ad6d7adab6bd6d79ca729ce52952938423184a54a4e108c614a4a328c2729ca73,[widePairW0,widePairW1,widePairW8,widePairW17,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xb52d4b5ab7ade73ad6d5b56b59ce94a5295bce75b56b6ace74a5294aded7b5715ad6d7adab6bd6d79ca729ce52952938c6528ca54a4e3194a34a4a328c2729ca73,[widePairW0,widePairW1,widePairW17,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbd2f4bde97a5e94ad6d5b52949ce739ce74bd295b56b6a4e739ce73b5ed7b5b16b56d7adab6bd6d7a4e93a52739d2938c63184e74a4e318c614a4e53946729ca73,[widePairW1,widePairW8,widePairW17,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbd6f5bdeb7ade94ad6d5b56b5a5294a5295bd295b56b6ad294a5294b5ed7b5b16b56d7adab6bd6d7a4e93a52739d29394a528ce74a4e5294a34a4e53946729ca73,[widePairW1,widePairW17,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xad6f5bd6759d6739ce93a56b59d274a5295bd6b4ad6b6ace939d294bdad7b56d7b52b5ad6b6b56b69ce93a4e7294a5194a518ce939ce5294633a4e749ca529ca72,[widePairW0,widePairW18,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xad6f5ade759d6739ce93a56b39d274a4e75ad6b4a56b59ce939ce93ad695a5f16bd296a5ab5bd2d69ce939d27294a5194a528ce93a4e5294a3294e749ca529ca53,[widePairW0,widePairW19,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xad6b5bde759d6739ce93a4eb59ce739d293ace73a4e74ace739d274bdad6b5f17bd2b6ada95b56d79ce73a527294a5194a528ca529465294a34a4e739ca5294a73,[widePairW0,widePairW20,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xaceb3ad6b7ade94ad6d5b56b59ce94a5295bd295b56b6ace74a5294b5ed7b56d6ad6d6ad6b6b56b69465194a339d2738c6518ce749ce3194633a4e53946729ca72,[widePairW21,widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xb52d4b5ab7adeb5ad6d5b56b5a5294a5295bd6b5b56b6ad294a5294bded7b5ad7b56d6ad6b6b56b69ca729ce54a527394a518d2949ce5294633a52749ca729ca72,[widePairW21,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xaceb3ad6b7ad694ad6b5ad6b39ce94a4e75ad295ad6b59ce74a4e93ad695a5b15b56b7a5ab5bd2d69465194a339d2938c6528ce74a4e3194a3294e53946729ca53,[widePairW22,widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xaceb3ad6b5ade94ad2b5b4eb59ca939d293ace73a4e74ace54a5274b5ed6b5b16b56d7ada95b56d79465194a329ce938c6528ca529463194a34a4e529467294a73,[widePairW23,widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xaceb3ad6759d6739ce93a56b594e74a5295bd294ad6b6aca739d294b5ad7b5b16b52b6adab6bd6d79465194a3294a518c6528ca73a4e3194a34a4a53946529ca73,[widePairW24,widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(true,12,2,0xad2d4b5a96a5a73a52b4ad6b594a54a5295bce73a56b6aca5295294ad6d7b5715ace95adab6bd6d794a729ce5294e72842528ca52a4e1094a34a4a328c2329ca73,[widePairW0,widePairW1,widePairW25,widePairW8,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbdaf6bd6d7b5e739ced3b5a76ad6b3aceb6bce73b4e76b56b3aceb5bde97a56d7b4ed69ce76b4e76a4691a4e74a52738ce32952949ce338ca53a52348ca709c272,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW26,widePairW5,widePairW27,widePairW6,widePairW7]),
(false,12,2,0xbdaf6bd6d7b5e94a52d4b5a96ad6b4ad2b6bd294b5296b56b4ad2b5bdeb7ad6d7b52d6a5296b5296a4a92a4e74a527394e52952949ce5394a53a525494a719c672,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW26,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbdaf6bdad7b5e739ced3b5ab6ad6b3aceb6bce73b4e76b56b3aceb5bde97a5af7aced59d276ace95a4691a4a74a52538ce319529494e338c652a52348ca709c271,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7,widePairW28]),
(false,12,2,0xbdaf6aded7b56739ceb3ada74ad6b3aca96ace73ace75a56b3acab4ad6759df16bceb795275bca96a46919d274a52938ce3395294a4e338ce52952348ca709c253,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW29,widePairW5,widePairW27,widePairW6,widePairW7]),
(false,12,2,0xbdaf6aded7b5694a52b4ada94ad6b4ace96ad294ad295a56b4aceb4ad695a5f16bd2b79d695bceb6a4a929d274a529394e5395294a4e5394e529525494a719c653,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW29,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbdaf6b5ed7b5a739ce93a5ab5ad6b3ace76b4e73a4e74ad6b3aceb3b5a96a5f15bce979d274bce95a469195274a52938ce3395294a4e338ce539d2348ca709c233,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7,widePairW30]),
(false,12,2,0xbdab6bded5b5e739cab3b5276ad2b2a4eb4aca52a4a54b5693ace95bde96a5f17bced79d255b4e97a4671a5273a4e938ce3394a52946338ce54a52338ca7094273,[widePairW0,widePairW1,widePairW3,widePairW31,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(false,12,2,0xbdab6bded5b5e94a4eb4b5296ad2b3a52b4ace73a4e74b5694ad295bdeb6adf17bd2d7a5675b52b7a4a72a5273a4e9394e5394a529465394e54a525394a7194673,[widePairW0,widePairW1,widePairW3,widePairW31,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xbdad6bded6b5e739ce93b56b6aceb39ceb5b4e73ace75b5673ace75bde95a5f17bced79d274ace97a4651a5272a4a938ce3394e739ca338ce54a52328ca708c273,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW32,widePairW6,widePairW7]),
(false,12,2,0xadaf6bde95a565294a92a5a76a5693aceb6bce72ace76b52b2a4eb5bda97a5f17bcab69d276bce979c691a527294a518ce3394e93a4e338ce54a4e348ca509c273,[widePairW0,widePairW33,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(false,12,2,0xadaf6bde95a56739ce93a5a96a5694ad2b6bd293ad296b52b3a52b5bdab7adf17bceb6a5696bd2b79ca92a527294a5194e5394e93a4e5394e54a4e5494a519c673,[widePairW0,widePairW33,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xb5af6bdeb6ada739ceb3adab69d673aceb6bce73a4e76b4eb39ceb5bd697a5f17bce959d276bce9794691a52739ce728ce3394a92a4e338ce54a4a348ca309c273,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW34,widePairW6,widePairW7]),
(false,12,2,0xad2b4ad6d7b5e529ced3b5a76a52b3aceb6bca53b4e76b5293aceb5b5e97a5b16b4ed79d276bce979425094a339d29384a3394e74a4e128ce54a4e13846709c273,[widePairW35,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(false,12,2,0xad2b4ad6d7b5e73a52d4b5a96a52b4ad2b6bce74b5296b5294ad2b5b5eb7adb16b52d7a5696bd2b79465194a339d2938ca5394e74a4e3294e54a4e338c6719c673,[widePairW35,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW6,widePairW7]),
(false,12,2,0xb56d5b5ad7b5e739ced3b5ab69ceb3aceb6bce73b4e76b4e73aceb5ade97a5715aced79d276bce979c6719ce52952938c63394a54a4e318ce54a4a328c2709c273,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW36,widePairW6,widePairW7]),
(true,12,2,0xbdaf4bd6d7a5e93a4ed3b5a76ad6b3aceb4bd274b5276a4e729ca73bdeb7a56d7b52d6a5276b4e76a4a91a4e74a52738ce32952949ce1184613a52548ca719c272,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW37,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbdaf4aded7a5693a4eb3ada74ad6b3aca94ad274ad275a4e729ca73ad6759df16bd2b79d675bca96a4a919d274a52938ce3395294a4e1184612952548ca719c253,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW38,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbdab6bd6d5b5e94a4eb4b52b6ad2b3a52b4aca52a4a54b5694ad295bdeb6ad6d7b52d6a5275ad296a4a72a4e73a4e7394e5294a529465394a53a525394a7194672,[widePairW0,widePairW1,widePairW3,widePairW39,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbdab6aded5b5694a4e94ad2b4ad2b3a4e94aca52a4a54a5694ace94ad6759df16bd2b79d674b4eb6a4a729d273a4e9394e5394a529465394e529525394a7194653,[widePairW0,widePairW1,widePairW3,widePairW40,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbdab4bded5a5e93a4ab3b5276ad2b2a4eb4aca52a4a54a4e729ca73bdeb6a5f17bd2d7a5655b4e97a4a71a5273a4e938ce3394a529461184614a52538ca7194273,[widePairW0,widePairW1,widePairW3,widePairW41,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd2f6bd697b5e749d2d4b52749ce729ca76bce93b4e96b56b3aceb5bde97ad6d7b4ed69ce96b5296a4692a4e74a527384611852949ce338ca53a523494a709c672,[widePairW0,widePairW1,widePairW42,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd2f6ade97b56749d2b4ad2749ce729ca76ace93ace95a56b3acab4ad6759df16bceb795295bceb6a46929d274a52938461185294a4e338ce529523494a709c653,[widePairW0,widePairW1,widePairW43,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd2f4bde97a5e739ced3b52749ce729ca74bce73b4e76a4e729ca73bde97a5f17bced79d276bce97a4691a5274a52938461185294a4e1184614a52348ca709c273,[widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd6f4bdeb7a5e93a4ed3b5695a5293a4e94bd274b5276a4e739ce73bdeb7a5f17bd2d7a5676bce97a4a91a5274a52938ca328d294a4e318c614a52548ca719c273,[widePairW0,widePairW1,widePairW8,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd2f5bde97ade749d2d4b52949ce739ce75bce93b4e96ad293a4e94bde97adf17bced79d296bd2b7a4692a5274a52938c63185294a4e328ca34a523494a709c673,[widePairW0,widePairW1,widePairW8,widePairW3,widePairW4,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd6f5bdeb7ade94a52d4b56b5a5294a5295bd294b5296ad294a5294bdeb7adf17bd2d7a5696bd2b7a4a92a5274a529394a528d294a4e5294a34a525494a719c673,[widePairW0,widePairW1,widePairW8,widePairW4,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xbd2b6bde95b5e749ceb4b52749ce729ca74aca52a4a54b5693ace95bde96adf17bced79d275b52b7a4672a5273a4e938461184a52946338ce54a523394a7094673,[widePairW0,widePairW1,widePairW44,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xadaf6bd695a565294a92a5ab6a5694ad2b6bd293ad296b52b3a52b5bdab7ad6d7b4eb5a5296b52969ca92a4e7294a5194e5294e939ce5394a53a4e5494a519c672,[widePairW0,widePairW18,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xadaf6ade95a565294a92a5ab4a5694ace96ad293a5295a52b3a4eb4ad6759df16bce969d695bceb69ca929d27294a5194e5394e93a4e5394e5294e5494a519c653,[widePairW0,widePairW19,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xadaf4bde95a565294a92a5a76a5693aceb4bd273ad276a4e729ca73bdab7a5f17bceb6a5676bce979ca91a527294a518ce3394e93a4e1184614a4e548ca519c273,[widePairW0,widePairW45,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xadab6bde95a565294a92a52b6a5293a52b4aca52a4a54b5293a5295bdab6adf17bceb6a5675b52b79ca72a527294a5194e5394a529465394e54a4e5394a5194673,[widePairW0,widePairW20,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xb5ad6bdeb5ada739ca93ad6b69ce729d2b5b4e72a4e75b4e729d275bd6b5adf17bca95a5654ad2b794a52a52729ca7294e5394a729ca5394e54a4a5294a318c673,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW46,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2f6bde95a565294a92a52749ce729ca76bce92ace96b52b2a4eb5bda97adf17bcab69d296bd2b79c692a527294a518461184e93a4e338ce54a4e3494a509c673,[widePairW0,widePairW47,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2b4ad6d7b5e73a52d4b5ab6a52b4ad2b6bce74b5296b5294ad2b5b5eb7ad6d6ad2d6a5296b52969425094a339d2738ca5294e749ce3294a53a4e338c6719c672,[widePairW21,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xb56d5b5ad7b5e94a52d4b5ab6ad6b4ad2b6bd294b5296b56b4ad2b5bdeb7adad7b52d6a5296b52969c6719ce54a527394e52952949ce5394a53a525494a719c672,[widePairW21,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2b4ad6d7b5673a52b4adab4a52b4ace96ace74ad295a5294aceb4ad6759db15b52b79d695bceb69425094a339d2938ca5394e74a4e3294e5294e338c6719c653,[widePairW22,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2b4ad6d7a5e72a4ed3b5a76a52b3aceb4bce54b5276a4e729ca73b5eb7a5b16b52d7a5676bce979425094a339d29384a3394e74a4e1184614a4e33846719c273,[widePairW48,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2b4ad6d5b5e73a4eb4b52b6a4eb3a52b4aca52a4a54b5274ad295b5eb6adb16b52d7a5675b52b79425094a329ce938ca5394a529463294e54a4e328c67194673,[widePairW23,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xb56b5b5ad6b5e52a4a94b56b69ceb29d2b5b4a53ace75b4e74ad275adeb5ad715ad2d7a5654ad2b79c6519ce5294a938465394a539ca1194e54a4a12842718c673,[widePairW0,widePairW1,widePairW3,widePairW4,widePairW49,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2b4ad697b5e539d2d4b52749ce729ca76bca73b4e96b5293aceb5b5e97adb16b4ed79d296bd2b79425094a339d2938461184e74a4e128ce54a4e138c6709c673,[widePairW50,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad2b4ad695a565294a92a5ab69d294ad2b6bce73ad296b4e93a52b5b5ab7adb16b4eb6a5696bd2b79425094a3294a518ca5394a73a4e3294e54a4a338c6519c673,[widePairW24,widePairW0,widePairW1,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7]),
(true,12,2,0xad6d5b5ab6ada529ceb3adab69ce74ad2b6bca52a5296b4e729d2b5ad6b7ad715aca95a5696bd2b7946719ce5294e728465394a52a4e1194e54a4a12842319c673,[widePairW0,widePairW1,widePairW25,widePairW3,widePairW4,widePairW5,widePairW27,widePairW6,widePairW7])]
def widePairEval (F : Bool → ℕ → ℕ → ℕ → List W → Bool) (i : ℕ) : Bool :=
  let q := widePairKeys.getD i (false,0,0,0,[])
  F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

def widePairWireDecidable (u v : W) : Decidable (u=v) := by
  cases u with
  | mk s a b c r =>
    cases v with
    | mk s' a' b' c' r' =>
      exact decidable_of_iff (s=s' ∧ a=a' ∧ b=b' ∧ c=c' ∧ r=r') (by simp)

def widePairListed (mode : Bool) (k t z : ℕ) (v : List W) : Bool :=
  letI : DecidableEq W := widePairWireDecidable
  decide ((mode,k,t,z,v) ∈ widePairKeys)

lemma widePairListed_eq (mode : Bool) (k t z : ℕ) (v : List W) :
    widePairListed mode k t z v = true ↔ (mode,k,t,z,v) ∈ widePairKeys := by
  letI : DecidableEq W := widePairWireDecidable
  unfold widePairListed
  exact decide_eq_true_iff

def widePairFilter (F : Bool → ℕ → ℕ → ℕ → List W → Bool) (mode : Bool) (k t z : ℕ) (v : List W) : Bool :=
  bif widePairListed mode k t z v then false else F mode k t z v

set_option maxRecDepth 100000 in
lemma widePairFilter_eq (F : Bool → ℕ → ℕ → ℕ → List W → Bool)
    (h : ∀ i, i < 68 → widePairEval F i = false) : F = widePairFilter F := by
  funext mode k t z v
  unfold widePairFilter
  cases hb : widePairListed mode k t z v with
  | false => rfl
  | true =>
    have hm := (widePairListed_eq mode k t z v).mp hb
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have hn : widePairKeys.length = 68 := by decide +kernel
    have hk := h i (by omega)
    have eq : widePairKeys.getD i (false,0,0,0,[]) = (mode,k,t,z,v) := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using he
    change F mode k t z v = false
    simpa only [widePairEval, eq] using hk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairRest : inspectPair 0x40000000000000000000000 (widePairFilter nextPairSearch) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf0 : widePairEval nextPairSearch 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf1 : widePairEval nextPairSearch 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf2 : widePairEval nextPairSearch 2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf3 : widePairEval nextPairSearch 3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf4 : widePairEval nextPairSearch 4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf5 : widePairEval nextPairSearch 5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf6 : widePairEval nextPairSearch 6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf7 : widePairEval nextPairSearch 7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf8 : widePairEval nextPairSearch 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf9 : widePairEval nextPairSearch 9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf10 : widePairEval nextPairSearch 10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf11 : widePairEval nextPairSearch 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf12 : widePairEval nextPairSearch 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf13 : widePairEval nextPairSearch 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf14 : widePairEval nextPairSearch 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf15 : widePairEval nextPairSearch 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf16 : widePairEval nextPairSearch 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf17 : widePairEval nextPairSearch 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf18 : widePairEval nextPairSearch 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf19 : widePairEval nextPairSearch 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf20 : widePairEval nextPairSearch 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf21 : widePairEval nextPairSearch 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf22 : widePairEval nextPairSearch 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf23 : widePairEval nextPairSearch 23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf24 : widePairEval nextPairSearch 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf25 : widePairEval nextPairSearch 25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf26 : widePairEval nextPairSearch 26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf27 : widePairEval nextPairSearch 27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf28 : widePairEval nextPairSearch 28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf29 : widePairEval nextPairSearch 29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf30 : widePairEval nextPairSearch 30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf31 : widePairEval nextPairSearch 31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf32 : widePairEval nextPairSearch 32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf33 : widePairEval nextPairSearch 33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf34 : widePairEval nextPairSearch 34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf35 : widePairEval nextPairSearch 35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf36 : widePairEval nextPairSearch 36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf37 : widePairEval nextPairSearch 37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf38 : widePairEval nextPairSearch 38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf39 : widePairEval nextPairSearch 39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf40 : widePairEval nextPairSearch 40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf41 : widePairEval nextPairSearch 41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf42 : widePairEval nextPairSearch 42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf43 : widePairEval nextPairSearch 43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf44 : widePairEval nextPairSearch 44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf45 : widePairEval nextPairSearch 45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf46 : widePairEval nextPairSearch 46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf47 : widePairEval nextPairSearch 47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf48 : widePairEval nextPairSearch 48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf49 : widePairEval nextPairSearch 49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf50 : widePairEval nextPairSearch 50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf51 : widePairEval nextPairSearch 51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf52 : widePairEval nextPairSearch 52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf53 : widePairEval nextPairSearch 53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf54 : widePairEval nextPairSearch 54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf55 : widePairEval nextPairSearch 55 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf56 : widePairEval nextPairSearch 56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf57 : widePairEval nextPairSearch 57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf58 : widePairEval nextPairSearch 58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf59 : widePairEval nextPairSearch 59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf60 : widePairEval nextPairSearch 60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf61 : widePairEval nextPairSearch 61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf62 : widePairEval nextPairSearch 62 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf63 : widePairEval nextPairSearch 63 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf64 : widePairEval nextPairSearch 64 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf65 : widePairEval nextPairSearch 65 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf66 : widePairEval nextPairSearch 66 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairLeaf67 : widePairEval nextPairSearch 67 = false := by decide +kernel
lemma pairLeaves : ∀ i, i < 68 → widePairEval nextPairSearch i = false := by
  intro i hi
  interval_cases i
  · exact pairLeaf0
  · exact pairLeaf1
  · exact pairLeaf2
  · exact pairLeaf3
  · exact pairLeaf4
  · exact pairLeaf5
  · exact pairLeaf6
  · exact pairLeaf7
  · exact pairLeaf8
  · exact pairLeaf9
  · exact pairLeaf10
  · exact pairLeaf11
  · exact pairLeaf12
  · exact pairLeaf13
  · exact pairLeaf14
  · exact pairLeaf15
  · exact pairLeaf16
  · exact pairLeaf17
  · exact pairLeaf18
  · exact pairLeaf19
  · exact pairLeaf20
  · exact pairLeaf21
  · exact pairLeaf22
  · exact pairLeaf23
  · exact pairLeaf24
  · exact pairLeaf25
  · exact pairLeaf26
  · exact pairLeaf27
  · exact pairLeaf28
  · exact pairLeaf29
  · exact pairLeaf30
  · exact pairLeaf31
  · exact pairLeaf32
  · exact pairLeaf33
  · exact pairLeaf34
  · exact pairLeaf35
  · exact pairLeaf36
  · exact pairLeaf37
  · exact pairLeaf38
  · exact pairLeaf39
  · exact pairLeaf40
  · exact pairLeaf41
  · exact pairLeaf42
  · exact pairLeaf43
  · exact pairLeaf44
  · exact pairLeaf45
  · exact pairLeaf46
  · exact pairLeaf47
  · exact pairLeaf48
  · exact pairLeaf49
  · exact pairLeaf50
  · exact pairLeaf51
  · exact pairLeaf52
  · exact pairLeaf53
  · exact pairLeaf54
  · exact pairLeaf55
  · exact pairLeaf56
  · exact pairLeaf57
  · exact pairLeaf58
  · exact pairLeaf59
  · exact pairLeaf60
  · exact pairLeaf61
  · exact pairLeaf62
  · exact pairLeaf63
  · exact pairLeaf64
  · exact pairLeaf65
  · exact pairLeaf66
  · exact pairLeaf67

lemma rawPair90 : chk [] selected 0 14 2 0x40000000000000000000000 0 = false := by
  rw [inspectPairEq, widePairFilter_eq nextPairSearch pairLeaves]
  exact pairRest

lemma rootPiece32Ok : rootPiece32.all (okS selected 0 14) = true := by
  have pin : pr selected 0 = selected := by decide +kernel
  change ((!chk [] (pr selected 0) 0 14 2 0x40000000000000000000000 0) && true) = true
  rw [pin, rawPair90]
  rfl

def rootPiece33 : List (ℕ × ℕ × ℕ) := [(2, 0x4000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece33Ok : rootPiece33.all (okS selected 0 14) = true := by decide +kernel
def rootPiece34 : List (ℕ × ℕ × ℕ) := [(2, 0x10000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece34Ok : rootPiece34.all (okS selected 0 14) = true := by decide +kernel
def rootPiece35 : List (ℕ × ℕ × ℕ) := [(2, 0x1000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece35Ok : rootPiece35.all (okS selected 0 14) = true := by decide +kernel
def rootPiece36 : List (ℕ × ℕ × ℕ) := [(2, 0x40000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece36Ok : rootPiece36.all (okS selected 0 14) = true := by decide +kernel
def rootPiece37 : List (ℕ × ℕ × ℕ) := [(2, 0x400000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece37Ok : rootPiece37.all (okS selected 0 14) = true := by decide +kernel
def rootPiece38 : List (ℕ × ℕ × ℕ) := [(2, 0x10000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece38Ok : rootPiece38.all (okS selected 0 14) = true := by decide +kernel
def rootPiece39 : List (ℕ × ℕ × ℕ) := [(2, 0x100000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece39Ok : rootPiece39.all (okS selected 0 14) = true := by decide +kernel
def rootPiece40 : List (ℕ × ℕ × ℕ) := [(2, 0x4000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece40Ok : rootPiece40.all (okS selected 0 14) = true := by decide +kernel
def rootPiece41 : List (ℕ × ℕ × ℕ) := [(2, 0x1000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece41Ok : rootPiece41.all (okS selected 0 14) = true := by decide +kernel
def rootPiece42 : List (ℕ × ℕ × ℕ) := [(2, 0x40000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece42Ok : rootPiece42.all (okS selected 0 14) = true := by decide +kernel
def rootPiece43 : List (ℕ × ℕ × ℕ) := [(2, 0x400000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece43Ok : rootPiece43.all (okS selected 0 14) = true := by decide +kernel
def rootPiece44 : List (ℕ × ℕ × ℕ) := [(2, 0x4000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece44Ok : rootPiece44.all (okS selected 0 14) = true := by decide +kernel
def rootPiece45 : List (ℕ × ℕ × ℕ) := [(2, 0x40000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece45Ok : rootPiece45.all (okS selected 0 14) = true := by decide +kernel
def rootPiece46 : List (ℕ × ℕ × ℕ) := [(2, 0x400000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece46Ok : rootPiece46.all (okS selected 0 14) = true := by decide +kernel
def rootPiece47 : List (ℕ × ℕ × ℕ) := [(3, 0x0, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece47Ok : rootPiece47.all (okS selected 0 14) = true := by decide +kernel
def rootPiece48 : List (ℕ × ℕ × ℕ) := [(3, 0x3ffbbbbbefffffbeeffffbbefefffbfbfffffbbfeffffbfbffefff, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece48Ok : rootPiece48.all (okS selected 0 14) = true := by decide +kernel
def rootPiece49 : List (ℕ × ℕ × ℕ) := [(3, 0x1000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece49Ok : rootPiece49.all (okS selected 0 14) = true := by decide +kernel
def rootPiece50 : List (ℕ × ℕ × ℕ) := [(3, 0x4000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece50Ok : rootPiece50.all (okS selected 0 14) = true := by decide +kernel
def rootPiece51 : List (ℕ × ℕ × ℕ) := [(3, 0x400000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece51Ok : rootPiece51.all (okS selected 0 14) = true := by decide +kernel
def rootPiece52 : List (ℕ × ℕ × ℕ) := [(3, 0x10000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece52Ok : rootPiece52.all (okS selected 0 14) = true := by decide +kernel
def rootPiece53 : List (ℕ × ℕ × ℕ) := [(3, 0x4000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece53Ok : rootPiece53.all (okS selected 0 14) = true := by decide +kernel
def rootPiece54 : List (ℕ × ℕ × ℕ) := [(3, 0x40000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece54Ok : rootPiece54.all (okS selected 0 14) = true := by decide +kernel
def rootPiece55 : List (ℕ × ℕ × ℕ) := [(3, 0x40000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece55Ok : rootPiece55.all (okS selected 0 14) = true := by decide +kernel
def rootPiece56 : List (ℕ × ℕ × ℕ) := [(3, 0x4000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece56Ok : rootPiece56.all (okS selected 0 14) = true := by decide +kernel
def rootPiece57 : List (ℕ × ℕ × ℕ) := [(3, 0x10000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece57Ok : rootPiece57.all (okS selected 0 14) = true := by decide +kernel
def rootPiece58 : List (ℕ × ℕ × ℕ) := [(3, 0x1000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece58Ok : rootPiece58.all (okS selected 0 14) = true := by decide +kernel
def rootPiece59 : List (ℕ × ℕ × ℕ) := [(3, 0x40000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece59Ok : rootPiece59.all (okS selected 0 14) = true := by decide +kernel
def rootPiece60 : List (ℕ × ℕ × ℕ) := [(3, 0x400000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece60Ok : rootPiece60.all (okS selected 0 14) = true := by decide +kernel
def rootPiece61 : List (ℕ × ℕ × ℕ) := [(3, 0x10000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece61Ok : rootPiece61.all (okS selected 0 14) = true := by decide +kernel
def rootPiece62 : List (ℕ × ℕ × ℕ) := [(3, 0x100000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece62Ok : rootPiece62.all (okS selected 0 14) = true := by decide +kernel
def rootPiece63 : List (ℕ × ℕ × ℕ) := [(3, 0x4000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece63Ok : rootPiece63.all (okS selected 0 14) = true := by decide +kernel
def rootPiece64 : List (ℕ × ℕ × ℕ) := [(3, 0x1000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece64Ok : rootPiece64.all (okS selected 0 14) = true := by decide +kernel
def rootPiece65 : List (ℕ × ℕ × ℕ) := [(3, 0x40000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece65Ok : rootPiece65.all (okS selected 0 14) = true := by decide +kernel
def rootPiece66 : List (ℕ × ℕ × ℕ) := [(3, 0x400000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece66Ok : rootPiece66.all (okS selected 0 14) = true := by decide +kernel
def rootPiece67 : List (ℕ × ℕ × ℕ) := [(3, 0x4000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece67Ok : rootPiece67.all (okS selected 0 14) = true := by decide +kernel
def rootPiece68 : List (ℕ × ℕ × ℕ) := [(3, 0x40000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece68Ok : rootPiece68.all (okS selected 0 14) = true := by decide +kernel
def rootPiece69 : List (ℕ × ℕ × ℕ) := [(3, 0x400000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece69Ok : rootPiece69.all (okS selected 0 14) = true := by decide +kernel
def rootPiece70 : List (ℕ × ℕ × ℕ) := [(4, 0x0, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece70Ok : rootPiece70.all (okS selected 0 14) = true := by decide +kernel
def rootPiece71 : List (ℕ × ℕ × ℕ) := [(4, 0x3ffbbbbbefffffbeeffffbbefefffbfbfffffbbfeffffbfbffefff, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece71Ok : rootPiece71.all (okS selected 0 14) = true := by decide +kernel
def rootPiece72 : List (ℕ × ℕ × ℕ) := [(4, 0x1000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece72Ok : rootPiece72.all (okS selected 0 14) = true := by decide +kernel
def rootPiece73 : List (ℕ × ℕ × ℕ) := [(4, 0x4000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece73Ok : rootPiece73.all (okS selected 0 14) = true := by decide +kernel
def rootPiece74 : List (ℕ × ℕ × ℕ) := [(4, 0x400000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece74Ok : rootPiece74.all (okS selected 0 14) = true := by decide +kernel
def rootPiece75 : List (ℕ × ℕ × ℕ) := [(4, 0x10000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece75Ok : rootPiece75.all (okS selected 0 14) = true := by decide +kernel
def rootPiece76 : List (ℕ × ℕ × ℕ) := [(4, 0x4000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece76Ok : rootPiece76.all (okS selected 0 14) = true := by decide +kernel
def rootPiece77 : List (ℕ × ℕ × ℕ) := [(4, 0x40000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece77Ok : rootPiece77.all (okS selected 0 14) = true := by decide +kernel
def rootPiece78 : List (ℕ × ℕ × ℕ) := [(4, 0x40000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece78Ok : rootPiece78.all (okS selected 0 14) = true := by decide +kernel
def rootPiece79 : List (ℕ × ℕ × ℕ) := [(4, 0x4000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece79Ok : rootPiece79.all (okS selected 0 14) = true := by decide +kernel
def rootPiece80 : List (ℕ × ℕ × ℕ) := [(4, 0x10000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece80Ok : rootPiece80.all (okS selected 0 14) = true := by decide +kernel
def rootPiece81 : List (ℕ × ℕ × ℕ) := [(4, 0x1000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece81Ok : rootPiece81.all (okS selected 0 14) = true := by decide +kernel
def rootPiece82 : List (ℕ × ℕ × ℕ) := [(4, 0x40000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece82Ok : rootPiece82.all (okS selected 0 14) = true := by decide +kernel
def rootPiece83 : List (ℕ × ℕ × ℕ) := [(4, 0x400000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece83Ok : rootPiece83.all (okS selected 0 14) = true := by decide +kernel
def rootPiece84 : List (ℕ × ℕ × ℕ) := [(4, 0x10000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece84Ok : rootPiece84.all (okS selected 0 14) = true := by decide +kernel
def rootPiece85 : List (ℕ × ℕ × ℕ) := [(4, 0x100000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece85Ok : rootPiece85.all (okS selected 0 14) = true := by decide +kernel
def rootPiece86 : List (ℕ × ℕ × ℕ) := [(4, 0x4000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece86Ok : rootPiece86.all (okS selected 0 14) = true := by decide +kernel
def rootPiece87 : List (ℕ × ℕ × ℕ) := [(4, 0x1000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece87Ok : rootPiece87.all (okS selected 0 14) = true := by decide +kernel
def rootPiece88 : List (ℕ × ℕ × ℕ) := [(4, 0x40000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece88Ok : rootPiece88.all (okS selected 0 14) = true := by decide +kernel
def rootPiece89 : List (ℕ × ℕ × ℕ) := [(4, 0x400000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece89Ok : rootPiece89.all (okS selected 0 14) = true := by decide +kernel
def rootPiece90 : List (ℕ × ℕ × ℕ) := [(4, 0x4000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece90Ok : rootPiece90.all (okS selected 0 14) = true := by decide +kernel
def rootPiece91 : List (ℕ × ℕ × ℕ) := [(4, 0x40000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece91Ok : rootPiece91.all (okS selected 0 14) = true := by decide +kernel
def rootPiece92 : List (ℕ × ℕ × ℕ) := [(4, 0x400000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece92Ok : rootPiece92.all (okS selected 0 14) = true := by decide +kernel
def rootPiece93 : List (ℕ × ℕ × ℕ) := [(5, 0x0, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece93Ok : rootPiece93.all (okS selected 0 14) = true := by decide +kernel
def rootPiece94 : List (ℕ × ℕ × ℕ) := [(5, 0x3ffbbbbbefffffbeeffffbbefefffbfbfffffbbfeffffbfbffefff, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece94Ok : rootPiece94.all (okS selected 0 14) = true := by decide +kernel
def rootPiece95 : List (ℕ × ℕ × ℕ) := [(5, 0x1000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece95Ok : rootPiece95.all (okS selected 0 14) = true := by decide +kernel
def rootPiece96 : List (ℕ × ℕ × ℕ) := [(5, 0x4000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece96Ok : rootPiece96.all (okS selected 0 14) = true := by decide +kernel
def rootPiece97 : List (ℕ × ℕ × ℕ) := [(5, 0x400000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece97Ok : rootPiece97.all (okS selected 0 14) = true := by decide +kernel
def rootPiece98 : List (ℕ × ℕ × ℕ) := [(5, 0x10000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece98Ok : rootPiece98.all (okS selected 0 14) = true := by decide +kernel
def rootPiece99 : List (ℕ × ℕ × ℕ) := [(5, 0x4000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece99Ok : rootPiece99.all (okS selected 0 14) = true := by decide +kernel
def rootPiece100 : List (ℕ × ℕ × ℕ) := [(5, 0x40000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece100Ok : rootPiece100.all (okS selected 0 14) = true := by decide +kernel
def rootPiece101 : List (ℕ × ℕ × ℕ) := [(5, 0x40000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece101Ok : rootPiece101.all (okS selected 0 14) = true := by decide +kernel
def rootPiece102 : List (ℕ × ℕ × ℕ) := [(5, 0x4000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece102Ok : rootPiece102.all (okS selected 0 14) = true := by decide +kernel
def rootPiece103 : List (ℕ × ℕ × ℕ) := [(5, 0x10000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece103Ok : rootPiece103.all (okS selected 0 14) = true := by decide +kernel
def rootPiece104 : List (ℕ × ℕ × ℕ) := [(5, 0x1000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece104Ok : rootPiece104.all (okS selected 0 14) = true := by decide +kernel
def rootPiece105 : List (ℕ × ℕ × ℕ) := [(5, 0x40000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece105Ok : rootPiece105.all (okS selected 0 14) = true := by decide +kernel
def rootPiece106 : List (ℕ × ℕ × ℕ) := [(5, 0x400000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece106Ok : rootPiece106.all (okS selected 0 14) = true := by decide +kernel
def rootPiece107 : List (ℕ × ℕ × ℕ) := [(5, 0x10000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece107Ok : rootPiece107.all (okS selected 0 14) = true := by decide +kernel
def rootPiece108 : List (ℕ × ℕ × ℕ) := [(5, 0x100000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece108Ok : rootPiece108.all (okS selected 0 14) = true := by decide +kernel
def rootPiece109 : List (ℕ × ℕ × ℕ) := [(5, 0x4000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece109Ok : rootPiece109.all (okS selected 0 14) = true := by decide +kernel
def rootPiece110 : List (ℕ × ℕ × ℕ) := [(5, 0x1000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece110Ok : rootPiece110.all (okS selected 0 14) = true := by decide +kernel
def rootPiece111 : List (ℕ × ℕ × ℕ) := [(5, 0x40000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece111Ok : rootPiece111.all (okS selected 0 14) = true := by decide +kernel
def rootPiece112 : List (ℕ × ℕ × ℕ) := [(5, 0x400000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece112Ok : rootPiece112.all (okS selected 0 14) = true := by decide +kernel
def rootPiece113 : List (ℕ × ℕ × ℕ) := [(5, 0x4000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece113Ok : rootPiece113.all (okS selected 0 14) = true := by decide +kernel
def rootPiece114 : List (ℕ × ℕ × ℕ) := [(5, 0x40000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece114Ok : rootPiece114.all (okS selected 0 14) = true := by decide +kernel
def rootPiece115 : List (ℕ × ℕ × ℕ) := [(5, 0x400000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece115Ok : rootPiece115.all (okS selected 0 14) = true := by decide +kernel
def rootPiece116 : List (ℕ × ℕ × ℕ) := [(6, 0x0, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece116Ok : rootPiece116.all (okS selected 0 14) = true := by decide +kernel
def rootPiece117 : List (ℕ × ℕ × ℕ) := [(6, 0x3ffbbbbbefffffbeeffffbbefefffbfbfffffbbfeffffbfbffefff, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece117Ok : rootPiece117.all (okS selected 0 14) = true := by decide +kernel
def rootPiece118 : List (ℕ × ℕ × ℕ) := [(6, 0x1000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece118Ok : rootPiece118.all (okS selected 0 14) = true := by decide +kernel
def rootPiece119 : List (ℕ × ℕ × ℕ) := [(6, 0x4000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece119Ok : rootPiece119.all (okS selected 0 14) = true := by decide +kernel
def rootPiece120 : List (ℕ × ℕ × ℕ) := [(6, 0x400000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece120Ok : rootPiece120.all (okS selected 0 14) = true := by decide +kernel
def rootPiece121 : List (ℕ × ℕ × ℕ) := [(6, 0x10000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece121Ok : rootPiece121.all (okS selected 0 14) = true := by decide +kernel
def rootPiece122 : List (ℕ × ℕ × ℕ) := [(6, 0x4000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece122Ok : rootPiece122.all (okS selected 0 14) = true := by decide +kernel
def rootPiece123 : List (ℕ × ℕ × ℕ) := [(6, 0x40000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece123Ok : rootPiece123.all (okS selected 0 14) = true := by decide +kernel
def rootPiece124 : List (ℕ × ℕ × ℕ) := [(6, 0x40000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece124Ok : rootPiece124.all (okS selected 0 14) = true := by decide +kernel
def rootPiece125 : List (ℕ × ℕ × ℕ) := [(6, 0x4000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece125Ok : rootPiece125.all (okS selected 0 14) = true := by decide +kernel
def rootPiece126 : List (ℕ × ℕ × ℕ) := [(6, 0x10000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece126Ok : rootPiece126.all (okS selected 0 14) = true := by decide +kernel
def rootPiece127 : List (ℕ × ℕ × ℕ) := [(6, 0x1000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece127Ok : rootPiece127.all (okS selected 0 14) = true := by decide +kernel
def rootPiece128 : List (ℕ × ℕ × ℕ) := [(6, 0x40000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece128Ok : rootPiece128.all (okS selected 0 14) = true := by decide +kernel
def rootPiece129 : List (ℕ × ℕ × ℕ) := [(6, 0x400000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece129Ok : rootPiece129.all (okS selected 0 14) = true := by decide +kernel
def rootPiece130 : List (ℕ × ℕ × ℕ) := [(6, 0x10000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece130Ok : rootPiece130.all (okS selected 0 14) = true := by decide +kernel
def rootPiece131 : List (ℕ × ℕ × ℕ) := [(6, 0x100000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece131Ok : rootPiece131.all (okS selected 0 14) = true := by decide +kernel
def rootPiece132 : List (ℕ × ℕ × ℕ) := [(6, 0x4000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece132Ok : rootPiece132.all (okS selected 0 14) = true := by decide +kernel
def rootPiece133 : List (ℕ × ℕ × ℕ) := [(6, 0x1000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece133Ok : rootPiece133.all (okS selected 0 14) = true := by decide +kernel
def rootPiece134 : List (ℕ × ℕ × ℕ) := [(6, 0x40000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece134Ok : rootPiece134.all (okS selected 0 14) = true := by decide +kernel
def rootPiece135 : List (ℕ × ℕ × ℕ) := [(6, 0x400000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece135Ok : rootPiece135.all (okS selected 0 14) = true := by decide +kernel
def rootPiece136 : List (ℕ × ℕ × ℕ) := [(6, 0x4000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece136Ok : rootPiece136.all (okS selected 0 14) = true := by decide +kernel
def rootPiece137 : List (ℕ × ℕ × ℕ) := [(6, 0x40000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece137Ok : rootPiece137.all (okS selected 0 14) = true := by decide +kernel
def rootPiece138 : List (ℕ × ℕ × ℕ) := [(6, 0x400000000000000000000000000000000000000000000000000, 0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootPiece138Ok : rootPiece138.all (okS selected 0 14) = true := by decide +kernel
def otherPieces := ((((((rootPiece0 ++ (rootPiece24 ++ rootPiece25)) ++ ((rootPiece26 ++ rootPiece27) ++ (rootPiece28 ++ rootPiece29))) ++ ((rootPiece30 ++ (rootPiece31 ++ rootPiece32)) ++ ((rootPiece33 ++ rootPiece34) ++ (rootPiece35 ++ rootPiece36)))) ++ (((rootPiece37 ++ (rootPiece38 ++ rootPiece39)) ++ ((rootPiece40 ++ rootPiece41) ++ (rootPiece42 ++ rootPiece43))) ++ (((rootPiece44 ++ rootPiece45) ++ (rootPiece46 ++ rootPiece47)) ++ ((rootPiece48 ++ rootPiece49) ++ (rootPiece50 ++ rootPiece51))))) ++ ((((rootPiece52 ++ (rootPiece53 ++ rootPiece54)) ++ ((rootPiece55 ++ rootPiece56) ++ (rootPiece57 ++ rootPiece58))) ++ ((rootPiece59 ++ (rootPiece60 ++ rootPiece61)) ++ ((rootPiece62 ++ rootPiece63) ++ (rootPiece64 ++ rootPiece65)))) ++ (((rootPiece66 ++ (rootPiece67 ++ rootPiece68)) ++ ((rootPiece69 ++ rootPiece70) ++ (rootPiece71 ++ rootPiece72))) ++ (((rootPiece73 ++ rootPiece74) ++ (rootPiece75 ++ rootPiece76)) ++ ((rootPiece77 ++ rootPiece78) ++ (rootPiece79 ++ rootPiece80)))))) ++ (((((rootPiece81 ++ (rootPiece82 ++ rootPiece83)) ++ ((rootPiece84 ++ rootPiece85) ++ (rootPiece86 ++ rootPiece87))) ++ ((rootPiece88 ++ (rootPiece89 ++ rootPiece90)) ++ ((rootPiece91 ++ rootPiece92) ++ (rootPiece93 ++ rootPiece94)))) ++ (((rootPiece95 ++ (rootPiece96 ++ rootPiece97)) ++ ((rootPiece98 ++ rootPiece99) ++ (rootPiece100 ++ rootPiece101))) ++ (((rootPiece102 ++ rootPiece103) ++ (rootPiece104 ++ rootPiece105)) ++ ((rootPiece106 ++ rootPiece107) ++ (rootPiece108 ++ rootPiece109))))) ++ ((((rootPiece110 ++ (rootPiece111 ++ rootPiece112)) ++ ((rootPiece113 ++ rootPiece114) ++ (rootPiece115 ++ rootPiece116))) ++ ((rootPiece117 ++ (rootPiece118 ++ rootPiece119)) ++ ((rootPiece120 ++ rootPiece121) ++ (rootPiece122 ++ rootPiece123)))) ++ (((rootPiece124 ++ (rootPiece125 ++ rootPiece126)) ++ ((rootPiece127 ++ rootPiece128) ++ (rootPiece129 ++ rootPiece130))) ++ (((rootPiece131 ++ rootPiece132) ++ (rootPiece133 ++ rootPiece134)) ++ ((rootPiece135 ++ rootPiece136) ++ (rootPiece137 ++ rootPiece138)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma otherAcceptance : otherPieces.all (okS selected 0 14) = true := (appS (appS (appS (appS (appS (appS rootPiece0Ok (appS rootPiece24Ok rootPiece25Ok)) (appS (appS rootPiece26Ok rootPiece27Ok) (appS rootPiece28Ok rootPiece29Ok))) (appS (appS rootPiece30Ok (appS rootPiece31Ok rootPiece32Ok)) (appS (appS rootPiece33Ok rootPiece34Ok) (appS rootPiece35Ok rootPiece36Ok)))) (appS (appS (appS rootPiece37Ok (appS rootPiece38Ok rootPiece39Ok)) (appS (appS rootPiece40Ok rootPiece41Ok) (appS rootPiece42Ok rootPiece43Ok))) (appS (appS (appS rootPiece44Ok rootPiece45Ok) (appS rootPiece46Ok rootPiece47Ok)) (appS (appS rootPiece48Ok rootPiece49Ok) (appS rootPiece50Ok rootPiece51Ok))))) (appS (appS (appS (appS rootPiece52Ok (appS rootPiece53Ok rootPiece54Ok)) (appS (appS rootPiece55Ok rootPiece56Ok) (appS rootPiece57Ok rootPiece58Ok))) (appS (appS rootPiece59Ok (appS rootPiece60Ok rootPiece61Ok)) (appS (appS rootPiece62Ok rootPiece63Ok) (appS rootPiece64Ok rootPiece65Ok)))) (appS (appS (appS rootPiece66Ok (appS rootPiece67Ok rootPiece68Ok)) (appS (appS rootPiece69Ok rootPiece70Ok) (appS rootPiece71Ok rootPiece72Ok))) (appS (appS (appS rootPiece73Ok rootPiece74Ok) (appS rootPiece75Ok rootPiece76Ok)) (appS (appS rootPiece77Ok rootPiece78Ok) (appS rootPiece79Ok rootPiece80Ok)))))) (appS (appS (appS (appS (appS rootPiece81Ok (appS rootPiece82Ok rootPiece83Ok)) (appS (appS rootPiece84Ok rootPiece85Ok) (appS rootPiece86Ok rootPiece87Ok))) (appS (appS rootPiece88Ok (appS rootPiece89Ok rootPiece90Ok)) (appS (appS rootPiece91Ok rootPiece92Ok) (appS rootPiece93Ok rootPiece94Ok)))) (appS (appS (appS rootPiece95Ok (appS rootPiece96Ok rootPiece97Ok)) (appS (appS rootPiece98Ok rootPiece99Ok) (appS rootPiece100Ok rootPiece101Ok))) (appS (appS (appS rootPiece102Ok rootPiece103Ok) (appS rootPiece104Ok rootPiece105Ok)) (appS (appS rootPiece106Ok rootPiece107Ok) (appS rootPiece108Ok rootPiece109Ok))))) (appS (appS (appS (appS rootPiece110Ok (appS rootPiece111Ok rootPiece112Ok)) (appS (appS rootPiece113Ok rootPiece114Ok) (appS rootPiece115Ok rootPiece116Ok))) (appS (appS rootPiece117Ok (appS rootPiece118Ok rootPiece119Ok)) (appS (appS rootPiece120Ok rootPiece121Ok) (appS rootPiece122Ok rootPiece123Ok)))) (appS (appS (appS rootPiece124Ok (appS rootPiece125Ok rootPiece126Ok)) (appS (appS rootPiece127Ok rootPiece128Ok) (appS rootPiece129Ok rootPiece130Ok))) (appS (appS (appS rootPiece131Ok rootPiece132Ok) (appS rootPiece133Ok rootPiece134Ok)) (appS (appS rootPiece135Ok rootPiece136Ok) (appS rootPiece137Ok rootPiece138Ok)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def otherCountsCovered : okOtherCounts selected otherPieces = true := by decide +kernel

lemma lowerBound : Imp [] 0 15 :=
  impRunClosedOne otherPieces selected_sound otherCountsCovered otherAcceptance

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
def pairedRows : Nat := 0x1f007a01e4078f1e007601d4074e9d0072e5c8071e203870e1c3870e1c387001b806d01b366c01ac06ad5a806701972e5018f180bc02e80b972e00b602cd9b202b80ad5ab00a74c04e9d3804d9a0264c993264c993264c012e5808f1c0438601f007a01d3a7401cb900d9b3600d5a8066018b162c58b162c58b100b972e00b5680560152a54a952a54a952a009c0254a952a54a952a54a011a30078f1e0074e803600c993264c993264c99005c0162c58b162c58b162c00993003c00d1a3468d1a3468d1a0058b001c380060c183060c1830603cf0dbae6315494c961a0c078d9a8076e1bb3cc62a92992c34180e9b3280e5ab180e397180e003d70bd6e6315494c961a0c078b964075e176bcc62a92992c34180e972b00e55a980e366980e00354e9602ccd9602600ad3a380cb3638098021808603e7098f9eb15494c961a0c07874e40746cd4072e131d3666c5525325868301c1880d8b968072b55805401b2e4e01280548c0314a8c05c3c7403a3c6c01900d4e9700580162601899260384e98c572a4a78c961e34180983402a1600c8d1600b070094687000c0030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f005a01a4068b0e00660154064a8d0062a4c8061a2034e6c16aad078c980e019806901a322c01a4068c52806601930c5018b080b402a80b150e00b402c519202a80a94a300a54404a8c380498a034e6b55644478c870c012a4808d140428201e007801c323401c2900d192600d0a8064034e6b555e32608488e00b130e00b148052034e6b555e32508870a0098069cd6aabc649108e0a011210070d0e0070a8034034e6b555e3230447090054069cd6aabc645090e0c009110038069cd6aabc64386090a005090018280d39ad5578c870202034e9d3a74e9d3a74e9d3a4068d1a0066cd9b366cd9b366cd9b300c993200c58b100c387080c002d5ab56ad5ab56ad5ab568058b160055ab56ad5ab56ad5ab56a80a952a00a54a900a346880a00254a94024c992024008d1a3008b1628088021008201e3c78f1e3c78f1e3c78f003870e003468d003264c993264c993264c993200c180058b160052a548050013264c012004488021428401c387001a34680180054a9500500122400891220070e1c3870e1c3870e1c38700183000a1400489120030600142850008001fffbefcf7ebcf8efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080

def rawSeven : List ℕ := rawP.take 7
lemma rawSeven_length : rawSeven.length = 7 := rfl

def actual (k : ℕ) (v : Fin 7) : Bool :=
  ((pairedRows >>> (7*k)) % 128).testBit v.val

def sampled (k : ℕ) (v : Fin 7) : Bool :=
  (rawSeven.getD v.val 0).testBit k

def target (x : Fin 7 → Bool) : Bool :=
  (67741692900918153008625158150007 : ℕ).testBit (tableIndex x)

lemma sampled_list (k : ℕ) :
    List.ofFn (sampled k) = rawSeven.map (fun w => w.testBit k) := by
  apply List.ext_getElem
  · simp [rawSeven_length]
  · intro i hi hj
    have lt : i < rawSeven.length := by simpa using hj
    rw [List.getElem_ofFn, List.getElem_map]
    simp only [sampled, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma maskBound : mz 0 < 2 ^ (2*NN) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma promisedRows : ∀ k : Fin (2*NN), (mz 0).testBit k.val = true →
    (∀ v, sampled k.val v = actual k.val v) ∧ target (actual k.val) = (tz 0).testBit k.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma projectCorrect (D : Circuit) (hD : FanInTwo D)
    (hf : ∀ x, D.eval (List.ofFn x) = target x) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let init : List ℕ := rawSeven.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, List.mem_append_left _ (List.mem_of_mem_take hw), rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true →
      init.map (fun w => w.testBit k) = List.ofFn (sampled k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    exact (sampled_list k).symm
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq
    intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1]
    cases hk : (mz 0).testBit k with
    | false =>
      simp only [Bool.and_false, tz, nl, Nat.testBit_and, hk]
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have bound : k < 2*NN := by
        by_contra! large
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le maskBound
          (Nat.pow_le_pow_right (by decide) large))] at hk
        contradiction
      obtain ⟨inputs,result⟩ := promisedRows ⟨k,bound⟩ hk
      have args : List.ofFn (sampled k) = List.ofFn (actual k) := congrArg List.ofFn (funext inputs)
      rw [args]
      have h := hf (actual k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) _).getD out false = _ at h
      exact h.trans result
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD ⟨out,hout⟩

def witness : Circuit :=
  ⟨[⟨.or, [5, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.and, [18, 1]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.not, [20]⟩], 21⟩

lemma upper : HasCircuitSize 7 target 15 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
lemma lower (s : ℕ) : HasCircuitSize 7 target s → 15 ≤ s := by
  rintro ⟨c, fit, hs, correct⟩
  by_contra! hn
  exact lowerBound c.size (by omega) (projectCorrect c fit correct)

end PEqualNP.Outside.V_meta_97142__k15_aux

theorem PEqualNP.Outside.V_meta_97142__k15 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (67741692900918153008625158150007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 15 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (67741692900918153008625158150007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 15 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97142__k15_aux.upper, PEqualNP.Outside.V_meta_97142__k15_aux.lower⟩
