import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123582__k8.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def M : ℕ := 33554431

def T : ℕ := 8622179

def base : List ℕ :=
  [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

def Gen (X : Multiset ℕ) (m : ℕ) : Prop :=
  m = M ∨ m = 0 ∨ ∃ a ∈ X, m = a ∨ m = a ^^^ M ∨ ∃ b ∈ X, ∃ d, m = op d a b

def Step (X Y : Multiset ℕ) : Prop :=
  (∃ d a b R, X = a ::ₘ b ::ₘ R ∧ Y = op d a b ::ₘ R) ∨
  (∃ d a b R, X = a ::ₘ b ::ₘ R ∧ Y = op d a b ::ₘ a ::ₘ R) ∨
  (∃ a R, X = a ::ₘ R ∧ Y = (a ^^^ M) ::ₘ R) ∨
  (∃ m, Gen X m ∧ Y = m ::ₘ X)

def Der : ℕ → Multiset ℕ → Multiset ℕ → Prop
  | 0, X, Z => X = Z
  | n + 1, X, Z => ∃ Y, Step X Y ∧ Der n Y Z

lemma der_snoc : ∀ (n : ℕ) (X Y Z : Multiset ℕ), Der n X Y → Step Y Z → Der (n + 1) X Z := by
  intro n
  induction n with
  | zero =>
    intro X Y Z h hs
    have hXY : X = Y := h
    subst hXY
    exact ⟨Z, hs, rfl⟩
  | succ n ih =>
    intro X Y Z h hs
    obtain ⟨W, hW, hd⟩ := h
    exact ⟨W, hW, ih W Y Z hd hs⟩

lemma step_card {X Y : Multiset ℕ} (h : Step X Y) : Multiset.card X ≤ Multiset.card Y + 1 := by
  rcases h with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨a, R, rfl, rfl⟩ | ⟨m, _, rfl⟩ <;>
    simp only [Multiset.card_cons] <;> omega

lemma der_card : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    Multiset.card X ≤ Multiset.card Z + n := by
  intro n
  induction n with
  | zero =>
    intro X Z h
    have hXZ : X = Z := h
    subst hXZ
    simp
  | succ n ih =>
    intro X Z h
    obtain ⟨Y, hs, hd⟩ := h
    have h1 := step_card hs
    have h2 := ih Y Z hd
    omega

lemma M_bit : ∀ p, p < 25 → M.testBit p = true := by decide

def Ag (p q x : ℕ) : Prop := x.testBit p = x.testBit q

lemma ag_op {p q : ℕ} (d : Bool) {a b : ℕ} (ha : Ag p q a) (hb : Ag p q b) : Ag p q (op d a b) := by
  unfold Ag at *
  cases d <;> simp [op, Nat.testBit_and, Nat.testBit_or, ha, hb]

lemma ag_neg {p q : ℕ} (hp : p < 25) (hq : q < 25) {a : ℕ} (ha : Ag p q a) : Ag p q (a ^^^ M) := by
  unfold Ag at *
  simp [Nat.testBit_xor, ha, M_bit p hp, M_bit q hq]

lemma ag_M {p q : ℕ} (hp : p < 25) (hq : q < 25) : Ag p q M := by
  unfold Ag
  rw [M_bit p hp, M_bit q hq]

lemma ag_zero (p q : ℕ) : Ag p q 0 := by
  unfold Ag
  simp

lemma step_ag {p q : ℕ} (hp : p < 25) (hq : q < 25) {X Y : Multiset ℕ} (h : Step X Y)
    (hX : ∀ x ∈ X, Ag p q x) : ∀ y ∈ Y, Ag p q y := by
  rcases h with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨a, R, rfl, rfl⟩ | ⟨m, hm, rfl⟩
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ag_op d (hX a (by simp)) (hX b (by simp))
    · exact hX y (by simp [hy])
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ag_op d (hX a (by simp)) (hX b (by simp))
    · rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hX y (by simp)
      · exact hX y (by simp [hy])
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ag_neg hp hq (hX a (by simp))
    · exact hX y (by simp [hy])
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · rcases hm with rfl | rfl | ⟨a, ha, rfl | rfl | ⟨b, hb, d, rfl⟩⟩
      · exact ag_M hp hq
      · exact ag_zero p q
      · exact hX y ha
      · exact ag_neg hp hq (hX a ha)
      · exact ag_op d (hX a ha) (hX b hb)
    · exact hX y hy

lemma der_ag {p q : ℕ} (hp : p < 25) (hq : q < 25) : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    (∀ x ∈ X, Ag p q x) → ∀ z ∈ Z, Ag p q z := by
  intro n
  induction n with
  | zero =>
    intro X Z h hX
    have hXZ : X = Z := h
    subst hXZ
    exact hX
  | succ n ih =>
    intro X Z h hX
    obtain ⟨Y, hs, hd⟩ := h
    exact ih Y Z hd (step_ag hp hq hs hX)


def pts : List ℕ := [0, 1, 5, 6, 12, 15, 16, 17, 23]

def Nm : ℕ := 24932252

def sep (X : List ℕ) : Bool :=
  pts.all (fun p =>
    Nat.beq (X.foldl (fun acc x => acc &&& (bif x.testBit p then x else x ^^^ M)) Nm) 0)

lemma pts_ok : ∀ p ∈ pts, p < 25 ∧ T.testBit p = true := by decide

lemma Nm_ok : ∀ q, q < 25 → Nm.testBit q = true → T.testBit q = false := by decide

lemma Nm_lt : Nm < 2 ^ 25 := by decide

lemma fold_bit (p q : ℕ) : ∀ (X : List ℕ) (acc : ℕ),
    (X.foldl (fun acc x => acc &&& (bif x.testBit p then x else x ^^^ M)) acc).testBit q =
      (acc.testBit q && X.all (fun x => (bif x.testBit p then x else x ^^^ M).testBit q)) := by
  intro X
  induction X with
  | nil =>
    intro acc
    simp
  | cons x X ih =>
    intro acc
    simp only [List.foldl_cons, List.all_cons]
    rw [ih, Nat.testBit_and, Bool.and_assoc]

lemma sel_bit (p q x : ℕ) (hq : q < 25)
    (h : (bif x.testBit p then x else x ^^^ M).testBit q = true) : x.testBit p = x.testBit q := by
  cases hx : x.testBit p
  · rw [hx] at h
    simp only [Bool.cond_false, Nat.testBit_xor, M_bit q hq] at h
    cases hb : x.testBit q
    · rfl
    · rw [hb] at h
      simp at h
  · rw [hx] at h
    simp only [Bool.cond_true] at h
    exact h.symm

lemma sep_of_der (n : ℕ) (X : List ℕ) (t : ℕ) (h : Der n (↑X) {t}) (ht : t &&& M = T) :
    sep X = true := by
  unfold sep
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨hp25, hTp⟩ := pts_ok p hp
  by_contra hne
  have hex : ∃ q, (X.foldl (fun acc x => acc &&& (bif x.testBit p then x else x ^^^ M))
      Nm).testBit q = true := by
    by_contra hno
    apply hne
    have h0 : X.foldl (fun acc x => acc &&& (bif x.testBit p then x else x ^^^ M)) Nm = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      cases hb : (X.foldl (fun acc x => acc &&& (bif x.testBit p then x else x ^^^ M))
        Nm).testBit i
      · rfl
      · exact absurd ⟨i, hb⟩ hno
    rw [h0]
    rfl
  obtain ⟨q, hq⟩ := hex
  rw [fold_bit, Bool.and_eq_true, List.all_eq_true] at hq
  obtain ⟨hNq, hall⟩ := hq
  have hq25 : q < 25 := by
    by_contra hge
    have hz : Nm.testBit q = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le Nm_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hz] at hNq
    exact Bool.false_ne_true hNq
  have hTq := Nm_ok q hq25 hNq
  have hag : ∀ x ∈ (↑X : Multiset ℕ), Ag p q x := by
    intro x hx
    exact sel_bit p q x hq25 (hall x (Multiset.mem_coe.mp hx))
  have htt : Ag p q t := der_ag hp25 hq25 n _ _ h hag t (by simp)
  unfold Ag at htt
  have e1 : T.testBit p = t.testBit p := by
    rw [← ht, Nat.testBit_and, M_bit p hp25, Bool.and_true]
  have e2 : T.testBit q = t.testBit q := by
    rw [← ht, Nat.testBit_and, M_bit q hq25, Bool.and_true]
  rw [e1, htt, ← e2, hTq] at hTp
  exact Bool.noConfusion hTp

def Le (p q x : ℕ) : Prop := x.testBit p = true → x.testBit q = true

lemma le_op {p q : ℕ} (d : Bool) {a b : ℕ} (ha : Le p q a) (hb : Le p q b) :
    Le p q (op d a b) := by
  unfold Le at *
  cases d
  · simp only [op, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨ha h.1, hb h.2⟩
  · simp only [op, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (ha h)) (fun h => Or.inr (hb h))

lemma der_le {p q : ℕ} : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    Multiset.card X = Multiset.card Z + n → (∀ x ∈ X, Le p q x) → ∀ z ∈ Z, Le p q z := by
  intro n
  induction n with
  | zero =>
    intro X Z h _ hX
    have hXZ : X = Z := h
    subst hXZ
    exact hX
  | succ n ih =>
    intro X Z h hc hX
    obtain ⟨Y, hs, hd⟩ := h
    have h1 := der_card n Y Z hd
    rcases hs with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨a, R, rfl, rfl⟩ | ⟨m, _, rfl⟩
    · apply ih _ Z hd
      · simp only [Multiset.card_cons] at hc h1 ⊢
        omega
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact le_op d (hX a (by simp)) (hX b (by simp))
        · exact hX y (by simp [hy])
    · exfalso
      simp only [Multiset.card_cons] at hc h1
      omega
    · exfalso
      simp only [Multiset.card_cons] at hc h1
      omega
    · exfalso
      simp only [Multiset.card_cons] at hc h1
      omega

def ones : List ℕ := [0, 1, 5, 6, 12, 15, 16, 17, 23]

def Zm : ℕ := 24932252

def sepm (X : List ℕ) : Bool :=
  ones.all (fun p =>
    Nat.beq (X.foldl (fun acc x => bif x.testBit p then acc &&& x else acc) Zm) 0)

lemma ones_ok : ∀ p ∈ ones, p < 25 ∧ T.testBit p = true := by decide

lemma Zm_ok : ∀ q, q < 25 → Zm.testBit q = true → T.testBit q = false := by decide

lemma Zm_lt : Zm < 2 ^ 25 := by decide

lemma exists_bit {x : ℕ} (h : Nat.beq x 0 ≠ true) : ∃ q, x.testBit q = true := by
  by_contra hno
  apply h
  have h0 : x = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hb : x.testBit i
    · rfl
    · exact absurd ⟨i, hb⟩ hno
  rw [h0]
  rfl

lemma bit_lt {x q : ℕ} (hx : x < 2 ^ 25) (h : x.testBit q = true) : q < 25 := by
  by_contra hge
  have hz : x.testBit q = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hz] at h
  exact Bool.false_ne_true h

lemma foldm_bit (p q : ℕ) : ∀ (X : List ℕ) (acc : ℕ),
    (X.foldl (fun acc x => bif x.testBit p then acc &&& x else acc) acc).testBit q =
      (acc.testBit q && X.all (fun x => !(x.testBit p) || x.testBit q)) := by
  intro X
  induction X with
  | nil =>
    intro acc
    simp
  | cons x X ih =>
    intro acc
    simp only [List.foldl_cons, List.all_cons]
    rw [ih]
    cases hx : x.testBit p
    · simp
    · simp [Nat.testBit_and, Bool.and_assoc]

def tb (x p : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x p) 1) 1

lemma tb_eq (x p : ℕ) : tb x p = x.testBit p := by
  unfold tb
  show Nat.beq ((x >>> p) &&& 1) 1 = (1 &&& (x >>> p) != 0)
  rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> p) with h | h <;> rw [h] <;> rfl

def sepF (X : List ℕ) : Bool :=
  pts.all (fun p =>
    Nat.beq (X.foldl (fun acc x => Nat.land acc (bif tb x p then x else Nat.xor x M)) Nm) 0)

def sepmF (X : List ℕ) : Bool :=
  ones.all (fun p =>
    Nat.beq (X.foldl (fun acc x => bif tb x p then Nat.land acc x else acc) Zm) 0)

lemma sepF_eq (X : List ℕ) : sepF X = sep X := by
  unfold sepF sep
  simp only [tb_eq]
  rfl

lemma sepmF_eq (X : List ℕ) : sepmF X = sepm X := by
  unfold sepmF sepm
  simp only [tb_eq]
  rfl

lemma sepm_fail {Y : List ℕ} (h : sepm Y ≠ true) :
    ∃ p q, p < 25 ∧ q < 25 ∧ T.testBit p = true ∧ T.testBit q = false ∧ ∀ y ∈ Y, Le p q y := by
  by_contra hcon
  apply h
  unfold sepm
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨hp25, hTp⟩ := ones_ok p hp
  by_contra hne
  apply hcon
  obtain ⟨q, hq⟩ := exists_bit hne
  rw [foldm_bit, Bool.and_eq_true, List.all_eq_true] at hq
  obtain ⟨hZq, hall⟩ := hq
  have hq25 : q < 25 := bit_lt Zm_lt hZq
  refine ⟨p, q, hp25, hq25, hTp, Zm_ok q hq25 hZq, ?_⟩
  intro y hy hyp
  have h1 := hall y hy
  rw [hyp] at h1
  simpa using h1

lemma t_contra {t p q : ℕ} (ht : t &&& M = T) (hp : p < 25) (hq : q < 25)
    (hTp : T.testBit p = true) (hTq : T.testBit q = false) (h : Le p q t) : False := by
  have e1 : T.testBit p = t.testBit p := by
    rw [← ht, Nat.testBit_and, M_bit p hp, Bool.and_true]
  have e2 : T.testBit q = t.testBit q := by
    rw [← ht, Nat.testBit_and, M_bit q hq, Bool.and_true]
  rw [e1] at hTp
  have h3 := h hTp
  rw [← e2, hTq] at h3
  exact Bool.noConfusion h3

lemma sepm_of_der (n : ℕ) (X : List ℕ) (t : ℕ) (h : Der n (↑X) {t}) (ht : t &&& M = T)
    (hc : X.length = n + 1) : sepm X = true := by
  by_contra hne
  obtain ⟨p, q, hp, hq, hTp, hTq, hall⟩ := sepm_fail hne
  have htt : Le p q t := der_le n _ _ h
    (by simp only [Multiset.coe_card, Multiset.card_singleton]; omega)
    (fun x hx => hall x (Multiset.mem_coe.mp hx)) t (by simp)
  exact t_contra ht hp hq hTp hTq htt

lemma le_neg {p q : ℕ} (hp : p < 25) (hq : q < 25) {a : ℕ} (h : Le q p a) :
    Le p q (a ^^^ M) := by
  unfold Le at *
  simp only [Nat.testBit_xor, M_bit p hp, M_bit q hq]
  cases hap : a.testBit p <;> cases haq : a.testBit q <;> simp_all

lemma le_of_neg {p q : ℕ} (hp : p < 25) (hq : q < 25) {a : ℕ} (h : Le p q (a ^^^ M)) :
    Le q p a := by
  unfold Le at *
  simp only [Nat.testBit_xor, M_bit p hp, M_bit q hq] at h
  cases hap : a.testBit p <;> cases haq : a.testBit q <;> simp_all

lemma der_unate {t : ℕ} : ∀ (n : ℕ) (X : Multiset ℕ), Der n X {t} → n ≤ Multiset.card X →
    ∃ N P : Multiset ℕ, X = N + P ∧ ∀ p q, p < 25 → q < 25 →
      (∀ x ∈ P, Le p q x) → (∀ x ∈ N, Le q p x) → Le p q t := by
  intro n
  induction n with
  | zero =>
    intro X h _
    have hX : X = {t} := h
    subst hX
    exact ⟨0, {t}, by simp, fun p q _ _ hP _ => hP t (by simp)⟩
  | succ n ih =>
    intro X h hc
    obtain ⟨Y, hs, hd⟩ := h
    have h1 := der_card n Y {t} hd
    simp only [Multiset.card_singleton] at h1
    rcases hs with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨a, R, rfl, rfl⟩ | ⟨m, _, rfl⟩
    · obtain ⟨N', P', hY, hprop⟩ := ih (op d a b ::ₘ R) hd (by
        simp only [Multiset.card_cons] at hc ⊢
        omega)
      have hmem : op d a b ∈ N' + P' := by
        rw [← hY]
        simp
      rcases Multiset.mem_add.mp hmem with hN | hP
      · obtain ⟨N'', rfl⟩ := Multiset.exists_cons_of_mem hN
        have hR : R = N'' + P' := by
          rw [Multiset.cons_add] at hY
          exact (Multiset.cons_inj_right _).mp hY
        refine ⟨a ::ₘ b ::ₘ N'', P', by rw [hR, Multiset.cons_add, Multiset.cons_add], ?_⟩
        intro p q hp hq hP' hN'
        apply hprop p q hp hq hP'
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact le_op d (hN' a (by simp)) (hN' b (by simp))
        · exact hN' x (by simp [hx])
      · obtain ⟨P'', rfl⟩ := Multiset.exists_cons_of_mem hP
        have hR : R = N' + P'' := by
          rw [Multiset.add_cons] at hY
          exact (Multiset.cons_inj_right _).mp hY
        refine ⟨N', a ::ₘ b ::ₘ P'', by rw [hR, Multiset.add_cons, Multiset.add_cons], ?_⟩
        intro p q hp hq hP' hN'
        apply hprop p q hp hq _ hN'
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact le_op d (hP' a (by simp)) (hP' b (by simp))
        · exact hP' x (by simp [hx])
    · refine ⟨0, a ::ₘ b ::ₘ R, by simp, ?_⟩
      intro p q _ _ hP _
      apply der_le n _ _ hd (by
        simp only [Multiset.card_cons, Multiset.card_singleton] at hc h1 ⊢
        omega) _ t (by simp)
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact le_op d (hP a (by simp)) (hP b (by simp))
      · rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hP y (by simp)
        · exact hP y (by simp [hy])
    · refine ⟨{a}, R, by simp, ?_⟩
      intro p q hp hq hP hN
      apply der_le n _ _ hd (by
        simp only [Multiset.card_cons, Multiset.card_singleton] at hc h1 ⊢
        omega) _ t (by simp)
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact le_neg hp hq (hN a (by simp))
      · exact hP y hy
    · exfalso
      simp only [Multiset.card_cons] at h1
      omega

def mix (Y X : List ℕ) : Bool :=
  ones.all (fun p =>
    Nat.beq (X.foldl (fun acc x => Nat.land acc (bif tb x p then x else Nat.xor x M))
      (Y.foldl (fun acc y => bif tb y p then Nat.land acc y else acc) Zm)) 0)

lemma mix_fail {Y X : List ℕ} (h : mix Y X ≠ true) :
    ∃ p q, p < 25 ∧ q < 25 ∧ T.testBit p = true ∧ T.testBit q = false ∧
      (∀ y ∈ Y, Le p q y) ∧ (∀ x ∈ X, x.testBit p = x.testBit q) := by
  by_contra hcon
  apply h
  unfold mix
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨hp25, hTp⟩ := ones_ok p hp
  by_contra hne
  apply hcon
  obtain ⟨q, hq⟩ := exists_bit hne
  have e1 : (fun (acc x : ℕ) => Nat.land acc (bif tb x p then x else Nat.xor x M)) =
      (fun (acc x : ℕ) => acc &&& (bif x.testBit p then x else x ^^^ M)) := by
    funext acc x
    rw [tb_eq]
    rfl
  have e2 : (fun (acc y : ℕ) => bif tb y p then Nat.land acc y else acc) =
      (fun (acc y : ℕ) => bif y.testBit p then acc &&& y else acc) := by
    funext acc y
    rw [tb_eq]
    rfl
  rw [e1, e2, fold_bit, foldm_bit, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true] at hq
  obtain ⟨⟨hZq, hallY⟩, hallX⟩ := hq
  have hq25 : q < 25 := bit_lt Zm_lt hZq
  refine ⟨p, q, hp25, hq25, hTp, Zm_ok q hq25 hZq, ?_, ?_⟩
  · intro y hy hyp
    have h1 := hallY y hy
    rw [hyp] at h1
    simpa using h1
  · intro x hx
    exact sel_bit p q x hq25 (hallX x hx)

def unateAux : List ℕ → List ℕ → Bool
  | [], Y => sepmF Y
  | x :: X, Y => mix Y (x :: X) && (unateAux X (x :: Y) || unateAux X ((x ^^^ M) :: Y))

def unate (X : List ℕ) : Bool := unateAux X []

lemma unateAux_true : ∀ (X Y : List ℕ) (N P : Multiset ℕ), (↑X : Multiset ℕ) = N + P →
    (∀ p q, p < 25 → q < 25 → T.testBit p = true → T.testBit q = false →
      (∀ y ∈ Y, Le p q y) → (∀ x ∈ P, Le p q x) → (∀ x ∈ N, Le q p x) → False) →
    unateAux X Y = true := by
  intro X
  induction X with
  | nil =>
    intro Y N P h H
    have hcard := congrArg Multiset.card h
    simp only [Multiset.coe_nil, Multiset.card_zero, Multiset.card_add] at hcard
    have hN : N = 0 := Multiset.card_eq_zero.mp (by omega)
    have hP : P = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hN
    subst hP
    simp only [unateAux]
    rw [sepmF_eq]
    by_contra hne
    obtain ⟨p, q, hp, hq, hTp, hTq, hall⟩ := sepm_fail hne
    exact H p q hp hq hTp hTq hall (by simp) (by simp)
  | cons x X ih =>
    intro Y N P h H
    have hin : ∀ z, z ∈ N + P → z ∈ x :: X := by
      intro z hz
      have hz' : z ∈ (↑(x :: X) : Multiset ℕ) := by
        rw [h]
        exact hz
      exact Multiset.mem_coe.mp hz'
    have hx : x ∈ N + P := by
      rw [← h]
      simp
    have hmix : mix Y (x :: X) = true := by
      by_contra hne
      obtain ⟨p, q, hp, hq, hTp, hTq, hY, hag⟩ := mix_fail hne
      refine H p q hp hq hTp hTq hY ?_ ?_
      · intro z hz hzp
        rw [← hag z (hin z (Multiset.mem_add.mpr (Or.inr hz)))]
        exact hzp
      · intro z hz hzq
        rw [hag z (hin z (Multiset.mem_add.mpr (Or.inl hz)))]
        exact hzq
    simp only [unateAux, hmix, Bool.true_and, Bool.or_eq_true]
    rw [← Multiset.cons_coe] at h
    rcases Multiset.mem_add.mp hx with hN | hP
    · right
      obtain ⟨N', rfl⟩ := Multiset.exists_cons_of_mem hN
      apply ih _ N' P
      · rw [Multiset.cons_add] at h
        exact (Multiset.cons_inj_right _).mp h
      · intro p q hp hq hTp hTq hY' hP' hN'
        refine H p q hp hq hTp hTq (fun y hy => hY' y (List.mem_cons_of_mem _ hy)) hP' ?_
        intro z hz
        rcases Multiset.mem_cons.mp hz with hzx | hz
        · rw [hzx]
          exact le_of_neg hp hq (hY' (x ^^^ M) (by simp))
        · exact hN' z hz
    · left
      obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hP
      apply ih _ N P'
      · rw [Multiset.add_cons] at h
        exact (Multiset.cons_inj_right _).mp h
      · intro p q hp hq hTp hTq hY' hP'' hN'
        refine H p q hp hq hTp hTq (fun y hy => hY' y (List.mem_cons_of_mem _ hy)) ?_ hN'
        intro z hz
        rcases Multiset.mem_cons.mp hz with hzx | hz
        · rw [hzx]
          exact hY' x (by simp)
        · exact hP'' z hz

lemma unate_of_der (n : ℕ) (X : List ℕ) (t : ℕ) (h : Der n (↑X) {t}) (ht : t &&& M = T)
    (hc : n ≤ X.length) : unate X = true := by
  unfold unate
  obtain ⟨N, P, hNP, hprop⟩ := der_unate n (↑X) h (by simpa using hc)
  apply unateAux_true X [] N P hNP
  intro p q hp hq hTp hTq _ hP hN
  exact t_contra ht hp hq hTp hTq (hprop p q hp hq hP hN)

def goal : List ℕ → Bool
  | [x] => Nat.beq (x &&& M) T
  | _ => false

lemma s_op {s : List ℕ → Bool} {d : Bool} {a b : ℕ} {L : List ℕ} (h : s (op d a b :: L) = true) :
    (s ((a &&& b) :: L) || s ((a ||| b) :: L)) = true := by
  cases d
  · simp only [op, Bool.cond_false] at h
    simp [h]
  · simp only [op, Bool.cond_true] at h
    simp [h]

lemma coe_erase_head {X : List ℕ} {a : ℕ} {R : Multiset ℕ} (h : (↑X : Multiset ℕ) = a ::ₘ R) :
    a ∈ X ∧ (↑(X.erase a) : Multiset ℕ) = R := by
  constructor
  · have : a ∈ (↑X : Multiset ℕ) := by rw [h]; simp
    exact Multiset.mem_coe.mp this
  · rw [← Multiset.coe_erase, h, Multiset.erase_cons_head]

def body (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) : Bool :=
  X.any (fun a => (X.erase a).any (fun b =>
      (Nat.ble a b && (s ((a &&& b) :: (X.erase a).erase b) ||
        s ((a ||| b) :: (X.erase a).erase b)))
      || (lf && (s ((a &&& b) :: X.erase b) || s ((a ||| b) :: X.erase b)))))
  || (lf && X.any (fun a => s ((a ^^^ M) :: X.erase a)))
  || (lg && (s (M :: X) || s (0 :: X) ||
      X.any (fun a => s ((a ^^^ M) :: X) ||
        X.any (fun b => Nat.ble a b && (s ((a &&& b) :: X) || s ((a ||| b) :: X))))))

lemma body_merge (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) (d : Bool) (R : Multiset ℕ)
    (a b : ℕ) (hab : a ≤ b) (hX : (↑X : Multiset ℕ) = a ::ₘ b ::ₘ R)
    (hs : ∀ L : List ℕ, (↑L : Multiset ℕ) = op d a b ::ₘ R → s L = true) :
    body s lf lg X = true := by
  obtain ⟨ha, hXa⟩ := coe_erase_head hX
  obtain ⟨hb, hXb⟩ := coe_erase_head hXa
  have h1 : s (op d a b :: (X.erase a).erase b) = true :=
    hs _ (by rw [← Multiset.cons_coe, hXb])
  unfold body
  rw [Bool.or_eq_true, Bool.or_eq_true]
  left
  left
  rw [List.any_eq_true]
  refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨b, hb, ?_⟩
  rw [Bool.or_eq_true]
  left
  rw [Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le hab, s_op h1⟩

lemma body_grow (s : List ℕ → Bool) (lf : Bool) (X : List ℕ) (d : Bool)
    (a b : ℕ) (hab : a ≤ b) (ha : a ∈ X) (hb : b ∈ X) (h1 : s (op d a b :: X) = true) :
    body s lf true X = true := by
  unfold body
  rw [Bool.or_eq_true]
  right
  rw [Bool.true_and, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le hab, s_op h1⟩

lemma body_complete (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) (Y : Multiset ℕ)
    (hstep : Step (↑X) Y) (hs : ∀ L : List ℕ, (↑L : Multiset ℕ) = Y → s L = true)
    (hlf : Multiset.card Y = X.length → lf = true)
    (hlg : Multiset.card Y = X.length + 1 → lg = true) : body s lf lg X = true := by
  rcases hstep with ⟨d, a, b, R, hX, rfl⟩ | ⟨d, a, b, R, hX, rfl⟩ | ⟨a, R, hX, rfl⟩ | ⟨m, hm, rfl⟩
  · rcases le_total a b with hab | hab
    · exact body_merge s lf lg X d R a b hab hX hs
    · apply body_merge s lf lg X d R b a hab
      · rw [hX, Multiset.cons_swap]
      · intro L hL
        apply hs
        rw [hL, op_comm]
  · obtain ⟨ha, hXa⟩ := coe_erase_head hX
    obtain ⟨hb, _⟩ := coe_erase_head hXa
    have hXb : (↑(X.erase b) : Multiset ℕ) = a ::ₘ R := by
      rw [← Multiset.coe_erase, hX, Multiset.cons_swap, Multiset.erase_cons_head]
    have hl : lf = true := by
      apply hlf
      have h1 := congrArg Multiset.card hX
      simp only [Multiset.coe_card, Multiset.card_cons] at h1 ⊢
      omega
    have h1 : s (op d a b :: X.erase b) = true := hs _ (by rw [← Multiset.cons_coe, hXb])
    unfold body
    rw [Bool.or_eq_true, Bool.or_eq_true]
    left
    left
    rw [List.any_eq_true]
    refine ⟨a, ha, ?_⟩
    rw [List.any_eq_true]
    refine ⟨b, hb, ?_⟩
    rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    exact ⟨hl, s_op h1⟩
  · obtain ⟨ha, hXa⟩ := coe_erase_head hX
    have hl : lf = true := by
      apply hlf
      have h1 := congrArg Multiset.card hX
      simp only [Multiset.coe_card, Multiset.card_cons] at h1 ⊢
      omega
    have h1 : s ((a ^^^ M) :: X.erase a) = true := hs _ (by rw [← Multiset.cons_coe, hXa])
    unfold body
    rw [Bool.or_eq_true, Bool.or_eq_true]
    left
    right
    rw [Bool.and_eq_true]
    refine ⟨hl, ?_⟩
    rw [List.any_eq_true]
    exact ⟨a, ha, h1⟩
  · have hl : lg = true := hlg (by simp)
    subst hl
    have h1 : s (m :: X) = true := hs _ (Multiset.cons_coe m X).symm
    rcases hm with rfl | rfl | ⟨a, ha, hma | rfl | ⟨b, hb, d, rfl⟩⟩
    · unfold body
      simp [h1]
    · unfold body
      simp [h1]
    · have ha' : a ∈ X := Multiset.mem_coe.mp ha
      rw [hma] at h1
      apply body_grow s lf X false a a (le_refl a) ha' ha'
      simp only [op, Bool.cond_false, Nat.and_self]
      exact h1
    · have ha' : a ∈ X := Multiset.mem_coe.mp ha
      unfold body
      rw [Bool.or_eq_true]
      right
      rw [Bool.true_and, Bool.or_eq_true]
      right
      rw [List.any_eq_true]
      refine ⟨a, ha', ?_⟩
      rw [Bool.or_eq_true]
      left
      exact h1
    · have ha' : a ∈ X := Multiset.mem_coe.mp ha
      have hb' : b ∈ X := Multiset.mem_coe.mp hb
      rcases le_total a b with hab | hab
      · exact body_grow s lf X d a b hab ha' hb' h1
      · apply body_grow s lf X d b a hab hb' ha'
        rw [op_comm]
        exact h1

def search : ℕ → List ℕ → Bool
  | 0, X => goal X
  | f + 1, X =>
    goal X || (Nat.ble X.length (f + 2) &&
      (bif Nat.ble X.length f then sepF X else
        bif Nat.ble X.length (f + 1) then unate X else sepmF X) &&
      body (search f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X)

lemma search_succ (f : ℕ) (X : List ℕ) : search (f + 1) X =
    (goal X || (Nat.ble X.length (f + 2) &&
      (bif Nat.ble X.length f then sepF X else
        bif Nat.ble X.length (f + 1) then unate X else sepmF X) &&
      body (search f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X)) := by
  rw [search]

theorem search_complete : ∀ (n fuel : ℕ) (X : List ℕ) (t : ℕ), Der n (↑X) {t} → t &&& M = T →
    n ≤ fuel → search fuel X = true := by
  intro n
  induction n with
  | zero =>
    intro fuel X t h ht _
    have hX : X = [t] := Multiset.coe_eq_singleton.mp h
    subst hX
    cases fuel with
    | zero => simp [search, goal, ht]
    | succ f => simp [search_succ, goal, ht]
  | succ n ih =>
    intro fuel X t h ht hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsz := der_card (n + 1) _ _ h
    simp only [Multiset.coe_card, Multiset.card_singleton] at hsz
    have hsep : (bif Nat.ble X.length f then sepF X else
        bif Nat.ble X.length (f + 1) then unate X else sepmF X) = true := by
      cases hb : Nat.ble X.length f
      · have hgt : ¬ X.length ≤ f := by
          intro hle
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact Bool.noConfusion hb
        simp only [Bool.cond_false]
        cases hb2 : Nat.ble X.length (f + 1)
        · have hgt2 : ¬ X.length ≤ f + 1 := by
            intro hle
            rw [Nat.ble_eq_true_of_le hle] at hb2
            exact Bool.noConfusion hb2
          simp only [Bool.cond_false]
          rw [sepmF_eq]
          exact sepm_of_der (n + 1) X t h ht (by omega)
        · simp only [Bool.cond_true]
          exact unate_of_der (n + 1) X t h ht (by omega)
      · simp only [Bool.cond_true]
        rw [sepF_eq]
        exact sep_of_der (n + 1) X t h ht
    obtain ⟨Y, hstep, hder⟩ := h
    have hszY := der_card n _ _ hder
    simp only [Multiset.card_singleton] at hszY
    have hguard : Nat.ble X.length (f + 2) = true := Nat.ble_eq_true_of_le (by omega)
    have key := body_complete (search f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X Y hstep
      (fun L hL => ih f L t (by rw [hL]; exact hder) ht (by omega))
      (fun hc => Nat.ble_eq_true_of_le (by omega))
      (fun hc => Nat.ble_eq_true_of_le (by omega))
    rw [search_succ, key, hguard, hsep]
    simp

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (fun s => a :: s)

lemma mem_subs : ∀ (l s : List ℕ), s.Sublist l → s ∈ subs l := by
  intro l
  induction l with
  | nil =>
    intro s h
    have : s = [] := List.sublist_nil.mp h
    subst this
    simp [subs]
  | cons a l ih =>
    intro s h
    rw [List.sublist_cons_iff] at h
    simp only [subs, List.mem_append, List.mem_map]
    rcases h with h | ⟨r, rfl, hr⟩
    · exact Or.inl (ih s h)
    · exact Or.inr ⟨r, ih r hr, rfl⟩

def chk : Bool :=
  (subs base).all (fun S => !(search 7 S))

theorem chk_true : chk = true := by decide +kernel

def gm (g : Gate) (w : List ℕ) : ℕ :=
  match g.op, g.inputs with
  | GateOp.and, [] => M
  | GateOp.and, [a] => w.getD a 0
  | GateOp.and, a :: b :: _ => w.getD a 0 &&& w.getD b 0
  | GateOp.or, [] => 0
  | GateOp.or, [a] => w.getD a 0
  | GateOp.or, a :: b :: _ => w.getD a 0 ||| w.getD b 0
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => w.getD a 0 ^^^ M
  | _, _ => 0

def mw (gs : List Gate) : List ℕ := gs.foldl (fun w g => w ++ [gm g w]) base

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map (fun m => m.testBit p)).getD i false = (w.getD i 0).testBit p := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

lemma gm_tb (p : ℕ) (hp : p < 25) (g : Gate) (hg : Ok g) (w : List ℕ) :
    (gm g w).testBit p =
      g.op.eval (g.inputs.map fun i => (w.map (fun m => m.testBit p)).getD i false) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  have hM := M_bit p hp
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_and]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_or]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval, Nat.testBit_xor, hM]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_xor, hM]
      cases w[a]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h

lemma fold_tb (p : ℕ) (hp : p < 25) : ∀ (gs : List Gate) (wm : List ℕ), (∀ g ∈ gs, Ok g) →
    (gs.foldl (fun w g => w ++ [gm g w]) wm).map (fun m => m.testBit p) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (wm.map (fun m => m.testBit p)) := by
  intro gs
  induction gs with
  | nil =>
    intro wm _
    rfl
  | cons g gs ih =>
    intro wm h
    simp only [List.foldl_cons]
    rw [ih (wm ++ [gm g wm]) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    rw [List.map_append, List.map_singleton, gm_tb p hp g (h g (by simp)) wm]

lemma base_tb : ∀ u v : Fin 5,
    base.map (fun m => m.testBit (5 * u.val + v.val)) = oneEach u v := by
  decide

lemma wires_tb (C : Circuit) (hC : FanInTwo C) (u v : Fin 5) :
    (mw C.gates).map (fun m => m.testBit (5 * u.val + v.val)) = C.wires (oneEach u v) := by
  unfold mw Circuit.wires
  rw [fold_tb _ (by omega) C.gates base (fun g hg => hC g hg), base_tb u v]

lemma out_mask (C : Circuit) (hC : FanInTwo C)
    (hR : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8622179 (5 * i.val + j.val)) C) :
    (mw C.gates).getD C.output 0 &&& M = T := by
  have key : ∀ u v : Fin 5, ((mw C.gates).getD C.output 0).testBit (5 * u.val + v.val) =
      T.testBit (5 * u.val + v.val) := by
    intro u v
    have h : C.eval (oneEach u v) = Nat.testBit 8622179 (5 * u.val + v.val) := hR u v
    unfold Circuit.eval at h
    rw [← wires_tb C hC u v, getD_tb] at h
    exact h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 25
  · have h := key ⟨i / 5, by omega⟩ ⟨i % 5, by omega⟩
    have e : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
    simp only [e] at h
    rw [h, M_bit i hi, Bool.and_true]
  · have h1 : M.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : M < 2 ^ 25)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : T.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : T < 2 ^ 25)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2, Bool.and_false]

lemma mw_snoc (gs : List Gate) (g : Gate) : mw (gs ++ [g]) = mw gs ++ [gm g (mw gs)] := by
  simp [mw, List.foldl_append]

lemma mw_length (gs : List Gate) : (mw gs).length = 10 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [mw_snoc]
    simp only [List.length_append, List.length_singleton, ih]
    omega

lemma gate_cases (g : Gate) (hg : Ok g) :
    ((∀ w : List ℕ, gm g w = M) ∨ (∀ w : List ℕ, gm g w = 0)) ∨
    (∃ a ∈ g.inputs, (∀ w : List ℕ, gm g w = w.getD a 0) ∨
      (∀ w : List ℕ, gm g w = w.getD a 0 ^^^ M)) ∨
    (∃ a ∈ g.inputs, ∃ b ∈ g.inputs, a ≠ b ∧ ∃ d, ∀ w : List ℕ,
      gm g w = op d (w.getD a 0) (w.getD b 0)) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inl (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => rfl)⟩)
    | [a, b], _ =>
      by_cases hab : a = b
      · subst hab
        exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => by simp [gm])⟩)
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, hab, false, fun w => by simp [gm, op]⟩)
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inr (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => rfl)⟩)
    | [a, b], _ =>
      by_cases hab : a = b
      · subst hab
        exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => by simp [gm])⟩)
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, hab, true, fun w => by simp [gm, op]⟩)
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inl (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inr (fun w => rfl)⟩)
    | [a, b], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inr (fun w => rfl)⟩)
    | _ :: _ :: _ :: _, h => simp at h

theorem frontier : ∀ (gs : List Gate), (∀ g ∈ gs, Ok g) →
    (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j) →
    ∀ W : Finset ℕ, (∀ w ∈ W, w < 10 + gs.length) →
    ∃ W0 : Finset ℕ, W0 ⊆ Finset.range 10 ∧ ∃ n, n ≤ gs.length ∧
      Der n (W0.val.map (fun i => base.getD i 0)) (W.val.map (fun i => (mw gs).getD i 0)) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ W hW
    refine ⟨W, ?_, 0, le_refl _, rfl⟩
    intro w hw
    have := hW w hw
    simpa using this
  | append_singleton gs g ih =>
    intro hok hrb W hW
    have hok' : ∀ g' ∈ gs, Ok g' := fun g' hg' => hok g' (by simp [hg'])
    have hg : Ok g := hok g (by simp)
    have hrb' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j := by
      intro j hj i hi
      apply hrb j (by simp only [List.length_append, List.length_singleton]; omega) i
      rwa [List.getD_append _ _ _ _ hj]
    have hin : ∀ i ∈ g.inputs, i < 10 + gs.length := by
      intro i hi
      apply hrb gs.length (by simp) i
      rw [List.getD_append_right _ _ _ _ (le_refl _)]
      simpa using hi
    have hlen : (mw gs).length = 10 + gs.length := mw_length gs
    have h1 : ∀ i < 10 + gs.length, (mw (gs ++ [g])).getD i 0 = (mw gs).getD i 0 := by
      intro i hi
      rw [mw_snoc, List.getD_append _ _ _ _ (by omega)]
    have h2 : (mw (gs ++ [g])).getD (10 + gs.length) 0 = gm g (mw gs) := by
      rw [mw_snoc, List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]
    have hmap : ∀ A : Finset ℕ, (∀ w ∈ A, w < 10 + gs.length) →
        A.val.map (fun i => (mw (gs ++ [g])).getD i 0) =
          A.val.map (fun i => (mw gs).getD i 0) := by
      intro A hA
      apply Multiset.map_congr rfl
      intro w hw
      exact h1 w (hA w (Finset.mem_val.mp hw))
    have hlen2 : (gs ++ [g]).length = gs.length + 1 := by simp
    by_cases hNW : (10 + gs.length) ∈ W
    · have hAlt : ∀ w ∈ W.erase (10 + gs.length), w < 10 + gs.length := by
        intro w hw
        have hw' := Finset.mem_erase.mp hw
        have := hW w hw'.2
        rw [hlen2] at this
        have hne := hw'.1
        omega
      have hWval : W.val = (10 + gs.length) ::ₘ (W.erase (10 + gs.length)).val := by
        rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr hNW)]
      have hWmap : W.val.map (fun i => (mw (gs ++ [g])).getD i 0) =
          gm g (mw gs) ::ₘ (W.erase (10 + gs.length)).val.map (fun i => (mw gs).getD i 0) := by
        rw [hWval, Multiset.map_cons, h2, hmap _ hAlt]
      rw [hWmap]
      generalize W.erase (10 + gs.length) = A at hAlt
      have ins : ∀ (a : ℕ) (B : Finset ℕ), a ∉ B →
          (insert a B).val.map (fun i => (mw gs).getD i 0) =
            (mw gs).getD a 0 ::ₘ B.val.map (fun i => (mw gs).getD i 0) := by
        intro a B ha
        rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
      have ers : ∀ (a : ℕ) (B : Finset ℕ), a ∈ B →
          B.val.map (fun i => (mw gs).getD i 0) =
            (mw gs).getD a 0 ::ₘ (B.erase a).val.map (fun i => (mw gs).getD i 0) := by
        intro a B ha
        rw [Finset.erase_val, ← Multiset.map_cons (fun i => (mw gs).getD i 0),
          Multiset.cons_erase (Finset.mem_val.mpr ha)]
      have finish : ∀ (W' : Finset ℕ), (∀ w ∈ W', w < 10 + gs.length) → ∀ Y : Multiset ℕ,
          Step (W'.val.map (fun i => (mw gs).getD i 0)) Y →
          ∃ W0 : Finset ℕ, W0 ⊆ Finset.range 10 ∧ ∃ n, n ≤ (gs ++ [g]).length ∧
            Der n (W0.val.map (fun i => base.getD i 0)) Y := by
        intro W' hW' Y hs
        obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' hrb' W' hW'
        exact ⟨W0, hW0, n + 1, by rw [hlen2]; omega, der_snoc n _ _ _ hD hs⟩
      have hinsLt : ∀ (a : ℕ) (B : Finset ℕ), a < 10 + gs.length →
          (∀ w ∈ B, w < 10 + gs.length) → ∀ w ∈ insert a B, w < 10 + gs.length := by
        intro a B ha hB w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        · exact hB w hw
      rcases gate_cases g hg with (hc | hc) | ⟨a, ha, hu⟩ | ⟨a, ha, b, hb, hab, d, hbin⟩
      · rw [hc]
        exact finish A hAlt _ (Or.inr (Or.inr (Or.inr ⟨M, Or.inl rfl, rfl⟩)))
      · rw [hc]
        exact finish A hAlt _ (Or.inr (Or.inr (Or.inr ⟨0, Or.inr (Or.inl rfl), rfl⟩)))
      · have haN := hin a ha
        by_cases haA : a ∈ A
        · have hmem : (mw gs).getD a 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
            Multiset.mem_map_of_mem _ (Finset.mem_val.mpr haA)
          rcases hu with hu | hu
          · rw [hu]
            exact finish A hAlt _ (Or.inr (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hmem, Or.inl rfl⟩), rfl⟩)))
          · rw [hu]
            exact finish A hAlt _ (Or.inr (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hmem, Or.inr (Or.inl rfl)⟩), rfl⟩)))
        · have hW' := hinsLt a A haN hAlt
          rcases hu with hu | hu
          · rw [hu]
            obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' hrb' (insert a A) hW'
            refine ⟨W0, hW0, n, by rw [hlen2]; omega, ?_⟩
            rw [← ins a A haA]
            exact hD
          · rw [hu]
            apply finish (insert a A) hW'
            rw [ins a A haA]
            exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
      · have haN := hin a ha
        have hbN := hin b hb
        rw [hbin]
        by_cases haA : a ∈ A
        · by_cases hbA : b ∈ A
          · have hma : (mw gs).getD a 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
              Multiset.mem_map_of_mem _ (Finset.mem_val.mpr haA)
            have hmb : (mw gs).getD b 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
              Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hbA)
            exact finish A hAlt _ (Or.inr (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hma, Or.inr (Or.inr ⟨_, hmb, d, rfl⟩)⟩), rfl⟩)))
          · apply finish (insert b A) (hinsLt b A hbN hAlt)
            rw [ins b A hbA, ers a A haA]
            exact Or.inr (Or.inl ⟨d, _, _, _, Multiset.cons_swap _ _ _, rfl⟩)
        · by_cases hbA : b ∈ A
          · apply finish (insert a A) (hinsLt a A haN hAlt)
            rw [ins a A haA, ers b A hbA]
            refine Or.inr (Or.inl ⟨d, (mw gs).getD b 0, (mw gs).getD a 0, _,
              Multiset.cons_swap _ _ _, ?_⟩)
            rw [op_comm]
          · have haB : a ∉ insert b A := by
              intro h
              rcases Finset.mem_insert.mp h with h | h
              · exact hab h
              · exact haA h
            apply finish (insert a (insert b A)) (hinsLt a _ haN (hinsLt b A hbN hAlt))
            rw [ins a _ haB, ins b A hbA]
            exact Or.inl ⟨d, _, _, _, rfl, rfl⟩
    · have hW' : ∀ w ∈ W, w < 10 + gs.length := by
        intro w hw
        have := hW w hw
        rw [hlen2] at this
        have hne : w ≠ 10 + gs.length := fun h => hNW (h ▸ hw)
        omega
      obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' hrb' W hW'
      refine ⟨W0, hW0, n, by rw [hlen2]; omega, ?_⟩
      rw [hmap W hW']
      exact hD

lemma start_list (W0 : Finset ℕ) (h : W0 ⊆ Finset.range 10) :
    ∃ S ∈ subs base, W0.val.map (fun i => base.getD i 0) = (↑S : Multiset ℕ) := by
  have hb : (List.range 10).map (fun i => base.getD i 0) = base := by decide
  have hs : (((List.range 10).filter (fun i => decide (i ∈ W0))).map
      (fun i => base.getD i 0)).Sublist ((List.range 10).map (fun i => base.getD i 0)) :=
    List.Sublist.map _ List.filter_sublist
  rw [hb] at hs
  refine ⟨_, mem_subs _ _ hs, ?_⟩
  have e : W0.val = (↑((List.range 10).filter (fun i => decide (i ∈ W0))) : Multiset ℕ) := by
    apply (Multiset.Nodup.ext W0.nodup
      (Multiset.coe_nodup.mpr (List.nodup_range.filter _))).mpr
    intro x
    simp only [Finset.mem_val, Multiset.mem_coe, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨Finset.mem_range.mp (h hx), hx⟩
    · exact fun hx => hx.2
  rw [e, Multiset.map_coe]

theorem lower (C : Circuit) (h1 : FanInTwo C) (h2 : NestedCover.ReadsBack 10 C)
    (h3 : C.size ≤ 7)
    (h4 : Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 8622179 (5 * i.val + j.val)) C) : False := by
  have hT := out_mask C h1 h4
  have h3' : C.gates.length ≤ 7 := h3
  by_cases hout : C.output < 10 + C.gates.length
  · obtain ⟨W0, hW0, n, hn, hD⟩ := frontier C.gates (fun g hg => h1 g hg)
      (fun j hj i hi => h2 j hj i hi) {C.output} (by simpa using hout)
    simp only [Finset.singleton_val, Multiset.map_singleton] at hD
    obtain ⟨S, hS, hSeq⟩ := start_list W0 hW0
    rw [hSeq] at hD
    have hc := List.all_eq_true.mp chk_true S hS
    simp only [Bool.not_eq_true'] at hc
    have hs := search_complete n 7 S _ hD hT (le_trans hn h3')
    rw [hc] at hs
    exact Bool.false_ne_true hs
  · have h0 : (mw C.gates).getD C.output 0 = 0 :=
      List.getD_eq_default _ _ (by rw [mw_length]; omega)
    rw [h0] at hT
    revert hT
    decide

def W : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.V_meta_123582__k8.Helpers

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.V_meta_123582__k8 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8622179 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8622179 (5 * i.val + j.val)) C →
  8 ≤ C.size)) :=
  ⟨⟨PEqualNP.Outside.V_meta_123582__k8.Helpers.W,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_123582__k8.Helpers.W],
    by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
    by decide,
    by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩,
   fun C h1 h2 h4 => Classical.byContradiction (fun hlt => PEqualNP.Outside.V_meta_123582__k8.Helpers.lower C h1 h2 (by omega) h4)⟩
