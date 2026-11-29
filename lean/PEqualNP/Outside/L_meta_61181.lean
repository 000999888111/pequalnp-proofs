import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61181_aux

def bm (a b c : Bool) : Bool := (a && b) || (c && (a || b))

def bmaj {k : Nat} (g1 g2 g3 : Fin k → Bool) : Fin k → Bool := fun i => bm (g1 i) (g2 i) (g3 i)

def bv (b : Bool) : Fin 3 := if b then 1 else 0

lemma bv_iff : ∀ (x : Fin 3) (b : Bool), x.val = b.toNat ↔ x = bv b := by decide

lemma rd_spec : ∀ y : Fin 3, y.val < 2 → y = bv (decide (y.val = 1)) := by decide

lemma rd_bit : ∀ (y : Fin 3) (b : Bool), y.val = b.toNat → decide (y.val = 1) = b := by decide

lemma bm_aab (a b : Bool) : bm a a b = a := by cases a <;> cases b <;> rfl
lemma bm_aba (a b : Bool) : bm a b a = a := by cases a <;> cases b <;> rfl
lemma bm_baa (a b : Bool) : bm b a a = a := by cases a <;> cases b <;> rfl

lemma bmaj_comm12 {k : Nat} (x y z : Fin k → Bool) : bmaj x y z = bmaj y x z := by
  funext i
  show bm (x i) (y i) (z i) = bm (y i) (x i) (z i)
  cases x i <;> cases y i <;> cases z i <;> rfl

lemma bmaj_rot {k : Nat} (x y z : Fin k → Bool) : bmaj x y z = bmaj z x y := by
  funext i
  show bm (x i) (y i) (z i) = bm (z i) (x i) (y i)
  cases x i <;> cases y i <;> cases z i <;> rfl

lemma b3 : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
lemma bA : ∀ p q r : Bool, p ≠ q → bm p q r ≠ q → r = p := by decide
lemma bB : ∀ p q r : Bool, p ≠ r → bm p q r ≠ r → q = p := by decide
lemma bnn : ∀ p : Bool, (!p) ≠ p := by decide
lemma bneg : ∀ p q : Bool, p ≠ q → q = !p := by decide
lemma bnt : ∀ x : Bool, x ≠ true → x = false := by decide
lemma bnf : ∀ x : Bool, x ≠ false → x = true := by decide

lemma op_bv (o : Fin 3 → Fin 3 → Fin 3 → Fin 3)
    (h1 : ∀ a b, o a a b = a) (h2 : ∀ a b, o a b a = a) (h3 : ∀ a b, o b a a = a)
    (a b c : Bool) : o (bv a) (bv b) (bv c) = bv (bm a b c) := by
  cases a <;> cases b <;> cases c <;> simp [bm, h1, h2, h3]

lemma fin3_cover : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by
  decide

lemma mem3 (o : Fin 3 → Fin 3 → Fin 3 → Fin 3)
    (h1 : ∀ a b, o a a b = a) (h2 : ∀ a b, o a b a = a) (h3 : ∀ a b, o b a a = a)
    (S : Finset (Fin 3)) (a b c : Fin 3) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    o a b c ∈ S := by
  by_cases hab : a = b
  · subst hab
    rw [h1]
    exact ha
  by_cases hac : a = c
  · subst hac
    rw [h2]
    exact ha
  by_cases hbc : b = c
  · subst hbc
    rw [h3]
    exact hb
  rcases fin3_cover a b c (o a b c) hab hac hbc with h | h | h <;> rw [h] <;> assumption

lemma glue {k : Nat} (W : (Fin k → Bool) → Prop)
    (hW : ∀ g1 g2 g3, W g1 → W g2 → W g3 → W (bmaj g1 g2 g3))
    (hne : ∃ g, W g)
    (hs1 : ∀ (g : Fin k → Bool) a, ∃ x, W x ∧ x a = g a)
    (hs2 : ∀ (g : Fin k → Bool) a b, ∃ x, W x ∧ x a = g a ∧ x b = g b) :
    ∀ g, W g := by
  intro g
  have key : ∀ S : Finset (Fin k), ∀ a, ∃ x, W x ∧ x a = g a ∧ ∀ i ∈ S, x i = g i := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro a
      obtain ⟨x, hx, hxa⟩ := hs1 g a
      exact ⟨x, hx, hxa, fun i hi => by simp at hi⟩
    · intro b S hb ih a
      obtain ⟨x1, hx1, hx1a, hx1S⟩ := ih a
      obtain ⟨x2, hx2, hx2b, hx2S⟩ := ih b
      obtain ⟨x3, hx3, hx3a, hx3b⟩ := hs2 g a b
      refine ⟨bmaj x1 x2 x3, hW _ _ _ hx1 hx2 hx3, ?_, ?_⟩
      · show bm (x1 a) (x2 a) (x3 a) = g a
        rw [hx1a, hx3a]
        exact bm_aba _ _
      · intro i hi
        show bm (x1 i) (x2 i) (x3 i) = g i
        rcases Finset.mem_insert.mp hi with h | h
        · rw [h, hx2b, hx3b]
          exact bm_baa _ _
        · rw [hx1S i h, hx2S i h]
          exact bm_aab _ _
  by_cases hk : k = 0
  · subst hk
    obtain ⟨x, hx⟩ := hne
    have : x = g := funext (fun i => i.elim0)
    rw [← this]
    exact hx
  · obtain ⟨x, hx, -, hxS⟩ := key Finset.univ ⟨0, by omega⟩
    have : x = g := funext (fun i => hxS i (Finset.mem_univ i))
    rw [← this]
    exact hx

lemma decomp {k : Nat} (W : (Fin k → Bool) → Prop)
    (hW : ∀ g1 g2 g3, W g1 → W g2 → W (bmaj g1 g2 g3))
    (hne : ∃ g, W g) (g : Fin k → Bool)
    (hs : ∀ i, ∃ x, W x ∧ x i = g i) : W g := by
  have key : ∀ S : Finset (Fin k), ∃ x, W x ∧ ∀ i ∈ S, x i = g i := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, fun i hi => by simp at hi⟩
    · intro a S ha ih
      obtain ⟨x1, hx1, hx1S⟩ := ih
      obtain ⟨x2, hx2, hx2a⟩ := hs a
      refine ⟨bmaj x1 x2 g, hW _ _ _ hx1 hx2, ?_⟩
      intro i hi
      show bm (x1 i) (x2 i) (g i) = g i
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, hx2a]
        exact bm_baa _ _
      · rw [hx1S i h]
        exact bm_aba _ _
  obtain ⟨x, hx, hxS⟩ := key Finset.univ
  have : x = g := funext (fun i => hxS i (Finset.mem_univ i))
  rw [← this]
  exact hx

lemma fixcoord {k : Nat} (W : (Fin k → Bool) → Prop)
    (hW : ∀ g1 g2 g3, W g1 → W g2 → W (bmaj g1 g2 g3))
    (hne : ∃ g, W g) (g : Fin k → Bool) (hg : ¬ W g) :
    ∃ j, ∀ x, W x → x j ≠ g j := by
  by_contra hc
  apply hg
  refine decomp W hW hne g (fun i => ?_)
  by_contra hi
  apply hc
  refine ⟨i, fun x hx hxi => hi ⟨x, hx, hxi⟩⟩

lemma three {k : Nat} (B : Fin 3 → (Fin k → Bool) → Prop) (c d e : Fin 3)
    (cov : ∀ g, B c g ∨ B d g ∨ B e g)
    (pc pd pe : Fin k → Bool) (hpc : B c pc) (hpd : B d pd) (hpe : B e pe)
    (j j' : Fin k) (hj : ∀ x, B c x → x j ≠ pd j) (hj' : ∀ x, B c x → x j' ≠ pe j')
    (H : ∀ x y, B d x → B e y → B c (bmaj pc x y)) : False := by
  have hcj : pc j ≠ pd j := hj pc hpc
  have hcj' : pc j' ≠ pe j' := hj' pc hpc
  have ha : ∀ y, B e y → y j = pc j :=
    fun y hy => bA (pc j) (pd j) (y j) hcj (hj _ (H pd y hpd hy))
  have hb : ∀ x, B d x → x j' = pc j' :=
    fun x hx => bB (pc j') (x j') (pe j') hcj' (hj' _ (H x pe hx hpe))
  rcases cov (fun t => !pc t) with h | h | h
  · exact hj _ h (bneg _ _ hcj).symm
  · exact bnn _ (hb _ h)
  · exact bnn _ (ha _ h)

lemma core {k : Nat} (o : Fin 3 → Fin 3 → Fin 3 → Fin 3)
    (h1 : ∀ a b, o a a b = a) (h2 : ∀ a b, o a b a = a) (h3 : ∀ a b, o b a a = a)
    (L : Finset (Fin 3)) (B : Fin 3 → (Fin k → Bool) → Prop)
    (F1 : ∀ g, ∃ c ∈ L, B c g) (F2 : ∀ c g, B c g → c ∈ L)
    (F3 : ∀ c ∈ L, ∃ g, B c g ∧ ∀ c', B c' g → c' = c)
    (F4 : ∀ c1 c2 c3 g1 g2 g3, B c1 g1 → B c2 g2 → B c3 g3 →
      B (o c1 c2 c3) (bmaj g1 g2 g3)) :
    ∃ f : (Fin k → Bool) → Fin 3,
      ((∃ a, L = {a} ∧ ∀ g, f g = a) ∨
        ∃ i a b, a ≠ b ∧ L = {a, b} ∧ ∀ g, f g = (if g i then b else a)) ∧
      ∀ c g, B c g ↔ c = f g := by
  have finish : ∀ f : (Fin k → Bool) → Fin 3, (∀ c g, B c g → c = f g) →
      ∀ c g, B c g ↔ c = f g := by
    intro f hf c g
    refine ⟨hf c g, fun hc => ?_⟩
    obtain ⟨c', -, hc'⟩ := F1 g
    rw [hc, ← hf c' g hc']
    exact hc'
  have hWc : ∀ c g1 g2 g3, B c g1 → B c g2 → B c (bmaj g1 g2 g3) := by
    intro c g1 g2 g3 hg1 hg2
    obtain ⟨c3, -, hg3⟩ := F1 g3
    have := F4 c c c3 g1 g2 g3 hg1 hg2 hg3
    rwa [h1] at this
  have fx : ∀ c g x0, B c x0 → ¬ B c g → ∃ j, ∀ x, B c x → x j ≠ g j :=
    fun c g x0 hx0 hg => fixcoord (B c) (hWc c) ⟨x0, hx0⟩ g hg
  have hpos : 0 < L.card := by
    obtain ⟨c, hc, -⟩ := F1 (fun _ => false)
    exact Finset.card_pos.mpr ⟨c, hc⟩
  have hle : L.card ≤ 3 := by
    have := Finset.card_le_univ L
    simpa using this
  rcases (by omega : L.card = 1 ∨ L.card = 2 ∨ L.card = 3) with hc1 | hc2 | hc3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    refine ⟨fun _ => a, Or.inl ⟨a, rfl, fun _ => rfl⟩, finish _ ?_⟩
    intro c g hB
    exact Finset.mem_singleton.mp (F2 c g hB)
  · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨pc, hpc, upc⟩ := F3 c (by simp)
    obtain ⟨pd, hpd, upd⟩ := F3 d (by simp)
    obtain ⟨i, hi⟩ := fx d pc pd hpd (fun hh => hcd (upc d hh).symm)
    obtain ⟨j, hj⟩ := fx c pd pc hpc (fun hh => hcd (upd c hh))
    have hij : j = i := by
      by_contra hji
      obtain ⟨l, hl, hB⟩ := F1 (fun t => if t = i then pc i else pd t)
      rcases Finset.mem_insert.mp hl with hl | hl
      · rw [hl] at hB
        exact hj _ hB (by simp [hji])
      · rw [Finset.mem_singleton.mp hl] at hB
        exact hi _ hB (by simp)
    rw [hij] at hj
    have hcx : ∀ x, B c x → x i = pc i := fun x hx => b3 _ _ _ (hj x hx) (hj pc hpc)
    have hdx : ∀ x, B d x → x i = pd i := fun x hx => b3 _ _ _ (hi x hx) (hi pd hpd)
    have hpi : pd i ≠ pc i := hi pd hpd
    rcases Bool.eq_false_or_eq_true (pc i) with hp | hp
    · have hq : pd i = false := bnt _ (by rw [← hp]; exact hpi)
      refine ⟨fun g => if g i then c else d,
        Or.inr ⟨i, d, c, fun h => hcd h.symm, Finset.pair_comm c d, fun _ => rfl⟩, finish _ ?_⟩
      intro l g hB
      rcases Finset.mem_insert.mp (F2 l g hB) with hl | hl
      · rw [hl] at hB ⊢
        simp [hcx g hB, hp]
      · rw [Finset.mem_singleton.mp hl] at hB ⊢
        simp [hdx g hB, hq]
    · have hq : pd i = true := bnf _ (by rw [← hp]; exact hpi)
      refine ⟨fun g => if g i then d else c,
        Or.inr ⟨i, c, d, hcd, rfl, fun _ => rfl⟩, finish _ ?_⟩
      intro l g hB
      rcases Finset.mem_insert.mp (F2 l g hB) with hl | hl
      · rw [hl] at hB ⊢
        simp [hcx g hB, hp]
      · rw [Finset.mem_singleton.mp hl] at hB ⊢
        simp [hdx g hB, hq]
  · obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := Finset.card_eq_three.mp hc3
    exfalso
    have cov : ∀ g, B c g ∨ B d g ∨ B e g := by
      intro g
      obtain ⟨l, hl, hB⟩ := F1 g
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with hl | hl | hl
      · rw [hl] at hB
        exact Or.inl hB
      · rw [hl] at hB
        exact Or.inr (Or.inl hB)
      · rw [hl] at hB
        exact Or.inr (Or.inr hB)
    obtain ⟨pc, hpc, upc⟩ := F3 c (by simp)
    obtain ⟨pd, hpd, upd⟩ := F3 d (by simp)
    obtain ⟨pe, hpe, upe⟩ := F3 e (by simp)
    have ht := F2 _ _ (F4 c d e pc pd pe hpc hpd hpe)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht | ht | ht
    · obtain ⟨j, hj⟩ := fx c pd pc hpc (fun hh => hcd (upd c hh))
      obtain ⟨j', hj'⟩ := fx c pe pc hpc (fun hh => hce (upe c hh))
      refine three B c d e cov pc pd pe hpc hpd hpe j j' hj hj' ?_
      intro x y hx hy
      have := F4 c d e pc x y hpc hx hy
      rwa [ht] at this
    · obtain ⟨j, hj⟩ := fx d pc pd hpd (fun hh => hcd (upc d hh).symm)
      obtain ⟨j', hj'⟩ := fx d pe pd hpd (fun hh => hde (upe d hh))
      refine three B d c e (fun g => by rcases cov g with h | h | h <;> tauto)
        pd pc pe hpd hpc hpe j j' hj hj' ?_
      intro x y hx hy
      have := F4 c d e x pd y hx hpd hy
      rw [ht, bmaj_comm12] at this
      exact this
    · obtain ⟨j, hj⟩ := fx e pc pe hpe (fun hh => hce (upc e hh).symm)
      obtain ⟨j', hj'⟩ := fx e pd pe hpe (fun hh => hde (upd e hh).symm)
      refine three B e c d (fun g => by rcases cov g with h | h | h <;> tauto)
        pe pc pd hpe hpc hpd j j' hj hj' ?_
      intro x y hx hy
      have := F4 c d e x y pe hx hy hpe
      rw [ht, bmaj_rot] at this
      exact this

abbrev Lift {n k : Nat} (ok : (Fin n → Fin 3) → Prop) (port : Fin k → Fin n)
    (D : Fin n → Finset (Fin 3)) (g : Fin k → Bool) (h : Fin n → Fin 3) : Prop :=
  ok h ∧ (∀ v, h v ∈ D v) ∧ ∀ i, h (port i) = bv (g i)

abbrev Cov {n k : Nat} (ok : (Fin n → Fin 3) → Prop) (port : Fin k → Fin n)
    (D : Fin n → Finset (Fin 3)) : Prop :=
  ∀ g, ∃ h, Lift ok port D g h

def sz {n : Nat} (D : Fin n → Finset (Fin 3)) : Nat := Finset.univ.sum (fun w => (D w).card)

lemma liftUpd {n k : Nat} (ok : (Fin n → Fin 3) → Prop) (port : Fin k → Fin n)
    (D : Fin n → Finset (Fin 3)) (v : Fin n) (c : Fin 3) (g : Fin k → Bool)
    (h : Fin n → Fin 3) (hl : Lift ok port D g h) (hv : h v ≠ c) :
    Lift ok port (Function.update D v ((D v).erase c)) g h := by
  refine ⟨hl.1, fun w => ?_, hl.2.2⟩
  by_cases hw : w = v
  · subst hw
    rw [Function.update_apply, if_pos rfl]
    exact Finset.mem_erase.mpr ⟨hv, hl.2.1 w⟩
  · rw [Function.update_apply, if_neg hw]
    exact hl.2.1 w

lemma sz_lt {n : Nat} (D : Fin n → Finset (Fin 3)) (v : Fin n) (c : Fin 3) (hc : c ∈ D v) :
    sz (Function.update D v ((D v).erase c)) < sz D := by
  unfold sz
  apply Finset.sum_lt_sum
  · intro w _
    by_cases hw : w = v
    · subst hw
      rw [Function.update_apply, if_pos rfl]
      exact Finset.card_erase_le
    · rw [Function.update_apply, if_neg hw]
  · refine ⟨v, Finset.mem_univ _, ?_⟩
    rw [Function.update_apply, if_pos rfl]
    exact Finset.card_erase_lt_of_mem hc

lemma liftMaj {n k : Nat} (ok : (Fin n → Fin 3) → Prop) (port : Fin k → Fin n)
    (op : Fin n → Fin 3 → Fin 3 → Fin 3 → Fin 3)
    (h1 : ∀ v a b, op v a a b = a) (h2 : ∀ v a b, op v a b a = a)
    (h3 : ∀ v a b, op v b a a = a)
    (hcl : ∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v)))
    (D : Fin n → Finset (Fin 3)) (g1 g2 g3 : Fin k → Bool) (x1 x2 x3 : Fin n → Fin 3)
    (l1 : Lift ok port D g1 x1) (l2 : Lift ok port D g2 x2) (l3 : Lift ok port D g3 x3) :
    Lift ok port D (bmaj g1 g2 g3) (fun v => op v (x1 v) (x2 v) (x3 v)) := by
  refine ⟨hcl _ _ _ l1.1 l2.1 l3.1, fun w => mem3 (op w) (h1 w) (h2 w) (h3 w) (D w) _ _ _
    (l1.2.1 w) (l2.2.1 w) (l3.2.1 w), fun i => ?_⟩
  show op (port i) (x1 (port i)) (x2 (port i)) (x3 (port i)) = bv (bm (g1 i) (g2 i) (g3 i))
  rw [l1.2.2 i, l2.2.2 i, l3.2.2 i]
  exact op_bv (op (port i)) (h1 _) (h2 _) (h3 _) _ _ _

theorem main (n k : Nat) (ok : (Fin n → Fin 3) → Prop) (port : Fin k → Fin n)
    (op : Fin n → Fin 3 → Fin 3 → Fin 3 → Fin 3)
    (hop : ∀ v a b, op v a a b = a ∧ op v a b a = a ∧ op v b a a = a)
    (hcl : ∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v)))
    (hex : ∃ x, ok x)
    (hpt : ∀ x, ok x → ∀ i, (x (port i)).val < 2)
    (hone : ∀ i (a : Bool), ∃ x, ok x ∧ (x (port i)).val = a.toNat)
    (htwo : ∀ i j, i ≠ j → ∀ a b : Bool,
      ∃ x, ok x ∧ (x (port i)).val = a.toNat ∧ (x (port j)).val = b.toNat) :
    ∃ (D : Fin n → Finset (Fin 3)) (pick : (Fin k → Bool) → Fin n → Fin 3),
      (∀ v, (∃ a, D v = {a} ∧ ∀ g, pick g v = a) ∨
        ∃ i a b, a ≠ b ∧ D v = {a,b} ∧ ∀ g, pick g v = (if g i then b else a)) ∧
      ∀ g h, (ok h ∧ (∀ v, h v ∈ D v) ∧ (∀ i, (h (port i)).val = (g i).toNat)) ↔
        h = pick g := by
  classical
  have h1 : ∀ v a b, op v a a b = a := fun v a b => (hop v a b).1
  have h2 : ∀ v a b, op v a b a = a := fun v a b => (hop v a b).2.1
  have h3 : ∀ v a b, op v b a a = a := fun v a b => (hop v a b).2.2
  have W1 : ∀ x, ok x → ∀ i, x (port i) = bv (decide ((x (port i)).val = 1)) :=
    fun x hx i => rd_spec _ (hpt x hx i)
  have hall : ∀ g : Fin k → Bool, ∃ x, ok x ∧ ∀ i, x (port i) = bv (g i) := by
    refine glue (fun g => ∃ x, ok x ∧ ∀ i, x (port i) = bv (g i)) ?_ ?_ ?_ ?_
    · rintro g1 g2 g3 ⟨x1, hx1, e1⟩ ⟨x2, hx2, e2⟩ ⟨x3, hx3, e3⟩
      refine ⟨fun v => op v (x1 v) (x2 v) (x3 v), hcl _ _ _ hx1 hx2 hx3, fun i => ?_⟩
      show op (port i) (x1 (port i)) (x2 (port i)) (x3 (port i)) = bv (bm (g1 i) (g2 i) (g3 i))
      rw [e1 i, e2 i, e3 i]
      exact op_bv (op (port i)) (h1 _) (h2 _) (h3 _) _ _ _
    · obtain ⟨x, hx⟩ := hex
      exact ⟨fun i => decide ((x (port i)).val = 1), x, hx, W1 x hx⟩
    · intro g a
      obtain ⟨x, hx, hxa⟩ := hone a (g a)
      exact ⟨fun i => decide ((x (port i)).val = 1), ⟨x, hx, W1 x hx⟩, rd_bit _ _ hxa⟩
    · intro g a b
      by_cases hab : a = b
      · subst hab
        obtain ⟨x, hx, hxa⟩ := hone a (g a)
        exact ⟨fun i => decide ((x (port i)).val = 1), ⟨x, hx, W1 x hx⟩,
          rd_bit _ _ hxa, rd_bit _ _ hxa⟩
      · obtain ⟨x, hx, hxa, hxb⟩ := htwo a b hab (g a) (g b)
        exact ⟨fun i => decide ((x (port i)).val = 1), ⟨x, hx, W1 x hx⟩,
          rd_bit _ _ hxa, rd_bit _ _ hxb⟩
  have hcovU : Cov ok port (fun _ => Finset.univ) := by
    intro g
    obtain ⟨x, hx, hxp⟩ := hall g
    exact ⟨x, hx, fun _ => Finset.mem_univ _, hxp⟩
  have hexm : ∃ m, ∃ D, Cov ok port D ∧ sz D = m := ⟨_, _, hcovU, rfl⟩
  obtain ⟨D, hD, hDm⟩ := Nat.find_spec hexm
  have hmin : ∀ D', Cov ok port D' → sz D ≤ sz D' := by
    intro D' hD'
    rw [hDm]
    exact Nat.find_min' hexm ⟨D', hD', rfl⟩
  have hv : ∀ v, ∃ f : (Fin k → Bool) → Fin 3,
      ((∃ a, D v = {a} ∧ ∀ g, f g = a) ∨
        ∃ i a b, a ≠ b ∧ D v = {a, b} ∧ ∀ g, f g = (if g i then b else a)) ∧
      ∀ c g, (∃ h, Lift ok port D g h ∧ h v = c) ↔ c = f g := by
    intro v
    refine core (op v) (h1 v) (h2 v) (h3 v) (D v)
      (fun c g => ∃ h, Lift ok port D g h ∧ h v = c) ?_ ?_ ?_ ?_
    · intro g
      obtain ⟨h, hl⟩ := hD g
      exact ⟨h v, hl.2.1 v, h, hl, rfl⟩
    · rintro c g ⟨h, hl, rfl⟩
      exact hl.2.1 v
    · intro c hc
      by_contra hno
      have hnc : ¬ Cov ok port (Function.update D v ((D v).erase c)) := by
        intro hc'
        have e1 := hmin _ hc'
        have e2 := sz_lt D v c hc
        omega
      apply hnc
      intro g
      by_cases hg : ∃ h0, Lift ok port D g h0 ∧ h0 v ≠ c
      · obtain ⟨h0, hl0, hv0⟩ := hg
        exact ⟨h0, liftUpd ok port D v c g h0 hl0 hv0⟩
      · exfalso
        apply hno
        have hg' : ∀ h0, Lift ok port D g h0 → h0 v = c :=
          fun h0 hl => Classical.byContradiction (fun hne => hg ⟨h0, hl, hne⟩)
        obtain ⟨h0, hl0⟩ := hD g
        refine ⟨g, ⟨h0, hl0, hg' h0 hl0⟩, ?_⟩
        rintro c' ⟨h', hl', rfl⟩
        exact hg' h' hl'
    · rintro c1 c2 c3 g1 g2 g3 ⟨x1, l1, rfl⟩ ⟨x2, l2, rfl⟩ ⟨x3, l3, rfl⟩
      exact ⟨_, liftMaj ok port op h1 h2 h3 hcl D g1 g2 g3 x1 x2 x3 l1 l2 l3, rfl⟩
  choose f hf using hv
  refine ⟨D, fun g v => f v g, fun v => (hf v).1, ?_⟩
  have fwd : ∀ g h, Lift ok port D g h → h = fun v => f v g := by
    intro g h hl
    funext v
    exact ((hf v).2 (h v) g).mp ⟨h, hl, rfl⟩
  intro g h
  constructor
  · rintro ⟨hok, hmem, hp⟩
    exact fwd g h ⟨hok, hmem, fun i => (bv_iff _ _).mp (hp i)⟩
  · intro hh
    subst hh
    obtain ⟨h0, hl0⟩ := hD g
    have e := fwd g h0 hl0
    subst e
    exact ⟨hl0.1, hl0.2.1, fun i => (bv_iff _ _).mpr (hl0.2.2 i)⟩

end PEqualNP.Outside.L_meta_61181_aux

theorem PEqualNP.Outside.L_meta_61181 : ∀ n k : Nat, let P := Fin n
  let I := Fin k
  let H := P → Fin 3
  let Word := I → Bool
  ∀ (ok : H → Prop) (port : I → P) (op : P → Fin 3 → Fin 3 → Fin 3 → Fin 3),
    (∀ v a b, op v a a b = a ∧ op v a b a = a ∧ op v b a a = a) →
    (∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v))) →
    (∃ x, ok x) →
    (∀ x, ok x → ∀ i, (x (port i)).val < 2) →
    (∀ i (a : Bool), ∃ x, ok x ∧ (x (port i)).val = a.toNat) →
    (∀ i j, i ≠ j → ∀ a b : Bool,
      ∃ x, ok x ∧ (x (port i)).val = a.toNat ∧ (x (port j)).val = b.toNat) →
    ∃ (D : P → Finset (Fin 3)) (pick : Word → H),
      (∀ v, (∃ a, D v = {a} ∧ ∀ g, pick g v = a) ∨
        ∃ i a b, a ≠ b ∧ D v = {a,b} ∧ ∀ g, pick g v = (if g i then b else a)) ∧
      ∀ g h, (ok h ∧ (∀ v, h v ∈ D v) ∧ (∀ i, (h (port i)).val = (g i).toNat)) ↔ h = pick g := by
  intro n k
  exact PEqualNP.Outside.L_meta_61181_aux.main n k
