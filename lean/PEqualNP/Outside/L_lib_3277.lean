import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3277

theorem main {X Y P Q : Type} {dX : DecidableEq X} {dY : DecidableEq Y}
    (L : Finset X → Finset Y → P → Q → ℕ) (LX : Finset X → ℕ → ℕ) (LY : Finset Y → ℕ → ℕ)
    (hleaf : ∀ U V p q h k, LX U h * LY V k ≤ L U V p q)
    (hatt : ∀ U V, ∃ p q, L U V p q = LX U 0 * LY V 0)
    (hX1 : ∀ U Z h, LX U (h+1) ≤ LX (U ∩ Z) h + LX (U \ Z) h)
    (hX2 : ∀ U h, ∃ Z, LX (U ∩ Z) h + LX (U \ Z) h ≤ LX U (h+1))
    (hY1 : ∀ V Z k, LY V (k+1) ≤ LY (V ∩ Z) k + LY (V \ Z) k)
    (hY2 : ∀ V k, ∃ Z, LY (V ∩ Z) k + LY (V \ Z) k ≤ LY V (k+1))
    (c d : ℕ) (S : Finset X) (T : Finset Y) :
    (∀ G : ℕ → ℕ → Finset X → Finset Y → ℕ → Prop,
        (∀ h k U V p q, G h k U V (L U V p q)) →
        (∀ h k U V (Z : Finset X) m n,
          G h k (U ∩ Z) V m → G h k (U \ Z) V n → G (h+1) k U V (m+n)) →
        (∀ h k U V (Z : Finset Y) m n,
          G h k U (V ∩ Z) m → G h k U (V \ Z) n → G h (k+1) U V (m+n)) →
        G c d S T (LX S c * LY T d)) ∧
    ∀ err, (∀ G : ℕ → ℕ → Finset X → Finset Y → ℕ → Prop,
        (∀ h k U V p q, G h k U V (L U V p q)) →
        (∀ h k U V (Z : Finset X) m n,
          G h k (U ∩ Z) V m → G h k (U \ Z) V n → G (h+1) k U V (m+n)) →
        (∀ h k U V (Z : Finset Y) m n,
          G h k U (V ∩ Z) m → G h k U (V \ Z) n → G h (k+1) U V (m+n)) →
        G c d S T err) → LX S c * LY T d ≤ err := by
  constructor
  · intro G hL hA hB
    have k0 : ∀ k V U, G 0 k U V (LX U 0 * LY V k) := by
      intro k
      induction k with
      | zero =>
        intro V U
        obtain ⟨p, q, e⟩ := hatt U V
        rw [← e]
        exact hL 0 0 U V p q
      | succ k ih =>
        intro V U
        obtain ⟨Z, hZ⟩ := hY2 V k
        have e : LY (V ∩ Z) k + LY (V \ Z) k = LY V (k+1) := le_antisymm hZ (hY1 V Z k)
        have := hB 0 k U V Z _ _ (ih (V ∩ Z) U) (ih (V \ Z) U)
        rwa [← Nat.mul_add, e] at this
    have all : ∀ h U k V, G h k U V (LX U h * LY V k) := by
      intro h
      induction h with
      | zero => intro U k V; exact k0 k V U
      | succ h ih =>
        intro U k V
        obtain ⟨Z, hZ⟩ := hX2 U h
        have e : LX (U ∩ Z) h + LX (U \ Z) h = LX U (h+1) := le_antisymm hZ (hX1 U Z h)
        have := hA h k U V Z _ _ (ih (U ∩ Z) k V) (ih (U \ Z) k V)
        rwa [← Nat.add_mul, e] at this
    exact all c S d T
  · intro err hc
    apply hc (fun h k U V e => LX U h * LY V k ≤ e)
    · exact fun h k U V p q => hleaf U V p q h k
    · intro h k U V Z m n h1 h2
      have := Nat.mul_le_mul_right (LY V k) (hX1 U Z h)
      rw [Nat.add_mul] at this
      omega
    · intro h k U V Z m n h1 h2
      have := Nat.mul_le_mul_left (LX U h) (hY1 V Z k)
      rw [Nat.mul_add] at this
      omega

theorem bool_key : ∀ A B C D : Bool, A ≠ Bool.xor C D →
    (Bool.xor B C ≠ (A && true) ∨ Bool.xor B D ≠ (A && false)) := by decide

theorem arith (n1 n0 S1 S0 m ct : ℕ) (H : n1 * (n0 * m) ≤ n0 * S1 + n1 * S0)
    (h1 : ct ≤ n1) (h0 : ct ≤ n0) : m * ct ≤ S1 + S0 := by
  rcases le_total n1 n0 with h | h
  · have h2 : n0 * (m * ct) ≤ n0 * (S1 + S0) := by
      calc n0 * (m * ct) ≤ n0 * (m * n1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = n1 * (n0 * m) := by ring
        _ ≤ n0 * S1 + n1 * S0 := H
        _ ≤ n0 * S1 + n0 * S0 := by have := Nat.mul_le_mul_right S0 h; omega
        _ = n0 * (S1 + S0) := by ring
    rcases Nat.eq_zero_or_pos n0 with e | e
    · have : ct = 0 := by omega
      simp [this]
    · exact Nat.le_of_mul_le_mul_left h2 e
  · have h2 : n1 * (m * ct) ≤ n1 * (S1 + S0) := by
      calc n1 * (m * ct) ≤ n1 * (m * n0) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h0)
        _ = n1 * (n0 * m) := by ring
        _ ≤ n0 * S1 + n1 * S0 := H
        _ ≤ n1 * S1 + n1 * S0 := by have := Nat.mul_le_mul_right S1 h; omega
        _ = n1 * (S1 + S0) := by ring
    rcases Nat.eq_zero_or_pos n1 with e | e
    · have : ct = 0 := by omega
      simp [this]
    · exact Nat.le_of_mul_le_mul_left h2 e

theorem core {X Y : Type} [DecidableEq X] (U : Finset X) (V : Finset Y)
    (a p : X → Bool) (b q : Y → Bool) (s t : Bool)
    (hs : ∀ s', (U.filter (fun x => a x ≠ s)).card ≤ (U.filter (fun x => a x ≠ s')).card)
    (ht : ∀ t', (V.filter (fun y => b y ≠ t)).card ≤ (V.filter (fun y => b y ≠ t')).card)
    {dP : DecidablePred (fun xy : X × Y => Bool.xor (p xy.1) (q xy.2) ≠ (a xy.1 && b xy.2))} :
    (U.filter (fun x => a x ≠ s)).card * (V.filter (fun y => b y ≠ t)).card ≤
      (@Finset.filter _ (fun xy : X × Y => Bool.xor (p xy.1) (q xy.2) ≠ (a xy.1 && b xy.2))
        dP (U ×ˢ V)).card := by
  obtain rfl : dP = (fun (xy : X × Y) => @instDecidableNot _
      (instDecidableEqBool (Bool.xor (p xy.1) (q xy.2)) (a xy.1 && b xy.2))) :=
    Subsingleton.elim _ _
  set e : Y → ℕ := fun y => (U.filter (fun x => Bool.xor (p x) (q y) ≠ (a x && b y))).card
    with he
  have step1 : ((U ×ˢ V).filter
      (fun xy : X × Y => Bool.xor (p xy.1) (q xy.2) ≠ (a xy.1 && b xy.2))).card
      = ∑ y ∈ V, e y := by
    rw [Finset.card_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl (fun y _ => (Finset.card_filter _ _).symm)
  set B1 := V.filter (fun y => b y ≠ false) with hB1
  set B0 := V.filter (fun y => b y ≠ true) with hB0
  have step2 : ∑ y ∈ V, e y = ∑ y ∈ B1, e y + ∑ y ∈ B0, e y := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun y => b y ≠ false) e]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    exact Finset.filter_congr (fun y _ => by cases b y <;> simp)
  have pair : ∀ y1 ∈ B1, ∀ y0 ∈ B0, (U.filter (fun x => a x ≠ s)).card ≤ e y1 + e y0 := by
    intro y1 h1 y0 h0
    have hb1 : b y1 = true := by
      have := (Finset.mem_filter.1 h1).2; cases h : b y1 <;> simp_all
    have hb0 : b y0 = false := by
      have := (Finset.mem_filter.1 h0).2; cases h : b y0 <;> simp_all
    calc (U.filter (fun x => a x ≠ s)).card
        ≤ (U.filter (fun x => a x ≠ Bool.xor (q y1) (q y0))).card := hs _
      _ ≤ ((U.filter (fun x => Bool.xor (p x) (q y1) ≠ (a x && b y1))) ∪
            (U.filter (fun x => Bool.xor (p x) (q y0) ≠ (a x && b y0)))).card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxU, hne⟩
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, hb1, hb0]
          rcases bool_key (a x) (p x) (q y1) (q y0) hne with h | h
          · exact Or.inl ⟨hxU, h⟩
          · exact Or.inr ⟨hxU, h⟩
      _ ≤ e y1 + e y0 := Finset.card_union_le _ _
  have H : ∑ y1 ∈ B1, ∑ y0 ∈ B0, (U.filter (fun x => a x ≠ s)).card ≤
      ∑ y1 ∈ B1, ∑ y0 ∈ B0, (e y1 + e y0) :=
    Finset.sum_le_sum (fun y1 h1 => Finset.sum_le_sum (fun y0 h0 => pair y1 h1 y0 h0))
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at H
  rw [step1, step2]
  exact arith B1.card B0.card _ _ _ _ H (ht false) (ht true)

noncomputable def cost {X I : Type} [Fintype I] (f : X → I → Bool) (α : I → ℕ)
    (dB : ∀ a b : Bool, Decidable (a = b)) (S : Finset X) (h : ℕ)
    (z : (X → (Fin h → Bool)) × ((Fin h → Bool) → I → Bool)) : ℕ :=
  ∑ x ∈ S, ∑ i : I, @ite ℕ (f x i = z.2 (z.1 x) i) (dB _ _) 0 (α i)

noncomputable def lx {X I : Type} [Fintype I] (f : X → I → Bool) (α : I → ℕ)
    (dB : ∀ a b : Bool, Decidable (a = b)) (S : Finset X) (h : ℕ) : ℕ :=
  sInf (Set.range (fun z : (X → (Fin h → Bool)) × ((Fin h → Bool) → I → Bool) =>
        ∑ x ∈ S, ∑ i : I, @ite ℕ (f x i = z.2 (z.1 x) i) (dB _ _) 0 (α i)))

theorem lx_le {X I : Type} [Fintype I] (f : X → I → Bool) (α : I → ℕ)
    (dB : ∀ a b : Bool, Decidable (a = b)) (S : Finset X) (h : ℕ) z :
    lx f α dB S h ≤ cost f α dB S h z := Nat.sInf_le ⟨z, rfl⟩

theorem lx_mem {X I : Type} [Fintype I] (f : X → I → Bool) (α : I → ℕ)
    (dB : ∀ a b : Bool, Decidable (a = b)) (S : Finset X) (h : ℕ) :
    ∃ z, cost f α dB S h z = lx f α dB S h := Nat.sInf_mem (Set.range_nonempty _)

theorem sum_split {X : Type} [DecidableEq X] (U Z : Finset X) (F : X → ℕ) :
    ∑ x ∈ U, F x = ∑ x ∈ U ∩ Z, F x + ∑ x ∈ U \ Z, F x := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 (fun x h1 h2 => by
    rw [Finset.mem_inter] at h1; rw [Finset.mem_sdiff] at h2; exact h2.2 h1.2))]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem glue {X I : Type} [DecidableEq X] {h : ℕ} (Z : Finset X)
    (z1 z2 : (X → (Fin h → Bool)) × ((Fin h → Bool) → I → Bool)) :
    ∃ z : (X → (Fin (h+1) → Bool)) × ((Fin (h+1) → Bool) → I → Bool),
      (∀ x, x ∈ Z → z.2 (z.1 x) = z1.2 (z1.1 x)) ∧
      (∀ x, x ∉ Z → z.2 (z.1 x) = z2.2 (z2.1 x)) := by
  refine ⟨(fun x => (Fin.cons (decide (x ∈ Z)) (if x ∈ Z then z1.1 x else z2.1 x) :
      Fin (h+1) → Bool),
    fun w => if w 0 = true then z1.2 (Fin.tail w) else z2.2 (Fin.tail w)), ?_, ?_⟩
  · intro x hx; simp [hx]
  · intro x hx; simp [hx]

def child {X I : Type} {h : ℕ} (b : Bool)
    (z : (X → (Fin (h+1) → Bool)) × ((Fin (h+1) → Bool) → I → Bool)) :
    (X → (Fin h → Bool)) × ((Fin h → Bool) → I → Bool) :=
  (fun x => Fin.tail (z.1 x), fun w => z.2 (Fin.cons b w))

theorem unglue {X I : Type} {h : ℕ} (b : Bool)
    (z : (X → (Fin (h+1) → Bool)) × ((Fin (h+1) → Bool) → I → Bool)) :
    ∀ x, z.1 x 0 = b → (child b z).2 ((child b z).1 x) = z.2 (z.1 x) := by
  intro x hx
  have e : (Fin.cons (z.1 x 0) (Fin.tail (z.1 x)) : Fin (h+1) → Bool) = z.1 x :=
    Fin.cons_self_tail _
  rw [hx] at e
  unfold child
  simp only
  rw [e]

theorem hX1 {X I : Type} [Fintype I] [dX : DecidableEq X] (f : X → I → Bool) (α : I → ℕ)
    (dB : ∀ a b : Bool, Decidable (a = b)) :
    ∀ U Z h, lx f α dB U (h+1) ≤ lx f α dB (U ∩ Z) h + lx f α dB (U \ Z) h := by
  intro U Z h
  obtain ⟨z1, e1⟩ := lx_mem f α dB (U ∩ Z) h
  obtain ⟨z2, e2⟩ := lx_mem f α dB (U \ Z) h
  obtain ⟨z, k1, k2⟩ := glue Z z1 z2
  rw [← e1, ← e2]
  refine (lx_le f α dB U (h+1) z).trans (le_of_eq ?_)
  unfold cost
  rw [sum_split U Z]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    rw [k1 x (Finset.mem_inter.1 hx).2]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [k2 x (Finset.mem_sdiff.1 hx).2]

theorem hX2 {X I : Type} [Fintype I] [dX : DecidableEq X] (f : X → I → Bool) (α : I → ℕ)
    (dB : ∀ a b : Bool, Decidable (a = b)) :
    ∀ U h, ∃ Z, lx f α dB (U ∩ Z) h + lx f α dB (U \ Z) h ≤ lx f α dB U (h+1) := by
  intro U h
  obtain ⟨z, e⟩ := lx_mem f α dB U (h+1)
  refine ⟨U.filter (fun x => z.1 x 0 = true), ?_⟩
  rw [← e]
  refine (Nat.add_le_add (lx_le f α dB _ h (child true z))
    (lx_le f α dB _ h (child false z))).trans (le_of_eq ?_)
  unfold cost
  rw [sum_split U (U.filter (fun x => z.1 x 0 = true))]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
    rw [unglue true z x hx']
  · apply Finset.sum_congr rfl
    intro x hx
    have hx1 := Finset.mem_sdiff.1 hx
    have hx' : z.1 x 0 = false := by
      cases h' : z.1 x 0
      · rfl
      · exact absurd (Finset.mem_filter.2 ⟨hx1.1, h'⟩) hx1.2
    rw [unglue false z x hx']

def maj {X : Type} (U : Finset X) (a : X → Bool) : Bool :=
  if (U.filter (fun x => a x ≠ true)).card ≤ (U.filter (fun x => a x ≠ false)).card
  then true else false

theorem maj_spec {X : Type} (U : Finset X) (a : X → Bool) :
    ∀ s', (U.filter (fun x => a x ≠ maj U a)).card ≤ (U.filter (fun x => a x ≠ s')).card := by
  intro s'
  by_cases h : (U.filter (fun x => a x ≠ true)).card ≤ (U.filter (fun x => a x ≠ false)).card
  · rw [maj, if_pos h]; cases s' <;> omega
  · rw [maj, if_neg h]; cases s' <;> omega

theorem cnt_lemma {X : Type} (U : Finset X) (a : X → Bool) (s : Bool) (w : ℕ) :
    ∑ x ∈ U, (if a x = s then 0 else w) = w * (U.filter (fun x => a x ≠ s)).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a x = s <;> simp [h]

theorem lx_le_maj {X I : Type} [Fintype I] (f : X → I → Bool) (α : I → ℕ)
    (U : Finset X) (h : ℕ) :
    lx f α (fun a b => instDecidableEqBool a b) U h ≤ ∑ i, α i * (U.filter (fun x => f x i ≠ maj U (fun x => f x i))).card := by
  refine (lx_le f α _ U h (fun _ _ => false, fun _ i => maj U (fun x => f x i))).trans
    (le_of_eq ?_)
  unfold cost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact cnt_lemma U (fun x => f x i) _ _

theorem lx0 {X I : Type} [Fintype I] (f : X → I → Bool) (α : I → ℕ)
    (U : Finset X) :
    ∃ D : I → Bool, lx f α (fun a b => instDecidableEqBool a b) U 0 = ∑ i, α i * (U.filter (fun x => f x i ≠ D i)).card := by
  obtain ⟨z, e⟩ := lx_mem f α (fun a b => instDecidableEqBool a b) U 0
  refine ⟨fun i => z.2 (fun k => k.elim0) i, ?_⟩
  rw [← e]
  unfold cost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cnt_lemma]
  apply Finset.sum_congr rfl
  intro x _
  have : z.1 x = fun k => k.elim0 := funext (fun k => k.elim0)
  rw [this]

noncomputable def Lf {X Y I J : Type} [Fintype I] [Fintype J] (f : X → I → Bool)
    (g : Y → J → Bool) (α : I → ℕ) (β : J → ℕ) (dN : ∀ a b : Bool, Decidable (a ≠ b))
    (S : Finset X) (T : Finset Y) (p : I → J → X → Bool) (q : I → J → Y → Bool) : ℕ :=
  ∑ i : I, ∑ j : J, (α i * β j) *
    (@Finset.filter (X × Y) (fun xy => Bool.xor (p i j xy.1) (q i j xy.2) ≠
      (f xy.1 i && g xy.2 j)) (fun xy => dN _ _) (S ×ˢ T)).card

theorem hleaf {X Y I J : Type} [Fintype I] [Fintype J] [dX : DecidableEq X] (f : X → I → Bool)
    (g : Y → J → Bool) (α : I → ℕ) (β : J → ℕ) (dB : ∀ a b : Bool, Decidable (a = b))
    (dN : ∀ a b : Bool, Decidable (a ≠ b)) :
    ∀ U V p q h k, lx f α dB U h * lx g β dB V k ≤ Lf f g α β dN U V p q := by
  obtain rfl : dB = fun a b => instDecidableEqBool a b := by
    funext a b; exact Subsingleton.elim _ _
  intro U V p q h k
  refine (Nat.mul_le_mul (lx_le_maj f α U h) (lx_le_maj g β V k)).trans ?_
  unfold Lf
  rw [Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [show ∀ a b c d : ℕ, (a * b) * (c * d) = (a * c) * (b * d) from
    fun _ _ _ _ => by ring]
  exact Nat.mul_le_mul_left _ (core U V (fun x => f x i) (p i j) (fun y => g y j) (q i j)
    _ _ (maj_spec _ _) (maj_spec _ _))

theorem card_att {X Y : Type} (U : Finset X) (V : Finset Y) (a : X → Bool) (b : Y → Bool)
    (s t : Bool)
    {dP : DecidablePred (fun xy : X × Y =>
      Bool.xor (Bool.xor (a xy.1 && t) (s && t)) (s && b xy.2) ≠ (a xy.1 && b xy.2))} :
    (@Finset.filter _ _ dP (U ×ˢ V)).card =
      (U.filter (fun x => a x ≠ s)).card * (V.filter (fun y => b y ≠ t)).card := by
  obtain rfl : dP = (fun (xy : X × Y) => @instDecidableNot _
      (instDecidableEqBool (Bool.xor (Bool.xor (a xy.1 && t) (s && t)) (s && b xy.2))
        (a xy.1 && b xy.2))) := Subsingleton.elim _ _
  rw [← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  have key : ∀ A B : Bool,
      (Bool.xor (Bool.xor (A && t) (s && t)) (s && B) ≠ (A && B)) ↔ (A ≠ s ∧ B ≠ t) := by
    cases s <;> cases t <;> decide
  rw [key]
  tauto

theorem hatt {X Y I J : Type} [Fintype I] [Fintype J] (f : X → I → Bool)
    (g : Y → J → Bool) (α : I → ℕ) (β : J → ℕ) (dB : ∀ a b : Bool, Decidable (a = b))
    (dN : ∀ a b : Bool, Decidable (a ≠ b)) :
    ∀ U V, ∃ p q, Lf f g α β dN U V p q = lx f α dB U 0 * lx g β dB V 0 := by
  obtain rfl : dB = fun a b => instDecidableEqBool a b := by
    funext a b; exact Subsingleton.elim _ _
  intro U V
  obtain ⟨D, hD⟩ := lx0 f α U
  obtain ⟨E, hE⟩ := lx0 g β V
  refine ⟨fun i j x => Bool.xor (f x i && E j) (D i && E j), fun i j y => D i && g y j, ?_⟩
  rw [hD, hE, Finset.sum_mul_sum]
  unfold Lf
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [card_att U V (fun x => f x i) (fun y => g y j) (D i) (E j)]
  ring

end PEqualNP.Outside.L_lib_3277

theorem PEqualNP.Outside.L_lib_3277 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ nx ny ni nj : ℕ,
  let X := Fin nx
  let Y := Fin ny
  let I := Fin ni
  let J := Fin nj
  ∀ (f : X → I → Bool) (g : Y → J → Bool) (α : I → ℕ) (β : J → ℕ),
    let leaf := fun (S : Finset X) (T : Finset Y)
        (p : I → J → X → Bool) (q : I → J → Y → Bool) =>
      ∑ i : I, ∑ j : J, (α i * β j) *
        ((S ×ˢ T).filter (fun xy => Bool.xor (p i j xy.1) (q i j xy.2) ≠
          (f xy.1 i && g xy.2 j))).card
    let can := fun (c d : ℕ) (S : Finset X) (T : Finset Y) (err : ℕ) =>
      ∀ G : ℕ → ℕ → Finset X → Finset Y → ℕ → Prop,
        (∀ h k U V p q, G h k U V (leaf U V p q)) →
        (∀ h k U V (Z : Finset X) m n,
          G h k (U ∩ Z) V m → G h k (U \ Z) V n → G (h+1) k U V (m+n)) →
        (∀ h k U V (Z : Finset Y) m n,
          G h k U (V ∩ Z) m → G h k U (V \ Z) n → G h (k+1) U V (m+n)) →
        G c d S T err
    let lossX := fun (S : Finset X) (h : ℕ) =>
      sInf (Set.range (fun z : (X → (Fin h → Bool)) × ((Fin h → Bool) → I → Bool) =>
        ∑ x ∈ S, ∑ i : I, if f x i = z.2 (z.1 x) i then 0 else α i))
    let lossY := fun (T : Finset Y) (h : ℕ) =>
      sInf (Set.range (fun z : (Y → (Fin h → Bool)) × ((Fin h → Bool) → J → Bool) =>
        ∑ y ∈ T, ∑ j : J, if g y j = z.2 (z.1 y) j then 0 else β j))
    ∀ c d S T, let opt := lossX S c * lossY T d
      can c d S T opt ∧ ∀ err, can c d S T err → opt ≤ err) := by
  intro nx ny ni nj X Y I J f g α β leaf can lossX lossY c d S T opt
  exact PEqualNP.Outside.L_lib_3277.main
    (dX := fun a b => Classical.propDecidable (a = b))
    (dY := fun a b => Classical.propDecidable (a = b))
    (PEqualNP.Outside.L_lib_3277.Lf f g α β (fun a b => Classical.propDecidable (a ≠ b)))
    (PEqualNP.Outside.L_lib_3277.lx f α (fun a b => Classical.propDecidable (a = b)))
    (PEqualNP.Outside.L_lib_3277.lx g β (fun a b => Classical.propDecidable (a = b)))
    (PEqualNP.Outside.L_lib_3277.hleaf (dX := fun a b => Classical.propDecidable (a = b))
      f g α β _ _)
    (PEqualNP.Outside.L_lib_3277.hatt f g α β _ _)
    (PEqualNP.Outside.L_lib_3277.hX1 (dX := fun a b => Classical.propDecidable (a = b)) f α _)
    (PEqualNP.Outside.L_lib_3277.hX2 (dX := fun a b => Classical.propDecidable (a = b)) f α _)
    (PEqualNP.Outside.L_lib_3277.hX1 (dX := fun a b => Classical.propDecidable (a = b)) g β _)
    (PEqualNP.Outside.L_lib_3277.hX2 (dX := fun a b => Classical.propDecidable (a = b)) g β _)
    c d S T
