import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2005

def Can (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k)) (h : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := inst
  let V := Fin 3 ⊕ (Fin k ⊕ Fin h)
    ∃ Adj : V → V → Prop, Symmetric Adj ∧ (∀ v, ¬ Adj v v) ∧
      (∀ a b : Fin 3, a ≠ b → Adj (Sum.inl a) (Sum.inl b)) ∧
      (∀ i : Fin k, Adj (Sum.inr (Sum.inl i)) (Sum.inl 2)) ∧
      ∀ w : Finset (Fin k), (w = x ∨ w = y) ↔
        ∃ col : V → Fin 3, (∀ u v, Adj u v → col u ≠ col v) ∧
          (∀ a : Fin 3, col (Sum.inl a) = a) ∧
          ∀ i : Fin k, col (Sum.inr (Sum.inl i)) = if i ∈ w then 1 else 0

def R {k h : Nat} (x y : Finset (Fin k)) :
    Fin 3 ⊕ (Fin k ⊕ Fin h) → Fin 3 ⊕ (Fin k ⊕ Fin h) → Prop
  | Sum.inl a, Sum.inl b => a ≠ b
  | Sum.inr (Sum.inl i), Sum.inl a =>
      a = 2 ∨ (a = 0 ∧ i ∈ x ∧ i ∈ y) ∨ (a = 1 ∧ i ∉ x ∧ i ∉ y)
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (i ∈ x ∧ i ∉ y) ∧ (j ∈ y ∧ j ∉ x)
  | Sum.inr (Sum.inr _), Sum.inl a => a = 2
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl i) => i ∈ x ∧ i ∉ y
  | _, _ => False

theorem three (c : Fin 3) (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ 2) : False := by
  revert c; decide

theorem ne02 : (0 : Fin 3) ≠ 2 := by decide
theorem ne12 : (1 : Fin 3) ≠ 2 := by decide
theorem ne10 : (1 : Fin 3) ≠ 0 := by decide
theorem ne01 : (0 : Fin 3) ≠ 1 := by decide

theorem good {k h : Nat} (x y w : Finset (Fin k)) (f : Fin k → Fin 3) (c : Fin 3)
    (f1 : ∀ i, i ∈ w → f i = 1) (f0 : ∀ i, i ∉ w → f i = 0) (hc : c ≠ 2)
    (hw : (w = x ∧ c = 0) ∨ (w = y ∧ c = 1)) (u v : Fin 3 ⊕ (Fin k ⊕ Fin h)) (huv : R x y u v) :
    (Sum.elim id (Sum.elim f (fun _ => c)) u : Fin 3) ≠ Sum.elim id (Sum.elim f (fun _ => c)) v := by
  have f2 : ∀ i, f i ≠ 2 := by
    intro i
    by_cases hi : i ∈ w
    · rw [f1 i hi]; decide
    · rw [f0 i hi]; decide
  rcases u with a | i | p <;> rcases v with b | j | q <;> simp only [R] at huv
  · simpa using huv
  · change f i ≠ b
    rcases huv with hb | ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ <;> subst hb
    · exact f2 i
    · rw [f1 i (by rcases hw with ⟨hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] <;> assumption)]; decide
    · rw [f0 i (by rcases hw with ⟨hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] <;> assumption)]; decide
  · change f i ≠ f j
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := huv
    rcases hw with ⟨hw, -⟩ | ⟨hw, -⟩
    · rw [f1 i (by rw [hw]; exact h1), f0 j (by rw [hw]; exact h4)]; decide
    · rw [f0 i (by rw [hw]; exact h2), f1 j (by rw [hw]; exact h3)]; decide
  · subst huv; exact hc
  · change c ≠ f j
    obtain ⟨h1, h2⟩ := huv
    rcases hw with ⟨hw, hc'⟩ | ⟨hw, hc'⟩
    · rw [f1 j (by rw [hw]; exact h1), hc']; decide
    · rw [f0 j (by rw [hw]; exact h2), hc']; decide

theorem swap (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k)) (h : Nat)
    (H : Can inst k x y h) : Can inst k y x h := by
  obtain ⟨Adj, h1, h2, h3, h4, h5⟩ := H
  exact ⟨Adj, h1, h2, h3, h4, fun w => (or_comm).trans (h5 w)⟩

theorem build (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k)) (h : Nat)
    (hf : ∀ w : Finset (Fin k), (∀ i, i ∈ x → i ∈ y → i ∈ w) → (∀ i, i ∉ x → i ∉ y → i ∉ w) →
      (∀ i j, i ∈ x → i ∉ y → j ∈ y → j ∉ x → (i ∈ w ↔ j ∉ w)) →
      (0 < h → ∀ i j, i ∈ x → i ∉ y → j ∈ x → j ∉ y → i ∈ w → j ∈ w) → w = x ∨ w = y) :
    Can inst k x y h := by
  refine ⟨fun u v => R x y u v ∨ R x y v u, fun u v huv => huv.symm, ?_, ?_, ?_, ?_⟩
  · rintro (a | i | p) <;> simp [R]
    intro h1 h2 h3; exact absurd h3 h2
  · intro a b hab; exact Or.inl hab
  · intro i; exact Or.inl (Or.inl rfl)
  · intro w
    constructor
    · intro hw
      obtain ⟨c, hc, hcw⟩ : ∃ c : Fin 3, c ≠ 2 ∧ ((w = x ∧ c = 0) ∨ (w = y ∧ c = 1)) := by
        rcases hw with hw | hw
        · exact ⟨0, ne02, Or.inl ⟨hw, rfl⟩⟩
        · exact ⟨1, ne12, Or.inr ⟨hw, rfl⟩⟩
      refine ⟨Sum.elim id (Sum.elim (fun i => @ite (Fin 3) (i ∈ w) (inst _) 1 0) (fun _ => c)),
        ?_, fun a => rfl, fun i => rfl⟩
      rintro u v (huv | huv)
      · exact good x y w _ c (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_right hi) hc hcw u v huv
      · exact (good x y w _ c (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_right hi) hc hcw v u huv).symm
    · rintro ⟨col, hadj, hpal, hter⟩
      have hin : ∀ i, i ∈ w → col (Sum.inr (Sum.inl i)) = 1 := by
        intro i hi; rw [hter i, ite_eq_left hi]
      have hout : ∀ i, i ∉ w → col (Sum.inr (Sum.inl i)) = 0 := by
        intro i hi; rw [hter i, ite_eq_right hi]
      apply hf w
      · intro i h1 h2
        by_contra hi
        refine hadj (Sum.inr (Sum.inl i)) (Sum.inl 0) (Or.inl (Or.inr (Or.inl ⟨rfl, h1, h2⟩))) ?_
        rw [hout i hi, hpal]
      · intro i h1 h2 hi
        refine hadj (Sum.inr (Sum.inl i)) (Sum.inl 1) (Or.inl (Or.inr (Or.inr ⟨rfl, h1, h2⟩))) ?_
        rw [hin i hi, hpal]
      · intro i j h1 h2 h3 h4
        have hne := hadj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) (Or.inl ⟨⟨h1, h2⟩, h3, h4⟩)
        constructor
        · intro hi hj; exact hne (by rw [hin i hi, hin j hj])
        · intro hj; by_contra hi; exact hne (by rw [hout i hi, hout j hj])
      · intro hh i j h1 h2 h3 h4 hi
        by_contra hj
        have e1 := hadj (Sum.inr (Sum.inr ⟨0, hh⟩)) (Sum.inr (Sum.inl i)) (Or.inl ⟨h1, h2⟩)
        have e2 := hadj (Sum.inr (Sum.inr ⟨0, hh⟩)) (Sum.inr (Sum.inl j)) (Or.inl ⟨h3, h4⟩)
        have e3 := hadj (Sum.inr (Sum.inr ⟨0, hh⟩)) (Sum.inl 2) (Or.inl rfl)
        rw [hin i hi] at e1
        rw [hout j hj] at e2
        rw [hpal] at e3
        exact three _ e2 e1 e3

theorem can_one (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k))
    (hx : ∃ i, i ∈ x ∧ i ∉ y) : Can inst k x y 1 := by
  obtain ⟨i, hi, hi'⟩ := hx
  apply build
  intro w h1 h2 h3 h4
  have h4 := h4 (by norm_num)
  by_cases hw : i ∈ w
  · left; ext t
    by_cases tx : t ∈ x <;> by_cases ty : t ∈ y
    · simp [tx, h1 t tx ty]
    · simp [tx, h4 i t hi hi' tx ty hw]
    · simp [tx, (h3 i t hi hi' ty tx).1 hw]
    · simp [tx, h2 t tx ty]
  · right; ext t
    by_cases tx : t ∈ x <;> by_cases ty : t ∈ y
    · simp [ty, h1 t tx ty]
    · simp only [ty, iff_false]; intro ht; exact hw (h4 t i tx ty hi hi' ht)
    · simp only [ty, iff_true]; by_contra ht; exact hw ((h3 i t hi hi' ty tx).2 ht)
    · simp [ty, h2 t tx ty]

theorem can_zero_both (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k))
    (hx : ∃ i, i ∈ x ∧ i ∉ y) (hy : ∃ j, j ∈ y ∧ j ∉ x) : Can inst k x y 0 := by
  obtain ⟨i, hi, hi'⟩ := hx
  obtain ⟨j, hj, hj'⟩ := hy
  apply build
  intro w h1 h2 h3 _
  by_cases hw : i ∈ w
  · have hjw := (h3 i j hi hi' hj hj').1 hw
    left; ext t
    by_cases tx : t ∈ x <;> by_cases ty : t ∈ y
    · simp [tx, h1 t tx ty]
    · simp [tx, (h3 t j tx ty hj hj').2 hjw]
    · simp [tx, (h3 i t hi hi' ty tx).1 hw]
    · simp [tx, h2 t tx ty]
  · have hjw : j ∈ w := by by_contra hc; exact hw ((h3 i j hi hi' hj hj').2 hc)
    right; ext t
    by_cases tx : t ∈ x <;> by_cases ty : t ∈ y
    · simp [ty, h1 t tx ty]
    · simp only [ty, iff_false]; intro ht; exact (h3 t j tx ty hj hj').1 ht hjw
    · simp only [ty, iff_true]; by_contra ht; exact hw ((h3 i t hi hi' ty tx).2 ht)
    · simp [ty, h2 t tx ty]

theorem can_zero_one (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k))
    (i : Fin k) (hi : i ∈ x) (hi' : i ∉ y) (ho : ∀ t, t ≠ i → (t ∈ x ↔ t ∈ y)) :
    Can inst k x y 0 := by
  apply build
  intro w h1 h2 _ _
  by_cases hw : i ∈ w
  · left; ext t
    by_cases e : t = i
    · subst e; simp [hi, hw]
    · by_cases tx : t ∈ x
      · simp [tx, h1 t tx ((ho t e).1 tx)]
      · simp [tx, h2 t tx (fun c => tx ((ho t e).2 c))]
  · right; ext t
    by_cases e : t = i
    · subst e; simp [hi', hw]
    · by_cases tx : t ∈ x
      · simp [(ho t e).1 tx, h1 t tx ((ho t e).1 tx)]
      · have ty : t ∉ y := fun c => tx ((ho t e).2 c)
        simp [ty, h2 t tx ty]

theorem no_zero (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k))
    (hyx : ∀ t, t ∈ y → t ∈ x) (i j : Fin k) (hij : i ≠ j) (hi : i ∈ x) (hi' : i ∉ y)
    (hj : j ∈ x) (hj' : j ∉ y) : ¬ Can inst k x y 0 := by
  rintro ⟨Adj, hsym, hirr, hpp, hp2, H⟩
  obtain ⟨cx, ax, px, tx⟩ := (H x).1 (Or.inl rfl)
  obtain ⟨cy, ay, py, ty⟩ := (H y).1 (Or.inr rfl)
  classical
  have key : insert i y = x ∨ insert i y = y := by
    refine (H (insert i y)).2 ?_
    have hmem : ∀ t, t ≠ i → (t ∈ insert i y ↔ t ∈ y) := by
      intro t ht; simp [ht]
    have hself : i ∈ insert i y := by simp
    have hpt : ∀ (t : Fin k) (a : Fin 3), Adj (Sum.inr (Sum.inl t)) (Sum.inl a) →
        (@ite (Fin 3) (t ∈ insert i y) (inst _) 1 0) ≠ a := by
      intro t a hta
      by_cases e : t = i
      · subst e
        have := ax _ _ hta
        rw [tx, px, ite_eq_left hi] at this
        rw [ite_eq_left hself]; exact this
      · have := ay _ _ hta
        rw [ty, py] at this
        by_cases hty : t ∈ y
        · rw [ite_eq_left hty] at this; rw [ite_eq_left ((hmem t e).2 hty)]; exact this
        · rw [ite_eq_right hty] at this; rw [ite_eq_right (fun c => hty ((hmem t e).1 c))]; exact this
    have hone : ∀ s : Fin k, s ≠ i → Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl s)) → s ∉ y := by
      intro s _ hs hsy
      have := ax _ _ hs
      rw [tx, tx, ite_eq_left hi, ite_eq_left (hyx s hsy)] at this
      exact this rfl
    have htt : ∀ t s : Fin k, Adj (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inl s)) →
        (@ite (Fin 3) (t ∈ insert i y) (inst _) 1 0) ≠ (@ite (Fin 3) (s ∈ insert i y) (inst _) 1 0) := by
      intro t s hts
      by_cases e : t = i
      · by_cases e' : s = i
        · subst e; subst e'; exact absurd hts (hirr _)
        · subst e
          rw [ite_eq_left hself, ite_eq_right (fun c => hone s e' hts ((hmem s e').1 c))]; exact ne10
      · by_cases e' : s = i
        · subst e'
          rw [ite_eq_left hself, ite_eq_right (fun c => hone t e (hsym hts) ((hmem t e).1 c))]; exact ne01
        · have := ay _ _ hts
          rw [ty, ty] at this
          by_cases h1 : t ∈ y <;> by_cases h2 : s ∈ y <;> simp_all
    refine ⟨Sum.elim id (Sum.elim (fun t => @ite (Fin 3) (t ∈ insert i y) (inst _) 1 0)
      (fun q => Fin.elim0 q)), ?_, fun a => rfl, fun t => rfl⟩
    rintro (a | t | p) (b | s | q) huv
    · intro hab
      have hab : a = b := hab
      subst hab; exact hirr _ huv
    · exact (hpt s a (hsym huv)).symm
    · exact Fin.elim0 q
    · exact hpt t b huv
    · exact htt t s huv
    · exact Fin.elim0 q
    all_goals exact Fin.elim0 p
  rcases key with e | e
  · have : j ∈ insert i y := by rw [e]; exact hj
    rcases Finset.mem_insert.1 this with h | h
    · exact hij h.symm
    · exact hj' h
  · apply hi'; rw [← e]; simp

theorem main (inst : ∀ P : Prop, Decidable P) (k : Nat) (x y : Finset (Fin k)) (hxy : x ≠ y) :
    Can inst k x y 1 ∧ (Can inst k x y 0 ↔
      (((∃ i, i ∈ x ∧ i ∉ y) ∧ (∃ j, j ∈ y ∧ j ∉ x)) ∨
        ∃ i, (¬ (i ∈ x ↔ i ∈ y)) ∧ ∀ t, t ≠ i → (t ∈ x ↔ t ∈ y))) := by
  have hne : (∃ i, i ∈ x ∧ i ∉ y) ∨ (∃ j, j ∈ y ∧ j ∉ x) := by
    by_contra hc
    push Not at hc
    exact hxy (Finset.Subset.antisymm (fun i hi => hc.1 i hi) (fun i hi => hc.2 i hi))
  refine ⟨?_, ?_, ?_⟩
  · rcases hne with h | h
    · exact can_one inst k x y h
    · exact swap inst k y x 1 (can_one inst k y x h)
  · intro hc
    by_contra hno
    rw [not_or] at hno
    obtain ⟨hn1, hn2⟩ := hno
    have aux : ∀ x y : Finset (Fin k), Can inst k x y 0 → (∃ i, i ∈ x ∧ i ∉ y) →
        (¬ ∃ j, j ∈ y ∧ j ∉ x) →
        (¬ ∃ i, (¬ (i ∈ x ↔ i ∈ y)) ∧ ∀ t, t ≠ i → (t ∈ x ↔ t ∈ y)) → False := by
      intro x y hc ⟨i, hi, hi'⟩ hno hn2
      have hyx : ∀ t, t ∈ y → t ∈ x := by
        intro t ht; by_contra h; exact hno ⟨t, ht, h⟩
      apply hn2
      refine ⟨i, fun h => hi' (h.1 hi), fun t ht => ⟨fun h => ?_, hyx t⟩⟩
      by_contra h'
      exact no_zero inst k x y hyx i t (Ne.symm ht) hi hi' h h' hc
    rcases hne with h | h
    · exact aux x y hc h (fun h' => hn1 ⟨h, h'⟩) hn2
    · refine aux y x (swap inst k x y 0 hc) h (fun h' => hn1 ⟨h', h⟩) ?_
      rintro ⟨i, h1, h2⟩
      exact hn2 ⟨i, fun h => h1 h.symm, fun t ht => (h2 t ht).symm⟩
  · rintro (⟨h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact can_zero_both inst k x y h1 h2
    · by_cases hi : i ∈ x
      · have hi' : i ∉ y := fun h => h1 ⟨fun _ => h, fun _ => hi⟩
        exact can_zero_one inst k x y i hi hi' h2
      · have hi' : i ∈ y := by
          by_contra h; exact h1 ⟨fun c => absurd c hi, fun c => absurd c h⟩
        exact swap inst k y x 0 (can_zero_one inst k y x i hi' hi (fun t ht => (h2 t ht).symm))

end PEqualNP.Outside.L_lib_2005

theorem PEqualNP.Outside.L_lib_2005 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat) (x y : Finset (Fin k)), x ≠ y →
  let can := fun (h : Nat) =>
    let V := Fin 3 ⊕ (Fin k ⊕ Fin h)
    ∃ Adj : V → V → Prop, Symmetric Adj ∧ (∀ v, ¬ Adj v v) ∧
      (∀ a b : Fin 3, a ≠ b → Adj (Sum.inl a) (Sum.inl b)) ∧
      (∀ i : Fin k, Adj (Sum.inr (Sum.inl i)) (Sum.inl 2)) ∧
      ∀ w : Finset (Fin k), (w = x ∨ w = y) ↔
        ∃ col : V → Fin 3, (∀ u v, Adj u v → col u ≠ col v) ∧
          (∀ a : Fin 3, col (Sum.inl a) = a) ∧
          ∀ i : Fin k, col (Sum.inr (Sum.inl i)) = if i ∈ w then 1 else 0
  can 1 ∧ (can 0 ↔
    ((x \ y).Nonempty ∧ (y \ x).Nonempty) ∨ ((x \ y) ∪ (y \ x)).card = 1)) := by
  intro k x y hxy can
  obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_lib_2005.main (fun P => Classical.propDecidable P) k x y hxy
  refine ⟨h1, Iff.trans h2 ?_⟩
  refine or_congr (and_congr ?_ ?_) ?_
  · simp only [Finset.Nonempty, Finset.mem_sdiff]
  · simp only [Finset.Nonempty, Finset.mem_sdiff]
  · rw [Finset.card_eq_one]
    refine exists_congr fun i => ?_
    rw [Finset.ext_iff]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h'⟩ t
      by_cases e : t = i
      · subst e; tauto
      · have := h' t e; tauto
    · intro h
      refine ⟨?_, fun t ht => ?_⟩
      · have := h i; tauto
      · have := h t; tauto
