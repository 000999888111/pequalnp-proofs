import Mathlib

namespace PEqualNP.Outside.L_pcx_697

open Finset

private abbrev Color := Fin 3

private noncomputable def tally {α : Type} [Fintype α] (p : α → Prop) : ℕ :=
  (univ.filter fun x => @decide (p x) (Classical.propDecidable _ ) = true).card

private theorem tally_filter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    tally p = (univ.filter p).card := by
  unfold tally
  congr 1
  ext x
  simp

private theorem tally_sub {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    tally p = Fintype.card {x // p x} := by
  rw [tally_filter, Fintype.card_subtype]

private theorem tally_equiv_sub {α β : Type} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) (e : {x // p x} ≃ {y // q y}) : tally p = tally q := by
  classical
  rw [tally_sub, tally_sub]
  exact Fintype.card_congr e

private theorem tally_congr {α : Type} [Fintype α] {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : tally p = tally q :=
  tally_equiv_sub p q (Equiv.subtypeEquivRight h)

private theorem tally_reindex {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop) (h : ∀ x, p x ↔ q (e x)) :
    tally p = tally q := tally_equiv_sub p q (e.subtypeEquiv h)

private theorem tally_prod {α β : Type} [Fintype α] [Fintype β] (p : α → Prop) (q : β → Prop) :
    tally (fun x : α × β => p x.1 ∧ q x.2) = tally p * tally q := by
  classical
  rw [tally_sub, tally_sub, tally_sub, ← Fintype.card_prod]
  apply Fintype.card_congr
  exact {
    toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
    invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem tally_split {α : Type} [Fintype α] (p q : α → Prop) :
    tally p = tally (fun x => p x ∧ q x) + tally (fun x => p x ∧ ¬ q x) := by
  classical
  simp only [tally_filter]
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

private theorem tally_fibers {α β : Type} [Fintype α] [Fintype β] (p : α → Prop) (f : α → β) :
    tally p = ∑ y, tally (fun x => p x ∧ f x = y) := by
  classical
  rw [tally_filter]
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  rw [tally_filter, filter_filter]

private theorem tally_empty {α : Type} [Fintype α] (p : α → Prop) (h : ∀ x, ¬ p x) :
    tally p = 0 := by
  classical
  rw [tally_filter, filter_eq_empty_iff.mpr (fun x _ => h x), card_empty]

private theorem tally_subsets {α : Type} [Fintype α] (s : Finset α) :
    tally (fun U : Finset α => U ⊆ s) = 2 ^ s.card := by
  classical
  rw [tally_filter, ← card_powerset s]
  congr 1
  ext U
  simp

private def third (c d : Color) : Color :=
  if c ≠ 0 ∧ d ≠ 0 then 0 else if c ≠ 1 ∧ d ≠ 1 then 1 else 2

private theorem third_ne : ∀ c d : Color, third c d ≠ c ∧ third c d ≠ d := by decide

private theorem palette_cases : ∀ c d e : Color, c ≠ d → c ≠ e → d ≠ e →
    ∀ z : Color, z ≠ e → z = c ∨ z = d := by decide

private theorem palette_unique : ∀ c d x y : Color, c ≠ d → x ≠ c → x ≠ d →
    y ≠ c → y ≠ d → x = y := by decide

private def nextColor (c : Color) : Color := if c = 0 then 1 else 0

private theorem nextColor_ne : ∀ c : Color, nextColor c ≠ c := by decide

private def binaryEquiv (c : Color) : Bool ≃ {d : Color // d ≠ c} where
  toFun b := if b then ⟨nextColor c, nextColor_ne c⟩ else ⟨third c (nextColor c), (third_ne _ _).1⟩
  invFun d := decide (d.1 = nextColor c)
  left_inv b := by
    cases b
    · change decide (third c (nextColor c) = nextColor c) = false
      simp [(third_ne c (nextColor c)).2]
    · simp
  right_inv d := by
    apply Subtype.ext
    obtain h | h := palette_cases _ _ _ (Ne.symm (third_ne c (nextColor c)).2)
      (nextColor_ne c) (third_ne c (nextColor c)).1 d.1 d.2
    · simp [h]
    · simp [h, (third_ne c (nextColor c)).2]

private theorem avoid_count {V : Type} [Fintype V] [DecidableEq V] (c : Color) :
    tally (fun f : V → Color => ∀ v, f v ≠ c) = 2 ^ Fintype.card V := by
  classical
  rw [tally_sub]
  let e : {f : V → Color // ∀ v, f v ≠ c} ≃ (V → Bool) := {
    toFun := fun f v => (binaryEquiv c).symm ⟨f.1 v, f.2 v⟩
    invFun := fun g => ⟨fun v => (binaryEquiv c (g v)).1, fun v => (binaryEquiv c (g v)).2⟩
    left_inv := by intro f; apply Subtype.ext; funext v; simp
    right_inv := by intro g; funext v; simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]

private theorem const_avoid_count {V : Type} [Fintype V] [DecidableEq V] (v₀ : V) (c : Color) :
    tally (fun f : V → Color => (∀ v, f v ≠ c) ∧ (∀ v, f v = f v₀)) = 2 := by
  classical
  rw [tally_sub]
  let e : {f : V → Color // (∀ v, f v ≠ c) ∧ (∀ v, f v = f v₀)} ≃
      {d : Color // d ≠ c} := {
    toFun := fun f => ⟨f.1 v₀, f.2.1 v₀⟩
    invFun := fun d => ⟨fun _ => d.1, fun _ => d.2, fun _ => rfl⟩
    left_inv := by intro f; apply Subtype.ext; exact funext fun v => (f.2.2 v).symm
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e.trans (binaryEquiv c).symm), Fintype.card_bool]

private theorem mixed_avoid_count {V : Type} [Fintype V] [DecidableEq V] (v₀ : V) (c : Color) :
    tally (fun f : V → Color => (∀ v, f v ≠ c) ∧ ¬ (∀ v, f v = f v₀)) =
      2 ^ Fintype.card V - 2 := by
  have h := tally_split (fun f : V → Color => ∀ v, f v ≠ c) (fun f => ∀ v, f v = f v₀)
  rw [avoid_count, const_avoid_count] at h
  omega

private def padded {A B P Q : Type} (link : P → Q → Prop) : A ⊕ P → B ⊕ Q → Prop :=
  Sum.elim (fun _ _ => True) (fun p => Sum.elim (fun _ => True) (link p))

private def proper {A B P Q : Type} (link : P → Q → Prop)
    (f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color)) : Prop :=
  ∀ x y, padded link x y → f.1 x ≠ f.2 y

private def uniform {A P : Type} (f : A ⊕ P → Color) (c : Color) : Prop :=
  ∀ a, f (.inl a) = c

private theorem mixed_forces {A B P Q : Type} {link : P → Q → Prop}
    {f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color)} (a₀ : A) (b₀ : B)
    (hp : proper link f) (hm : ¬ uniform f.1 (f.1 (.inl a₀))) :
    ∀ y, f.2 y = f.2 (.inl b₀) := by
  obtain ⟨a, ha⟩ := not_forall.mp hm
  intro y
  exact palette_unique _ _ _ _ ha
    (hp (.inl a) y trivial).symm (hp (.inl a₀) y trivial).symm
    (hp (.inl a) (.inl b₀) trivial).symm (hp (.inl a₀) (.inl b₀) trivial).symm

private theorem mixed_fixed {A B P Q : Type} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (link : P → Q → Prop) (a₀ : A) (b₀ : B) (c : Color) :
    tally (fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) =>
      (proper link f ∧ ¬ uniform f.1 (f.1 (.inl a₀))) ∧ f.2 (.inl b₀) = c) =
    (2 ^ Fintype.card A - 2) * 2 ^ Fintype.card P := by
  classical
  let p := fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) =>
    (proper link f ∧ ¬ uniform f.1 (f.1 (.inl a₀))) ∧ f.2 (.inl b₀) = c
  let q := fun f : A ⊕ P → Color => (∀ x, f x ≠ c) ∧ ¬ uniform f (f (.inl a₀))
  change tally p = _
  have hpq : tally p = tally q := by
    apply tally_equiv_sub
    exact {
      toFun := fun f => ⟨f.1.1, fun x hc =>
        f.2.1.1 x (.inl b₀) (by cases x <;> trivial) (hc.trans f.2.2.symm), f.2.1.2⟩
      invFun := fun f => ⟨(f.1, fun _ => c), ⟨fun x _ _ => f.2.1 x, f.2.2⟩, rfl⟩
      left_inv := by
        intro f
        apply Subtype.ext
        exact Prod.ext rfl (funext fun y => ((mixed_forces a₀ b₀ f.2.1.1 f.2.1.2 y).trans f.2.2).symm)
      right_inv := fun _ => rfl }
  rw [hpq]
  let qA := fun g : A → Color => (∀ a, g a ≠ c) ∧ ¬ (∀ a, g a = g a₀)
  let qP := fun g : P → Color => ∀ p, g p ≠ c
  have hq : tally q = tally (fun g : (A → Color) × (P → Color) => qA g.1 ∧ qP g.2) := by
    apply tally_reindex (Equiv.sumArrowEquivProdArrow A P Color)
    intro f
    change ((∀ x, f x ≠ c) ∧ ¬ (∀ a, f (.inl a) = f (.inl a₀))) ↔ _
    constructor
    · rintro ⟨hf, hm⟩
      exact ⟨⟨fun a => hf (.inl a), hm⟩, fun p => hf (.inr p)⟩
    · rintro ⟨⟨hA, hm⟩, hP⟩
      exact ⟨fun x => Sum.rec hA hP x, hm⟩
  rw [hq, tally_prod, mixed_avoid_count, avoid_count]

private theorem mixed_total {A B P Q : Type} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (link : P → Q → Prop) (a₀ : A) (b₀ : B) :
    tally (fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) =>
      proper link f ∧ ¬ uniform f.1 (f.1 (.inl a₀))) =
    3 * (2 ^ Fintype.card A - 2) * 2 ^ Fintype.card P := by
  rw [tally_fibers _ (fun f => f.2 (.inl b₀))]
  simp_rw [mixed_fixed link a₀ b₀]
  simp [mul_assoc]

private noncomputable def available {P Q : Type} [Fintype Q]
    (link : P → Q → Prop) (S : Finset P) : Finset Q := by
  classical
  exact univ.filter (fun q => ∀ p ∈ S, ¬ link p q)

private theorem mem_available {P Q : Type} [Fintype Q] (link : P → Q → Prop)
    (S : Finset P) (q : Q) : q ∈ available link S ↔ ∀ p ∈ S, ¬ link p q := by
  classical
  simp [available]

private noncomputable def uniformColor {A B P Q : Type} (c d : Color)
    (S : Finset P) (U : Finset Q) : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) := by
  classical
  exact (Sum.elim (fun _ => c) (fun p => if p ∈ S then third c d else c),
    Sum.elim (fun _ => d) (fun q => if q ∈ U then third c d else d))

private theorem uniformColor_proper {A B P Q : Type} [Fintype Q] (link : P → Q → Prop)
    {c d : Color} (hcd : c ≠ d) (S : Finset P) (U : Finset Q) (hU : U ⊆ available link S) :
    proper link (uniformColor (A := A) (B := B) c d S U) := by
  classical
  intro x y he
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hcd
    | inr q =>
      simpa [uniformColor] using (show c ≠ (if q ∈ U then third c d else d) by
        split <;> simp_all [(third_ne c d).1.symm])
  | inr p =>
    cases y with
    | inl b =>
      simpa [uniformColor] using (show (if p ∈ S then third c d else c) ≠ d by
        split <;> simp_all [(third_ne c d).2])
    | inr q =>
      change link p q at he
      simp only [uniformColor, Sum.elim_inr]
      by_cases hp : p ∈ S <;> by_cases hq : q ∈ U <;>
        simp only [hp, hq, ite_true, ite_false]
      · exact False.elim ((mem_available link S q).1 (hU hq) p hp he)
      · exact (third_ne c d).2
      · exact (third_ne c d).1.symm
      · exact hcd

private theorem uniform_fixed {A B P Q : Type} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (link : P → Q → Prop) (a₀ : A) (b₀ : B) {c d : Color} (hcd : c ≠ d) :
    tally (fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) =>
      proper link f ∧ (uniform f.1 c ∧ uniform f.2 d)) =
    ∑ S : Finset P, 2 ^ (available link S).card := by
  classical
  let p := fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) =>
    proper link f ∧ (uniform f.1 c ∧ uniform f.2 d)
  let q := fun f : Finset P × Finset Q => f.2 ⊆ available link f.1
  let extractL := fun f : (A ⊕ P) → Color => (univ : Finset P).filter (fun v => f (.inr v) = third c d)
  let extractR := fun f : (B ⊕ Q) → Color => (univ : Finset Q).filter (fun v => f (.inr v) = third c d)
  have hpq : tally p = tally q := by
    apply tally_equiv_sub
    exact {
      toFun := fun f => ⟨(extractL f.1.1, extractR f.1.2), by
        intro y hy
        apply (mem_available _ _ _).2
        intro x hx he
        have hl : f.1.1 (.inr x) = third c d := (mem_filter.mp hx).2
        have hr : f.1.2 (.inr y) = third c d := (mem_filter.mp hy).2
        exact f.2.1 (.inr x) (.inr y) he (hl.trans hr.symm)⟩
      invFun := fun f => ⟨uniformColor c d f.1.1 f.1.2,
        uniformColor_proper link hcd f.1.1 f.1.2 f.2, ⟨fun _ => rfl, fun _ => rfl⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        apply Prod.ext <;> funext x
        · cases x with
          | inl a => exact (f.2.2.1 a).symm
          | inr a =>
            have hne : f.1.1 (.inr a) ≠ d := fun h =>
              f.2.1 (.inr a) (.inl b₀) trivial (h.trans (f.2.2.2 b₀).symm)
            obtain h | h := palette_cases c (third c d) d (Ne.symm (third_ne c d).1) hcd
              (third_ne c d).2 _ hne
            · simp [uniformColor, extractL, h, (third_ne c d).1.symm]
            · simp [uniformColor, extractL, h]
        · cases x with
          | inl b => exact (f.2.2.2 b).symm
          | inr b =>
            have hne : f.1.2 (.inr b) ≠ c := fun h =>
              f.2.1 (.inl a₀) (.inr b) trivial ((f.2.2.1 a₀).trans h.symm)
            obtain h | h := palette_cases d (third c d) c (Ne.symm (third_ne c d).2)
              hcd.symm (third_ne c d).1 _ hne
            · simp [uniformColor, extractR, h, (third_ne c d).2.symm]
            · simp [uniformColor, extractR, h]
      right_inv := by
        intro f
        apply Subtype.ext
        apply Prod.ext <;> ext x
        · by_cases hx : x ∈ f.1.1 <;> simp [uniformColor, extractL, hx, (third_ne c d).1.symm]
        · by_cases hx : x ∈ f.1.2 <;> simp [uniformColor, extractR, hx, (third_ne c d).2.symm] }
  change tally p = _
  rw [hpq, tally_fibers q Prod.fst]
  apply sum_congr rfl
  intro S _
  rw [← tally_subsets (available link S)]
  apply tally_equiv_sub
  exact {
    toFun := fun f => ⟨f.1.2, by
      have he : f.1.1 = S := f.2.2
      have hs : f.1.2 ⊆ available link f.1.1 := f.2.1
      simpa only [he] using hs⟩
    invFun := fun U => ⟨(S, U.1), U.2, rfl⟩
    left_inv := fun f => Subtype.ext (Prod.ext f.2.2.symm rfl)
    right_inv := fun _ => rfl }

private theorem padded_count {A B P Q : Type} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (link : P → Q → Prop) (a₀ : A) (b₀ : B) :
    tally (proper (A := A) (B := B) link) =
      3 * (2 ^ Fintype.card A - 2) * 2 ^ Fintype.card P +
      3 * (2 ^ Fintype.card B - 2) * 2 ^ Fintype.card Q +
      6 * (∑ S : Finset P, 2 ^ (available link S).card) := by
  classical
  let ul := fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) => uniform f.1 (f.1 (.inl a₀))
  let ur := fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) => uniform f.2 (f.2 (.inl b₀))
  have hproper : ∀ f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color),
      proper link f ↔ proper (fun q p => link p q) f.swap := by
    intro f
    have hs : ∀ x : A ⊕ P, ∀ y : B ⊕ Q,
        padded link x y ↔ padded (fun q p => link p q) y x := by
      intro x y
      cases x <;> cases y <;> rfl
    exact ⟨fun h y x he => (h x y ((hs x y).2 he)).symm,
      fun h x y he => (h y x ((hs x y).1 he)).symm⟩
  have hright : tally (fun f => (proper link f ∧ ul f) ∧ ¬ ur f) =
      3 * (2 ^ Fintype.card B - 2) * 2 ^ Fintype.card Q := by
    calc
      _ = tally (fun f : ((B ⊕ Q) → Color) × ((A ⊕ P) → Color) =>
          proper (fun q p => link p q) f ∧ ¬ uniform f.1 (f.1 (.inl b₀))) := by
        apply tally_reindex (Equiv.prodComm _ _)
        intro f
        constructor
        · intro h
          exact ⟨(hproper f).1 h.1.1, h.2⟩
        · rintro ⟨hp, hm⟩
          have hh := mixed_forces b₀ a₀ hp hm
          exact ⟨⟨(hproper f).2 hp, fun a => hh (.inl a)⟩, hm⟩
      _ = _ := mixed_total _ b₀ a₀
  let W := ∑ S : Finset P, 2 ^ (available link S).card
  have huniform : tally (fun f => (proper link f ∧ ul f) ∧ ur f) = 6 * W := by
    rw [tally_fibers _ (fun f => (f.1 (.inl a₀), f.2 (.inl b₀)))]
    have hf (c d : Color) : tally (fun f => ((proper link f ∧ ul f) ∧ ur f) ∧
        (f.1 (.inl a₀), f.2 (.inl b₀)) = (c,d)) = if c = d then 0 else W := by
      have he : tally (fun f => ((proper link f ∧ ul f) ∧ ur f) ∧
          (f.1 (.inl a₀), f.2 (.inl b₀)) = (c,d)) =
          tally (fun f : ((A ⊕ P) → Color) × ((B ⊕ Q) → Color) =>
            proper link f ∧ (uniform f.1 c ∧ uniform f.2 d)) := by
        apply tally_congr
        intro f
        constructor
        · rintro ⟨⟨⟨hp, hl⟩, hr⟩, h⟩
          exact ⟨hp, fun a => (hl a).trans (congrArg Prod.fst h),
            fun b => (hr b).trans (congrArg Prod.snd h)⟩
        · rintro ⟨hp, hl, hr⟩
          exact ⟨⟨⟨hp, fun a => (hl a).trans (hl a₀).symm⟩,
            fun b => (hr b).trans (hr b₀).symm⟩, Prod.ext (hl a₀) (hr b₀)⟩
      rw [he]
      split
      · rename_i h
        apply tally_empty
        rintro f ⟨hp, hl, hr⟩
        exact hp (.inl a₀) (.inl b₀) trivial ((hl a₀).trans (h.trans (hr b₀).symm))
      · rename_i h
        exact uniform_fixed link a₀ b₀ h
    rw [Fintype.sum_prod_type]
    simp_rw [hf]
    simp [Fin.sum_univ_three, add_left_comm, add_comm]
    omega
  rw [tally_split (proper link) ul, tally_split (fun f => proper link f ∧ ul f) ur,
    hright, huniform]
  change (6 * W + 3 * (2 ^ Fintype.card B - 2) * 2 ^ Fintype.card Q) +
    tally (fun f => proper link f ∧ ¬ uniform f.1 (f.1 (.inl a₀))) = _ + _ + 6 * W
  rw [mixed_total link a₀ b₀]
  ac_rfl
theorem digit_extract {A : Type} [DecidableEq A] (U : Finset A) (idx w : A → ℕ)
    (base k : ℕ) (hb : 0 < base)
    (hcoeff : ∀ j, (U.filter (fun x => idx x = j)).sum w < base) :
    ((U.sum (fun x => w x * base ^ idx x)) / base ^ k) % base =
      (U.filter (fun x => idx x = k)).sum w := by
  -- The tail at j drops the terms below j and shifts the remaining exponents down by j.
  let T (j : ℕ) : ℕ := (U.filter (fun x => j ≤ idx x)).sum
    (fun x => w x * base ^ (idx x - j))
  have hstep (j : ℕ) : T j = (U.filter (fun x => idx x = j)).sum w + T (j + 1) * base := by
    have heq : (U.filter (fun x => j ≤ idx x)).filter (fun x => idx x = j) =
        U.filter (fun x => idx x = j) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, _⟩, hj⟩
        exact ⟨hx, hj⟩
      · rintro ⟨hx, hj⟩
        exact ⟨⟨hx, le_of_eq hj.symm⟩, hj⟩
    have hrest : (U.filter (fun x => j ≤ idx x)).filter (fun x => idx x ≠ j) =
        U.filter (fun x => j + 1 ≤ idx x) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, hle⟩, hne⟩
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, hle⟩
        exact ⟨⟨hx, by omega⟩, by omega⟩
    change (U.filter (fun x => j ≤ idx x)).sum (fun x => w x * base ^ (idx x - j)) =
      (U.filter (fun x => idx x = j)).sum w +
        (U.filter (fun x => j + 1 ≤ idx x)).sum (fun x => w x * base ^ (idx x - (j + 1))) * base
    rw [← Finset.sum_filter_add_sum_filter_not (U.filter (fun x => j ≤ idx x))
      (fun x => idx x = j) (fun x => w x * base ^ (idx x - j)), heq, hrest, Finset.sum_mul]
    apply congrArg₂ (fun a b : ℕ => a + b)
    · apply Finset.sum_congr rfl
      intro x hx
      simp [(Finset.mem_filter.mp hx).2]
    · apply Finset.sum_congr rfl
      intro x hx
      have hle : j + 1 ≤ idx x := (Finset.mem_filter.mp hx).2
      have hshift : idx x - j = idx x - (j + 1) + 1 := by omega
      rw [hshift, Nat.pow_succ, Nat.mul_assoc]
  have hquot (j : ℕ) : (U.sum (fun x => w x * base ^ idx x)) / base ^ j = T j := by
    induction j with
    | zero =>
      have hzero : U.filter (fun x => 0 ≤ idx x) = U :=
        Finset.filter_true_of_mem (fun x _ => Nat.zero_le (idx x))
      simp only [T, hzero, pow_zero, Nat.div_one, Nat.sub_zero]
    | succ j ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, hstep j,
        Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (hcoeff j), zero_add]
  rw [hquot k, hstep k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcoeff k)]
private theorem transversal_balance (x y n : ℕ) (h : y + x = n * 2) :
    x = n ↔ y = n := by omega

theorem transversal_sum (n m : ℕ) (H : (Fin n × Bool) → Fin m → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (Finset.univ.filter (fun S : Finset (Fin n × Bool) =>
      (Finset.univ.filter (fun p : Fin n × Bool => p ∉ S)).card = n ∧
      (Finset.univ.filter (fun i : Fin n => (i,false) ∉ S ∧ (i,true) ∉ S)).card = 0)).sum
      (fun S => (2 : ℕ) ^ (Finset.univ.filter (fun j : Fin m => ∀ p ∈ S, H p j = false)).card) =
    (Finset.univ : Finset (Fin n → Bool)).sum (fun z =>
      (2 : ℕ) ^ (Finset.univ.filter (fun j : Fin m => ∀ i, H (i,z i) j = false)).card) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let emb (z : Fin n → Bool) : Fin n ↪ Fin n × Bool :=
    ⟨fun i => (i, z i), fun _ _ h => congrArg Prod.fst h⟩
  let graph (z : Fin n → Bool) : Finset (Fin n × Bool) := Finset.univ.map (emb z)
  have hmem (z : Fin n → Bool) (p : Fin n × Bool) : p ∈ graph z ↔ z p.1 = p.2 := by
    change p ∈ (Finset.univ : Finset (Fin n)).map (emb z) ↔ _
    constructor
    · intro hp
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp
      change (i, z i) = p at hi
      rw [← hi]
    · intro hp
      refine Finset.mem_map.mpr ⟨p.1, Finset.mem_univ _, ?_⟩
      change (p.1, z p.1) = p
      exact Prod.ext rfl hp
  have hgraphAt (z : Fin n → Bool) (i : Fin n) : (i, z i) ∈ graph z :=
    (hmem z (i, z i)).mpr rfl
  have hgraphCard (z : Fin n → Bool) : (graph z).card = n := by
    simp only [graph, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard (S : Finset (Fin n × Bool)) :
      (Finset.univ.filter (fun p : Fin n × Bool => p ∉ S)).card = n ↔ S.card = n := by
    have hpresent : Finset.univ.filter (fun p => p ∈ S) = S := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hbalance := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Bool))) (fun p => p ∈ S)
    rw [hpresent] at hbalance
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hbalance
    exact transversal_balance _ _ _ hbalance
  symm
  refine Finset.sum_bij (fun z _ => graph z) ?_ ?_ ?_ ?_
  · intro z _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcard _).mpr (hgraphCard z), ?_⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hmissing
    cases hz : z i with
    | false => exact hmissing.1 (by simpa only [hz] using hgraphAt z i)
    | true => exact hmissing.2 (by simpa only [hz] using hgraphAt z i)
  · intro z _ w _ heq
    funext i
    have hp := hgraphAt z i
    rw [heq] at hp
    exact ((hmem w (i, z i)).mp hp).symm
  · intro S hS
    have hstats := (Finset.mem_filter.mp hS).2
    have hScard := (hcard S).mp hstats.1
    have hnone := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hstats.2)
    have hex (i : Fin n) : ∃ b : Bool, (i, b) ∈ S := by
      by_contra h
      exact hnone (Finset.mem_univ i) ⟨fun hf => h ⟨false, hf⟩, fun ht => h ⟨true, ht⟩⟩
    let z : Fin n → Bool := fun i => Classical.choose (hex i)
    have hsub : graph z ⊆ S := by
      intro p hp
      have hpair : (p.1, z p.1) = p := Prod.ext rfl ((hmem z p).mp hp)
      rw [← hpair]
      exact Classical.choose_spec (hex p.1)
    refine ⟨z, Finset.mem_univ _, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [hScard, hgraphCard]
  · intro z _
    have heq :
        Finset.univ.filter (fun j : Fin m => ∀ i, H (i, z i) j = false) =
        Finset.univ.filter (fun j : Fin m => ∀ p ∈ graph z, H p j = false) := by
      apply Finset.filter_congr
      intro j _
      constructor
      · intro h p hp
        have hpair : (p.1, z p.1) = p := Prod.ext rfl ((hmem z p).mp hp)
        rw [← hpair]
        exact h p.1
      · intro h i
        exact h (i, z i) (hgraphAt z i)
    exact congrArg (fun t : Finset (Fin m) => (2 : ℕ) ^ t.card) heq

private theorem padded_count_filter {A B P Q : Type}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]
    (link : P → Q → Prop) (a₀ : A) (b₀ : B)
    (f : Fintype (((A ⊕ P) → Color) × ((B ⊕ Q) → Color)))
    (d : DecidablePred (proper (A := A) (B := B) link)) :
    (@Finset.filter _ (proper link) d (@Finset.univ _ f)).card =
      3 * (2 ^ Fintype.card A - 2) * 2 ^ Fintype.card P +
      3 * (2 ^ Fintype.card B - 2) * 2 ^ Fintype.card Q +
      6 * (∑ S : Finset P, 2 ^ (available link S).card) := by
  let canon := instFintypeProd (A ⊕ P → Color) (B ⊕ Q → Color)
  rw [show f = canon from Subsingleton.elim _ _]
  exact (@tally_filter _ canon (proper link) d).symm.trans (padded_count link a₀ b₀)

private theorem tally_sum_type {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    tally (Sum.elim p q) = tally p + tally q := by
  classical
  simp only [tally_filter]
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

private theorem tally_true {A : Type} [Fintype A] :
    tally (fun _ : A => True) = Fintype.card A := by
  rw [tally_filter]
  simp

private theorem tally_replicated {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) :
    tally (fun v : A × B => p v.1) = tally p * Fintype.card B := by
  calc
    _ = tally (fun v : A × B => p v.1 ∧ True) :=
      tally_congr (fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩)
    _ = _ := by simpa only [tally_true] using tally_prod p (fun _ : B => True)

private theorem tally_le {A : Type} [Fintype A] (p : A → Prop) :
    tally p ≤ Fintype.card A := by
  classical
  rw [tally_filter]
  exact card_filter_le _ _

private abbrev Ports (n : ℕ) := Fin n × Bool
private abbrev Tests (n r : ℕ) := Ports n ⊕ (Fin n × Fin r)
private abbrev Rows (n m r t : ℕ) := Fin m ⊕ (Tests n r × Fin t)

private def probes {n m r t : ℕ} (H : Ports n → Fin m → Bool) : Ports n → Rows n m r t → Prop :=
  fun p => Sum.elim (fun j => H p j = true)
    (fun v => Sum.elim (fun s => p = s) (fun i => p.1 = i.1) v.1)

private noncomputable def missed {n : ℕ} (S : Finset (Ports n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter fun p : Ports n => p ∉ S).card

private noncomputable def untouched {n : ℕ} (S : Finset (Ports n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter fun i : Fin n => (i,false) ∉ S ∧ (i,true) ∉ S).card

private noncomputable def freeRows {n m : ℕ} (H : Ports n → Fin m → Bool) (S : Finset (Ports n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter fun j : Fin m => ∀ p ∈ S, H p j = false).card

private theorem card_ports (n : ℕ) : Fintype.card (Ports n) = 2 * n := by
  simp [mul_comm]

private theorem card_rows (n m r t : ℕ) : Fintype.card (Rows n m r t) = m + t * (2*n + n*r) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [Nat.mul_comm n 2, Nat.mul_comm t]

private theorem bool_false_iff : ∀ b : Bool, (¬ b = true) ↔ b = false := by decide

private theorem available_probes {n m r t : ℕ} (H : Ports n → Fin m → Bool) (S : Finset (Ports n)) :
    (available (probes (r := r) (t := t) H) S).card =
      freeRows H S + t * (missed S + r * untouched S) := by
  classical
  let rowOK := fun j : Fin m => ∀ p ∈ S, H p j = false
  let portOK := fun p : Ports n => p ∉ S
  let pairOK := fun i : Fin n => (i,false) ∉ S ∧ (i,true) ∉ S
  let testOK : Tests n r → Prop := Sum.elim portOK (fun i => pairOK i.1)
  let allOK : Rows n m r t → Prop := Sum.elim rowOK (fun v => testOK v.1)
  have hg : (available (probes (r := r) (t := t) H) S).card = tally allOK := by
    rw [tally_filter]
    congr 1
    ext q
    rw [mem_available, mem_filter_univ]
    cases q with
    | inl j =>
      change (∀ p ∈ S, ¬ H p j = true) ↔ ∀ p ∈ S, H p j = false
      exact ⟨fun h p hp => (bool_false_iff _).1 (h p hp),
        fun h p hp => (bool_false_iff _).2 (h p hp)⟩
    | inr v =>
      rcases v with ⟨s, k⟩
      cases s with
      | inl x =>
        change (∀ p ∈ S, p ≠ x) ↔ x ∉ S
        exact ⟨fun h hx => h x hx rfl, fun h p hp hp' => h (hp' ▸ hp)⟩
      | inr v =>
        change (∀ p ∈ S, p.1 ≠ v.1) ↔ (v.1,false) ∉ S ∧ (v.1,true) ∉ S
        constructor
        · intro h
          exact ⟨fun hf => h (v.1,false) hf rfl, fun ht => h (v.1,true) ht rfl⟩
        · rintro ⟨hf, ht⟩ ⟨i, b⟩ hi hei
          change i = v.1 at hei
          subst i
          cases b
          · exact hf hi
          · exact ht hi
  have hprod : tally (fun v : Tests n r × Fin t => testOK v.1) = tally testOK * t := by
    simpa only [Fintype.card_fin] using tally_replicated (B := Fin t) testOK
  have hpair : tally (fun v : Fin n × Fin r => pairOK v.1) = tally pairOK * r := by
    simpa only [Fintype.card_fin] using tally_replicated (B := Fin r) pairOK
  have hrow : tally rowOK = freeRows H S := @tally_filter _ _ rowOK (fun _ => Classical.propDecidable _)
  have hu : tally portOK = missed S := @tally_filter _ _ portOK (fun _ => Classical.propDecidable _)
  have hh : tally pairOK = untouched S := @tally_filter _ _ pairOK (fun _ => Classical.propDecidable _)
  rw [hg]
  unfold allOK
  rw [tally_sum_type, hrow, hprod]
  unfold testOK
  rw [tally_sum_type, hpair, hu, hh, Nat.mul_comm r, Nat.mul_comm t]

private theorem left_nonedges {A B P Q : Type} [Fintype B] [Fintype Q]
    (link : P → Q → Prop) (x : A ⊕ P) :
    tally (fun y => ¬ padded (B := B) link x y) ≤ Fintype.card Q := by
  let p : Q → Prop := fun q => ¬ padded (B := B) link x (.inr q)
  have he : ∀ y : B ⊕ Q, (¬ padded link x y) ↔ Sum.elim (fun _ => False) p y := by
    intro y
    cases y with
    | inl b => cases x <;> simp [padded]
    | inr q => rfl
  rw [tally_congr he, tally_sum_type, tally_empty (fun _ => False) (fun _ h => h), zero_add]
  exact tally_le p

private theorem right_nonedges {A B P Q : Type} [Fintype A] [Fintype P]
    (link : P → Q → Prop) (y : B ⊕ Q) :
    tally (fun x => ¬ padded (A := A) link x y) ≤ Fintype.card P := by
  let p : P → Prop := fun v => ¬ padded (A := A) link (.inr v) y
  have he : ∀ x : A ⊕ P, (¬ padded link x y) ↔ Sum.elim (fun _ => False) p x := by
    intro x
    cases x with
    | inl a => simp [padded]
    | inr v => rfl
  rw [tally_congr he, tally_sum_type, tally_empty (fun _ => False) (fun _ h => h), zero_add]
  exact tally_le p

private theorem missed_le {n : ℕ} (S : Finset (Ports n)) : missed S ≤ 2*n := by
  rw [← card_ports]
  exact @card_filter_le _ univ (fun p : Ports n => p ∉ S) (fun _ => Classical.propDecidable _)

private theorem coefficient_lt {n m : ℕ} (H : Ports n → Fin m → Bool) (p : Finset (Ports n) → Prop)
    [DecidablePred p] : (univ.filter p).sum (fun S => (2 : ℕ) ^ freeRows H S) < 2 ^ (2*n+m+1) := by
  have hw (S : Finset (Ports n)) : (2 : ℕ) ^ freeRows H S ≤ 2 ^ m := by
    apply pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2)
    simpa only [freeRows, card_univ, Fintype.card_fin] using
      (@card_filter_le (Fin m) univ (fun j => ∀ p ∈ S, H p j = false)
      (fun _ => Classical.propDecidable _))
  calc
    _ ≤ (univ.filter p).sum (fun _ => (2 : ℕ) ^ m) := sum_le_sum fun S _ => hw S
    _ = (univ.filter p).card * 2 ^ m := by simp
    _ ≤ (2 : ℕ) ^ (2*n) * 2 ^ m := by
      apply Nat.mul_le_mul_right
      simpa only [card_univ, Fintype.card_finset, card_ports] using card_filter_le (s := univ) p
    _ < _ := by
      rw [← pow_add, pow_succ]
      exact lt_mul_of_one_lt_right (by positivity) (by decide)

private theorem index_eq_iff {n u s h e : ℕ} (hu : u ≤ 2*n) (hs : s ≤ 2*n) :
    u + (2*n+1)*h = s + (2*n+1)*e ↔ u = s ∧ h = e := by
  constructor
  · intro he
    have h₂ : h = e := by
      rcases lt_trichotomy h e with hlt | heq | hgt
      · have hl := Nat.mul_le_mul_left (2*n+1) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hl
        omega
      · exact heq
      · have hl := Nat.mul_le_mul_left (2*n+1) (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at hl
        omega
    subst e
    exact ⟨by omega, rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private noncomputable def encoded {n m : ℕ} (H : Ports n → Fin m → Bool) : ℕ :=
  ∑ S : Finset (Ports n), (2 : ℕ) ^ freeRows H S * (2 ^ (2*n+m+1)) ^ (missed S + (2*n+1)*untouched S)

private theorem encoded_eq {n m : ℕ} (H : Ports n → Fin m → Bool) :
    (∑ S : Finset (Ports n), (2 : ℕ) ^ (available (probes (r := 2*n+1) (t := 2*n+m+1) H) S).card) =
      encoded H := by
  unfold encoded
  apply sum_congr rfl
  intro S _
  rw [available_probes, pow_add, ← pow_mul]

private theorem encoded_digit {n m : ℕ} (H : Ports n → Fin m → Bool) {s e : ℕ} (hs : s ≤ 2*n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (encoded H / (2 ^ (2*n+m+1)) ^ (s+(2*n+1)*e)) % (2 ^ (2*n+m+1)) =
      (univ.filter (fun S : Finset (Ports n) => missed S = s ∧ untouched S = e)).sum
        (fun S => (2 : ℕ) ^ freeRows H S) := by
  let ix := fun S : Finset (Ports n) => missed S + (2*n+1)*untouched S
  change (encoded H / (2 ^ (2*n+m+1)) ^ (s+(2*n+1)*e)) % (2 ^ (2*n+m+1)) = _
  unfold encoded
  rw [digit_extract univ ix (fun S => (2 : ℕ) ^ freeRows H S) (2 ^ (2*n+m+1)) _
    (by positivity) (fun j => coefficient_lt H (fun S => ix S = j))]
  congr 1
  ext S
  simpa only [mem_filter_univ] using (index_eq_iff (missed_le S) hs : _)

private theorem recover_quotient (offset W : ℕ) : (offset + 6 * W - offset) / 6 = W := by
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

end PEqualNP.Outside.L_pcx_697

open PEqualNP.Outside.L_pcx_697

set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_pcx_697 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m a b : ℕ, ∀ H : (Fin n × Bool) → Fin m → Bool,
  let P := Fin n × Bool
  let t := 2*n+m+1
  let base := 2^t
  let rad := 2*n+1
  let T := P ⊕ (Fin n × Fin rad)
  let Q := Fin m ⊕ (T × Fin t)
  let L := Fin (a+1) ⊕ P
  let R := Fin (b+1) ⊕ Q
  let link : P → Q → Prop := fun p => Sum.elim (fun j => H p j = true)
    (fun v => Sum.elim (fun s => p = s) (fun i => p.1 = i.1) v.1)
  let E : L → R → Prop := Sum.elim (fun _ _ => True)
    (fun p => Sum.elim (fun _ => True) (link p))
  let X : Finset L := Finset.univ
  let Y : Finset R := Finset.univ
  let ports : Finset P := Finset.univ
  let pairs : Finset (Fin n) := Finset.univ
  let rows : Finset (Fin m) := Finset.univ
  let subsets : Finset (Finset P) := Finset.univ
  let u := fun (S : Finset P) => (ports.filter (fun p => p ∉ S)).card
  let h := fun (S : Finset P) =>
    (pairs.filter (fun i => (i,false) ∉ S ∧ (i,true) ∉ S)).card
  let free := fun (S : Finset P) =>
    (rows.filter (fun j => ∀ p ∈ S, H p j = false)).card
  let M := m+t*(2*n+n*rad)
  let offset := 3*(2^(a+1)-2)*2^(2*n) + 3*(2^(b+1)-2)*2^M
  let C := (Finset.univ.filter (fun f : (L → Fin 3) × (R → Fin 3) =>
    ∀ x y, E x y → f.1 x ≠ f.2 y)).card
  let Z := (C-offset)/6
  X.card = a+1+2*n ∧ Y.card = b+1+M ∧
  (∀ x, (Y.filter (fun y => ¬ E x y)).card ≤ M) ∧
  (∀ y, (X.filter (fun x => ¬ E x y)).card ≤ 2*n) ∧
  C = offset+6*Z ∧
  (∀ s e : ℕ, s ≤ 2*n → e ≤ n →
    (Z / base^(s+rad*e)) % base =
      (subsets.filter (fun S => u S = s ∧ h S = e)).sum (fun S => (2:ℕ)^(free S))) ∧
  (Z / base^n) % base =
    (Finset.univ : Finset (Fin n → Bool)).sum (fun z =>
      (2:ℕ)^((rows.filter (fun j => ∀ i, H (i,z i) j = false)).card))
 := by
  intro n m a b H
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let t := 2*n+m+1
  let r := 2*n+1
  let A := Fin (a+1)
  let B := Fin (b+1)
  let P := Ports n
  let Q := Rows n m r t
  let link : P → Q → Prop := probes H
  let M := m+t*(2*n+n*r)
  let offset := 3*(2^(a+1)-2)*2^(2*n) + 3*(2^(b+1)-2)*2^M
  let C := (Finset.univ.filter (fun f : (A ⊕ P → Fin 3) × (B ⊕ Q → Fin 3) => proper link f)).card
  have hC : C = offset + 6 * encoded H := by
    have hc := padded_count_filter link (0 : A) (0 : B) inferInstance
      (fun _ => Classical.propDecidable _)
    rw [encoded_eq, card_ports, card_rows, show Fintype.card A = a+1 from Fintype.card_fin _,
      show Fintype.card B = b+1 from Fintype.card_fin _] at hc
    exact hc
  have hZ : (C - offset) / 6 = encoded H := hC ▸ recover_quotient offset (encoded H)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (A ⊕ P) = a+1+2*n
    rw [Fintype.card_sum, card_ports, show Fintype.card A = a+1 from Fintype.card_fin _]
  · change Fintype.card (B ⊕ Q) = b+1+M
    rw [Fintype.card_sum, card_rows, show Fintype.card B = b+1 from Fintype.card_fin _]
  · intro x
    have h := left_nonedges (B := B) link x
    rw [card_rows, @tally_filter _ _ _ (fun _ => Classical.propDecidable _)] at h
    exact h
  · intro y
    have h := right_nonedges (A := A) link y
    rw [card_ports, @tally_filter _ _ _ (fun _ => Classical.propDecidable _)] at h
    exact h
  · change C = offset + 6 * ((C-offset)/6)
    rw [hZ]
    exact hC
  · intro s e hs _
    change (((C-offset)/6) / (2 ^ t) ^ (s+r*e)) % (2 ^ t) = _
    rw [hZ]
    exact encoded_digit H hs
  · change (((C-offset)/6) / (2 ^ t) ^ n) % (2 ^ t) = _
    rw [hZ]
    have hd := encoded_digit (e := 0) H (show n ≤ 2*n by rw [two_mul]; exact Nat.le_add_right _ _)
    rw [Nat.mul_zero, Nat.add_zero] at hd
    exact hd.trans (transversal_sum n m H)
