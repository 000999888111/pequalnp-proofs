import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card

namespace PEqualNP.Outside.L_lib_2696.Base

open Finset

def cover {d : ℕ} (E : Finset (Fin d × Fin d)) (C : Finset (Fin d)) : Prop :=
  ∀ z ∈ E, z.1 ∈ C ∨ z.2 ∈ C

def minimum {d : ℕ} (E : Finset (Fin d × Fin d)) (C : Finset (Fin d)) : Prop :=
  cover E C ∧ ∀ V, cover E V → C.card ≤ V.card

def ideal {ι : Type} (R : ι → ι → Prop) (T : Finset ι) : Prop :=
  ∀ i j, R i j → j ∈ T → i ∈ T

noncomputable def boundary {ι : Type} [Fintype ι] (R : ι → ι → Prop) :
    Finset (ι × ι) := by
  classical
  exact univ.filter (fun z => z.1 ≠ z.2 ∧ R z.1 z.2 ∧
    ∀ u, R z.1 u → R u z.2 → u = z.1 ∨ u = z.2)

def inside (b : ℕ) : ℕ := b + (if b = 1 then 0 else b)

noncomputable def coverPattern {n d : ℕ} (p : Fin n → Fin d) (C : Finset (Fin d)) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun i => p i ∉ C)

noncomputable def idealPattern {n t : ℕ} (p : Fin n → Fin t) (flip : Finset (Fin n))
    (T : Finset (Fin t)) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => (p i ∈ T ↔ i ∉ flip))

noncomputable def coverCount {n d : ℕ} (E : Finset (Fin d × Fin d)) (p : Fin n → Fin d)
    (X : Finset (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin d))).filter
    (fun T => cover E T ∧ coverPattern p T = X ∧ ∀ V, cover E V → T.card ≤ V.card)).card

noncomputable def idealCount {n t : ℕ} (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
    (flip X : Finset (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin t))).filter
    (fun T => ideal R T ∧ idealPattern p flip T = X)).card

def Host (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (d : ℕ) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (p : Fin n → Fin d),
    d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
    (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
    Function.Injective p ∧ ∀ X, coverCount E p X = m X

def PosetData (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (t : ℕ) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
      (flip : Finset (Fin n)) (b : Fin t → ℕ),
    let H := boundary R
    (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧
    (∀ i j, R i j → R j i → i = j) ∧ Function.Injective p ∧
    (∀ i j, R (p i) (p j) → i = j) ∧ (∀ i, 0 < b i) ∧
    2 * univ.sum b ≤ k ∧ univ.sum (fun i => inside (b i)) + H.card ≤ e ∧
    (∀ i, inside (b i) + (H.filter (fun z => z.1 = i)).card ≤ D * b i ∧
      inside (b i) + (H.filter (fun z => z.2 = i)).card ≤ D * b i) ∧
    ∀ X, idealCount R p flip X = m X

theorem mem_boundary {ι : Type} [Fintype ι] {R : ι → ι → Prop} {i j : ι} :
    (i,j) ∈ boundary R ↔ i ≠ j ∧ R i j ∧
      ∀ u, R i u → R u j → u = i ∨ u = j := by
  classical
  simp [boundary]

theorem mem_coverPattern {n d : ℕ} {p : Fin n → Fin d} {C : Finset (Fin d)} {i : Fin n} :
    i ∈ coverPattern p C ↔ p i ∉ C := by
  classical
  simp [coverPattern]

theorem mem_idealPattern {n t : ℕ} {p : Fin n → Fin t} {flip : Finset (Fin n)}
    {T : Finset (Fin t)} {i : Fin n} :
    i ∈ idealPattern p flip T ↔ (p i ∈ T ↔ i ∉ flip) := by
  classical
  simp [idealPattern]

end PEqualNP.Outside.L_lib_2696.Base
namespace PEqualNP.Outside.L_lib_2696

-- The Hall argument is adapted from rifter0418's L-meta-17703 (PR #22368).
namespace Cover

theorem side {α β : Type} [DecidableEq α] [DecidableEq β] (E : Finset (α × β))
    (P : Finset α) (Q : Finset β)
    (hmin : ∀ (P' : Finset α) (Q' : Finset β), (∀ e ∈ E, e.1 ∈ P' ∨ e.2 ∈ Q') →
      P.card + Q.card ≤ P'.card + Q'.card)
    (hcov : ∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ Q) :
    ∃ f : {p // p ∈ P} → β, Function.Injective f ∧ ∀ p, (p.val, f p) ∈ E ∧ f p ∉ Q := by
  let t : {p // p ∈ P} → Finset β :=
    fun p => ((E.filter (fun e => e.1 = p.val)).image Prod.snd) \ Q
  have hall : ∀ S : Finset {p // p ∈ P}, S.card ≤ (S.biUnion t).card := by
    intro S
    have hsub : S.image Subtype.val ⊆ P := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact p.property
    have hc := hmin (P \ S.image Subtype.val) (Q ∪ S.biUnion t) (by
      intro e he
      rcases hcov e he with h | h
      · by_cases hS : e.1 ∈ S.image Subtype.val
        · right
          by_cases hq : e.2 ∈ Q
          · exact Finset.mem_union_left _ hq
          · apply Finset.mem_union_right
            obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hS
            rw [Finset.mem_biUnion]
            refine ⟨p, hp, ?_⟩
            show e.2 ∈ ((E.filter (fun e => e.1 = p.val)).image Prod.snd) \ Q
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hpe.symm⟩, rfl⟩, hq⟩
        · left
          exact Finset.mem_sdiff.mpr ⟨h, hS⟩
      · right
        exact Finset.mem_union_left _ h)
    have h1 : (P \ S.image Subtype.val).card + (S.image Subtype.val).card = P.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have h3 := Finset.card_union_le Q (S.biUnion t)
    omega
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f, hinj, fun p => ?_⟩
  have := hf p
  have h' : f p ∈ ((E.filter (fun e => e.1 = p.val)).image Prod.snd) \ Q := this
  rw [Finset.mem_sdiff] at h'
  obtain ⟨e, he, hef⟩ := Finset.mem_image.mp h'.1
  obtain ⟨heE, hep⟩ := Finset.mem_filter.mp he
  refine ⟨?_, h'.2⟩
  have : e = (p.val, f p) := Prod.ext hep hef
  rw [← this]
  exact heE

theorem konig {α β : Type} [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) :
    ∃ (M : Finset (α × β)) (P : Finset α) (Q : Finset β), M ⊆ E ∧
      (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') ∧
      (∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ Q) ∧ P.card + Q.card ≤ M.card := by
  classical
  have hex : ∃ k : ℕ, ∃ (P : Finset α) (Q : Finset β),
      (∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ Q) ∧ P.card + Q.card = k :=
    ⟨_, E.image Prod.fst, ∅, fun e he => Or.inl (Finset.mem_image_of_mem _ he), rfl⟩
  obtain ⟨P, Q, hcov, hk⟩ := Nat.find_spec hex
  have hmin : ∀ (P' : Finset α) (Q' : Finset β), (∀ e ∈ E, e.1 ∈ P' ∨ e.2 ∈ Q') →
      P.card + Q.card ≤ P'.card + Q'.card := by
    intro P' Q' h
    rw [hk]
    exact Nat.find_min' hex ⟨P', Q', h, rfl⟩
  obtain ⟨f, hfi, hf⟩ := side E P Q hmin hcov
  have hswap : ∀ (a : α) (b : β), (b, a) ∈ E.image Prod.swap ↔ (a, b) ∈ E := by
    intro a b
    constructor
    · intro h
      obtain ⟨e, he, hab⟩ := Finset.mem_image.mp h
      have : e = (a, b) := by
        rw [← Prod.swap_swap e, hab]; rfl
      rw [← this]; exact he
    · intro h
      exact Finset.mem_image.mpr ⟨(a, b), h, rfl⟩
  obtain ⟨g, hgi, hg⟩ := side (E.image Prod.swap) Q P (by
      intro Q' P' h
      have := hmin P' Q' (fun e he => by
        have := h (e.2, e.1) ((hswap e.1 e.2).mpr he)
        exact this.symm)
      omega) (by
      intro e he
      have h1 : (e.2, e.1) ∈ E := (hswap e.2 e.1).mp he
      exact (hcov _ h1).symm)
  have hg' : ∀ q : {q // q ∈ Q}, (g q, q.val) ∈ E ∧ g q ∉ P :=
    fun q => ⟨(hswap _ _).mp (hg q).1, (hg q).2⟩
  let M1 : Finset (α × β) := P.attach.image (fun p => (p.val, f p))
  let M2 : Finset (α × β) := Q.attach.image (fun q => (g q, q.val))
  have m1 : ∀ e ∈ M1, ∃ p : {p // p ∈ P}, e = (p.val, f p) := by
    intro e he
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp he
    exact ⟨p, hp.symm⟩
  have m2 : ∀ e ∈ M2, ∃ q : {q // q ∈ Q}, e = (g q, q.val) := by
    intro e he
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp he
    exact ⟨q, hq.symm⟩
  refine ⟨M1 ∪ M2, P, Q, ?_, ?_, ?_, hcov, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨p, rfl⟩ := m1 e h
      exact (hf p).1
    · obtain ⟨q, rfl⟩ := m2 e h
      exact (hg' q).1
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with h1 | h1 <;> rcases Finset.mem_union.mp he' with h2 | h2
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨p', rfl⟩ := m1 e' h2
      have : p = p' := Subtype.ext h
      rw [this]
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨q, rfl⟩ := m2 e' h2
      exfalso
      apply (hg' q).2
      have h' : p.val = g q := h
      rw [← h']
      exact p.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨p, rfl⟩ := m1 e' h2
      exfalso
      apply (hg' q).2
      have h' : g q = p.val := h
      rw [h']
      exact p.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨q', rfl⟩ := m2 e' h2
      have : q = q' := hgi h
      rw [this]
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with h1 | h1 <;> rcases Finset.mem_union.mp he' with h2 | h2
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨p', rfl⟩ := m1 e' h2
      have : p = p' := hfi h
      rw [this]
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨q, rfl⟩ := m2 e' h2
      exfalso
      apply (hf p).2
      have h' : f p = q.val := h
      rw [h']
      exact q.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨p, rfl⟩ := m1 e' h2
      exfalso
      apply (hf p).2
      have h' : q.val = f p := h
      rw [← h']
      exact q.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨q', rfl⟩ := m2 e' h2
      have : q = q' := Subtype.ext h
      rw [this]
  · have hd : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨q, hq⟩ := m2 _ h2
      apply (hg' q).2
      have h' : p.val = g q := congrArg Prod.fst hq
      rw [← h']
      exact p.property
    have c1 : M1.card = P.card := by
      rw [Finset.card_image_of_injective _ (fun p p' h => Subtype.ext (congrArg Prod.fst h)),
        Finset.card_attach]
    have c2 : M2.card = Q.card := by
      rw [Finset.card_image_of_injective _ (fun q q' h => Subtype.ext (congrArg Prod.snd h)),
        Finset.card_attach]
    rw [Finset.card_union_of_disjoint hd, c1, c2]

end Cover

end PEqualNP.Outside.L_lib_2696
namespace PEqualNP.Outside.L_lib_2696.Match

open Base Finset

variable {α : Type} [Fintype α] {d : ℕ}

def endAt (l r : α → Fin d) (bits : α → Bool) (a : α) : Fin d :=
  if bits a = true then l a else r a

def choices (l r : α → Fin d) (bits : α → Bool) : Finset (Fin d) :=
  univ.image (endAt l r bits)

omit [Fintype α] in
theorem endAt_injective {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    Function.Injective (endAt l r bits) := by
  intro a b h
  by_cases ha : bits a = true <;> by_cases hb : bits b = true
  · exact hl (by simpa [endAt, ha, hb] using h)
  · exact False.elim (sep a b (by simpa [endAt, ha, hb] using h))
  · exact False.elim (sep b a (by simpa [endAt, ha, hb] using h.symm))
  · exact hr (by simpa [endAt, ha, hb] using h)

theorem card_choices {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    (choices l r bits).card = Fintype.card α := by
  rw [choices, card_image_of_injective _ (endAt_injective hl hr sep bits), card_univ]

theorem left_mem {l r : α → Fin d} (hl : Function.Injective l)
    (sep : ∀ a b, l a ≠ r b) (a : α) (bits : α → Bool) :
    l a ∈ choices l r bits ↔ bits a = true := by
  constructor
  · intro hm
    obtain ⟨b, _, hb⟩ := mem_image.mp hm
    by_cases h : bits b = true
    · have eq : b = a := hl (by simpa [endAt, h] using hb)
      simpa [eq] using h
    · exact False.elim (sep a b (by simpa [endAt, h] using hb.symm))
  · intro h
    exact mem_image.mpr ⟨a, mem_univ _, by simp [endAt, h]⟩

theorem right_mem {l r : α → Fin d} (hr : Function.Injective r)
    (sep : ∀ a b, l a ≠ r b) (a : α) (bits : α → Bool) :
    r a ∈ choices l r bits ↔ bits a = false := by
  constructor
  · intro hm
    obtain ⟨b, _, hb⟩ := mem_image.mp hm
    by_cases h : bits b = true
    · exact False.elim (sep b a (by simpa [endAt, h] using hb))
    · have eq : b = a := hr (by simpa [endAt, h] using hb)
      simpa [eq] using h
  · intro h
    exact mem_image.mpr ⟨a, mem_univ _, by simp [endAt, h]⟩

def read (l : α → Fin d) (C : Finset (Fin d)) (a : α) : Bool :=
  decide (l a ∈ C)

theorem read_choices {l r : α → Fin d} (hl : Function.Injective l)
    (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    read l (choices l r bits) = bits := by
  funext a
  cases h : bits a <;> simp [read, left_mem hl sep, h]

theorem choices_subset {l r : α → Fin d} {E : Finset (Fin d × Fin d)}
    (hedge : ∀ a, (l a, r a) ∈ E) {C : Finset (Fin d)} (hC : cover E C) :
    choices l r (read l C) ⊆ C := by
  intro v hv
  obtain ⟨a, _, ha⟩ := mem_image.mp hv
  subst v
  by_cases h : l a ∈ C
  · simp [endAt, read, h]
  · have h' := (hC (l a, r a) (hedge a)).resolve_left h
    simpa [endAt, read, h] using h'

theorem choices_eq_of_small {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b)
    {E : Finset (Fin d × Fin d)} (hedge : ∀ a, (l a, r a) ∈ E)
    {C : Finset (Fin d)} (hC : cover E C) (hsmall : C.card ≤ Fintype.card α) :
    choices l r (read l C) = C :=
  eq_of_subset_of_card_le (choices_subset hedge hC) (by
    rw [card_choices hl hr sep]
    exact hsmall)

theorem minimum_iff_choices (l r : α → Fin d) (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) {E : Finset (Fin d × Fin d)}
    (hedge : ∀ a, (l a, r a) ∈ E) {B : Finset (Fin d)} (hB : cover E B)
    (hBcard : B.card ≤ Fintype.card α) {C : Finset (Fin d)} :
    minimum E C ↔ cover E C ∧ ∃ bits, choices l r bits = C := by
  constructor
  · intro h
    exact ⟨h.1, read l C, choices_eq_of_small hl hr sep hedge h.1 ((h.2 _ hB).trans hBcard)⟩
  · rintro ⟨hC, bits, rfl⟩
    refine ⟨hC, fun V hV => ?_⟩
    rw [card_choices hl hr sep, ← card_choices hl hr sep (read l V)]
    exact card_le_card (choices_subset hedge hV)

end PEqualNP.Outside.L_lib_2696.Match
namespace PEqualNP.Outside.L_lib_2696.Quot

open Relation

structure Model {α : Type*} [Fintype α] (edge : α → α → Prop) where
  t : Nat
  index : α → Fin t
  onto : Function.Surjective index
  R : Fin t → Fin t → Prop
  reach : ∀ x y, R (index x) (index y) ↔ ReflTransGen edge x y
  refl : ∀ i, R i i
  trans : ∀ i j k, R i j → R j k → R i k
  antisymm : ∀ i j, R i j → R j i → i = j
  b : Fin t → Nat
  b_eq : ∀ i, b i = (Finset.univ.filter (fun x : α => index x = i)).card
  b_pos : ∀ i, 0 < b i
  sum_b : (∑ i, b i) = Fintype.card α
  cross : ∀ i j, i ≠ j → R i j → (∀ k, R i k → R k j → k = i ∨ k = j) →
    ∃ x y, index x = i ∧ index y = j ∧ edge x y
  insideOut : ∀ x, 1 < b (index x) → ∃ y, x ≠ y ∧ index y = index x ∧ edge x y
  insideIn : ∀ x, 1 < b (index x) → ∃ y, x ≠ y ∧ index y = index x ∧ edge y x

theorem Model.same {α : Type*} [Fintype α] {edge : α → α → Prop} (q : Model edge)
    (x y : α) : q.index x = q.index y ↔ ReflTransGen edge x y ∧ ReflTransGen edge y x := by
  rw [← q.reach x y, ← q.reach y x]
  constructor
  · intro eq
    rw [eq]
    exact ⟨q.refl _, q.refl _⟩
  · exact fun ⟨xy, yx⟩ => q.antisymm _ _ xy yx

private def components {α : Type*} (edge : α → α → Prop) : Setoid α where
  r x y := ReflTransGen edge x y ∧ ReflTransGen edge y x
  iseqv := by
    constructor
    · exact fun _ => ⟨.refl, .refl⟩
    · exact fun h => ⟨h.2, h.1⟩
    · exact fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩

private theorem crossing {α β : Type*} {edge : α → α → Prop} (idx : α → β) {x y : α}
    (path : ReflTransGen edge x y) (diff : idx x ≠ idx y)
    (between : ∀ z, ReflTransGen edge x z → ReflTransGen edge z y →
      idx z = idx x ∨ idx z = idx y) :
    ∃ a b, idx a = idx x ∧ idx b = idx y ∧ edge a b := by
  induction path with
  | refl => exact (diff rfl).elim
  | @tail w y first last ih =>
    rcases between w first (.single last) with left | right
    · exact ⟨w, y, left, rfl, last⟩
    · have diff' : idx x ≠ idx w := fun eq => diff (eq.trans right)
      have between' (z : α) (xz : ReflTransGen edge x z) (zw : ReflTransGen edge z w) :
          idx z = idx x ∨ idx z = idx w :=
        (between z xz (zw.tail last)).imp_right (fun h => h.trans right.symm)
      obtain ⟨a, b, ha, hb, ab⟩ := ih diff' between'
      exact ⟨a, b, ha, hb.trans right, ab⟩

private theorem firstNonloop {α : Type*} {edge : α → α → Prop} {x y : α}
    (path : ReflTransGen edge x y) (diff : x ≠ y) :
    ∃ z, x ≠ z ∧ edge x z ∧ ReflTransGen edge z y := by
  classical
  induction path with
  | refl => exact (diff rfl).elim
  | @tail w y _ last ih =>
    by_cases eq : x = w
    · subst w
      exact ⟨y, diff, last, .refl⟩
    · obtain ⟨z, hz, first, rest⟩ := ih eq
      exact ⟨z, hz, first, rest.tail last⟩

noncomputable def model {α : Type*} [Fintype α] (edge : α → α → Prop) : Model edge := by
  classical
  let Q := Quotient (components edge)
  letI : Fintype Q := Fintype.ofFinite Q
  let t := Fintype.card Q
  let label := Fintype.equivFin Q
  let idx (x : α) : Fin t := label (Quotient.mk (components edge) x)
  have onto : Function.Surjective idx := label.surjective.comp Quotient.mk_surjective
  have same (x y : α) : idx x = idx y ↔ ReflTransGen edge x y ∧ ReflTransGen edge y x :=
    ⟨fun eq => Quotient.exact (label.injective eq),
      fun both => congrArg label (Quotient.sound both)⟩
  let rep (i : Fin t) : α := Classical.choose (onto i)
  have index_rep (i : Fin t) : idx (rep i) = i := Classical.choose_spec (onto i)
  let R (i j : Fin t) := ReflTransGen edge (rep i) (rep j)
  have reach (x y : α) : R (idx x) (idx y) ↔ ReflTransGen edge x y := by
    have hx := (same x (rep (idx x))).mp (index_rep (idx x)).symm
    have hy := (same y (rep (idx y))).mp (index_rep (idx y)).symm
    exact ⟨fun h => hx.1.trans (h.trans hy.2), fun h => hx.2.trans (h.trans hy.1)⟩
  let fiber (i : Fin t) := Finset.univ.filter (fun x : α => idx x = i)
  have memFiber (i : Fin t) (x : α) : x ∈ fiber i ↔ idx x = i := by
    simp [fiber]
  have other (x : α) (large : 1 < (fiber (idx x)).card) : ∃ y, x ≠ y ∧ idx y = idx x := by
    obtain ⟨a, ha, c, hc, ac⟩ := Finset.one_lt_card.mp large
    by_cases eq : x = a
    · exact ⟨c, fun h => ac (eq.symm.trans h), (memFiber _ _).mp hc⟩
    · exact ⟨a, eq, (memFiber _ _).mp ha⟩
  refine
    { t := t, index := idx, onto := onto, R := R, reach := reach
      refl := fun _ => .refl, trans := fun _ _ _ first last => first.trans last
      antisymm := fun i j first last => by
        have eq := (same (rep i) (rep j)).mpr ⟨first,last⟩
        simpa only [index_rep] using eq
      b := fun i => (fiber i).card, b_eq := fun _ => rfl
      b_pos := fun i => Finset.card_pos.mpr ⟨rep i, (memFiber _ _).mpr (index_rep i)⟩
      sum_b := ?_, cross := ?_, insideOut := ?_, insideIn := ?_ }
  · symm
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
  · intro i j diff r interval
    have diff' : idx (rep i) ≠ idx (rep j) := by simpa only [index_rep] using diff
    have between (z : α) (iz : ReflTransGen edge (rep i) z)
        (zj : ReflTransGen edge z (rep j)) : idx z = idx (rep i) ∨ idx z = idx (rep j) := by
      have left : R i (idx z) := by
        simpa only [index_rep] using (reach _ _).mpr iz
      have right : R (idx z) j := by
        simpa only [index_rep] using (reach _ _).mpr zj
      simpa only [index_rep] using interval _ left right
    simpa only [index_rep] using crossing idx r diff' between
  · intro x large
    obtain ⟨y, diff, sameIdx⟩ := other x large
    obtain ⟨xy, yx⟩ := (same x y).mp sameIdx.symm
    obtain ⟨z, xz, first, rest⟩ := firstNonloop xy diff
    exact ⟨z, xz, (same x z).mpr ⟨.single first, rest.trans yx⟩ |>.symm, first⟩
  · intro x large
    obtain ⟨y, diff, sameIdx⟩ := other x large
    obtain ⟨xy, yx⟩ := (same x y).mp sameIdx.symm
    have path : ReflTransGen (Function.swap edge) x y := reflTransGen_swap.mpr yx
    obtain ⟨z, xz, first, rest⟩ := firstNonloop path diff
    have yz : ReflTransGen edge y z := reflTransGen_swap.mp rest
    exact ⟨z, xz, (same x z).mpr ⟨xy.trans yz, .single first⟩ |>.symm, first⟩

theorem boundaryTrans {ι : Type} [Fintype ι] (R : ι → ι → Prop) (refl : ∀ i, R i i)
    (trans : ∀ i j k, R i j → R j k → R i k)
    (antisymm : ∀ i j, R i j → R j i → i = j) {i j : ι} (h : R i j) :
    ReflTransGen (fun a b => (a,b) ∈ Base.boundary R) i j := by
  classical
  let interval (a b : ι) := Finset.univ.filter (fun k => R a k ∧ R k b)
  have memInterval (a b k : ι) : k ∈ interval a b ↔ R a k ∧ R k b := by simp [interval]
  suffices go : ∀ (n : Nat) (a b : ι), (interval a b).card = n → R a b →
      ReflTransGen (fun x y => (x,y) ∈ Base.boundary R) a b by
    exact go _ i j rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b card ab
    by_cases eq : a = b
    · subst b
      exact .refl
    by_cases continuous : ∀ k, R a k → R k b → k = a ∨ k = b
    · exact .single (Base.mem_boundary.mpr ⟨eq, ab, continuous⟩)
    push Not at continuous
    obtain ⟨k, ak, kb, ka, kbn⟩ := continuous
    have leftSub : interval a k ⊆ interval a b := by
      intro x hx
      obtain ⟨ax, xk⟩ := (memInterval a k x).mp hx
      exact (memInterval a b x).mpr ⟨ax, trans _ _ _ xk kb⟩
    have rightSub : interval k b ⊆ interval a b := by
      intro x hx
      obtain ⟨kx, xb⟩ := (memInterval k b x).mp hx
      exact (memInterval a b x).mpr ⟨trans _ _ _ ak kx, xb⟩
    have leftSmaller : (interval a k).card < n := by
      rw [← card]
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset leftSub).mpr
      refine ⟨b, (memInterval a b b).mpr ⟨ab, refl b⟩, ?_⟩
      exact fun hm => kbn (antisymm _ _ kb ((memInterval a k b).mp hm).2)
    have rightSmaller : (interval k b).card < n := by
      rw [← card]
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset rightSub).mpr
      refine ⟨a, (memInterval a b a).mpr ⟨refl a, ab⟩, ?_⟩
      exact fun hm => ka (antisymm _ _ ((memInterval k b a).mp hm).1 ak)
    exact (ih _ leftSmaller a k rfl ak).trans (ih _ rightSmaller k b rfl kb)

end PEqualNP.Outside.L_lib_2696.Quot
namespace PEqualNP.Outside.L_lib_2696.Quot

open Relation

variable {α : Type*} {edge : α → α → Prop} {f : α → Bool}

theorem reach_closed (hclosed : ∀ a b, edge a b → f b = true → f a = true)
    {a b : α} (path : ReflTransGen edge a b) (hb : f b = true) : f a = true := by
  induction path with
  | refl => exact hb
  | tail _ step ih => exact ih (hclosed _ _ step hb)

variable [Fintype α]

private noncomputable def representative (q : Model edge) (i : Fin q.t) : α :=
  Classical.choose (q.onto i)

private theorem index_representative (q : Model edge) (i : Fin q.t) :
    q.index (representative q i) = i := Classical.choose_spec (q.onto i)

noncomputable def asIdeal (q : Model edge) (f : α → Bool) : Finset (Fin q.t) :=
  Finset.univ.filter (fun i => f (representative q i) = true)

def asBits (q : Model edge) (T : Finset (Fin q.t)) (a : α) : Bool :=
  decide (q.index a ∈ T)

theorem asBits_eq_true (q : Model edge) (T : Finset (Fin q.t)) (a : α) :
    asBits q T a = true ↔ q.index a ∈ T := by simp [asBits]

private theorem mem_asIdeal_rep (q : Model edge) (f : α → Bool) (i : Fin q.t) :
    i ∈ asIdeal q f ↔ f (representative q i) = true := by simp [asIdeal]

theorem mem_asIdeal (q : Model edge) (hclosed : ∀ a b, edge a b → f b = true → f a = true)
    (a : α) : q.index a ∈ asIdeal q f ↔ f a = true := by
  rw [mem_asIdeal_rep]
  have both := (q.same (representative q (q.index a)) a).mp (index_representative q _)
  exact ⟨reach_closed hclosed both.2, reach_closed hclosed both.1⟩

theorem asIdeal_isIdeal (q : Model edge)
    (hclosed : ∀ a b, edge a b → f b = true → f a = true) : Base.ideal q.R (asIdeal q f) := by
  intro i j ij hj
  rw [mem_asIdeal_rep] at hj ⊢
  have path : ReflTransGen edge (representative q i) (representative q j) :=
    (q.reach _ _).mp (by simpa only [index_representative] using ij)
  exact reach_closed hclosed path hj

theorem closed_asBits (q : Model edge) {T : Finset (Fin q.t)} (hI : Base.ideal q.R T) :
    ∀ a b, edge a b → asBits q T b = true → asBits q T a = true := by
  intro a b edgeAB hb
  rw [asBits_eq_true] at hb ⊢
  exact hI _ _ ((q.reach _ _).mpr (.single edgeAB)) hb

theorem asBits_asIdeal (q : Model edge)
    (hclosed : ∀ a b, edge a b → f b = true → f a = true) : asBits q (asIdeal q f) = f := by
  funext a
  have h := (asBits_eq_true q (asIdeal q f) a).trans (mem_asIdeal q hclosed a)
  cases left : asBits q (asIdeal q f) a <;> cases right : f a <;> simp_all

theorem asIdeal_asBits (q : Model edge) (T : Finset (Fin q.t)) : asIdeal q (asBits q T) = T := by
  apply Finset.ext
  intro i
  rw [mem_asIdeal_rep, asBits_eq_true, index_representative]

end PEqualNP.Outside.L_lib_2696.Quot
namespace PEqualNP.Outside.L_lib_2696.ForwardBits

open Base

variable {α : Type} [Fintype α] {d : Nat}

def legal (E : Finset (Fin d × Fin d)) (l r : α → Fin d) (bits : α → Bool) : Prop :=
  cover E (Match.choices l r bits)

def varies (E : Finset (Fin d × Fin d)) (l r : α → Fin d) (a : α) : Prop :=
  (∃ bits, legal E l r bits ∧ bits a = true) ∧
    (∃ bits, legal E l r bits ∧ bits a = false)

abbrev Active (E : Finset (Fin d × Fin d)) (l r : α → Fin d) :=
  {a : α // varies E l r a}

def edge (E : Finset (Fin d × Fin d)) (l r : α → Fin d)
    (a b : Active E l r) : Prop :=
  (l a.val, r b.val) ∈ E

noncomputable def extend (E : Finset (Fin d × Fin d)) (l r : α → Fin d)
    (base : α → Bool) (bits : Active E l r → Bool) (a : α) : Bool := by
  classical
  exact if h : varies E l r a then bits ⟨a, h⟩ else base a

variable {E : Finset (Fin d × Fin d)} {l r : α → Fin d}

theorem extend_active (base : α → Bool) (bits : Active E l r → Bool) (a : Active E l r) :
    extend E l r base bits a.val = bits a := by
  simp only [extend, dite_eq_left a.property]

private theorem agree_inactive {f g : α → Bool} (hf : legal E l r f) (hg : legal E l r g)
    {a : α} (ha : ¬varies E l r a) : f a = g a := by
  cases hfa : f a <;> cases hga : g a
  · rfl
  · exact (ha ⟨⟨g, hg, hga⟩, ⟨f, hf, hfa⟩⟩).elim
  · exact (ha ⟨⟨f, hf, hfa⟩, ⟨g, hg, hga⟩⟩).elim
  · rfl

theorem extend_restrict {base f : α → Bool} (hbase : legal E l r base) (hf : legal E l r f) :
    extend E l r base (fun a => f a.val) = f := by
  classical
  funext a
  by_cases h : varies E l r a
  · exact extend_active base (fun x => f x.val) (⟨a, h⟩ : Active E l r)
  · rw [extend, dite_eq_right h]
    exact agree_inactive hbase hf h

private theorem transfer_choice {f g : α → Bool} {v : Fin d}
    (agree : ∀ a, (v = l a ∨ v = r a) → f a = g a) :
    v ∈ Match.choices l r f → v ∈ Match.choices l r g := by
  intro hv
  obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp hv
  have ends : v = l a ∨ v = r a := by
    cases h : f a with
    | false => exact Or.inr (by simpa [Match.endAt, h] using hv.symm)
    | true => exact Or.inl (by simpa [Match.endAt, h] using hv.symm)
  exact Finset.mem_image.mpr ⟨a, ha, by simpa only [Match.endAt, ← agree a ends] using hv⟩

private theorem stable_membership {base f : α → Bool} (hbase : legal E l r base)
    (hf : legal E l r f) (bits : Active E l r → Bool) {v : Fin d}
    (none : ∀ a : Active E l r, ¬(v = l a.val ∨ v = r a.val)) :
    v ∈ Match.choices l r (extend E l r base bits) ↔ v ∈ Match.choices l r f := by
  have agree (a : α) (he : v = l a ∨ v = r a) : extend E l r base bits a = f a := by
    have hi : ¬varies E l r a := fun hv => none ⟨a, hv⟩ he
    rw [extend, dite_eq_right hi]
    exact agree_inactive hbase hf hi
  exact ⟨transfer_choice agree, transfer_choice (fun a h => (agree a h).symm)⟩

theorem restrict_closed (hl : Function.Injective l) (hr : Function.Injective r)
    (sep : ∀ a b, l a ≠ r b) {f : α → Bool} (hf : legal E l r f)
    (a b : Active E l r) (hab : edge E l r a b) (hb : f b.val = true) :
    f a.val = true := by
  rcases hf (l a.val, r b.val) hab with h | h
  · exact (Match.left_mem hl sep a.val f).mp h
  · have hfalse := (Match.right_mem hr sep b.val f).mp h
    rw [hb] at hfalse
    contradiction

theorem extend_legal {left : Finset (Fin d)}
    (shore : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left)
    (lmem : ∀ a, l a ∈ left) (rout : ∀ a, r a ∉ left)
    (hl : Function.Injective l) (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b)
    {base : α → Bool} (hbase : legal E l r base) {bits : Active E l r → Bool}
    (closed : ∀ a b, edge E l r a b → bits b = true → bits a = true) :
    legal E l r (extend E l r base bits) := by
  classical
  intro z hz
  by_contra hUncovered
  let C := Match.choices l r (extend E l r base bits)
  have missingL : z.1 ∉ C := fun h => hUncovered (Or.inl h)
  have missingR : z.2 ∉ C := fun h => hUncovered (Or.inr h)
  have atLeft (a : Active E l r) (ha : z.1 = l a.val) : bits a = false := by
    cases h : bits a with
    | false => rfl
    | true =>
      exact (missingL (ha.symm ▸ (Match.left_mem hl sep a.val (extend E l r base bits)).mpr
        ((extend_active base bits a).trans h))).elim
  have atRight (a : Active E l r) (ha : z.2 = r a.val) : bits a = true := by
    cases h : bits a with
    | false =>
      exact (missingR (ha.symm ▸ (Match.right_mem hr sep a.val (extend E l r base bits)).mpr
        ((extend_active base bits a).trans h))).elim
    | true => rfl
  have remainsL {f : α → Bool} (hf : legal E l r f)
      (none : ¬∃ a : Active E l r, z.1 = l a.val) :
      z.1 ∈ C ↔ z.1 ∈ Match.choices l r f := by
    apply stable_membership hbase hf bits
    intro a ha
    rcases ha with h | h
    · exact none ⟨a, h⟩
    · exact rout a.val (h ▸ (shore z hz).1)
  have remainsR {f : α → Bool} (hf : legal E l r f)
      (none : ¬∃ a : Active E l r, z.2 = r a.val) :
      z.2 ∈ C ↔ z.2 ∈ Match.choices l r f := by
    apply stable_membership hbase hf bits
    intro a ha
    rcases ha with h | h
    · exact (shore z hz).2 (h.symm ▸ lmem a.val)
    · exact none ⟨a, h⟩
  by_cases exL : ∃ a : Active E l r, z.1 = l a.val
  · obtain ⟨a, ha⟩ := exL
    by_cases exR : ∃ b : Active E l r, z.2 = r b.val
    · obtain ⟨b, hb⟩ := exR
      have eab : edge E l r a b := by
        change (l a.val, r b.val) ∈ E
        have hp : (l a.val, r b.val) = z := Prod.ext ha.symm hb.symm
        rw [hp]
        exact hz
      have eq := closed a b eab (atRight b hb)
      rw [atLeft a ha] at eq
      contradiction
    · obtain ⟨f, hf, haFalse⟩ := a.property.2
      have missF : z.1 ∉ Match.choices l r f := by
        rw [ha, Match.left_mem hl sep, haFalse]
        decide
      exact missingR ((remainsR hf exR).mpr ((hf z hz).resolve_left missF))
  · by_cases exR : ∃ b : Active E l r, z.2 = r b.val
    · obtain ⟨b, hb⟩ := exR
      obtain ⟨f, hf, hbTrue⟩ := b.property.1
      have missF : z.2 ∉ Match.choices l r f := by
        rw [hb, Match.right_mem hr sep, hbTrue]
        decide
      exact missingL ((remainsL hf exL).mpr ((hf z hz).resolve_right missF))
    · rcases hbase z hz with h | h
      · exact missingL ((remainsL hbase exL).mpr h)
      · exact missingR ((remainsR hbase exR).mpr h)

theorem port_active {f g : α → Bool} (hf : legal E l r f) (hg : legal E l r g)
    {v : Fin d} (hv : v ∈ Match.choices l r f) (hn : v ∉ Match.choices l r g) :
    ∃ a : Active E l r, v = l a.val ∨ v = r a.val := by
  classical
  by_contra h
  apply hn
  apply transfer_choice _ hv
  intro a ha
  exact agree_inactive hf hg (fun hvar => h ⟨⟨a, hvar⟩, ha⟩)

end PEqualNP.Outside.L_lib_2696.ForwardBits
namespace PEqualNP.Outside.L_lib_2696.Capacity

open Base
open Classical
open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] {t d D : Nat}

omit [Fintype α] in
private theorem card_rows (A : Finset (α × α)) (index : α → Fin t) :
    A.card = ∑ i, (A.filter (fun z => index z.1 = i)).card :=
  Finset.card_eq_sum_card_fiberwise (f := fun (z : α × α) => index z.1)
    (fun _ _ => Finset.mem_univ _)

private theorem row_lower {A : Finset (α × α)} {H : Finset (Fin t × Fin t)}
    {index : α → Fin t} {b : Fin t → Nat}
    (hb : ∀ i, b i = (Finset.univ.filter (fun a => index a = i)).card)
    (hp : ∀ i, 0 < b i) (hm : ∀ a : α, (a,a) ∈ A)
    (hn : ∀ z ∈ H, z.1 ≠ z.2)
    (hx : ∀ z ∈ H, ∃ p ∈ A, index p.1 = z.1 ∧ index p.2 = z.2)
    (ho : ∀ a, 1 < b (index a) → ∃ c, index c = index a ∧ c ≠ a ∧ (a,c) ∈ A)
    (i : Fin t) :
    inside (b i) + (H.filter (fun z => z.1 = i)).card ≤
      (A.filter (fun z => index z.1 = i)).card := by
  let fiber : Finset α := Finset.univ.filter (fun a => index a = i)
  let row : Finset (α × α) := A.filter (fun z => index z.1 = i)
  let within := row.filter (fun z => index z.2 = i)
  let across := row.filter (fun z => index z.2 ≠ i)
  let matched := within.filter (fun z => z.1 = z.2)
  let extra := within.filter (fun z => z.1 ≠ z.2)
  have splitRow : within.card + across.card = row.card :=
    Finset.card_filter_add_card_filter_not (s := row) (fun z => index z.2 = i)
  have splitWithin : matched.card + extra.card = within.card :=
    Finset.card_filter_add_card_filter_not (s := within) (fun z => z.1 = z.2)
  have matchedImage : fiber ⊆ matched.image Prod.fst := by
    intro a ha
    have hi : index a = i := (Finset.mem_filter.mp ha).2
    apply Finset.mem_image.mpr
    exact ⟨(a,a), by simp [matched, within, row, hm a, hi], rfl⟩
  have matchedCount : b i ≤ matched.card := by
    rw [hb i]
    exact (Finset.card_le_card matchedImage).trans Finset.card_image_le
  have diagonalCount : inside (b i) ≤ within.card := by
    by_cases hi : b i = 1
    · simp only [inside, hi, ite_true, Nat.add_zero]
      omega
    · have hlarge : 1 < b i := by have := hp i; omega
      have extraImage : fiber ⊆ extra.image Prod.fst := by
        intro a ha
        have hai : index a = i := (Finset.mem_filter.mp ha).2
        obtain ⟨c, hc, hne, hac⟩ := ho a (by simpa only [hai] using hlarge)
        apply Finset.mem_image.mpr
        exact ⟨(a,c), by simp [extra, within, row, hac, hai, hc, hne.symm], rfl⟩
      have extraCount : b i ≤ extra.card := by
        rw [hb i]
        exact (Finset.card_le_card extraImage).trans Finset.card_image_le
      simp only [inside, ite_eq_right hi]
      omega
  have acrossImage : H.filter (fun z => z.1 = i) ⊆
      across.image (fun p => (index p.1, index p.2)) := by
    intro z hz
    obtain ⟨hzH, hzi⟩ := Finset.mem_filter.mp hz
    obtain ⟨p, hp, hp₁, hp₂⟩ := hx z hzH
    have hpi : index p.1 = i := hp₁.trans hzi
    have hpj : index p.2 ≠ i := by
      rw [hp₂, ← hzi]
      exact (hn z hzH).symm
    exact Finset.mem_image.mpr ⟨p, by simp [across, row, hp, hpi, hpj], Prod.ext hp₁ hp₂⟩
  have acrossCount : (H.filter (fun z => z.1 = i)).card ≤ across.card :=
    (Finset.card_le_card acrossImage).trans Finset.card_image_le
  change _ ≤ row.card
  omega

private theorem row_upper {A : Finset (α × α)} {index : α → Fin t} {b : Fin t → Nat}
    (hb : ∀ i, b i = (Finset.univ.filter (fun a => index a = i)).card)
    (hd : ∀ a, (A.filter (fun z => z.1 = a)).card ≤ D) (i : Fin t) :
    (A.filter (fun z => index z.1 = i)).card ≤ D * b i := by
  let row : Finset (α × α) := A.filter (fun z => index z.1 = i)
  let fiber : Finset α := Finset.univ.filter (fun a => index a = i)
  have hf : fiber.card = b i := (hb i).symm
  have maps : (row : Set (α × α)).MapsTo Prod.fst fiber := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  calc
    row.card = ∑ a ∈ fiber, (row.filter (fun z => z.1 = a)).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _a ∈ fiber, D := by
      apply Finset.sum_le_sum
      intro a _
      apply le_trans (Finset.card_le_card _) (hd a)
      intro z hz
      obtain ⟨hz, hza⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hza⟩
    _ = D * b i := by simp [hf, Nat.mul_comm]

private theorem mem_flip {β : Type*} [DecidableEq β] {F : Finset (β × β)} {z : β × β} :
    z ∈ F.image Prod.swap ↔ z.swap ∈ F := by
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    simpa using hp
  · intro hz
    exact Finset.mem_image.mpr ⟨z.swap, hz, by simp⟩

private theorem card_filter_flip {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (F : Finset (β × β)) (f : β → γ) (a : γ) :
    ((F.image Prod.swap).filter (fun z => f z.1 = a)).card =
      (F.filter (fun z => f z.2 = a)).card := by
  have eq : (F.image Prod.swap).filter (fun z => f z.1 = a) =
      (F.filter (fun z => f z.2 = a)).image Prod.swap := by
    ext z
    simp only [Finset.mem_filter, mem_flip, Prod.snd_swap]
  rw [eq, Finset.card_image_of_injective _ Prod.swap_injective]

omit [Fintype α] in
private theorem slot_degree {A : Finset (α × α)} {E : Finset (Fin d × Fin d)}
    (slot : α × α → Fin d × Fin d) (inj : Function.Injective slot)
    (contained : ∀ z ∈ A, slot z ∈ E)
    (deg : ∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D)
    (coord : α × α → α) (point : α → Fin d)
    (coord_eq : ∀ z, (slot z).1 = point (coord z) ∨ (slot z).2 = point (coord z))
    (a : α) : (A.filter (fun z => coord z = a)).card ≤ D := by
  let row := A.filter (fun z => coord z = a)
  have sub : row.image slot ⊆ E.filter (fun z => z.1 = point a ∨ z.2 = point a) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpA, hpa⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨contained p hpA, hpa ▸ coord_eq p⟩
  calc
    row.card = (row.image slot).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ _ := (Finset.card_le_card sub).trans (deg (point a))

theorem capacity {E : Finset (Fin d × Fin d)} {left : Finset (Fin d)}
    {l r : α → Fin d} {index : α → Fin t} {R : Fin t → Fin t → Prop} {b : Fin t → Nat}
    (hl : Function.Injective l) (hr : Function.Injective r)
    (hm : ∀ a, (l a, r a) ∈ E)
    (shore : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left)
    (deg : ∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D)
    (hb : ∀ i, b i = (Finset.univ.filter (fun a => index a = i)).card)
    (hp : ∀ i, 0 < b i)
    (cross : ∀ i j, (i,j) ∈ boundary R →
      ∃ a c, index a = i ∧ index c = j ∧ (l a, r c) ∈ E)
    (out : ∀ a, 1 < b (index a) → ∃ c, index c = index a ∧ c ≠ a ∧ (l a,r c) ∈ E)
    (inc : ∀ a, 1 < b (index a) → ∃ c, index c = index a ∧ c ≠ a ∧ (l c,r a) ∈ E) :
    2 * (∑ i, b i) ≤ d ∧
      (∑ i, inside (b i)) + (boundary R).card ≤ E.card ∧
      ∀ i, inside (b i) + ((boundary R).filter (fun z => z.1 = i)).card ≤ D * b i ∧
        inside (b i) + ((boundary R).filter (fun z => z.2 = i)).card ≤ D * b i := by
  let H := boundary R
  let slot : α × α → Fin d × Fin d := fun z => (l z.1, r z.2)
  let A : Finset (α × α) := Finset.univ.filter (fun z => slot z ∈ E)
  have slotInj : Function.Injective slot := by
    intro a c h
    exact Prod.ext (hl (congrArg Prod.fst h)) (hr (congrArg Prod.snd h))
  have a_mem (z : α × α) : z ∈ A ↔ slot z ∈ E := by simp [A]
  have a_subset : A.image slot ⊆ E := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact (a_mem a).mp ha
  have aCard : A.card ≤ E.card :=
    (Finset.card_image_of_injective _ slotInj).symm ▸ Finset.card_le_card a_subset
  have matchA (a : α) : (a,a) ∈ A := (a_mem (a,a)).mpr (hm a)
  have noLoop (z : Fin t × Fin t) (hz : z ∈ H) : z.1 ≠ z.2 :=
    (mem_boundary.mp hz).1
  have crossA (z : Fin t × Fin t) (hz : z ∈ H) :
      ∃ p ∈ A, index p.1 = z.1 ∧ index p.2 = z.2 := by
    obtain ⟨a,c,ha,hc,hac⟩ := cross z.1 z.2 hz
    exact ⟨(a,c), (a_mem _).mpr hac, ha, hc⟩
  have outA (a : α) (h : 1 < b (index a)) :
      ∃ c, index c = index a ∧ c ≠ a ∧ (a,c) ∈ A := by
    obtain ⟨c,hc,hn,he⟩ := out a h
    exact ⟨c,hc,hn,(a_mem _).mpr he⟩
  have inA (a : α) (h : 1 < b (index a)) :
      ∃ c, index c = index a ∧ c ≠ a ∧ (c,a) ∈ A := by
    obtain ⟨c,hc,hn,he⟩ := inc a h
    exact ⟨c,hc,hn,(a_mem _).mpr he⟩
  have rowsLow := row_lower hb hp matchA noLoop crossA outA
  have rowsHigh := row_upper hb
    (slot_degree slot slotInj (fun z => (a_mem z).mp) deg Prod.fst l (fun _ => Or.inl rfl))
  have colsDegree := slot_degree slot slotInj (fun z => (a_mem z).mp)
    deg Prod.snd r (fun _ => Or.inr rfl)
  have colsLow (i : Fin t) :
      inside (b i) + (H.filter (fun z => z.2 = i)).card ≤
        (A.filter (fun z => index z.2 = i)).card := by
    have hflip (z : Fin t × Fin t) (hz : z ∈ H.image Prod.swap) :
        ∃ p ∈ A.image Prod.swap, index p.1 = z.1 ∧ index p.2 = z.2 := by
      obtain ⟨p,hpA,hp₁,hp₂⟩ := crossA z.swap (mem_flip.mp hz)
      exact ⟨p.swap, mem_flip.mpr (by simpa using hpA), hp₂, hp₁⟩
    have h := row_lower hb hp
      (fun a => mem_flip.mpr (matchA a))
      (fun z hz => (noLoop z.swap (mem_flip.mp hz)).symm) hflip
      (fun a ha => by
        obtain ⟨c,hc,hn,hca⟩ := inA a ha
        exact ⟨c,hc,hn, mem_flip.mpr hca⟩) i
    have hh : ((H.image Prod.swap).filter (fun z => z.1 = i)).card =
        (H.filter (fun z => z.2 = i)).card := card_filter_flip H id i
    rw [hh, card_filter_flip A index i] at h
    exact h
  have colsHigh (i : Fin t) :
      (A.filter (fun z => index z.2 = i)).card ≤ D * b i := by
    have h := row_upper (A := A.image Prod.swap) hb
      (fun a => (card_filter_flip A id a).trans_le (colsDegree a)) i
    simpa only [card_filter_flip A index i] using h
  refine ⟨?_, ?_, fun i => ⟨(rowsLow i).trans (rowsHigh i), (colsLow i).trans (colsHigh i)⟩⟩
  · have total : Fintype.card α = ∑ i, b i := by
      simpa only [Finset.card_univ, hb] using
        (Finset.card_eq_sum_card_fiberwise (f := index) (s := (Finset.univ : Finset α))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have combined : Function.Injective (Sum.elim l r) := by
      intro a c h
      rcases a with a | a <;> rcases c with c | c
      · exact congrArg Sum.inl (hl h)
      · have he : l a = r c := h
        have hx : l a ∈ left := (shore _ (hm a)).1
        have hy : r c ∈ left := he ▸ hx
        exact ((shore _ (hm c)).2 hy).elim
      · have he : l c = r a := h.symm
        have hx : l c ∈ left := (shore _ (hm c)).1
        have hy : r a ∈ left := he ▸ hx
        exact ((shore _ (hm a)).2 hy).elim
      · exact congrArg Sum.inr (hr h)
    have card := Fintype.card_le_of_injective _ combined
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.two_mul, total] using card
  · have hH : H.card = ∑ i, (H.filter (fun z => z.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun _ _ => Finset.mem_univ _)
    change (∑ i, inside (b i)) + H.card ≤ E.card
    rw [hH, ← Finset.sum_add_distrib]
    apply le_trans _ aCard
    rw [card_rows A index]
    exact Finset.sum_le_sum (fun i _ => rowsLow i)

end

end PEqualNP.Outside.L_lib_2696.Capacity
namespace PEqualNP.Outside.L_lib_2696.Forward

open Base Finset

theorem matching_host {n D k e d : ℕ} {m : Finset (Fin n) → ℕ}
    (hm : ∀ X, 0 < m X) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (p : Fin n → Fin d) (hd : d ≤ k) (he : E.card ≤ e)
    (shore : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left)
    (deg : ∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D)
    (counts : ∀ X, coverCount E p X = m X)
    {α : Type} [Fintype α] (l r : α → Fin d)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (matched : ∀ a, (l a,r a) ∈ E)
    (B : Finset (Fin d)) (hB : cover E B) (hBcard : B.card ≤ Fintype.card α) :
    PosetData n D k e m := by
  classical
  have lmem (a : α) : l a ∈ left := (shore _ (matched a)).1
  have rout (a : α) : r a ∉ left := (shore _ (matched a)).2
  have sep (a b : α) : l a ≠ r b := fun eq => rout b (eq ▸ lmem a)
  let base := Match.read l B
  have hbase : ForwardBits.legal E l r base := by
    change cover E (Match.choices l r (Match.read l B))
    rw [Match.choices_eq_of_small hl hr sep matched hB hBcard]
    exact hB
  have witness (X : Finset (Fin n)) :
      ∃ f, ForwardBits.legal E l r f ∧ coverPattern p (Match.choices l r f) = X := by
    have h : 0 < coverCount E p X := by rw [counts X]; exact hm X
    unfold coverCount at h
    obtain ⟨C,hC⟩ := card_pos.mp h
    have hc := (mem_filter.mp hC).2
    obtain ⟨legal,f,eq⟩ :=
      (Match.minimum_iff_choices l r hl hr sep matched hB hBcard (C := C)).mp ⟨hc.1,hc.2.2⟩
    exact ⟨f,by simpa only [ForwardBits.legal,eq] using legal,
      by simpa only [eq] using hc.2.1⟩
  let A := ForwardBits.Active E l r
  let activeFintype : Fintype A := Fintype.ofFinite A
  let q : Quot.Model (ForwardBits.edge E l r) := Quot.model (α := A) (ForwardBits.edge E l r)
  have hports : ∀ i, ∃ a : A, p i = l a.val ∨ p i = r a.val := by
    intro i
    obtain ⟨f,hf,hf0⟩ := witness ∅
    obtain ⟨g,hg,hg1⟩ := witness {i}
    have pf : p i ∈ Match.choices l r f := by
      by_contra absent
      have h := mem_coverPattern.mpr absent
      rw [hf0] at h
      exact notMem_empty i h
    have pg : p i ∉ Match.choices l r g := by
      apply mem_coverPattern.mp
      rw [hg1]
      exact mem_singleton_self i
    exact ForwardBits.port_active hf hg pf pg
  choose portPair hport using hports
  let ip (i : Fin n) : Fin q.t := q.index (portPair i)
  let flip : Finset (Fin n) := univ.filter (fun i => p i = l (portPair i).val)
  have pattern (f : α → Bool) (I : Finset (Fin q.t))
      (agree : ∀ a : A, q.index a ∈ I ↔ f a.val = true) :
      idealPattern ip flip I = coverPattern p (Match.choices l r f) := by
    ext i
    rw [mem_idealPattern,mem_coverPattern]
    change ((q.index (portPair i) ∈ I ↔ i ∉ flip) ↔ p i ∉ Match.choices l r f)
    rw [agree]
    rcases hport i with hp | hp
    · have hflip : i ∈ flip := mem_filter.mpr ⟨mem_univ _,hp⟩
      rw [hp,Match.left_mem hl sep]
      simp [hflip]
    · have hflip : i ∉ flip := by
        intro h
        exact sep _ _ (((mem_filter.mp h).2).symm.trans hp)
      rw [hp,Match.right_mem hr sep]
      cases f (portPair i).val <;> simp [hflip]
  have closed {f : α → Bool} (hf : ForwardBits.legal E l r f) :
      ∀ a b : A, ForwardBits.edge E l r a b → f b.val = true → f a.val = true :=
    ForwardBits.restrict_closed hl hr sep hf
  have incomparable : ∀ i j, q.R (ip i) (ip j) → i = j := by
    intro i j hij
    let X : Finset (Fin n) := univ.filter (fun a => (a = j ↔ a ∉ flip))
    obtain ⟨f,hf,hX⟩ := witness X
    let I := Quot.asIdeal q (fun a : A => f a.val)
    have hi : ideal q.R I := Quot.asIdeal_isIdeal q (closed hf)
    have heq : idealPattern ip flip I = X :=
      (pattern f I (Quot.mem_asIdeal q (closed hf))).trans hX
    have criterion (a : Fin n) : ip a ∈ I ↔ a = j := by
      have hh : (ip a ∈ I ↔ a ∉ flip) ↔ (a = j ↔ a ∉ flip) := by
        rw [← mem_idealPattern, heq]
        simp [X]
      by_cases hb : a ∉ flip
      · simpa [hb] using hh
      · have neg : (¬ ip a ∈ I) ↔ (¬ a = j) := by simpa [hb] using hh
        simpa only [not_not] using not_congr neg
    exact (criterion i).mp (hi _ _ hij ((criterion j).mpr rfl))
  have inj : Function.Injective ip := fun i j h => incomparable i j (h ▸ q.refl (ip i))
  have cross (i j : Fin q.t) (h : (i,j) ∈ boundary q.R) :
      ∃ a c : A, q.index a = i ∧ q.index c = j ∧ (l a.val,r c.val) ∈ E := by
    obtain ⟨ne,rel,mid⟩ := mem_boundary.mp h
    exact q.cross i j ne rel mid
  have out (a : A) (h : 1 < q.b (q.index a)) :
      ∃ c : A, q.index c = q.index a ∧ c ≠ a ∧ (l a.val,r c.val) ∈ E := by
    obtain ⟨c,hac,hi,hac'⟩ := q.insideOut a h
    exact ⟨c,hi,Ne.symm hac,hac'⟩
  have inc (a : A) (h : 1 < q.b (q.index a)) :
      ∃ c : A, q.index c = q.index a ∧ c ≠ a ∧ (l c.val,r a.val) ∈ E := by
    obtain ⟨c,hac,hi,hac'⟩ := q.insideIn a h
    exact ⟨c,hi,Ne.symm hac,hac'⟩
  have lInj : Function.Injective (fun a : A => l a.val) := fun _ _ h => Subtype.ext (hl h)
  have rInj : Function.Injective (fun a : A => r a.val) := fun _ _ h => Subtype.ext (hr h)
  obtain ⟨boundV,boundE,boundD⟩ :=
    Capacity.capacity lInj rInj (fun a => matched a.val) shore deg q.b_eq q.b_pos cross out inc
  refine ⟨q.t,q.R,ip,flip,q.b,q.refl,q.trans,q.antisymm,inj,incomparable,q.b_pos,
    boundV.trans hd,boundE.trans he,boundD,?_⟩
  let F (C : Finset (Fin d)) : Finset (Fin q.t) :=
    Quot.asIdeal q (fun a : A => Match.read l C a.val)
  let G (I : Finset (Fin q.t)) : Finset (Fin d) :=
    Match.choices l r (ForwardBits.extend E l r base (Quot.asBits q I))
  have readCover (C : Finset (Fin d)) (hC : minimum E C) :
      Match.choices l r (Match.read l C) = C :=
    Match.choices_eq_of_small hl hr sep matched hC.1 ((hC.2 _ hB).trans hBcard)
  have readLegal (C : Finset (Fin d)) (hC : minimum E C) :
      ForwardBits.legal E l r (Match.read l C) := by
    change cover E (Match.choices l r (Match.read l C))
    rw [readCover C hC]
    exact hC.1
  have gMin (I : Finset (Fin q.t)) (hI : ideal q.R I) : minimum E (G I) := by
    let f := ForwardBits.extend E l r base (Quot.asBits q I)
    have hf : ForwardBits.legal E l r f :=
      ForwardBits.extend_legal shore lmem rout hl hr sep hbase (Quot.closed_asBits q hI)
    exact (Match.minimum_iff_choices l r hl hr sep matched hB hBcard).mpr ⟨hf,f,rfl⟩
  have gPattern (I : Finset (Fin q.t)) : idealPattern ip flip I = coverPattern p (G I) := by
    apply pattern
    intro a
    rw [ForwardBits.extend_active,Quot.asBits_eq_true]
  have fPattern (C : Finset (Fin d)) (hC : minimum E C) :
      idealPattern ip flip (F C) = coverPattern p C := by
    have h := pattern (Match.read l C) (F C) (Quot.mem_asIdeal q (closed (readLegal C hC)))
    rwa [readCover C hC] at h
  intro X
  rw [← counts X]
  unfold idealCount coverCount
  refine Finset.card_nbij' G F ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨_,hi,hx⟩ := Finset.mem_filter.mp hI
    have min := gMin I hi
    exact Finset.mem_filter.mpr ⟨mem_univ _,min.1,(gPattern I).symm.trans hx,min.2⟩
  · intro C hC
    obtain ⟨_,hc,hx,hmC⟩ := Finset.mem_filter.mp hC
    let min : minimum E C := ⟨hc,hmC⟩
    exact Finset.mem_filter.mpr
      ⟨mem_univ _,Quot.asIdeal_isIdeal q (closed (readLegal C min)),(fPattern C min).trans hx⟩
  · intro I hI
    have actual : (fun a : A => Match.read l (G I) a.val) = Quot.asBits q I := by
      dsimp only [G]
      rw [Match.read_choices hl sep]
      funext a
      exact ForwardBits.extend_active base (Quot.asBits q I) a
    change Quot.asIdeal q (fun a : A => Match.read l (G I) a.val) = I
    rw [actual,Quot.asIdeal_asBits]
  · intro C hC
    obtain ⟨_,hc,_,hmC⟩ := Finset.mem_filter.mp hC
    let min : minimum E C := ⟨hc,hmC⟩
    dsimp only [G,F]
    rw [Quot.asBits_asIdeal q (closed (readLegal C min)),
      ForwardBits.extend_restrict hbase (readLegal C min),readCover C min]

theorem forward {n D k e : ℕ} {m : Finset (Fin n) → ℕ} (hm : ∀ X, 0 < m X) :
    Host n D k e m → PosetData n D k e m := by
  classical
  rintro ⟨d,E,left,p,hd,he,shore,deg,_,counts⟩
  obtain ⟨M,P,Q,hsub,hleft,hright,hcov,hcard⟩ := Cover.konig E
  let l (a : ↥M) := a.val.1
  let r (a : ↥M) := a.val.2
  have hl : Function.Injective l := fun a b eq => Subtype.ext (hleft _ a.property _ b.property eq)
  have hr : Function.Injective r := fun a b eq => Subtype.ext (hright _ a.property _ b.property eq)
  have matched (a : ↥M) : (l a,r a) ∈ E := hsub a.property
  have hB : cover E (P ∪ Q) := fun z hz => (hcov z hz).imp
    (Finset.mem_union_left _) (Finset.mem_union_right _)
  have hBcard : (P ∪ Q).card ≤ Fintype.card ↥M := by
    rw [Fintype.card_coe]
    exact (Finset.card_union_le P Q).trans hcard
  exact matching_host hm E left p hd he shore deg counts l r hl hr matched (P ∪ Q) hB hBcard

end PEqualNP.Outside.L_lib_2696.Forward
namespace PEqualNP.Outside.L_lib_2696.Backward

open Finset Base
noncomputable section
open Classical

private abbrev Slot {t : ℕ} (b : Fin t → ℕ) := Σ i, Fin (b i)
private def load (k : ℕ) : ℕ := if k = 1 then 1 else 2

private theorem inside_load {k : ℕ} : inside k = k * load k := by
  by_cases h : k = 1 <;> simp [inside, load, h, Nat.mul_succ]

private theorem capacity {k D q : ℕ} (hk : 0 < k) (h : inside k + q ≤ D*k) :
    load k ≤ D ∧ q ≤ k*(D-load k) := by
  rw [inside_load, Nat.mul_comm D] at h
  have le : load k ≤ D := Nat.le_of_mul_le_mul_left (by omega) hk
  have add : k * load k + k * (D - load k) = k * D := by
    rw [← Nat.mul_add, Nat.add_sub_of_le le]
  exact ⟨le, by omega⟩

private abbrev Ticket {t : ℕ} (b : Fin t → ℕ) (C : Fin t → ℕ) :=
  Σ i, Fin (b i) × Fin (C i)

private def location {t : ℕ} {b C : Fin t → ℕ} (a : Ticket b C) : Slot b :=
  ⟨a.1, a.2.1⟩

private def fibEquiv {α β : Type} (S : Finset α) (w : α → β) (i : β) :
    {x : ↥S // w x.val = i} ≃ ↥(S.filter (fun x => w x = i)) where
  toFun x := ⟨x.val.val, mem_filter.mpr ⟨x.val.property, x.property⟩⟩
  invFun x := ⟨⟨x.val, (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def allocation {α : Type} {t : ℕ} {b C : Fin t → ℕ}
    (S : Finset α) (w : α → Fin t)
    (h : ∀ i, (S.filter (fun x => w x = i)).card ≤ b i * C i) :
    ↥S ↪ Ticket b C := by
  let p (i : Fin t) : {x : ↥S // w x.val = i} ↪ Fin (b i) × Fin (C i) := by
    let A := {x : ↥S // w x.val = i}
    have hcard : Fintype.card A ≤ b i * C i := by
      rw [Fintype.card_congr (fibEquiv S w i), Fintype.card_coe]
      convert h i using 2; apply filter_congr_decidable
    exact ⟨fun x => finProdFinEquiv.symm (Fin.castLE hcard (Fintype.equivFin A x)),
      fun _ _ he => (Fintype.equivFin A).injective (Fin.castLE_injective hcard
        (finProdFinEquiv.symm.injective he))⟩
  refine ⟨fun x => ⟨w x.val, p (w x.val) ⟨x, rfl⟩⟩, ?_⟩
  let split : ↥S → Σ i, {x : ↥S // w x.val = i} :=
    fun x => ⟨w x.val, ⟨x, rfl⟩⟩
  let pack : (Σ i, {x : ↥S // w x.val = i}) → Ticket b C := fun a => ⟨a.1, p a.1 a.2⟩
  change Function.Injective (pack ∘ split)
  apply Function.Injective.comp _ (fun x y eq => congrArg (fun a => a.2.val) eq)
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have hi : i = j := congrArg Sigma.fst eq
  subst j
  exact congrArg (Sigma.mk i) ((p i).injective (eq_of_heq (Sigma.mk.inj_iff.mp eq).2))

private theorem allocation_class {α : Type} {t : ℕ} {b C : Fin t → ℕ}
    (S : Finset α) (w : α → Fin t)
    (h : ∀ i, (S.filter (fun x => w x = i)).card ≤ b i * C i) (x : ↥S) :
    (location (allocation S w h x)).1 = w x.val := rfl

private def ticketEquiv {t : ℕ} {b C : Fin t → ℕ} (x : Slot b) :
    {a : Ticket b C // location a = x} ≃ Fin (C x.1) where
  toFun a := Fin.cast (congrArg C (congrArg Sigma.fst a.property)) a.val.2.2
  invFun a := ⟨⟨x.1,x.2,a⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨i,a,c⟩, hc⟩
    obtain ⟨j,u⟩ := x
    have eq : i = j := congrArg Sigma.fst hc
    subst j
    have he : a = u := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
    subst u
    rfl
  right_inv := by intro a; apply Fin.ext; rfl

private theorem allocation_bound {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (a : ↥S ↪ Ticket b C) (x : Slot b) :
    ((univ : Finset ↥S).filter (fun h => location (a h) = x)).card ≤ C x.1 := by
  let A := ↥((univ : Finset ↥S).filter (fun h => location (a h) = x))
  let f : A → {q : Ticket b C // location q = x} := fun h =>
    ⟨a h.val, (mem_filter.mp h.property).2⟩
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext (a.injective (congrArg Subtype.val eq))
  have hb := Fintype.card_le_of_injective f hi
  rw [Fintype.card_congr (ticketEquiv x), Fintype.card_fin] at hb
  change Fintype.card A ≤ C x.1 at hb
  rw [Fintype.card_coe] at hb
  exact hb

private def cycleNext {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) (x : Slot b) :
    Slot b :=
  ⟨x.1, ⟨(x.2.val+1) % b x.1, Nat.mod_lt _ (hb x.1)⟩⟩

private theorem cycle_injective {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) :
    Function.Injective (cycleNext hb) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ hc
  have he : i = j := congrArg Sigma.fst hc
  subst j
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  have eq : (a.val + 1) % b i = (c.val + 1) % b i :=
    congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)
  have undo (v : Fin (b i)) : ((v.val + 1) % b i + (b i - 1)) % b i = v.val := by
    rw [Nat.mod_add_mod, show v.val + 1 + (b i-1) = v.val + b i by have := hb i; omega]
    simp [Nat.mod_eq_of_lt v.isLt]
  exact (undo a).symm.trans ((congrArg (fun k : ℕ => (k + (b i-1)) % b i) eq).trans (undo c))


private abbrev dim {t : ℕ} (b : Fin t → ℕ) := Fintype.card (Slot b ⊕ Slot b)

private def leftAt {t : ℕ} {b : Fin t → ℕ} (x : Slot b) : Fin (dim b) :=
  Fintype.equivFin (Slot b ⊕ Slot b) (Sum.inl x)
private def rightAt {t : ℕ} {b : Fin t → ℕ} (x : Slot b) : Fin (dim b) :=
  Fintype.equivFin (Slot b ⊕ Slot b) (Sum.inr x)

private theorem leftAt_inj {t : ℕ} {b : Fin t → ℕ} :
    Function.Injective (leftAt (b := b)) := fun _ _ h =>
  Sum.inl.inj ((Fintype.equivFin (Slot b ⊕ Slot b)).injective h)

private theorem rightAt_inj {t : ℕ} {b : Fin t → ℕ} :
    Function.Injective (rightAt (b := b)) := fun _ _ h =>
  Sum.inr.inj ((Fintype.equivFin (Slot b ⊕ Slot b)).injective h)

private theorem left_right {t : ℕ} {b : Fin t → ℕ} (x y : Slot b) :
    leftAt x ≠ rightAt y := fun h =>
  Sum.inl_ne_inr ((Fintype.equivFin (Slot b ⊕ Slot b)).injective h)

private theorem cover_vertices {t : ℕ} {b : Fin t → ℕ} (v : Fin (dim b)) :
    (∃ x : Slot b, leftAt x = v) ∨ (∃ x : Slot b, rightAt x = v) := by
  let e := Fintype.equivFin (Slot b ⊕ Slot b)
  rcases hc : e.symm v with x | y
  · exact Or.inl ⟨x, (congrArg e hc).symm.trans (e.apply_symm_apply v)⟩
  · exact Or.inr ⟨y, (congrArg e hc).symm.trans (e.apply_symm_apply v)⟩

private def pairAt {t : ℕ} {b : Fin t → ℕ} (x y : Slot b) :
    Fin (dim b) × Fin (dim b) := (leftAt x, rightAt y)

private def cycleDomain {t : ℕ} (b : Fin t → ℕ) : Finset (Slot b) :=
  univ.filter (fun x => b x.1 ≠ 1)

private theorem cycleDomain_card {t : ℕ} (b : Fin t → ℕ) :
    (cycleDomain b).card ≤ univ.sum (fun i => if b i = 1 then 0 else b i) := by
  let A := ↥(cycleDomain b)
  let f (a : A) : Σ i : Fin t, Fin (if b i = 1 then 0 else b i) :=
    ⟨a.val.1, Fin.cast (ite_eq_right ((mem_filter.mp a.property).2)).symm a.val.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ eq
    have h : i = j := congrArg Sigma.fst eq
    subst j
    apply Subtype.ext
    apply congrArg (Sigma.mk i)
    apply Fin.ext
    have he := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    exact congrArg (fun z : Fin (if b i = 1 then 0 else b i) => z.val) he
  have hc := Fintype.card_le_of_injective f inj
  change Fintype.card ↥(cycleDomain b) ≤ _ at hc
  rw [Fintype.card_coe, Fintype.card_sigma] at hc
  simpa only [Fintype.card_fin] using hc

private def diag {t : ℕ} (b : Fin t → ℕ) : Finset (Fin (dim b) × Fin (dim b)) :=
  univ.image (fun x : Slot b => pairAt x x)

private def ring {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) :
    Finset (Fin (dim b) × Fin (dim b)) :=
  (cycleDomain b).image (fun x => pairAt x (cycleNext hb x))

private def cross {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (al ar : ↥S ↪ Ticket b C) : Finset (Fin (dim b) × Fin (dim b)) :=
  univ.image (fun h => pairAt (location (al h)) (location (ar h)))

private def graph {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) :
    Finset (Fin (dim b) × Fin (dim b)) := (diag b ∪ ring hb) ∪ cross al ar

private theorem dim_eq {t : ℕ} (b : Fin t → ℕ) : dim b = 2 * univ.sum b := by
  simp [Fintype.card_sum, Fintype.card_sigma, two_mul]

private theorem graph_card {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) :
    (graph hb al ar).card ≤ univ.sum (fun i => inside (b i)) + S.card := by
  have hd : (diag b).card ≤ univ.sum b := by
    unfold diag
    apply card_image_le.trans
    simp [Fintype.card_sigma]
  have hr : (ring hb).card ≤ univ.sum (fun i => if b i = 1 then 0 else b i) := by
    exact card_image_le.trans (cycleDomain_card b)
  have hc : (cross al ar).card ≤ S.card := by
    apply card_image_le.trans
    simp
  unfold graph
  have h := card_union_le (diag b ∪ ring hb) (cross al ar)
  have h' := card_union_le (diag b) (ring hb)
  simp only [inside, sum_add_distrib]
  change _ ≤ univ.sum b + _ + _
  omega

private theorem graph_cases {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) {z : Fin (dim b) × Fin (dim b)}
    (hz : z ∈ graph hb al ar) :
    ∃ x y : Slot b, z = pairAt x y ∧
      (x.1 = y.1 ∨ ∃ h : ↥S, x = location (al h) ∧ y = location (ar h)) := by
  rcases mem_union.mp hz with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact ⟨x,x,rfl,Or.inl rfl⟩
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact ⟨x,cycleNext hb x,rfl,Or.inl rfl⟩
  · obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact ⟨_,_,rfl,Or.inr ⟨x,rfl,rfl⟩⟩

private theorem pair_filter {α : Type} {t : ℕ} {b : Fin t → ℕ} (S : Finset α)
    (f g : α → Slot b) (x : Slot b) :
    (((S.image (fun a => pairAt (f a) (g a))).filter
      (fun e => e.1 = leftAt x ∨ e.2 = leftAt x)).card ≤ (S.filter (fun a => f a = x)).card) ∧
    (((S.image (fun a => pairAt (f a) (g a))).filter
      (fun e => e.1 = rightAt x ∨ e.2 = rightAt x)).card ≤ (S.filter (fun a => g a = x)).card) := by
  constructor
  · rw [filter_image]
    apply card_image_le.trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha, eq⟩ := mem_filter.mp ha
    rcases eq with eq | eq
    · exact mem_filter.mpr ⟨ha, leftAt_inj eq⟩
    · exact False.elim (left_right x (g a) eq.symm)
  · rw [filter_image]
    apply card_image_le.trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha, eq⟩ := mem_filter.mp ha
    rcases eq with eq | eq
    · exact False.elim (left_right (f a) x eq)
    · exact mem_filter.mpr ⟨ha, rightAt_inj eq⟩

private theorem filter_unique {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α → β) (hf : Function.Injective f) (v : β) :
    (S.filter (fun a => f a = v)).card ≤ 1 :=
  card_le_one.mpr (fun _ ha _ hb => hf ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

private theorem ring_bound {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) (x : Slot b) :
    ((cycleDomain b).filter (fun a => a = x)).card ≤ load (b x.1)-1 ∧
    ((cycleDomain b).filter (fun a => cycleNext hb a = x)).card ≤ load (b x.1)-1 := by
  by_cases hi : b x.1 = 1
  · have hl : (cycleDomain b).filter (fun a => a = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,rfl⟩ := mem_filter.mp ha
      exact (mem_filter.mp hm).2 hi
    have hr : (cycleDomain b).filter (fun a => cycleNext hb a = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,hc⟩ := mem_filter.mp ha
      exact (mem_filter.mp hm).2 ((congrArg (fun y : Slot b => b y.1) hc).trans hi)
    simp [hl, hr, load, hi]
  · simpa [load, hi] using
      And.intro (filter_unique (cycleDomain b) id (fun _ _ h => h) x)
        (filter_unique (cycleDomain b) (cycleNext hb) (cycle_injective hb) x)

private theorem graph_degree {α : Type} {t D : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C)
    (budget : ∀ i, load (b i) + C i ≤ D) (v : Fin (dim b)) :
    ((graph hb al ar).filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ D := by
  have sums (v : Fin (dim b)) :
      ((graph hb al ar).filter (fun e => e.1 = v ∨ e.2 = v)).card ≤
        ((diag b).filter (fun e => e.1 = v ∨ e.2 = v)).card +
        ((ring hb).filter (fun e => e.1 = v ∨ e.2 = v)).card +
        ((cross al ar).filter (fun e => e.1 = v ∨ e.2 = v)).card := by
    rw [graph, filter_union, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rcases cover_vertices (b := b) v with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · have hd := (pair_filter univ id id x).1.trans (filter_unique univ id (fun _ _ h => h) x)
    have hr := (pair_filter (cycleDomain b) id (cycleNext hb) x).1.trans (ring_bound hb x).1
    have hc := (pair_filter univ (fun h => location (al h)) (fun h => location (ar h)) x).1.trans
      (allocation_bound al x)
    have final := (sums (leftAt x)).trans (Nat.add_le_add (Nat.add_le_add hd hr) hc)
    have hpos : 1 ≤ load (b x.1) := by unfold load; split <;> omega
    exact final.trans (by have := budget x.1; omega)
  · have hd := (pair_filter univ id id x).2.trans (filter_unique univ id (fun _ _ h => h) x)
    have hr := (pair_filter (cycleDomain b) id (cycleNext hb) x).2.trans (ring_bound hb x).2
    have hc := (pair_filter univ (fun h => location (al h)) (fun h => location (ar h)) x).2.trans
      (allocation_bound ar x)
    have final := (sums (rightAt x)).trans (Nat.add_le_add (Nat.add_le_add hd hr) hc)
    have hpos : 1 ≤ load (b x.1) := by unfold load; split <;> omega
    exact final.trans (by have := budget x.1; omega)


private def rootSlot {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) (i : Fin t) : Slot b :=
  ⟨i, ⟨0,hb i⟩⟩

private def port {n t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i)
    (p : Fin n → Fin t) (flip : Finset (Fin n)) (i : Fin n) : Fin (dim b) :=
  if i ∈ flip then leftAt (rootSlot hb (p i)) else rightAt (rootSlot hb (p i))

private theorem port_inj {n t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i)
    {p : Fin n → Fin t} (hp : Function.Injective p) (flip : Finset (Fin n)) :
    Function.Injective (port hb p flip) := by
  intro i j h
  by_cases hi : i ∈ flip <;> by_cases hj : j ∈ flip <;> simp only [port, hi, hj, ↓reduceIte] at h
  · exact hp (congrArg Sigma.fst (leftAt_inj h))
  · exact False.elim (left_right _ _ h)
  · exact False.elim (left_right _ _ h.symm)
  · exact hp (congrArg Sigma.fst (rightAt_inj h))

private def mkBits {t : ℕ} {b : Fin t → ℕ} (T : Finset (Fin t)) (x : Slot b) : Bool :=
  decide (x.1 ∈ T)

private theorem pattern_eq {n t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i)
    (p : Fin n → Fin t) (flip : Finset (Fin n)) (T : Finset (Fin t)) :
    coverPattern (port hb p flip) (Match.choices leftAt rightAt (mkBits (b := b) T)) =
      idealPattern p flip T := by
  ext i
  rw [mem_coverPattern, mem_idealPattern]
  by_cases hf : i ∈ flip
  · simp [port, hf, Match.left_mem leftAt_inj left_right, mkBits, rootSlot]
  · simp [port, hf, Match.right_mem rightAt_inj left_right, mkBits, rootSlot]

private theorem constant_cycle {k : ℕ} (hk : 0 < k) (p : Fin k → Bool)
    (step : ∀ (j : Fin k), p j = false →
      p ⟨(j.val+1)%k, Nat.mod_lt _ hk⟩ = false) :
    ∀ j, p j = p ⟨0,hk⟩ := by
  let idx (a : ℕ) : Fin k := ⟨a % k, Nat.mod_lt _ hk⟩
  have atVal (j : Fin k) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have atZero : idx 0 = ⟨0,hk⟩ := Fin.ext (Nat.zero_mod k)
  have atPeriod : idx k = ⟨0,hk⟩ := Fin.ext (Nat.mod_self k)
  have forward (a c : ℕ) (ha : p (idx a) = false) : p (idx (a+c)) = false := by
    induction c with
    | zero => simpa using ha
    | succ c ih =>
      have he : idx (a+(c+1)) = ⟨((idx (a+c)).val+1)%k, Nat.mod_lt _ hk⟩ := by
        apply Fin.ext
        simp [idx, Nat.add_assoc, Nat.mod_add_mod]
      exact he ▸ step (idx (a+c)) ih
  intro j
  by_cases hz : p ⟨0,hk⟩ = false
  · have h := forward 0 j.val (atZero.symm ▸ hz)
    simpa [atVal, hz] using h
  · cases hj : p j with
    | true => cases he : p ⟨0,hk⟩ <;> simp_all
    | false =>
      have h := forward j.val (k - j.val) (atVal j |>.symm ▸ hj)
      rw [Nat.add_sub_of_le j.isLt.le, atPeriod] at h
      exact (hz h).elim

private theorem diag_mem {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) (x : Slot b) :
    pairAt x x ∈ graph hb al ar :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))

private theorem ring_mem {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) (x : Slot b) (hx : b x.1 ≠ 1) :
    pairAt x (cycleNext hb x) ∈ graph hb al ar :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)))

private theorem cross_mem {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) (h : ↥S) :
    pairAt (location (al h)) (location (ar h)) ∈ graph hb al ar :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

private theorem covered_iff {t : ℕ} {b C : Fin t → ℕ} {R : Fin t → Fin t → Prop}
    (hb : ∀ i, 0 < b i)
    (al ar : ↥(boundary R) ↪ Ticket b C)
    (alClass : ∀ h, (location (al h)).1 = h.val.1)
    (arClass : ∀ h, (location (ar h)).1 = h.val.2)
    (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k)
    (antisymm : ∀ i j, R i j → R j i → i = j) (bits : Slot b → Bool) :
    cover (graph hb al ar) (Match.choices leftAt rightAt bits) ↔
      ∃ T, ideal R T ∧ bits = mkBits T := by
  let E := graph hb al ar
  constructor
  · intro h
    have edge (x y : Slot b) (hh : pairAt x y ∈ E) :
        bits y = true → bits x = true := by
      intro hy
      rcases h (pairAt x y) hh with hl | hr
      · exact (Match.left_mem leftAt_inj left_right x bits).mp hl
      · exact Bool.noConfusion (((Match.right_mem rightAt_inj left_right y bits).mp hr).symm.trans hy)
    have uniform (x : Slot b) : bits x = bits (rootSlot hb x.1) := by
      rcases x with ⟨i,j⟩
      by_cases hi : b i = 1
      · have eq : j = (⟨0,hb i⟩ : Fin (b i)) := Fin.ext (by have := j.isLt; simp at *; omega)
        subst j
        rfl
      · apply constant_cycle (hb i) (fun j => bits ⟨i,j⟩) _ j
        intro j hfalse
        let x : Slot b := ⟨i,j⟩
        change bits (cycleNext hb x) = false
        cases he : bits (cycleNext hb x)
        · rfl
        · exact Bool.noConfusion (hfalse.symm.trans (edge x _ (ring_mem hb al ar x hi) he))
    let T : Finset (Fin t) := univ.filter (fun i => bits (rootSlot hb i) = true)
    have mT (i : Fin t) : i ∈ T ↔ bits (rootSlot hb i) = true := by simp [T]
    refine ⟨T, ?_, ?_⟩
    · intro i j hij hj
      have path := Quot.boundaryTrans R refl trans antisymm hij
      clear hij
      induction path using Relation.ReflTransGen.head_induction_on with
      | refl => exact hj
      | @head i k eh _ ih =>
        let v : ↥(boundary R) := ⟨(i,k),eh⟩
        have step := edge _ _ (cross_mem hb al ar v)
        have hl := uniform (location (al v))
        have hr := uniform (location (ar v))
        rw [alClass v] at hl
        rw [arClass v] at hr
        exact (mT i).mpr (hl.symm.trans (step (hr.trans ((mT k).mp ih))))
    · funext x
      rw [uniform x]
      cases he : bits (rootSlot hb x.1)
      · have hn : x.1 ∉ T := fun h => Bool.noConfusion (he.symm.trans ((mT x.1).mp h))
        simp [mkBits, hn]
      · simp [mkBits, (mT x.1).mpr he]
  · rintro ⟨T, hT, rfl⟩ z hz
    obtain ⟨x,y,rfl,hxy⟩ := graph_cases hb al ar hz
    by_cases hy : y.1 ∈ T
    · left
      apply (Match.left_mem leftAt_inj left_right x (mkBits T)).mpr
      have hx : x.1 ∈ T := by
        rcases hxy with he | ⟨w,rfl,rfl⟩
        · simpa [he] using hy
        · rw [alClass w]
          rw [arClass w] at hy
          exact hT _ _ (mem_boundary.mp w.property).2.1 hy
      simp [mkBits, hx]
    · right
      exact (Match.right_mem rightAt_inj left_right y (mkBits T)).mpr (by simp [mkBits, hy])

private theorem graph_count {n t : ℕ} {b C : Fin t → ℕ} {R : Fin t → Fin t → Prop}
    (p : Fin n → Fin t) (flip : Finset (Fin n)) (hb : ∀ i, 0 < b i)
    (al ar : ↥(boundary R) ↪ Ticket b C)
    (alClass : ∀ h, (location (al h)).1 = h.val.1)
    (arClass : ∀ h, (location (ar h)).1 = h.val.2)
    (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k)
    (antisymm : ∀ i j, R i j → R j i → i = j) (X : Finset (Fin n)) :
    coverCount (graph hb al ar) (port hb p flip) X = idealCount R p flip X := by
  let E := graph hb al ar
  let make (T : Finset (Fin t)) := Match.choices leftAt rightAt (mkBits (b := b) T)
  have closes (bits : Slot b → Bool) := covered_iff hb al ar alClass arClass refl trans antisymm bits
  have allCover : cover E (make univ) := (closes _).mpr ⟨univ, fun _ _ _ _ => mem_univ _, rfl⟩
  have allCard : (make univ).card ≤ Fintype.card (Slot b) :=
    (Match.card_choices leftAt_inj rightAt_inj left_right _).le
  have mn {Y : Finset (Fin (dim b))} :=
    Match.minimum_iff_choices leftAt rightAt leftAt_inj rightAt_inj left_right
      (diag_mem hb al ar) allCover allCard (C := Y)
  have make_inj : Function.Injective make := by
    intro T U eq
    ext i
    have h (V : Finset (Fin t)) : leftAt (rootSlot hb i) ∈ make V ↔ i ∈ V := by
      rw [show make V = Match.choices leftAt rightAt (mkBits V) from rfl,
        Match.left_mem leftAt_inj left_right]
      change decide (i ∈ V) = true ↔ i ∈ V
      exact ⟨of_decide_eq_true, decide_eq_true⟩
    rw [← h T, eq, h U]
  let targets : Finset (Finset (Fin (dim b))) :=
    univ.filter (fun Y => cover E Y ∧ coverPattern (port hb p flip) Y = X ∧
      ∀ V, cover E V → Y.card ≤ V.card)
  let sources : Finset (Finset (Fin t)) :=
    univ.filter (fun T => ideal R T ∧ idealPattern p flip T = X)
  have same : targets = sources.image make := by
    ext Y
    simp only [targets, sources, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hY, hPat, hMin⟩
      obtain ⟨_, bits, rfl⟩ := mn.mp ⟨hY,hMin⟩
      obtain ⟨T,hT,rfl⟩ := (closes bits).mp hY
      exact ⟨T, ⟨hT, (pattern_eq hb p flip T).symm.trans hPat⟩, rfl⟩
    · rintro ⟨T, ⟨hT,hPat⟩, rfl⟩
      have hCov : cover E (make T) := (closes _).mpr ⟨T,hT,rfl⟩
      exact ⟨hCov, (pattern_eq hb p flip T).trans hPat, (mn.mpr ⟨hCov, _, rfl⟩).2⟩
  change targets.card = sources.card
  rw [same, card_image_of_injective _ make_inj]

theorem backward {n D k e : ℕ} {m : Finset (Fin n) → ℕ} :
    PosetData n D k e m → Host n D k e m := by
  rintro ⟨t,R,p,flip,b,refl,trans,antisymm,hp,_,hb,hk,he,hbudget,hm⟩
  let H := boundary R
  let C (i : Fin t) := D - load (b i)
  have leftCap (i : Fin t) : (H.filter (fun z => z.1 = i)).card ≤ b i * C i :=
    (capacity (hb i) (hbudget i).1).2
  have rightCap (i : Fin t) : (H.filter (fun z => z.2 = i)).card ≤ b i * C i :=
    (capacity (hb i) (hbudget i).2).2
  have budget (i : Fin t) : load (b i) + C i ≤ D :=
    (Nat.add_sub_of_le (capacity (hb i) (hbudget i).1).1).le
  let al := allocation H Prod.fst leftCap
  let ar := allocation H Prod.snd rightCap
  let sh : Finset (Fin (dim b)) := univ.image (leftAt (b := b))
  refine ⟨dim b, graph hb al ar, sh, port hb p flip, ?_, ?_, ?_, ?_, port_inj hb hp flip, ?_⟩
  · simpa only [dim_eq] using hk
  · exact (graph_card hb al ar).trans he
  · intro z hz
    obtain ⟨x,y,rfl,_⟩ := graph_cases hb al ar hz
    refine ⟨mem_image_of_mem _ (mem_univ x), ?_⟩
    intro hy
    obtain ⟨x,_,hy⟩ := mem_image.mp hy
    exact left_right x y hy
  · exact graph_degree hb al ar budget
  · intro X
    exact (graph_count p flip hb al ar (allocation_class H Prod.fst leftCap)
      (allocation_class H Prod.snd rightCap) refl trans antisymm X).trans (hm X)

end
end PEqualNP.Outside.L_lib_2696.Backward
namespace PEqualNP.Outside.L_lib_2696.Base

theorem filter_classical {α : Type*} (s : Finset α) (p : α → Prop) (h : DecidablePred p) :
    @Finset.filter α p h s =
      @Finset.filter α p (fun x => Classical.propDecidable (p x)) s :=
  @Finset.filter_congr_decidable α s p h (fun x => Classical.propDecidable (p x))

theorem ite_classical {α : Sort*} (p : Prop) (d : Decidable p) (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b :=
  congrArg (fun d => @ite α p d a b) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_2696.Base
open PEqualNP.Outside.L_lib_2696 in
theorem PEqualNP.Outside.L_lib_2696 :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let host := fun (n D k e : Nat) (m : Finset (Fin n) → Nat) =>
    ∃ (d : Nat) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
        (p : Fin n → Fin d),
      d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
      (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
      Function.Injective p ∧ ∀ X : Finset (Fin n),
        let cover := fun (T : Finset (Fin d)) => ∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T
        ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
          cover T ∧ (Finset.univ.filter (fun i => p i ∉ T)) = X ∧
          ∀ V, cover V → T.card ≤ V.card)).card = m X
  ∀ (n D k e : Nat) (m : Finset (Fin n) → Nat), (∀ X, 0 < m X) →
    (host n D k e m ↔
      ∃ (t : Nat) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
          (flip : Finset (Fin n)) (b : Fin t → Nat),
        let all := (Finset.univ : Finset (Fin t))
        let H := (Finset.univ : Finset (Fin t × Fin t)).filter (fun z =>
          z.1 ≠ z.2 ∧ R z.1 z.2 ∧
          ∀ u, R z.1 u → R u z.2 → u = z.1 ∨ u = z.2)
        let inside := fun i => b i + (if b i = 1 then 0 else b i)
        (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧
        (∀ i j, R i j → R j i → i = j) ∧ Function.Injective p ∧
        (∀ i j, R (p i) (p j) → i = j) ∧ (∀ i, 0 < b i) ∧
        2 * all.sum b ≤ k ∧ all.sum inside + H.card ≤ e ∧
        (∀ i, inside i + (H.filter (fun z => z.1 = i)).card ≤ D * b i ∧
          inside i + (H.filter (fun z => z.2 = i)).card ≤ D * b i) ∧
        ∀ X : Finset (Fin n),
          ((Finset.univ : Finset (Finset (Fin t))).filter (fun T =>
            (∀ i j, R i j → j ∈ T → i ∈ T) ∧
            (Finset.univ.filter (fun i => (p i ∈ T ↔ i ∉ flip))) = X)).card = m X) := by
  classical
  dsimp only
  intro n D k e m hm
  have proof : Base.Host n D k e m ↔ Base.PosetData n D k e m :=
    ⟨Forward.forward hm, Backward.backward⟩
  simpa only [Base.Host, Base.PosetData, Base.coverCount, Base.coverPattern, Base.idealCount,
    Base.idealPattern, Base.inside, Base.cover, Base.ideal, Base.boundary,
    Base.filter_classical, Base.ite_classical] using proof
