import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1583_aux

namespace Lib1583
open scoped BigOperators Classical
abbrev Bits (k : Nat) := Finset (Fin k)

def red {k l : Nat} (u : Fin k → Nat) (v : Fin l → Nat)
    (F : Bits k → Bits l → Nat) (X : Bits k) (Y : Bits l) : Int :=
  (F X Y : Int) - ((X.sum u : Nat) : Int) - ((Y.sum v : Nat) : Int)

def Offers {k l : Nat} (h : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (F N : Bits k → Bits l → Nat) : Prop :=
  ∃ (a : Fin (2 ^ h) → Bits k → Int × Nat)
    (b : Fin (2 ^ h) → Bits l → Int × Nat),
    ∀ X Y,
      (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
        0 < (a i U).2 → 0 < (b i V).2 → red u v F X Y ≤ (a i U).1 + (b i V).1) ∧
      N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        if (a i U).1 + (b i V).1 = red u v F X Y then (a i U).2 * (b i V).2 else 0

def Host {k l : Nat} (h : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (F N : Bits k → Bits l → Nat) (clean : Bool) : Prop :=
  ∃ (n c : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Bits n) (p : Fin k → Fin n) (q : Fin l → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = u i) ∧
    (∀ j, q j ∉ A ∧ q j ∉ D ∧ w (q j) = v j) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    (clean = true → I = ∅ ∧ O = ∅) ∧
    ∀ X Y,
      let fits := fun C : Bits n => I ⊆ C ∧ Disjoint C O ∧
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
      (∀ C, fits C → c + F X Y ≤ C.sum w) ∧
      N X Y = (Finset.univ.filter (fun C => fits C ∧ C.sum w = c + F X Y)).card
end Lib1583

namespace Lib1583Labels

variable {α : Type*} [Fintype α] [DecidableEq α]

def Hit (G : Finset (α × α)) (C : Finset α) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def Fits (G : Finset (α × α)) (I O C : Finset α) : Prop :=
  Hit G C ∧ I ⊆ C ∧ Disjoint C O

def HiddenOK (G : Finset (α × α)) (I O T H : Finset α) : Prop :=
  (∀ e ∈ G, e.1 ∉ T → e.2 ∉ T → e.1 ∈ H ∨ e.2 ∈ H) ∧
    I ⊆ H ∧ Disjoint H O

noncomputable def demand (G : Finset (α × α)) (T H : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => a ∈ T ∧ ∃ e ∈ G,
    (e.1 = a ∧ e.2 ∉ H) ∨ (e.2 = a ∧ e.1 ∉ H))

theorem mem_demand {G : Finset (α × α)} {T H : Finset α} {a : α} :
    a ∈ demand G T H ↔ a ∈ T ∧ ∃ e ∈ G,
      (e.1 = a ∧ e.2 ∉ H) ∨ (e.2 = a ∧ e.1 ∉ H) := by
  classical
  simp only [demand, Finset.mem_filter, Finset.mem_univ, true_and]

theorem terminal_free (G : Finset (α × α)) (I O T : Finset α)
    (hempty : ∃ C, Fits G I O C ∧ Disjoint C T)
    (hfull : ∃ C, Fits G I O C ∧ T ⊆ C) :
    Disjoint I T ∧ Disjoint O T ∧ (∀ e ∈ G, ¬ (e.1 ∈ T ∧ e.2 ∈ T)) := by
  obtain ⟨C, hC, hCT⟩ := hempty
  obtain ⟨D, hD, hTD⟩ := hfull
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr (fun a ha ht =>
      Finset.disjoint_left.mp hCT (hC.2.1 ha) ht)
  · exact Finset.disjoint_left.mpr (fun a ha ht =>
      Finset.disjoint_left.mp hD.2.2 (hTD ht) ha)
  · intro e he ht
    rcases hC.1 e he with h | h
    · exact Finset.disjoint_left.mp hCT h ht.1
    · exact Finset.disjoint_left.mp hCT h ht.2

theorem rebuild_iff (G : Finset (α × α)) (I O T H E : Finset α)
    (hind : ∀ e ∈ G, ¬ (e.1 ∈ T ∧ e.2 ∈ T))
    (hIT : Disjoint I T) (hOT : Disjoint O T)
    (hHT : Disjoint H T) (hET : E ⊆ T) :
    Fits G I O (H ∪ E) ↔ HiddenOK G I O T H ∧ demand G T H ⊆ E := by
  classical
  constructor
  · intro hc
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he h1 h2
      rcases hc.1 e he with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · exact (h1 (hET h)).elim
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inr h
        · exact (h2 (hET h)).elim
    · intro a ha
      rcases Finset.mem_union.mp (hc.2.1 ha) with h | h
      · exact h
      · exact (Finset.disjoint_left.mp hIT ha (hET h)).elim
    · exact Finset.disjoint_left.mpr (fun a ha ho =>
        Finset.disjoint_left.mp hc.2.2 (Finset.mem_union_left E ha) ho)
    · intro a ha
      obtain ⟨hat, e, he, heq⟩ := mem_demand.mp ha
      rcases heq with ⟨heq, hmiss⟩ | ⟨heq, hmiss⟩
      · have hnotT : e.2 ∉ T := fun ht => hind e he ⟨heq.symm ▸ hat, ht⟩
        have hnot : e.2 ∉ H ∪ E := by
          intro hh
          rcases Finset.mem_union.mp hh with hh | hh
          · exact hmiss hh
          · exact hnotT (hET hh)
        have hmem := (hc.1 e he).resolve_right hnot
        rw [heq] at hmem
        exact (Finset.mem_union.mp hmem).resolve_left
          (fun hh => Finset.disjoint_left.mp hHT hh hat)
      · have hnotT : e.1 ∉ T := fun ht => hind e he ⟨ht, heq.symm ▸ hat⟩
        have hnot : e.1 ∉ H ∪ E := by
          intro hh
          rcases Finset.mem_union.mp hh with hh | hh
          · exact hmiss hh
          · exact hnotT (hET hh)
        have hmem := (hc.1 e he).resolve_left hnot
        rw [heq] at hmem
        exact (Finset.mem_union.mp hmem).resolve_left
          (fun hh => Finset.disjoint_left.mp hHT hh hat)
  · rintro ⟨hh, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      by_cases h1 : e.1 ∈ T
      · by_cases h2 : e.2 ∈ H
        · exact Or.inr (Finset.mem_union_left E h2)
        · exact Or.inl (Finset.mem_union_right H (hd
            (mem_demand.mpr ⟨h1, e, he, Or.inl ⟨rfl, h2⟩⟩)))
      · by_cases h2 : e.2 ∈ T
        · by_cases h3 : e.1 ∈ H
          · exact Or.inl (Finset.mem_union_left E h3)
          · exact Or.inr (Finset.mem_union_right H (hd
              (mem_demand.mpr ⟨h2, e, he, Or.inr ⟨rfl, h3⟩⟩)))
        · exact (hh.1 e he h1 h2).imp
            (Finset.mem_union_left E) (Finset.mem_union_left E)
    · exact fun a ha => Finset.mem_union_left E (hh.2.1 ha)
    · apply Finset.disjoint_left.mpr
      intro a ha ho
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.disjoint_left.mp hh.2.2 ha ho
      · exact Finset.disjoint_left.mp hOT ho (hET ha)

theorem hidden_rebuild (T H E : Finset α) (hHT : Disjoint H T) (hET : E ⊆ T) :
    (H ∪ E) \ T = H := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨ha | ha, ht⟩
    · exact ha
    · exact (ht (hET ha)).elim
  · intro ha
    exact ⟨Or.inl ha, fun ht => Finset.disjoint_left.mp hHT ha ht⟩

theorem rebuild_injective (T E : Finset α) (hET : E ⊆ T) :
    Function.Injective (fun H : {H : Finset α // Disjoint H T} => H.val ∪ E) := by
  intro H J heq
  apply Subtype.ext
  have hh := congrArg (fun C : Finset α => C \ T) heq
  simpa only [hidden_rebuild T H.val E H.property hET,
    hidden_rebuild T J.val E J.property hET] using hh

theorem rebuild_cost (w : α → Nat) (T H E : Finset α)
    (hHT : Disjoint H T) (hET : E ⊆ T) :
    (H ∪ E).sum w = H.sum w + E.sum w := by
  exact Finset.sum_union (Finset.disjoint_left.mpr
    (fun a ha he => Finset.disjoint_left.mp hHT ha (hET he)))

end Lib1583Labels

namespace Lib1583Labels

variable {α : Type*} [Fintype α] [DecidableEq α]

def pattern (D C : Finset α) := C ∩ D

def splice (D A X Y : Finset α) := (X ∩ (D ∪ A)) ∪ (Y \ (D ∪ A))

theorem splice_left {D A X Y : Finset α} {i : α} (hi : i ∈ D ∨ i ∈ A) :
    i ∈ splice D A X Y ↔ i ∈ X := by
  simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem splice_right {D A X Y : Finset α} {i : α}
    (heq : pattern D X = pattern D Y) (hi : i ∈ D ∨ i ∉ A) :
    i ∈ splice D A X Y ↔ i ∈ Y := by
  have same : i ∈ D → (i ∈ X ↔ i ∈ Y) := by
    intro h
    have hh := Finset.ext_iff.mp heq i
    simpa only [pattern, Finset.mem_inter, h, and_true] using hh
  simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem splice_hidden {G : Finset (α × α)} {D A I O T X Y : Finset α}
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hx : HiddenOK G I O T X) (hy : HiddenOK G I O T Y)
    (heq : pattern D X = pattern D Y) :
    HiddenOK G I O T (splice D A X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he h1 h2
    by_cases hl : (e.1 ∈ D ∨ e.1 ∈ A) ∧ (e.2 ∈ D ∨ e.2 ∈ A)
    · exact (hx.1 e he h1 h2).imp (splice_left hl.1).mpr (splice_left hl.2).mpr
    · have hr : (e.1 ∈ D ∨ e.1 ∉ A) ∧ (e.2 ∈ D ∨ e.2 ∉ A) := by
        have hc := cut e he
        tauto
      exact (hy.1 e he h1 h2).imp
        (splice_right heq hr.1).mpr (splice_right heq hr.2).mpr
  · intro a ha
    by_cases h : a ∈ A
    · exact (splice_left (Or.inr h)).mpr (hx.2.1 ha)
    · exact (splice_right heq (Or.inr h)).mpr (hy.2.1 ha)
  · apply Finset.disjoint_left.mpr
    intro a ha ho
    by_cases h : a ∈ A
    · exact Finset.disjoint_left.mp hx.2.2 ((splice_left (Or.inr h)).mp ha) ho
    · exact Finset.disjoint_left.mp hy.2.2 ((splice_right heq (Or.inr h)).mp ha) ho

theorem demand_congr_at {G : Finset (α × α)} {T H J : Finset α} {a : α}
    (hleft : ∀ e ∈ G, e.1 = a → (e.2 ∈ H ↔ e.2 ∈ J))
    (hright : ∀ e ∈ G, e.2 = a → (e.1 ∈ H ↔ e.1 ∈ J)) :
    a ∈ demand G T H ↔ a ∈ demand G T J := by
  rw [mem_demand, mem_demand]
  constructor
  · rintro ⟨ha, e, he, hh⟩
    refine ⟨ha, e, he, ?_⟩
    rcases hh with ⟨eq, hn⟩ | ⟨eq, hn⟩
    · exact Or.inl ⟨eq, fun h => hn ((hleft e he eq).mpr h)⟩
    · exact Or.inr ⟨eq, fun h => hn ((hright e he eq).mpr h)⟩
  · rintro ⟨ha, e, he, hh⟩
    refine ⟨ha, e, he, ?_⟩
    rcases hh with ⟨eq, hn⟩ | ⟨eq, hn⟩
    · exact Or.inl ⟨eq, fun h => hn ((hleft e he eq).mp h)⟩
    · exact Or.inr ⟨eq, fun h => hn ((hright e he eq).mp h)⟩

theorem demand_splice_left {G : Finset (α × α)} {D A T X Y : Finset α} {a : α}
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (haD : a ∉ D) (haA : a ∈ A) :
    a ∈ demand G T (splice D A X Y) ↔ a ∈ demand G T X := by
  apply demand_congr_at
  · intro e he eq
    apply splice_left
    by_cases hd : e.2 ∈ D
    · exact Or.inl hd
    · exact Or.inr ((cut e he (eq.symm ▸ haD) hd).mp (eq.symm ▸ haA))
  · intro e he eq
    apply splice_left
    by_cases hd : e.1 ∈ D
    · exact Or.inl hd
    · exact Or.inr ((cut e he hd (eq.symm ▸ haD)).mpr (eq.symm ▸ haA))

theorem demand_splice_right {G : Finset (α × α)} {D A T X Y : Finset α} {a : α}
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (heq : pattern D X = pattern D Y) (haD : a ∉ D) (haA : a ∉ A) :
    a ∈ demand G T (splice D A X Y) ↔ a ∈ demand G T Y := by
  apply demand_congr_at
  · intro e he eq
    apply splice_right heq
    by_cases hd : e.2 ∈ D
    · exact Or.inl hd
    · exact Or.inr (fun h => haA (eq ▸ (cut e he (eq.symm ▸ haD) hd).mpr h))
  · intro e he eq
    apply splice_right heq
    by_cases hd : e.1 ∈ D
    · exact Or.inl hd
    · exact Or.inr (fun h => haA (eq ▸ (cut e he hd (eq.symm ▸ haD)).mp h))

theorem splice_components (D A X Y : Finset α) :
    splice D A X Y ∩ (D ∪ A) = X ∩ (D ∪ A) ∧
    splice D A X Y \ (D ∪ A) = Y \ (D ∪ A) := by
  constructor <;> ext a <;> simp only [splice, Finset.mem_inter,
    Finset.mem_union, Finset.mem_sdiff] <;> tauto

theorem components_injective (R : Finset α) :
    Function.Injective (fun H : Finset α => (H ∩ R, H \ R)) := by
  intro H J heq
  have h1 := congrArg (fun x : Finset α × Finset α => x.1) heq
  have h2 := congrArg (fun x : Finset α × Finset α => x.2) heq
  ext a
  have e1 := Finset.ext_iff.mp h1 a
  have e2 := Finset.ext_iff.mp h2 a
  simp only [Finset.mem_inter, Finset.mem_sdiff] at e1 e2
  tauto

end Lib1583Labels

namespace Lib1583Fibers

variable {α β : Type*}

def Rectangular (R : α → β → Prop) : Prop :=
  ∀ a b a' b', R a b → R a' b' → R a b'

noncomputable def rectangleEquiv (R : α → β → Prop) (hR : Rectangular R) :
    {ab : α × β // R ab.1 ab.2} ≃
      {a : α // ∃ b, R a b} × {b : β // ∃ a, R a b} := by
  classical
  refine
    { toFun := fun ab => (⟨ab.val.1, ab.val.2, ab.property⟩,
        ⟨ab.val.2, ab.val.1, ab.property⟩)
      invFun := fun ab => ⟨(ab.1.val, ab.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨b, hb⟩ := ab.1.property
    obtain ⟨a, ha⟩ := ab.2.property
    exact hR ab.1.val b a ab.2.val hb ha
  · intro ab
    apply Subtype.ext
    rfl
  · intro ab
    apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem card_rectangle [Fintype α] [Fintype β] (R : α → β → Prop)
    [DecidableRel R] (hR : Rectangular R) :
    Fintype.card {ab : α × β // R ab.1 ab.2} =
      Fintype.card {a : α // ∃ b, R a b} *
        Fintype.card {b : β // ∃ a, R a b} := by
  classical
  rw [Fintype.card_congr (rectangleEquiv R hR), Fintype.card_prod]

theorem rectangle_iff (R : α → β → Prop) (hR : Rectangular R) (a : α) (b : β) :
    R a b ↔ (∃ b', R a b') ∧ (∃ a', R a' b) := by
  constructor
  · intro h
    exact ⟨⟨b, h⟩, ⟨a, h⟩⟩
  · rintro ⟨⟨b', hb⟩, ⟨a', ha⟩⟩
    exact hR a b' a' b hb ha

end Lib1583Fibers

namespace Lib1583Labels

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def tag (G : Finset (α × α)) (T H : Finset α) (p : ι → α) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => p i ∈ demand G T H)

theorem pattern_splice (D A X Y : Finset α) :
    pattern D (splice D A X Y) = pattern D X := by
  ext a
  simp only [pattern, Finset.mem_inter]
  by_cases ha : a ∈ D
  · simp only [ha, and_true, splice_left (Or.inl ha)]
  · simp only [ha, and_false]

theorem splice_disjoint {D A X Y T : Finset α}
    (hx : Disjoint X T) (hy : Disjoint Y T) : Disjoint (splice D A X Y) T := by
  apply Finset.disjoint_left.mpr
  intro a ha ht
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.disjoint_left.mp hx (Finset.mem_inter.mp ha).1 ht
  · exact Finset.disjoint_left.mp hy (Finset.mem_sdiff.mp ha).1 ht

theorem tag_splice_left {G : Finset (α × α)} {D A T X Y : Finset α} (p : ι → α)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hp : ∀ i, p i ∉ D ∧ p i ∈ A) :
    tag G T (splice D A X Y) p = tag G T X p := by
  classical
  ext i
  simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and]
  exact demand_splice_left cut (hp i).1 (hp i).2

theorem tag_splice_right {G : Finset (α × α)} {D A T X Y : Finset α} (q : κ → α)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (heq : pattern D X = pattern D Y) (hq : ∀ i, q i ∉ D ∧ q i ∉ A) :
    tag G T (splice D A X Y) q = tag G T Y q := by
  classical
  ext i
  simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and]
  exact demand_splice_right cut heq (hq i).1 (hq i).2

def Fiber (G : Finset (α × α)) (I O D A T : Finset α) (p : ι → α) (q : κ → α)
    (z : Finset α) (U : Finset ι) (V : Finset κ) (L R : Finset α) : Prop :=
  ∃ H, HiddenOK G I O T H ∧ Disjoint H T ∧ pattern D H = z ∧
    tag G T H p = U ∧ tag G T H q = V ∧ H ∩ (D ∪ A) = L ∧ H \ (D ∪ A) = R

def LeftFiber (G : Finset (α × α)) (I O D A T : Finset α) (p : ι → α)
    (z : Finset α) (U : Finset ι) (L : Finset α) : Prop :=
  ∃ H, HiddenOK G I O T H ∧ Disjoint H T ∧ pattern D H = z ∧
    tag G T H p = U ∧ H ∩ (D ∪ A) = L

def RightFiber (G : Finset (α × α)) (I O D A T : Finset α) (q : κ → α)
    (z : Finset α) (V : Finset κ) (R : Finset α) : Prop :=
  ∃ H, HiddenOK G I O T H ∧ Disjoint H T ∧ pattern D H = z ∧
    tag G T H q = V ∧ H \ (D ∪ A) = R

theorem fiber_iff (G : Finset (α × α)) (I O D A T : Finset α)
    (p : ι → α) (q : κ → α)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hp : ∀ i, p i ∉ D ∧ p i ∈ A) (hq : ∀ i, q i ∉ D ∧ q i ∉ A)
    (z : Finset α) (U : Finset ι) (V : Finset κ) (L R : Finset α) :
    Fiber G I O D A T p q z U V L R ↔
      LeftFiber G I O D A T p z U L ∧ RightFiber G I O D A T q z V R := by
  constructor
  · rintro ⟨H, hh, ht, hz, hu, hv, hl, hr⟩
    exact ⟨⟨H, hh, ht, hz, hu, hl⟩, ⟨H, hh, ht, hz, hv, hr⟩⟩
  · rintro ⟨⟨X, hX, hXT, hXz, hXu, hXL⟩, ⟨Y, hY, hYT, hYz, hYv, hYR⟩⟩
    have heq : pattern D X = pattern D Y := hXz.trans hYz.symm
    refine ⟨splice D A X Y, splice_hidden cut hX hY heq,
      splice_disjoint hXT hYT, ?_, ?_, ?_, ?_, ?_⟩
    · exact (pattern_splice D A X Y).trans hXz
    · exact (tag_splice_left p cut hp).trans hXu
    · exact (tag_splice_right q cut heq hq).trans hYv
    · exact (splice_components D A X Y).1.trans hXL
    · exact (splice_components D A X Y).2.trans hYR

theorem fiber_rectangular (G : Finset (α × α)) (I O D A T : Finset α)
    (p : ι → α) (q : κ → α)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hp : ∀ i, p i ∉ D ∧ p i ∈ A) (hq : ∀ i, q i ∉ D ∧ q i ∉ A)
    (z : Finset α) (U : Finset ι) (V : Finset κ) :
    Lib1583Fibers.Rectangular (Fiber G I O D A T p q z U V) := by
  intro L R L' R' hx hy
  obtain ⟨X, hX, hXT, hXz, hXu, hXv, hXL, hXR⟩ := hx
  obtain ⟨Y, hY, hYT, hYz, hYu, hYv, hYL, hYR⟩ := hy
  have heq : pattern D X = pattern D Y := hXz.trans hYz.symm
  refine ⟨splice D A X Y, splice_hidden cut hX hY heq,
    splice_disjoint hXT hYT, ?_, ?_, ?_, ?_, ?_⟩
  · exact (pattern_splice D A X Y).trans hXz
  · exact (tag_splice_left p cut hp).trans hXu
  · exact (tag_splice_right q cut heq hq).trans hYv
  · exact (splice_components D A X Y).1.trans hXL
  · exact (splice_components D A X Y).2.trans hYR

theorem fiber_unique_hidden {G : Finset (α × α)} {I O D A T : Finset α}
    {p : ι → α} {q : κ → α} {z : Finset α} {U : Finset ι} {V : Finset κ}
    {L R : Finset α} (hf : Fiber G I O D A T p q z U V L R) :
    ∃! H, HiddenOK G I O T H ∧ Disjoint H T ∧ pattern D H = z ∧
      tag G T H p = U ∧ tag G T H q = V ∧ H ∩ (D ∪ A) = L ∧ H \ (D ∪ A) = R := by
  obtain ⟨H, hH⟩ := hf
  refine ⟨H, hH, ?_⟩
  intro J hJ
  apply components_injective (D ∪ A)
  apply Prod.ext
  · exact hJ.2.2.2.2.2.1.trans hH.2.2.2.2.2.1.symm
  · exact hJ.2.2.2.2.2.2.trans hH.2.2.2.2.2.2.symm

theorem hidden_cost (w : α → Nat) (D A H : Finset α) :
    (H ∩ (D ∪ A)).sum w + (H \ (D ∪ A)).sum w = H.sum w := by
  rw [← Finset.sum_union]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2

end Lib1583Labels

namespace Lib1583Labels
open scoped BigOperators

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ports (p : ι → α) (q : κ → α) : Finset α :=
  Finset.univ.image p ∪ Finset.univ.image q

def assignment (p : ι → α) (q : κ → α) (X : Finset ι) (Y : Finset κ) : Finset α :=
  X.image p ∪ Y.image q

theorem assignment_subset_ports (p : ι → α) (q : κ → α) (X : Finset ι) (Y : Finset κ) :
    assignment p q X Y ⊆ ports p q := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ ((Finset.image_mono p (Finset.subset_univ X)) ha)
  · exact Finset.mem_union_right _ ((Finset.image_mono q (Finset.subset_univ Y)) ha)

theorem left_mem_ports (p : ι → α) (q : κ → α) (i : ι) : p i ∈ ports p q :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem right_mem_ports (p : ι → α) (q : κ → α) (i : κ) : q i ∈ ports p q :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem mem_assignment_left (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (sep : ∀ i j, p i ≠ q j)
    (X : Finset ι) (Y : Finset κ) (i : ι) : p i ∈ assignment p q X Y ↔ i ∈ X := by
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
      exact hp heq ▸ hj
    · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hi
      exact (sep i j heq.symm).elim
  · intro hi
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem mem_assignment_right (p : ι → α) (q : κ → α)
    (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (X : Finset ι) (Y : Finset κ) (i : κ) : q i ∈ assignment p q X Y ↔ i ∈ Y := by
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hi
      exact (sep j i heq).elim
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
      exact hq heq ▸ hj
  · intro hi
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem demand_subset_assignment (G : Finset (α × α)) (H : Finset α)
    (p : ι → α) (q : κ → α) (hp : Function.Injective p) (hq : Function.Injective q)
    (sep : ∀ i j, p i ≠ q j) (X : Finset ι) (Y : Finset κ) :
    demand G (ports p q) H ⊆ assignment p q X Y ↔
      tag G (ports p q) H p ⊆ X ∧ tag G (ports p q) H q ⊆ Y := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      apply (mem_assignment_left p q hp sep X Y i).mp
      exact h (Finset.mem_filter.mp hi).2
    · intro i hi
      apply (mem_assignment_right p q hq sep X Y i).mp
      exact h (Finset.mem_filter.mp hi).2
  · rintro ⟨hl, hr⟩ a ha
    have ht := (mem_demand.mp ha).1
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_assignment_left p q hp sep X Y i).mpr
        (hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_assignment_right p q hq sep X Y i).mpr
        (hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))

theorem assignment_cost (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (sep : ∀ i j, p i ≠ q j) (w : α → Nat) (u : ι → Nat) (v : κ → Nat)
    (hu : ∀ i, w (p i) = u i) (hv : ∀ j, w (q j) = v j)
    (X : Finset ι) (Y : Finset κ) :
    (assignment p q X Y).sum w = X.sum u + Y.sum v := by
  have hd : Disjoint (X.image p) (Y.image q) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hb
    exact sep i j heq.symm
  rw [assignment, Finset.sum_union hd,
    Finset.sum_image (fun i _ j _ hij => hp hij),
    Finset.sum_image (fun i _ j _ hij => hq hij)]
  simp only [hu, hv]

theorem cover_rebuild (C : Finset α) (p : ι → α) (q : κ → α)
    (X : Finset ι) (Y : Finset κ)
    (hx : ∀ i, i ∈ X ↔ p i ∈ C) (hy : ∀ j, j ∈ Y ↔ q j ∈ C) :
    (C \ ports p q) ∪ assignment p q X Y = C := by
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_sdiff.mp ha).1
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact (hx i).mp hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        exact (hy j).mp hj
  · intro ha
    by_cases ht : a ∈ ports p q
    · apply Finset.mem_union_right
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, (hx i).mpr ha, rfl⟩)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, (hy j).mpr ha, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, ht⟩)

theorem rebuilt_views (H : Finset α) (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (hH : Disjoint H (ports p q)) (X : Finset ι) (Y : Finset κ) :
    (∀ i, i ∈ X ↔ p i ∈ H ∪ assignment p q X Y) ∧
      (∀ j, j ∈ Y ↔ q j ∈ H ∪ assignment p q X Y) := by
  constructor
  · intro i
    have hn : p i ∉ H := fun h => Finset.disjoint_left.mp hH h (left_mem_ports p q i)
    simp only [Finset.mem_union, hn, false_or, mem_assignment_left p q hp sep]
  · intro j
    have hn : q j ∉ H := fun h => Finset.disjoint_left.mp hH h (right_mem_ports p q j)
    simp only [Finset.mem_union, hn, false_or, mem_assignment_right p q hq sep]

end Lib1583Labels

namespace Lib1583Labels
open scoped Classical BigOperators

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ObservedFit (G : Finset (α × α)) (I O : Finset α) (p : ι → α) (q : κ → α)
    (X : Finset ι) (Y : Finset κ) (C : Finset α) : Prop :=
  Fits G I O C ∧ (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)

def HiddenFit (G : Finset (α × α)) (I O : Finset α) (p : ι → α) (q : κ → α)
    (X : Finset ι) (Y : Finset κ) (H : Finset α) : Prop :=
  HiddenOK G I O (ports p q) H ∧ Disjoint H (ports p q) ∧
    tag G (ports p q) H p ⊆ X ∧ tag G (ports p q) H q ⊆ Y

theorem strip_disjoint (C T : Finset α) : Disjoint (C \ T) T := by
  exact Finset.disjoint_left.mpr (fun a ha ht => (Finset.mem_sdiff.mp ha).2 ht)

theorem strip_fit (G : Finset (α × α)) (I O : Finset α) (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (hind : ∀ e ∈ G, ¬ (e.1 ∈ ports p q ∧ e.2 ∈ ports p q))
    (hIT : Disjoint I (ports p q)) (hOT : Disjoint O (ports p q))
    (X : Finset ι) (Y : Finset κ) (C : Finset α) (hc : ObservedFit G I O p q X Y C) :
    HiddenFit G I O p q X Y (C \ ports p q) := by
  have hd := strip_disjoint C (ports p q)
  have hh := (rebuild_iff G I O (ports p q) (C \ ports p q) (assignment p q X Y)
    hind hIT hOT hd (assignment_subset_ports p q X Y)).mp
    (by rw [cover_rebuild C p q X Y hc.2.1 hc.2.2]; exact hc.1)
  have ht := (demand_subset_assignment G (C \ ports p q) p q hp hq sep X Y).mp hh.2
  exact ⟨hh.1, hd, ht.1, ht.2⟩

theorem unstrip_fit (G : Finset (α × α)) (I O : Finset α) (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (hind : ∀ e ∈ G, ¬ (e.1 ∈ ports p q ∧ e.2 ∈ ports p q))
    (hIT : Disjoint I (ports p q)) (hOT : Disjoint O (ports p q))
    (X : Finset ι) (Y : Finset κ) (H : Finset α) (hh : HiddenFit G I O p q X Y H) :
    ObservedFit G I O p q X Y (H ∪ assignment p q X Y) := by
  have ht := (demand_subset_assignment G H p q hp hq sep X Y).mpr ⟨hh.2.2.1, hh.2.2.2⟩
  exact ⟨(rebuild_iff G I O (ports p q) H (assignment p q X Y)
    hind hIT hOT hh.2.1 (assignment_subset_ports p q X Y)).mpr ⟨hh.1, ht⟩,
    rebuilt_views H p q hp hq sep hh.2.1 X Y⟩

noncomputable def coverHiddenEquiv (G : Finset (α × α)) (I O : Finset α)
    (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (hind : ∀ e ∈ G, ¬ (e.1 ∈ ports p q ∧ e.2 ∈ ports p q))
    (hIT : Disjoint I (ports p q)) (hOT : Disjoint O (ports p q))
    (w : α → Nat) (X : Finset ι) (Y : Finset κ) (b : Nat)
    (hb : (assignment p q X Y).sum w ≤ b) :
    {C : Finset α // ObservedFit G I O p q X Y C ∧ C.sum w = b} ≃
    {H : Finset α // HiddenFit G I O p q X Y H ∧
      H.sum w = b - (assignment p q X Y).sum w} := by
  refine
    { toFun := fun C => ⟨C.val \ ports p q, ?_⟩
      invFun := fun H => ⟨H.val ∪ assignment p q X Y, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨strip_fit G I O p q hp hq sep hind hIT hOT X Y C.val C.property.1, ?_⟩
    have heq := rebuild_cost w (ports p q) (C.val \ ports p q) (assignment p q X Y)
      (strip_disjoint C.val (ports p q)) (assignment_subset_ports p q X Y)
    rw [cover_rebuild C.val p q X Y C.property.1.2.1 C.property.1.2.2,
      C.property.2] at heq
    omega
  · refine ⟨unstrip_fit G I O p q hp hq sep hind hIT hOT X Y H.val H.property.1, ?_⟩
    rw [rebuild_cost w (ports p q) H.val (assignment p q X Y)
      H.property.1.2.1 (assignment_subset_ports p q X Y), H.property.2]
    exact Nat.sub_add_cancel hb
  · intro C
    apply Subtype.ext
    exact cover_rebuild C.val p q X Y C.property.1.2.1 C.property.1.2.2
  · intro H
    apply Subtype.ext
    exact hidden_rebuild (ports p q) H.val (assignment p q X Y)
      H.property.1.2.1 (assignment_subset_ports p q X Y)

theorem cover_hidden_card (G : Finset (α × α)) (I O : Finset α)
    (p : ι → α) (q : κ → α)
    (hp : Function.Injective p) (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (hind : ∀ e ∈ G, ¬ (e.1 ∈ ports p q ∧ e.2 ∈ ports p q))
    (hIT : Disjoint I (ports p q)) (hOT : Disjoint O (ports p q))
    (w : α → Nat) (X : Finset ι) (Y : Finset κ) (b : Nat)
    (hb : (assignment p q X Y).sum w ≤ b) :
    (Finset.univ.filter (fun C => ObservedFit G I O p q X Y C ∧ C.sum w = b)).card =
      (Finset.univ.filter (fun H => HiddenFit G I O p q X Y H ∧
        H.sum w = b - (assignment p q X Y).sum w)).card := by
  have hh := Fintype.card_congr (coverHiddenEquiv G I O p q hp hq sep hind hIT hOT w X Y b hb)
  simpa only [Fintype.card_subtype] using hh

end Lib1583Labels

namespace Lib1583Labels
open scoped Classical BigOperators

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem assignment_le (w : α → Nat) (C : Finset α) (p : ι → α) (q : κ → α)
    (X : Finset ι) (Y : Finset κ)
    (hx : ∀ i, i ∈ X ↔ p i ∈ C) (hy : ∀ j, j ∈ Y ↔ q j ∈ C) :
    (assignment p q X Y).sum w ≤ C.sum w := by
  apply Finset.sum_le_sum_of_subset
  intro a ha
  have h := Finset.mem_union_right (C \ ports p q) ha
  rw [cover_rebuild C p q X Y hx hy] at h
  exact h

theorem fiber_price_lower (G : Finset (α × α)) (I O D A : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (hp : Function.Injective p) (hq : Function.Injective q) (sep : ∀ i j, p i ≠ q j)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hpl : ∀ i, p i ∉ D ∧ p i ∈ A) (hqr : ∀ i, q i ∉ D ∧ q i ∉ A)
    (hind : ∀ e ∈ G, ¬ (e.1 ∈ ports p q ∧ e.2 ∈ ports p q))
    (hIT : Disjoint I (ports p q)) (hOT : Disjoint O (ports p q))
    (X : Finset ι) (Y : Finset κ) (b : Nat)
    (hlow : ∀ C, ObservedFit G I O p q X Y C → b ≤ C.sum w)
    (z : Finset α) (U : Finset ι) (V : Finset κ) (hUX : U ⊆ X) (hVY : V ⊆ Y)
    (L R : Finset α)
    (hL : LeftFiber G I O D A (ports p q) p z U L)
    (hR : RightFiber G I O D A (ports p q) q z V R) :
    b ≤ L.sum w + R.sum w + (assignment p q X Y).sum w := by
  have hf := (fiber_iff G I O D A (ports p q) p q cut hpl hqr z U V L R).mpr ⟨hL, hR⟩
  obtain ⟨H, hh, ht, hz, hu, hv, hl, hr⟩ := hf
  have hH : HiddenFit G I O p q X Y H := by
    refine ⟨hh, ht, ?_, ?_⟩
    · rw [hu]
      exact hUX
    · rw [hv]
      exact hVY
  have hc := unstrip_fit G I O p q hp hq sep hind hIT hOT X Y H hH
  have hlo := hlow _ hc
  rw [rebuild_cost w (ports p q) H (assignment p q X Y) ht
    (assignment_subset_ports p q X Y)] at hlo
  have heq := hidden_cost w D A H
  rw [hl, hr] at heq
  omega

end Lib1583Labels

namespace Lib1583Codes
open scoped BigOperators

variable {C D U V : Type*}

noncomputable def pad (e : C ↪ D) (a : C → U → Int × Nat) : D → U → Int × Nat :=
  Function.extend e a (fun _ _ => (0, 0))

theorem pad_image (e : C ↪ D) (a : C → U → Int × Nat) (c : C) (u : U) :
    pad e a (e c) u = a c u := by
  rw [pad, e.injective.extend_apply]

theorem pad_out (e : C ↪ D) (a : C → U → Int × Nat) (d : D)
    (hd : ¬ ∃ c, e c = d) (u : U) : pad e a d u = (0, 0) := by
  rw [pad, Function.extend_apply' _ _ _ hd]

theorem pad_positive (e : C ↪ D) (a : C → U → Int × Nat) (d : D) (u : U)
    (hp : 0 < (pad e a d u).2) : ∃ c, e c = d := by
  classical
  by_contra hn
  rw [pad_out e a d hn u] at hp
  exact Nat.lt_irrefl 0 hp

theorem pad_pair_sum [Fintype C] [Fintype D] (e : C ↪ D)
    (a : C → U → Int × Nat) (b : C → V → Int × Nat)
    (u : U) (v : V) (target : Int) :
    (∑ d, if (pad e a d u).1 + (pad e b d v).1 = target
      then (pad e a d u).2 * (pad e b d v).2 else 0) =
    ∑ c, if (a c u).1 + (b c v).1 = target then (a c u).2 * (b c v).2 else 0 := by
  classical
  let f : C → Nat := fun c =>
    if (a c u).1 + (b c v).1 = target then (a c u).2 * (b c v).2 else 0
  have pointwise (d : D) :
      (if (pad e a d u).1 + (pad e b d v).1 = target
        then (pad e a d u).2 * (pad e b d v).2 else 0) =
      Function.extend e f 0 d := by
    by_cases hd : ∃ c, e c = d
    · obtain ⟨c, rfl⟩ := hd
      rw [pad_image, pad_image, e.injective.extend_apply]
    · rw [pad_out e a d hd u, pad_out e b d hd v,
        Function.extend_apply' _ _ _ hd]
      simp
  simp_rw [pointwise]
  exact Finset.sum_extend_zero_of_injective f e.injective (fun c => Finset.mem_univ (e c))

noncomputable def cutEmbedding {n h : Nat} (D : Finset (Fin n)) (hd : D.card ≤ h) :
    {z : Finset (Fin n) // z ⊆ D} ↪ Fin (2 ^ h) := by
  classical
  have hc : Fintype.card {z : Finset (Fin n) // z ⊆ D} ≤ 2 ^ h := by
    have hc' : Fintype.card {z : Finset (Fin n) // z ⊆ D} = 2 ^ D.card := by
      rw [Fintype.card_subtype]
      have hs : Finset.univ.filter (fun z : Finset (Fin n) => z ⊆ D) = D.powerset := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      rw [hs, Finset.card_powerset]
    rw [hc']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  exact (Fintype.equivFin {z : Finset (Fin n) // z ⊆ D}).toEmbedding.trans (Fin.castLEEmb hc)

end Lib1583Codes

namespace Lib1583Minima

noncomputable def best {α : Type*} (ok : α → Prop) (cost : α → Nat) : Nat := by
  classical
  exact if h : ∃ n, ∃ a, ok a ∧ cost a = n then Nat.find h else 0

theorem best_le {α : Type*} (ok : α → Prop) (cost : α → Nat) (a : α)
    (ha : ok a) : best ok cost ≤ cost a := by
  classical
  have h : ∃ n, ∃ b, ok b ∧ cost b = n := ⟨cost a, a, ha, rfl⟩
  simp only [best, dif_pos h]
  exact Nat.find_min' h ⟨a, ha, rfl⟩

theorem exists_best {α : Type*} (ok : α → Prop) (cost : α → Nat)
    (hne : ∃ a, ok a) : ∃ a, ok a ∧ cost a = best ok cost := by
  classical
  have h : ∃ n, ∃ b, ok b ∧ cost b = n := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨cost a, a, ha, rfl⟩
  simp only [best, dif_pos h]
  exact Nat.find_spec h

theorem best_empty {α : Type*} (ok : α → Prop) (cost : α → Nat)
    (hne : ¬ ∃ a, ok a) : best ok cost = 0 := by
  classical
  have h : ¬ ∃ n, ∃ a, ok a ∧ cost a = n := by
    rintro ⟨_, a, ha, _⟩
    exact hne ⟨a, ha⟩
  simp only [best, dif_neg h]

noncomputable def minima {α : Type*} [Fintype α]
    (ok : α → Prop) (cost : α → Nat) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => ok a ∧ cost a = best ok cost)

noncomputable def count {α : Type*} [Fintype α]
    (ok : α → Prop) (cost : α → Nat) : Nat := (minima ok cost).card

theorem mem_minima {α : Type*} [Fintype α]
    (ok : α → Prop) (cost : α → Nat) (a : α) :
    a ∈ minima ok cost ↔ ok a ∧ cost a = best ok cost := by
  classical
  simp [minima]

theorem count_empty {α : Type*} [Fintype α]
    (ok : α → Prop) (cost : α → Nat) (hne : ¬ ∃ a, ok a) :
    count ok cost = 0 := by
  classical
  have hm : minima ok cost = ∅ := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      exact False.elim (hne ⟨a, ((mem_minima ok cost a).mp ha).1⟩)
    · intro ha
      exact False.elim (by simpa using ha)
  simp only [count, hm, Finset.card_empty]

theorem optimal_iff {α β : Type*}
    (okL : α → Prop) (okR : β → Prop) (costL : α → Nat) (costR : β → Nat)
    (target : Nat)
    (hlow : ∀ a b, okL a → okR b → target ≤ costL a + costR b)
    {a : α} {b : β} (ha : okL a) (hb : okR b) :
    costL a + costR b = target ↔
      costL a = best okL costL ∧ costR b = best okR costR ∧
        best okL costL + best okR costR = target := by
  constructor
  · intro hab
    obtain ⟨a₀, ha₀, hca⟩ := exists_best okL costL ⟨a, ha⟩
    obtain ⟨b₀, hb₀, hcb⟩ := exists_best okR costR ⟨b, hb⟩
    have hmin := hlow a₀ b₀ ha₀ hb₀
    have hla := best_le okL costL a ha
    have hlb := best_le okR costR b hb
    omega
  · rintro ⟨hca, hcb, hsum⟩
    omega

noncomputable def targetPairs {α β : Type*} [Fintype α] [Fintype β]
    (okL : α → Prop) (okR : β → Prop) (costL : α → Nat) (costR : β → Nat)
    (target : Nat) : Finset (α × β) := by
  classical
  exact Finset.univ.filter (fun x => okL x.1 ∧ okR x.2 ∧ costL x.1 + costR x.2 = target)

theorem mem_targetPairs {α β : Type*} [Fintype α] [Fintype β]
    (okL : α → Prop) (okR : β → Prop) (costL : α → Nat) (costR : β → Nat)
    (target : Nat) (a : α) (b : β) :
    (a, b) ∈ targetPairs okL okR costL costR target ↔
      okL a ∧ okR b ∧ costL a + costR b = target := by
  classical
  simp [targetPairs]

theorem targetPairs_card {α β : Type*} [Fintype α] [Fintype β]
    (okL : α → Prop) (okR : β → Prop) (costL : α → Nat) (costR : β → Nat)
    (target : Nat)
    (hlow : ∀ a b, okL a → okR b → target ≤ costL a + costR b) :
    (targetPairs okL okR costL costR target).card =
      if best okL costL + best okR costR = target then
        count okL costL * count okR costR else 0 := by
  classical
  by_cases hsum : best okL costL + best okR costR = target
  · have he : targetPairs okL okR costL costR target =
        (minima okL costL) ×ˢ (minima okR costR) := by
      apply Finset.ext
      rintro ⟨a, b⟩
      rw [mem_targetPairs, Finset.mem_product, mem_minima, mem_minima]
      constructor
      · rintro ⟨ha, hb, hab⟩
        obtain ⟨hca, hcb, _⟩ := (optimal_iff okL okR costL costR target hlow ha hb).mp hab
        exact ⟨⟨ha, hca⟩, ⟨hb, hcb⟩⟩
      · rintro ⟨⟨ha, hca⟩, ⟨hb, hcb⟩⟩
        change costL a = best okL costL at hca
        change costR b = best okR costR at hcb
        exact ⟨ha, hb, by
          change costL a + costR b = target
          omega⟩
    simp only [he, Finset.card_product, count, if_pos hsum]
  · have he : targetPairs okL okR costL costR target = ∅ := by
      apply Finset.ext
      rintro ⟨a, b⟩
      constructor
      · intro hab
        obtain ⟨ha, hb, hc⟩ := (mem_targetPairs okL okR costL costR target a b).mp hab
        have hh := (optimal_iff okL okR costL costR target hlow ha hb).mp hc
        exact False.elim (hsum hh.2.2)
      · intro h
        exact False.elim (by simpa using h)
    simp only [he, Finset.card_empty, if_neg hsum]

end Lib1583Minima

namespace Lib1583Labels

variable {α ι κ : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def hiddenFamily (G : Finset (α × α)) (I O T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (X : Finset ι) (Y : Finset κ) (target : Nat) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (fun H => HiddenOK G I O T H ∧ Disjoint H T ∧
    tag G T H p ⊆ X ∧ tag G T H q ⊆ Y ∧ H.sum w = target)

noncomputable def hiddenFiber (G : Finset (α × α)) (I O D T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (z : Finset α) (U : Finset ι) (V : Finset κ) (target : Nat) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (fun H => HiddenOK G I O T H ∧ Disjoint H T ∧
    pattern D H = z ∧ tag G T H p = U ∧ tag G T H q = V ∧ H.sum w = target)

theorem mem_hiddenFamily (G : Finset (α × α)) (I O T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (X : Finset ι) (Y : Finset κ) (target : Nat) (H : Finset α) :
    H ∈ hiddenFamily G I O T p q w X Y target ↔
      HiddenOK G I O T H ∧ Disjoint H T ∧ tag G T H p ⊆ X ∧
        tag G T H q ⊆ Y ∧ H.sum w = target := by
  classical
  simp [hiddenFamily]

theorem mem_hiddenFiber (G : Finset (α × α)) (I O D T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (z : Finset α) (U : Finset ι) (V : Finset κ) (target : Nat) (H : Finset α) :
    H ∈ hiddenFiber G I O D T p q w z U V target ↔
      HiddenOK G I O T H ∧ Disjoint H T ∧ pattern D H = z ∧
        tag G T H p = U ∧ tag G T H q = V ∧ H.sum w = target := by
  classical
  simp [hiddenFiber]

theorem hiddenFiber_card (G : Finset (α × α)) (I O D A T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hp : ∀ i, p i ∉ D ∧ p i ∈ A) (hq : ∀ i, q i ∉ D ∧ q i ∉ A)
    (z : Finset α) (U : Finset ι) (V : Finset κ) (target : Nat) :
    (hiddenFiber G I O D T p q w z U V target).card =
      (Lib1583Minima.targetPairs (LeftFiber G I O D A T p z U)
        (RightFiber G I O D A T q z V) (fun L => L.sum w) (fun R => R.sum w) target).card := by
  classical
  apply Finset.card_bij (fun H _ => (H ∩ (D ∪ A), H \ (D ∪ A)))
  · intro H hH
    obtain ⟨hh, ht, hz, hu, hv, hc⟩ := (mem_hiddenFiber G I O D T p q w z U V target H).mp hH
    apply (Lib1583Minima.mem_targetPairs _ _ _ _ _ _ _).mpr
    refine ⟨⟨H, hh, ht, hz, hu, rfl⟩, ⟨H, hh, ht, hz, hv, rfl⟩, ?_⟩
    exact (hidden_cost w D A H).trans hc
  · intro H _ J _ he
    exact components_injective (D ∪ A) he
  · rintro ⟨L, R⟩ hLR
    obtain ⟨hl, hr, hc⟩ := (Lib1583Minima.mem_targetPairs _ _ _ _ _ L R).mp hLR
    obtain ⟨H, hh, ht, hz, hu, hv, hL, hR⟩ :=
      (fiber_iff G I O D A T p q cut hp hq z U V L R).mpr ⟨hl, hr⟩
    have hcost := hidden_cost w D A H
    rw [hL, hR] at hcost
    refine ⟨H, (mem_hiddenFiber G I O D T p q w z U V target H).mpr
      ⟨hh, ht, hz, hu, hv, hcost.symm.trans hc⟩, ?_⟩
    exact Prod.ext hL hR

theorem hidden_label_filter (G : Finset (α × α)) (I O D T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (X : Finset ι) (Y : Finset κ) (z : Finset α) (U : Finset ι) (V : Finset κ)
    (hU : U ⊆ X) (hV : V ⊆ Y) (target : Nat) :
    (hiddenFamily G I O T p q w X Y target).filter
      (fun H => (pattern D H, (tag G T H p, tag G T H q)) = (z, (U, V))) =
      hiddenFiber G I O D T p q w z U V target := by
  classical
  apply Finset.ext
  intro H
  simp only [Finset.mem_filter, mem_hiddenFamily, mem_hiddenFiber, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hh, ht, _, _, hc⟩, hz, hu, hv⟩
    exact ⟨hh, ht, hz, hu, hv, hc⟩
  · rintro ⟨hh, ht, hz, hu, hv, hc⟩
    exact ⟨⟨hh, ht, by simpa only [hu] using hU, by simpa only [hv] using hV, hc⟩,
      hz, hu, hv⟩

theorem hiddenFamily_card (G : Finset (α × α)) (I O D A T : Finset α)
    (p : ι → α) (q : κ → α) (w : α → Nat)
    (cut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hp : ∀ i, p i ∉ D ∧ p i ∈ A) (hq : ∀ i, q i ∉ D ∧ q i ∉ A)
    (X : Finset ι) (Y : Finset κ) (target : Nat) :
    (hiddenFamily G I O T p q w X Y target).card =
      ∑ z ∈ D.powerset, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        (Lib1583Minima.targetPairs (LeftFiber G I O D A T p z U)
          (RightFiber G I O D A T q z V) (fun L => L.sum w) (fun R => R.sum w) target).card := by
  classical
  have hmap : (hiddenFamily G I O T p q w X Y target : Set (Finset α)).MapsTo
      (fun H => (pattern D H, (tag G T H p, tag G T H q)))
      (↑(D.powerset ×ˢ (X.powerset ×ˢ Y.powerset)) :
        Set (Finset α × (Finset ι × Finset κ))) := by
    intro H hH
    obtain ⟨_, _, hu, hv, _⟩ := (mem_hiddenFamily G I O T p q w X Y target H).mp hH
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hu, Finset.mem_powerset.mpr hv⟩⟩
    exact Finset.inter_subset_right
  have hpart := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.sum_product] at hpart
  calc
    (hiddenFamily G I O T p q w X Y target).card =
        ∑ z ∈ D.powerset, ∑ uv ∈ X.powerset ×ˢ Y.powerset,
          ((hiddenFamily G I O T p q w X Y target).filter
            (fun H => (pattern D H, (tag G T H p, tag G T H q)) = (z, uv))).card := hpart
    _ = ∑ z ∈ D.powerset, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        (Lib1583Minima.targetPairs (LeftFiber G I O D A T p z U)
          (RightFiber G I O D A T q z V) (fun L => L.sum w) (fun R => R.sum w) target).card := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro U hU
      apply Finset.sum_congr rfl
      intro V hV
      rw [hidden_label_filter G I O D T p q w X Y z U V
        (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV) target]
      exact hiddenFiber_card G I O D A T p q w cut hp hq z U V target

end Lib1583Labels

namespace Lib1583
open scoped Classical BigOperators
open Lib1583Labels Lib1583Minima Lib1583Codes

theorem forward {k l h : Nat} (u : Fin k → Nat) (v : Fin l → Nat)
    (F N : Bits k → Bits l → Nat) (hN : ∀ X Y, 0 < N X Y)
    (host : Host h u v F N false) : Offers h u v F N := by
  classical
  obtain ⟨n, c, G, w, D, A, I, O, p, q, hd, hp, hq, hpl, hqr, cut, _, answer⟩ := host
  have sep : ∀ i j, p i ≠ q j := by
    intro i j heq
    exact (hqr j).1 (heq ▸ (hpl i).1)
  have obs_iff (X : Bits k) (Y : Bits l) (C : Bits n) :
      ObservedFit G I O p q X Y C ↔ I ⊆ C ∧ Disjoint C O ∧
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C) := by
    constructor
    · rintro ⟨⟨hg, hi, ho⟩, hx, hy⟩
      exact ⟨hi, ho, hg, hx, hy⟩
    · rintro ⟨hi, ho, hg, hx, hy⟩
      exact ⟨⟨hg, hi, ho⟩, hx, hy⟩
  have low (X : Bits k) (Y : Bits l) (C : Bits n)
      (hc : ObservedFit G I O p q X Y C) : c + F X Y ≤ C.sum w :=
    (answer X Y).1 C ((obs_iff X Y C).mp hc)
  have number (X : Bits k) (Y : Bits l) :
      N X Y = (Finset.univ.filter (fun C =>
        ObservedFit G I O p q X Y C ∧ C.sum w = c + F X Y)).card := by
    simpa only [← obs_iff] using (answer X Y).2
  have exists_opt (X : Bits k) (Y : Bits l) :
      ∃ C, ObservedFit G I O p q X Y C ∧ C.sum w = c + F X Y := by
    have hpos := hN X Y
    rw [number X Y] at hpos
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
    exact ⟨C, (Finset.mem_filter.mp hC).2⟩
  have hempty : ∃ C, Fits G I O C ∧ Disjoint C (ports p q) := by
    obtain ⟨C, hc, _⟩ := exists_opt ∅ ∅
    refine ⟨C, hc.1, Finset.disjoint_left.mpr ?_⟩
    intro a ha ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.notMem_empty i ((hc.2.1 i).mpr ha)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.notMem_empty j ((hc.2.2 j).mpr ha)
  have hfull : ∃ C, Fits G I O C ∧ ports p q ⊆ C := by
    obtain ⟨C, hc, _⟩ := exists_opt Finset.univ Finset.univ
    refine ⟨C, hc.1, ?_⟩
    intro a ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact (hc.2.1 i).mp (Finset.mem_univ _)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact (hc.2.2 j).mp (Finset.mem_univ _)
  obtain ⟨hIT, hOT, hind⟩ := terminal_free G I O (ports p q) hempty hfull
  have hlp : ∀ i, p i ∉ D ∧ p i ∈ A := fun i => ⟨(hpl i).2.1, (hpl i).1⟩
  have hrq : ∀ j, q j ∉ D ∧ q j ∉ A := fun j => ⟨(hqr j).2.1, (hqr j).1⟩
  let Code := {z : Bits n // z ⊆ D}
  let lc (z : Code) (U : Bits k) := LeftFiber G I O D A (ports p q) p z.val U
  let rc (z : Code) (V : Bits l) := RightFiber G I O D A (ports p q) q z.val V
  let cost (C : Bits n) := C.sum w
  let a (z : Code) (U : Bits k) : Int × Nat := ((best (lc z U) cost : Int) - c, count (lc z U) cost)
  let b (z : Code) (V : Bits l) : Int × Nat := (best (rc z V) cost, count (rc z V) cost)
  have term_eq (X : Bits k) (Y : Bits l) :
      (assignment p q X Y).sum w = X.sum u + Y.sum v :=
    assignment_cost p q hp hq sep w u v (fun i => (hpl i).2.2) (fun j => (hqr j).2.2) X Y
  have term_le (X : Bits k) (Y : Bits l) : (assignment p q X Y).sum w ≤ c + F X Y := by
    obtain ⟨C, hc, heq⟩ := exists_opt X Y
    have hh := assignment_le w C p q X Y hc.2.1 hc.2.2
    simpa only [heq] using hh
  have pair_low (X : Bits k) (Y : Bits l) (z : Code) (U : Bits k) (V : Bits l)
      (hU : U ⊆ X) (hV : V ⊆ Y) (L R : Bits n) (hL : lc z U L) (hR : rc z V R) :
      c + F X Y - (assignment p q X Y).sum w ≤ cost L + cost R := by
    have hh := fiber_price_lower G I O D A p q w hp hq sep cut hlp hrq hind hIT hOT
      X Y (c + F X Y) (low X Y) z.val U V hU hV L R hL hR
    change c + F X Y ≤ cost L + cost R + (assignment p q X Y).sum w at hh
    omega
  have basic_low (X : Bits k) (Y : Bits l) (z : Code) (U : Bits k) (V : Bits l)
      (hU : U ⊆ X) (hV : V ⊆ Y)
      (hca : 0 < (a z U).2) (hcb : 0 < (b z V).2) :
      red u v F X Y ≤ (a z U).1 + (b z V).1 := by
    change 0 < (minima (lc z U) cost).card at hca
    change 0 < (minima (rc z V) cost).card at hcb
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hca
    obtain ⟨R, hR⟩ := Finset.card_pos.mp hcb
    obtain ⟨hL, hcL⟩ := (mem_minima (lc z U) cost L).mp hL
    obtain ⟨hR, hcR⟩ := (mem_minima (rc z V) cost R).mp hR
    have hh := pair_low X Y z U V hU hV L R hL hR
    have ht := term_le X Y
    rw [term_eq] at hh ht
    dsimp only [a, b, red]
    omega
  have basic_count (X : Bits k) (Y : Bits l) :
      N X Y = ∑ z : Code, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        if (a z U).1 + (b z V).1 = red u v F X Y then (a z U).2 * (b z V).2 else 0 := by
    let target := c + F X Y - (assignment p q X Y).sum w
    have hhid : N X Y = (hiddenFamily G I O (ports p q) p q w X Y target).card := by
      rw [number X Y]
      have hh := cover_hidden_card G I O p q hp hq sep hind hIT hOT w X Y (c + F X Y) (term_le X Y)
      simpa only [hiddenFamily, HiddenFit, and_assoc] using hh
    rw [hhid, hiddenFamily_card G I O D A (ports p q) p q w cut hlp hrq]
    rw [Finset.sum_subtype D.powerset (fun z => Finset.mem_powerset)
      (fun z => ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        (targetPairs (LeftFiber G I O D A (ports p q) p z U)
          (RightFiber G I O D A (ports p q) q z V) cost cost target).card)]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro U hU
    apply Finset.sum_congr rfl
    intro V hV
    have hpairs := targetPairs_card (lc z U) (rc z V) cost cost target
      (pair_low X Y z U V (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV))
    change (targetPairs (lc z U) (rc z V) cost cost target).card = _
    rw [hpairs]
    have heq : best (lc z U) cost + best (rc z V) cost = target ↔
        (a z U).1 + (b z V).1 = red u v F X Y := by
      have ht := term_le X Y
      rw [term_eq] at ht
      dsimp only [target, a, b, red]
      rw [term_eq]
      omega
    simp only [heq, a, b]
  let emb : Code ↪ Fin (2 ^ h) := cutEmbedding D hd
  refine ⟨pad emb a, pad emb b, ?_⟩
  intro X Y
  constructor
  · intro i U hU V hV ha hb
    obtain ⟨z, rfl⟩ := pad_positive emb a i U ha
    have ha' : 0 < (a z U).2 := by simpa only [pad_image] using ha
    have hb' : 0 < (b z V).2 := by simpa only [pad_image] using hb
    simpa only [pad_image] using basic_low X Y z U V
      (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV) ha' hb'
  · rw [basic_count X Y]
    symm
    calc
      (∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
          if (pad emb a i U).1 + (pad emb b i V).1 = red u v F X Y
          then (pad emb a i U).2 * (pad emb b i V).2 else 0) =
        ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, ∑ i,
          if (pad emb a i U).1 + (pad emb b i V).1 = red u v F X Y
          then (pad emb a i U).2 * (pad emb b i V).2 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro U _
        rw [Finset.sum_comm]
      _ = ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, ∑ z : Code,
          if (a z U).1 + (b z V).1 = red u v F X Y
          then (a z U).2 * (b z V).2 else 0 := by
        apply Finset.sum_congr rfl
        intro U _
        apply Finset.sum_congr rfl
        intro V _
        exact pad_pair_sum emb a b U V (red u v F X Y)
      _ = ∑ z : Code, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
          if (a z U).1 + (b z V).1 = red u v F X Y
          then (a z U).2 * (b z V).2 else 0 := by
        symm
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro U _
        rw [Finset.sum_comm]

end Lib1583

namespace Lib1583Selector
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def Admissible (allowed : α → Prop) (C : Finset α) : Prop :=
  (∀ a, a ∉ C → allowed a) ∧ (∀ a, a ∉ C → ∀ b, b ∉ C → a = b)

def Optimal (allowed : α → Prop) (w : α → Nat) (C : Finset α) : Prop :=
  Admissible allowed C ∧ ∀ D, Admissible allowed D → C.sum w ≤ D.sum w

theorem erase_admissible (allowed : α → Prop) {a : α} (ha : allowed a) :
    Admissible allowed (Finset.univ.erase a) := by
  classical
  constructor
  · intro b hb
    have : b = a := by simpa using hb
    simpa [this] using ha
  · intro b hb c hc
    have hba : b = a := by simpa using hb
    have hca : c = a := by simpa using hc
    exact hba.trans hca.symm

theorem normal_of_missing {allowed : α → Prop} {C : Finset α}
    (hc : Admissible allowed C) {a : α} (ha : a ∉ C) :
    C = Finset.univ.erase a := by
  ext b
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hb hba
    exact ha (hba ▸ hb)
  · intro hba
    by_contra hb
    exact hba (hc.2 b hb a ha)

theorem erase_sum (w : α → Nat) (a : α) :
    (Finset.univ.erase a).sum w + w a = Finset.univ.sum w := by
  exact Finset.sum_erase_add _ _ (Finset.mem_univ a)

theorem optimal_normal {allowed : α → Prop} {w : α → Nat} {C : Finset α}
    (hp : ∀ a, 0 < w a) (hne : ∃ a, allowed a) (hc : Optimal allowed w C) :
    ∃! a, allowed a ∧ C = Finset.univ.erase a := by
  classical
  have hx : ∃ a, a ∉ C := by
    by_contra hn
    have hall : C = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      exact Classical.byContradiction (fun h => hn ⟨a, h⟩)
    obtain ⟨a, ha⟩ := hne
    have hle := hc.2 _ (erase_admissible allowed ha)
    have heq := erase_sum w a
    have hpos := hp a
    rw [hall] at hle
    omega
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ⟨hc.1.1 a ha, normal_of_missing hc.1 ha⟩, ?_⟩
  intro b hb
  have hbC : b ∉ C := by rw [hb.2]; simp
  exact hc.1.2 b hbC a ha

theorem optimal_iff {allowed : α → Prop} {w : α → Nat} {C : Finset α}
    (hp : ∀ a, 0 < w a) (hne : ∃ a, allowed a) :
    Optimal allowed w C ↔ ∃ a, allowed a ∧ C = Finset.univ.erase a ∧
      ∀ b, allowed b → w b ≤ w a := by
  classical
  constructor
  · intro hc
    obtain ⟨a, ha, _⟩ := optimal_normal hp hne hc
    refine ⟨a, ha.1, ha.2, ?_⟩
    intro b hb
    have hle := hc.2 _ (erase_admissible allowed hb)
    have ea := erase_sum w a
    have eb := erase_sum w b
    rw [ha.2] at hle
    omega
  · rintro ⟨a, ha, rfl, hmax⟩
    refine ⟨erase_admissible allowed ha, ?_⟩
    intro D hd
    by_cases hD : D = Finset.univ
    · rw [hD]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    · have hx : ∃ b, b ∉ D := by
        by_contra hn
        apply hD
        ext b
        simp only [Finset.mem_univ, iff_true]
        exact Classical.byContradiction (fun h => hn ⟨b, h⟩)
      obtain ⟨b, hb⟩ := hx
      have eb := erase_sum w b
      have ea := erase_sum w a
      have hba := hmax b (hd.1 b hb)
      rw [normal_of_missing hd hb]
      omega

theorem pair_normal
    {allowL : α → Prop} {allowR : β → Prop}
    {wL : α → Nat} {wR : β → Nat} {C : Finset α} {D : Finset β}
    (posL : ∀ a, 0 < wL a) (posR : ∀ b, 0 < wR b)
    (existsL : ∃ a, allowL a) (existsR : ∃ b, allowR b)
    (hC : Admissible allowL C) (hD : Admissible allowR D)
    (hmin : ∀ C' D', Admissible allowL C' → Admissible allowR D' →
      C.sum wL + D.sum wR ≤ C'.sum wL + D'.sum wR) :
    (∃! a, allowL a ∧ C = Finset.univ.erase a) ∧
    (∃! b, allowR b ∧ D = Finset.univ.erase b) := by
  constructor
  · apply optimal_normal posL existsL
    refine ⟨hC, ?_⟩
    intro C' hC'
    have hh := hmin C' D hC' hD
    omega
  · apply optimal_normal posR existsR
    refine ⟨hD, ?_⟩
    intro D' hD'
    have hh := hmin C D' hC hD'
    omega

theorem copied_pair_count (μ : α → Nat) (ν : β → Nat) (P : α → β → Prop) [DecidableRel P] :
    Fintype.card {ab : (Σ a, Fin (μ a)) × (Σ b, Fin (ν b)) // P ab.1.1 ab.2.1} =
      ∑ a, ∑ b, if P a b then μ a * ν b else 0 := by
  classical
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hh : P a b <;> simp [hh]

end Lib1583Selector

namespace Lib1583Penalty

theorem one_omission {K L B H z x a target : Int}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hx : x ≤ H) (ha : -B ≤ a) (ht : target ≤ 2 * B)
    (hK : L * H + 3 * B < K) :
    -2 * K + target < 2 * L * z - (K + L * x - a) := by
  have hprod := mul_nonneg hL (sub_nonneg.mpr hx)
  have hzprod := mul_nonneg hL hz
  nlinarith

theorem no_omission {K L B H z target : Int}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (ht : target ≤ 2 * B)
    (hK : L * H + 3 * B < K) :
    -2 * K + target < 2 * L * z := by
  have hprod := mul_nonneg hL hH
  have hzprod := mul_nonneg hL hz
  nlinarith

theorem code_defect {L B δ a b target : Int}
    (hB : 0 ≤ B) (hL : 4 * B < L) (hδ : 1 ≤ δ)
    (ha : -B ≤ a) (hb : -B ≤ b) (ht : target ≤ 2 * B) :
    target < a + b + L * δ := by
  have hL0 : 0 ≤ L := by omega
  have hprod := mul_nonneg hL0 (sub_nonneg.mpr hδ)
  nlinarith

theorem cheap_normal {K L B H z x y a b target : Int} (left right : Bool)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hz : 0 ≤ z) (hxH : x ≤ H) (hyH : y ≤ H)
    (hxz : x ≤ z) (hyz : y ≤ z)
    (ha : -B ≤ a) (hb : -B ≤ b) (ht : target ≤ 2 * B)
    (hL : 4 * B < L) (hK : L * H + 3 * B < K)
    (hcheap : 2 * L * z - (if left then K + L * x - a else 0) -
      (if right then K + L * y - b else 0) ≤ -2 * K + target) :
    left = true ∧ right = true ∧ x = z ∧ y = z ∧ a + b ≤ target := by
  have hL0 : 0 ≤ L := by omega
  cases left <;> cases right
  · simp at hcheap
    have hh := no_omission hB hH hL0 hz ht hK
    omega
  · simp at hcheap
    have hh := one_omission hB hH hL0 hz hyH hb ht hK
    omega
  · simp at hcheap
    have hh := one_omission hB hH hL0 hz hxH ha ht hK
    omega
  · simp at hcheap
    have hsame : x = z ∧ y = z := by
      by_contra hn
      have hδ : 1 ≤ 2 * z - x - y := by omega
      have hh := code_defect hB hL hδ ha hb ht
      nlinarith
    refine ⟨rfl, rfl, hsame.1, hsame.2, ?_⟩
    rcases hsame with ⟨rfl, rfl⟩
    nlinarith

end Lib1583Penalty

namespace Lib1583Selector
open scoped BigOperators
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem omission_data {allowed : α → Prop} {C : Finset α}
    (hc : Admissible allowed C) (w : α → Nat) :
    ∃ o : Option α,
      (∀ a, o = some a → allowed a ∧ C = Finset.univ.erase a) ∧
      (o = none → C = Finset.univ) ∧
      ((C.sum w : Nat) : Int) = ((Finset.univ.sum w : Nat) : Int) - o.elim 0 (fun a => (w a : Int)) := by
  classical
  by_cases hx : ∃ a, a ∉ C
  · obtain ⟨a, ha⟩ := hx
    have hn := normal_of_missing hc ha
    refine ⟨some a, ?_, by simp, ?_⟩
    · intro b hb
      have hab : a = b := Option.some.inj hb
      subst b
      exact ⟨hc.1 a ha, hn⟩
    · have hs := erase_sum w a
      rw [hn]
      simp only [Option.elim_some]
      omega
  · have hall : C = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      exact Classical.byContradiction (fun h => hx ⟨a,h⟩)
    refine ⟨none, by simp, fun _ => hall, ?_⟩
    simp [hall]

theorem cheap_matched_codes {h : Nat}
    (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (allowedL : α → Prop) (allowedR : β → Prop)
    (Z : Finset (Fin h)) (C : Finset α) (D : Finset β)
    (wL : α → Nat) (wR : β → Nat) (priceL : α → Int) (priceR : β → Int)
    (K L B target : Int) (hB : 0 ≤ B) (hL : 4 * B < L)
    (hK : L * h + 3 * B < K)
    (hc : Admissible allowedL C) (hd : Admissible allowedR D)
    (subL : ∀ a, allowedL a → codeL a ⊆ Z)
    (subR : ∀ b, allowedR b → codeR b ⊆ Z)
    (lowerL : ∀ a, -B ≤ priceL a) (lowerR : ∀ b, -B ≤ priceR b)
    (weightL : ∀ a, (wL a : Int) = K + L * (codeL a).card - priceL a)
    (weightR : ∀ b, (wR b : Int) = K + L * (codeR b).card - priceR b)
    (ht : target ≤ 2 * B)
    (hcheap : 2 * L * Z.card + ((C.sum wL : Nat) : Int) + ((D.sum wR : Nat) : Int) ≤
      ((Finset.univ.sum wL : Nat) : Int) + ((Finset.univ.sum wR : Nat) : Int) - 2 * K + target) :
    ∃ a b, allowedL a ∧ allowedR b ∧
      C = Finset.univ.erase a ∧ D = Finset.univ.erase b ∧
      codeL a = Z ∧ codeR b = Z ∧ priceL a + priceR b ≤ target := by
  classical
  obtain ⟨o, ho, hon, hoSum⟩ := omission_data hc wL
  obtain ⟨p, hp, hpn, hpSum⟩ := omission_data hd wR
  have hL0 : 0 ≤ L := by omega
  have hH : (0 : Int) ≤ h := by omega
  have hz : (0 : Int) ≤ Z.card := by omega
  have codeBoundL (a : α) : ((codeL a).card : Int) ≤ h := by
    have hh := Finset.card_le_univ (s := codeL a)
    simpa using (Int.ofNat_le.mpr hh)
  have codeBoundR (b : β) : ((codeR b).card : Int) ≤ h := by
    have hh := Finset.card_le_univ (s := codeR b)
    simpa using (Int.ofNat_le.mpr hh)
  cases o with
  | none =>
    simp only [Option.elim_none, sub_zero] at hoSum
    cases p with
    | none =>
      simp only [Option.elim_none, sub_zero] at hpSum
      have hh := Lib1583Penalty.no_omission hB hH hL0 hz ht hK
      omega
    | some b =>
      simp only [Option.elim_some] at hpSum
      rw [weightR] at hpSum
      have hh := Lib1583Penalty.one_omission hB hH hL0 hz (codeBoundR b) (lowerR b) ht hK
      linarith
  | some a =>
    simp only [Option.elim_some] at hoSum
    rw [weightL] at hoSum
    cases p with
    | none =>
      simp only [Option.elim_none, sub_zero] at hpSum
      have hh := Lib1583Penalty.one_omission hB hH hL0 hz (codeBoundL a) (lowerL a) ht hK
      linarith
    | some b =>
      simp only [Option.elim_some] at hpSum
      rw [weightR] at hpSum
      have ha := ho a rfl
      have hb := hp b rfl
      have hx : ((codeL a).card : Int) ≤ Z.card := Int.ofNat_le.mpr (Finset.card_le_card (subL a ha.1))
      have hy : ((codeR b).card : Int) ≤ Z.card := Int.ofNat_le.mpr (Finset.card_le_card (subR b hb.1))
      have hh := Lib1583Penalty.cheap_normal true true hB hH hz (codeBoundL a) (codeBoundR b)
        hx hy (lowerL a) (lowerR b) ht hL hK (by simpa using (show
          2 * L * (Z.card : Int) - (K + L * (codeL a).card - priceL a) -
            (K + L * (codeR b).card - priceR b) ≤ -2 * K + target by linarith))
      have eqL : codeL a = Z := Finset.eq_of_subset_of_card_le (subL a ha.1) (by exact_mod_cast hh.2.2.1.ge)
      have eqR : codeR b = Z := Finset.eq_of_subset_of_card_le (subR b hb.1) (by exact_mod_cast hh.2.2.2.1.ge)
      exact ⟨a,b,ha.1,hb.1,ha.2,hb.2,eqL,eqR,hh.2.2.2.2⟩

end Lib1583Selector

namespace Lib1583Graph
open scoped BigOperators Classical
variable {h k l : Nat} {α β : Type*}
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Node (h k l : Nat) (α β : Type*) :=
  Fin h ⊕ (Fin k ⊕ (Fin l ⊕ (α ⊕ (β ⊕ Bool))))
def cut (i : Fin h) : Node h k l α β := .inl i
def portL (i : Fin k) : Node h k l α β := .inr (.inl i)
def portR (i : Fin l) : Node h k l α β := .inr (.inr (.inl i))
def selL (a : α) : Node h k l α β := .inr (.inr (.inr (.inl a)))
def selR (b : β) : Node h k l α β := .inr (.inr (.inr (.inr (.inl b))))
def pad (b : Bool) : Node h k l α β := .inr (.inr (.inr (.inr (.inr b))))

inductive Edge (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l)) :
    Node h k l α β → Node h k l α β → Prop
  | cutLeft (i a) : i ∈ codeL a → Edge codeL codeR needL needR (cut i) (selL a)
  | cutRight (i b) : i ∈ codeR b → Edge codeL codeR needL needR (cut i) (selR b)
  | portLeft (i a) : i ∈ needL a → Edge codeL codeR needL needR (portL i) (selL a)
  | portRight (i b) : i ∈ needR b → Edge codeL codeR needL needR (portR i) (selR b)
  | cliqueLeft (a a') : a ≠ a' → Edge codeL codeR needL needR (selL a) (selL a')
  | cliqueRight (b b') : b ≠ b' → Edge codeL codeR needL needR (selR b) (selR b')
  | padding : Edge codeL codeR needL needR (pad false) (pad true)

def Covers (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l))
    (c : Node h k l α β → Bool) : Prop :=
  ∀ x y, Edge codeL codeR needL needR x y → c x = true ∨ c y = true

noncomputable def make (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) : Node h k l α β → Bool :=
  Sum.elim (fun i => decide (i ∈ Z)) (Sum.elim (fun i => decide (i ∈ X))
    (Sum.elim (fun i => decide (i ∈ Y)) (Sum.elim (fun a => decide (a ∈ C))
      (Sum.elim (fun b => decide (b ∈ D)) (fun b => decide (b ∈ P))))))

@[simp] theorem make_cut (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) (i) :
    make Z X Y C D P (cut i) = decide (i ∈ Z) := rfl
@[simp] theorem make_portL (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) (i) :
    make Z X Y C D P (portL i) = decide (i ∈ X) := rfl
@[simp] theorem make_portR (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) (i) :
    make Z X Y C D P (portR i) = decide (i ∈ Y) := rfl
@[simp] theorem make_selL (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) (a) :
    make Z X Y C D P (selL a) = decide (a ∈ C) := rfl
@[simp] theorem make_selR (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) (b) :
    make Z X Y C D P (selR b) = decide (b ∈ D) := rfl
@[simp] theorem make_pad (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) (b) :
    make Z X Y C D P (pad b) = decide (b ∈ P) := rfl

theorem covers_make_iff (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l))
    (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) :
    Covers codeL codeR needL needR (make Z X Y C D P) ↔
      Lib1583Selector.Admissible (fun a => codeL a ⊆ Z ∧ needL a ⊆ X) C ∧
      Lib1583Selector.Admissible (fun b => codeR b ⊆ Z ∧ needR b ⊆ Y) D ∧
      (false ∈ P ∨ true ∈ P) := by
  classical
  constructor
  · intro hc
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      constructor
      · intro i hi
        have hh := hc _ _ (Edge.cutLeft i a hi)
        simpa [ha] using hh
      · intro i hi
        have hh := hc _ _ (Edge.portLeft i a hi)
        simpa [ha] using hh
    · intro a ha b hb
      by_contra hab
      have hh := hc _ _ (Edge.cliqueLeft a b hab)
      simpa [ha, hb] using hh
    · intro b hb
      constructor
      · intro i hi
        have hh := hc _ _ (Edge.cutRight i b hi)
        simpa [hb] using hh
      · intro i hi
        have hh := hc _ _ (Edge.portRight i b hi)
        simpa [hb] using hh
    · intro a ha b hb
      by_contra hab
      have hh := hc _ _ (Edge.cliqueRight a b hab)
      simpa [ha, hb] using hh
    · simpa using hc _ _ Edge.padding
  · rintro ⟨hC, hD, hP⟩ x y he
    cases he with
    | cutLeft i a hi =>
      by_cases ha : a ∈ C
      · simp [ha]
      · simp [ha, (hC.1 a ha).1 hi]
    | cutRight i b hi =>
      by_cases hb : b ∈ D
      · simp [hb]
      · simp [hb, (hD.1 b hb).1 hi]
    | portLeft i a hi =>
      by_cases ha : a ∈ C
      · simp [ha]
      · simp [ha, (hC.1 a ha).2 hi]
    | portRight i b hi =>
      by_cases hb : b ∈ D
      · simp [hb]
      · simp [hb, (hD.1 b hb).2 hi]
    | cliqueLeft a b hab =>
      by_cases ha : a ∈ C
      · simp [ha]
      · have hb : b ∈ C := Classical.byContradiction (fun hb => hab (hC.2 a ha b hb))
        simp [hb]
    | cliqueRight a b hab =>
      by_cases ha : a ∈ D
      · simp [ha]
      · have hb : b ∈ D := Classical.byContradiction (fun hb => hab (hD.2 a ha b hb))
        simp [hb]
    | padding => simpa using hP

noncomputable def view {γ : Type*} [Fintype γ] (p : γ → Node h k l α β)
    (c : Node h k l α β → Bool) : Finset γ := Finset.univ.filter (fun i => c (p i) = true)

theorem view_decide {γ : Type*} [Fintype γ] [DecidableEq γ] (p : γ → Node h k l α β)
    (c : Node h k l α β → Bool) (i : γ) : decide (i ∈ view p c) = c (p i) := by
  classical
  have hm : i ∈ view p c ↔ c (p i) = true := by
    simp only [view, Finset.mem_filter, Finset.mem_univ, true_and]
  cases he : c (p i) with
  | false =>
    have hn : i ∉ view p c := by rw [hm, he]; decide
    simp [hn]
  | true =>
    have hn : i ∈ view p c := hm.mpr he
    exact decide_eq_true_eq.mpr hn

theorem make_views (c : Node h k l α β → Bool) :
    make (view cut c) (view portL c) (view portR c) (view selL c) (view selR c) (view pad c) = c := by
  funext z
  rcases z with i | i | i | a | b | b
  · change decide (i ∈ view cut c) = c (cut i)
    exact view_decide cut c i
  · change decide (i ∈ view portL c) = c (portL i)
    exact view_decide portL c i
  · change decide (i ∈ view portR c) = c (portR i)
    exact view_decide portR c i
  · change decide (a ∈ view selL c) = c (selL a)
    exact view_decide selL c a
  · change decide (b ∈ view selR c) = c (selR b)
    exact view_decide selR c b
  · change decide (b ∈ view pad c) = c (pad b)
    exact view_decide pad c b

end Lib1583Graph

namespace Lib1583Graph
open scoped BigOperators Classical
variable {h k l : Nat} {α β : Type*}
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def weights (K L : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (wL : α → Nat) (wR : β → Nat) : Node h k l α β → Nat :=
  Sum.elim (fun _ => 2 * L) (Sum.elim u (Sum.elim v
    (Sum.elim wL (Sum.elim wR (fun b => if b then 2 * K + 1 else 2 * K)))))

def bill (w : Node h k l α β → Nat) (c : Node h k l α β → Bool) : Nat :=
  ∑ z, if c z then w z else 0

theorem sum_ite_mem {γ : Type*} [Fintype γ] [DecidableEq γ]
    (S : Finset γ) (w : γ → Nat) :
    (∑ a, if a ∈ S then w a else 0) = S.sum w := by
  rw [← Finset.sum_filter]
  simp

theorem bill_make (K L : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (wL : α → Nat) (wR : β → Nat)
    (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (C : Finset α) (D : Finset β) (P : Finset Bool) :
    bill (weights K L u v wL wR) (make Z X Y C D P) =
      2 * L * Z.card + X.sum u + Y.sum v + C.sum wL + D.sum wR +
        P.sum (fun b => if b then 2 * K + 1 else 2 * K) := by
  have hc := make_cut Z X Y C D P
  have hl := make_portL Z X Y C D P
  have hr := make_portR Z X Y C D P
  have ha := make_selL Z X Y C D P
  have hb := make_selR Z X Y C D P
  have hp := make_pad Z X Y C D P
  simp only [cut, portL, portR, selL, selR, pad] at hc hl hr ha hb hp
  simp only [bill, Fintype.sum_sum_type]
  simp only [hc, hl, hr, ha, hb, hp, decide_eq_true_eq]
  simp only [weights, Sum.elim_inl, Sum.elim_inr]
  simp only [sum_ite_mem, Finset.sum_const, Nat.nsmul_eq_mul]
  ring

theorem padding_min (K : Nat) (P : Finset Bool) (hp : false ∈ P ∨ true ∈ P) :
    2 * K ≤ P.sum (fun b => if b then 2 * K + 1 else 2 * K) ∧
      (P.sum (fun b => if b then 2 * K + 1 else 2 * K) = 2 * K ↔ P = {false}) := by
  classical
  have heq : P.sum (fun b => if b then 2 * K + 1 else 2 * K) =
      (if false ∈ P then 2 * K else 0) + (if true ∈ P then 2 * K + 1 else 0) := by
    rw [← sum_ite_mem]
    rw [Fintype.sum_bool]
    simp [add_comm]
  have hsing : P = {false} ↔ false ∈ P ∧ true ∉ P := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hf, ht⟩
      ext b
      cases b <;> simp [hf, ht]
  rw [heq, hsing]
  by_cases hf : false ∈ P <;> by_cases ht : true ∈ P <;> simp_all

theorem canonical_injective (X : Finset (Fin k)) (Y : Finset (Fin l)) :
    Function.Injective (fun t : Finset (Fin h) × α × β =>
      make t.1 X Y (Finset.univ.erase t.2.1) (Finset.univ.erase t.2.2) {false}) := by
  classical
  intro a b hab
  have hz : a.1 = b.1 := by
    ext i
    have hh := congrFun hab (cut i)
    simpa using hh
  have hl : a.2.1 = b.2.1 := by
    have hh := congrFun hab (selL a.2.1)
    simpa using hh
  have hr : a.2.2 = b.2.2 := by
    have hh := congrFun hab (selR a.2.2)
    simpa using hh
  exact Prod.ext hz (Prod.ext hl hr)

end Lib1583Graph

namespace Lib1583Graph
open scoped BigOperators Classical
variable {h k l : Nat} {α β : Type*}
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem canonical_bill (K L : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (wL : α → Nat) (wR : β → Nat)
    (Z : Finset (Fin h)) (X : Finset (Fin k)) (Y : Finset (Fin l)) (a : α) (b : β) :
    bill (weights K L u v wL wR)
      (make Z X Y (Finset.univ.erase a) (Finset.univ.erase b) {false}) + wL a + wR b =
      Finset.univ.sum wL + Finset.univ.sum wR + 2 * L * Z.card + X.sum u + Y.sum v + 2 * K := by
  rw [bill_make]
  simp only [Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte]
  have hl := Lib1583Selector.erase_sum wL a
  have hr := Lib1583Selector.erase_sum wR b
  omega

theorem cheap_make_normal
    (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l))
    (K L : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (wL : α → Nat) (wR : β → Nat) (priceL : α → Int) (priceR : β → Int)
    (B target : Int) (hB : 0 ≤ B) (hL : 4 * B < L) (hK : (L : Int) * h + 3 * B < K)
    (lowerL : ∀ a, -B ≤ priceL a) (lowerR : ∀ b, -B ≤ priceR b)
    (weightL : ∀ a, (wL a : Int) = K + (L : Int) * (codeL a).card - priceL a)
    (weightR : ∀ b, (wR b : Int) = K + (L : Int) * (codeR b).card - priceR b)
    (ht : target ≤ 2 * B)
    (X : Finset (Fin k)) (Y : Finset (Fin l))
    (targetLower : ∀ a b, codeL a = codeR b → needL a ⊆ X → needR b ⊆ Y →
      target ≤ priceL a + priceR b)
    (Z : Finset (Fin h)) (C : Finset α) (D : Finset β) (P : Finset Bool)
    (hcover : Covers codeL codeR needL needR (make Z X Y C D P))
    (hcheap : (bill (weights K L u v wL wR) (make Z X Y C D P) : Int) ≤
      ((Finset.univ.sum wL : Nat) : Int) + ((Finset.univ.sum wR : Nat) : Int) +
      ((X.sum u : Nat) : Int) + ((Y.sum v : Nat) : Int) + target) :
    ∃ a b, C = Finset.univ.erase a ∧ D = Finset.univ.erase b ∧ P = {false} ∧
      codeL a = Z ∧ codeR b = Z ∧ needL a ⊆ X ∧ needR b ⊆ Y ∧
      priceL a + priceR b = target := by
  classical
  obtain ⟨hc, hd, hp⟩ := (covers_make_iff codeL codeR needL needR Z X Y C D P).mp hcover
  obtain ⟨padLower, padExact⟩ := padding_min K P hp
  have padLower' : (2 : Int) * K ≤ ((P.sum (fun b => if b then 2 * K + 1 else 2 * K) : Nat) : Int) := by
    exact_mod_cast padLower
  have sumEq := congrArg (fun n : Nat => (n : Int)) (bill_make K L u v wL wR Z X Y C D P)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at sumEq
  have small : 2 * (L : Int) * Z.card + ((C.sum wL : Nat) : Int) + ((D.sum wR : Nat) : Int) ≤
      ((Finset.univ.sum wL : Nat) : Int) + ((Finset.univ.sum wR : Nat) : Int) - 2 * K + target := by
    linarith
  obtain ⟨a,b,ha,hb,hC,hD,ca,cb,hprices⟩ :=
    Lib1583Selector.cheap_matched_codes codeL codeR
      (fun a => codeL a ⊆ Z ∧ needL a ⊆ X)
      (fun b => codeR b ⊆ Z ∧ needR b ⊆ Y)
      Z C D wL wR priceL priceR K L B target hB hL hK hc hd
      (fun _ hh => hh.1) (fun _ hh => hh.1) lowerL lowerR weightL weightR ht small
  have pricesEq : priceL a + priceR b = target := le_antisymm hprices (targetLower a b (ca.trans cb.symm) ha.2 hb.2)
  have el := Lib1583Selector.erase_sum wL a
  have er := Lib1583Selector.erase_sum wR b
  have el' : ((C.sum wL : Nat) : Int) + wL a = ((Finset.univ.sum wL : Nat) : Int) := by
    rw [hC]
    exact_mod_cast el
  have er' : ((D.sum wR : Nat) : Int) + wR b = ((Finset.univ.sum wR : Nat) : Int) := by
    rw [hD]
    exact_mod_cast er
  have wl := weightL a
  have wr := weightR b
  rw [ca] at wl
  rw [cb] at wr
  have padEq : P.sum (fun b => if b then 2 * K + 1 else 2 * K) = 2 * K := by
    have hh : ((P.sum (fun b => if b then 2 * K + 1 else 2 * K) : Nat) : Int) = 2 * K := by
      linarith
    exact_mod_cast hh
  exact ⟨a,b,hC,hD,padExact.mp padEq,ca,cb,ha.2,hb.2,pricesEq⟩

end Lib1583Graph

namespace Lib1583Graph
open scoped BigOperators Classical
variable {h k l : Nat} {α β : Type*}
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

structure Pricing (h k l : Nat) (α β : Type*) where
  codeL : α → Finset (Fin h)
  codeR : β → Finset (Fin h)
  needL : α → Finset (Fin k)
  needR : β → Finset (Fin l)
  K : Nat
  L : Nat
  u : Fin k → Nat
  v : Fin l → Nat
  wL : α → Nat
  wR : β → Nat
  priceL : α → Int
  priceR : β → Int
  B : Int
  nonneg : 0 ≤ B
  largeL : 4 * B < (L : Int)
  largeK : (L : Int) * (h : Int) + 3 * B < (K : Int)
  lowerL : ∀ a, -B ≤ priceL a
  lowerR : ∀ b, -B ≤ priceR b
  weightL : ∀ a, (wL a : Int) = (K : Int) + (L : Int) * ((codeL a).card : Int) - priceL a
  weightR : ∀ b, (wR b : Int) = (K : Int) + (L : Int) * ((codeR b).card : Int) - priceR b

def Fits (d : Pricing h k l α β) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (c : Node h k l α β → Bool) : Prop :=
  Covers d.codeL d.codeR d.needL d.needR c ∧
    (∀ i, c (portL i) = decide (i ∈ X)) ∧ (∀ j, c (portR j) = decide (j ∈ Y))

def Good (d : Pricing h k l α β) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (target : Int) (p : α × β) : Prop :=
  d.codeL p.1 = d.codeR p.2 ∧ d.needL p.1 ⊆ X ∧ d.needR p.2 ⊆ Y ∧
    d.priceL p.1 + d.priceR p.2 = target

noncomputable def canonical (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (p : α × β) : Node h k l α β → Bool :=
  make (d.codeL p.1) X Y (Finset.univ.erase p.1) (Finset.univ.erase p.2) {false}

def cost (d : Pricing h k l α β) (c : Node h k l α β → Bool) : Nat :=
  bill (weights d.K d.L d.u d.v d.wL d.wR) c

def offset (d : Pricing h k l α β) : Nat := Finset.univ.sum d.wL + Finset.univ.sum d.wR

def goal (d : Pricing h k l α β) (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int) : Int :=
  (offset d : Int) + ((X.sum d.u : Nat) : Int) + ((Y.sum d.v : Nat) : Int) + target

theorem canonical_fits (d : Pricing h k l α β) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (target : Int) (p : α × β) (hp : Good d X Y target p) : Fits d X Y (canonical d X Y p) := by
  classical
  refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
  apply (covers_make_iff _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨Lib1583Selector.erase_admissible _ ⟨Finset.Subset.refl _, hp.2.1⟩,
    Lib1583Selector.erase_admissible _ ⟨?_,hp.2.2.1⟩, by simp⟩
  exact hp.1.symm.subset

theorem canonical_cost (d : Pricing h k l α β) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (target : Int) (p : α × β) (hp : Good d X Y target p) :
    (cost d (canonical d X Y p) : Int) = goal d X Y target := by
  have hh := congrArg (fun n : Nat => (n : Int))
    (canonical_bill d.K d.L d.u d.v d.wL d.wR (d.codeL p.1) X Y p.1 p.2)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
  have hl := d.weightL p.1
  have hr := d.weightR p.2
  rw [← hp.1] at hr
  have he := hp.2.2.2
  unfold cost canonical goal offset
  simp only [Nat.cast_add]
  linarith

theorem canonical_pair_injective (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) : Function.Injective (canonical d X Y) := by
  intro a b hab
  change make (d.codeL a.1) X Y (Finset.univ.erase a.1) (Finset.univ.erase a.2) {false} =
    make (d.codeL b.1) X Y (Finset.univ.erase b.1) (Finset.univ.erase b.2) {false} at hab
  have hinj := canonical_injective (h := h) (α := α) (β := β) X Y
  have hh := @hinj (d.codeL a.1, a) (d.codeL b.1, b) hab
  exact congrArg Prod.snd hh

theorem fits_views (d : Pricing h k l α β) (X : Finset (Fin k)) (Y : Finset (Fin l))
    (c : Node h k l α β → Bool) (hc : Fits d X Y c) :
    view portL c = X ∧ view portR c = Y := by
  constructor
  · ext i
    simp only [view, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc.2.1 i]
    simp only [decide_eq_true_eq]
  · ext i
    simp only [view, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc.2.2 i]
    simp only [decide_eq_true_eq]

theorem cheap_canonical (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int)
    (ht : target ≤ 2 * d.B)
    (hlow : ∀ a b, d.codeL a = d.codeR b → d.needL a ⊆ X → d.needR b ⊆ Y → target ≤ d.priceL a + d.priceR b)
    (c : Node h k l α β → Bool) (hc : Fits d X Y c)
    (hcost : (cost d c : Int) ≤ goal d X Y target) :
    ∃ p, Good d X Y target p ∧ c = canonical d X Y p := by
  classical
  obtain ⟨hx,hy⟩ := fits_views d X Y c hc
  have hmake : make (view cut c) X Y (view selL c) (view selR c) (view pad c) = c := by
    rw [← hx, ← hy]
    exact make_views c
  have cover : Covers d.codeL d.codeR d.needL d.needR
      (make (view cut c) X Y (view selL c) (view selR c) (view pad c)) := by rw [hmake]; exact hc.1
  have cheap : (bill (weights d.K d.L d.u d.v d.wL d.wR)
      (make (view cut c) X Y (view selL c) (view selR c) (view pad c)) : Int) ≤
      ((Finset.univ.sum d.wL : Nat) : Int) + ((Finset.univ.sum d.wR : Nat) : Int) +
      ((X.sum d.u : Nat) : Int) + ((Y.sum d.v : Nat) : Int) + target := by
    rw [hmake]
    simpa only [cost, goal, offset, Nat.cast_add] using hcost
  obtain ⟨a,b,hC,hD,hP,hca,hcb,hna,hnb,hp⟩ := cheap_make_normal d.codeL d.codeR d.needL d.needR
    d.K d.L d.u d.v d.wL d.wR d.priceL d.priceR d.B target d.nonneg d.largeL d.largeK
    d.lowerL d.lowerR d.weightL d.weightR ht X Y hlow
    (view cut c) (view selL c) (view selR c) (view pad c) cover cheap
  refine ⟨(a,b),⟨hca.trans hcb.symm,hna,hnb,hp⟩,?_⟩
  rw [← hmake, hC, hD, hP, ← hca]
  rfl

theorem all_lower (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int)
    (ht : target ≤ 2 * d.B)
    (hlow : ∀ a b, d.codeL a = d.codeR b → d.needL a ⊆ X → d.needR b ⊆ Y → target ≤ d.priceL a + d.priceR b)
    (c : Node h k l α β → Bool) (hc : Fits d X Y c) : goal d X Y target ≤ (cost d c : Int) := by
  by_contra hn
  have hlt : (cost d c : Int) < goal d X Y target := by omega
  obtain ⟨p,hp,rfl⟩ := cheap_canonical d X Y target ht hlow c hc hlt.le
  have hh := canonical_cost d X Y target p hp
  omega

theorem exact_count (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int)
    (ht : target ≤ 2 * d.B)
    (hlow : ∀ a b, d.codeL a = d.codeR b → d.needL a ⊆ X → d.needR b ⊆ Y → target ≤ d.priceL a + d.priceR b) :
    Nat.card {c : Node h k l α β → Bool // Fits d X Y c ∧ (cost d c : Int) = goal d X Y target} =
      Nat.card {p : α × β // Good d X Y target p} := by
  classical
  let e : {p : α × β // Good d X Y target p} ≃
      {c : Node h k l α β → Bool // Fits d X Y c ∧ (cost d c : Int) = goal d X Y target} :=
    Equiv.ofBijective (fun p : {p : α × β // Good d X Y target p} =>
      (⟨canonical d X Y p.1, canonical_fits d X Y target p.1 p.2,
        canonical_cost d X Y target p.1 p.2⟩ :
          {c : Node h k l α β → Bool // Fits d X Y c ∧ (cost d c : Int) = goal d X Y target})) (by
      constructor
      · intro p q he
        apply Subtype.ext
        exact canonical_pair_injective d X Y (congrArg Subtype.val he)
      · intro c
        obtain ⟨p,hp,he⟩ := cheap_canonical d X Y target ht hlow c.1 c.2.1 c.2.2.le
        refine ⟨⟨p,hp⟩,?_⟩
        apply Subtype.ext
        exact he.symm)
  exact (Nat.card_congr e).symm

end Lib1583Graph

namespace Lib1583Graph
open scoped BigOperators Classical
variable {h k l : Nat} {α β : Type*}
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

noncomputable def priceBound {γ : Type*} [Fintype γ] (f : γ → Int) : Nat :=
  Finset.univ.sup (fun x => (f x).natAbs)

theorem priceBound_spec {γ : Type*} [Fintype γ] (f : γ → Int) (x : γ) :
    -(priceBound f : Int) ≤ f x ∧ f x ≤ (priceBound f : Int) := by
  have hh := Finset.le_sup (s := Finset.univ) (f := fun x => (f x).natAbs) (Finset.mem_univ x)
  change (f x).natAbs ≤ priceBound f at hh
  omega

noncomputable def fromPrices
    (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l))
    (u : Fin k → Nat) (v : Fin l → Nat) (priceL : α → Int) (priceR : β → Int) :
    Pricing h k l α β := by
  classical
  let B := priceBound priceL + priceBound priceR
  let L := 4 * B + 1
  let K := L * h + 3 * B + 1
  have bl (a : α) : -(B : Int) ≤ priceL a ∧ priceL a ≤ B := by
    have hh := priceBound_spec priceL a
    dsimp only [B]
    push_cast
    omega
  have br (b : β) : -(B : Int) ≤ priceR b ∧ priceR b ≤ B := by
    have hh := priceBound_spec priceR b
    dsimp only [B]
    push_cast
    omega
  have hKB : (B : Int) < K := by
    have hz : 0 ≤ L * h := Nat.zero_le _
    dsimp only [K]
    omega
  have wl (a : α) : 0 ≤ (K : Int) + (L : Int) * (codeL a).card - priceL a := by
    have hh := (bl a).2
    have hz : (0 : Int) ≤ (L : Int) * (codeL a).card := mul_nonneg (by omega) (by omega)
    omega
  have wr (b : β) : 0 ≤ (K : Int) + (L : Int) * (codeR b).card - priceR b := by
    have hh := (br b).2
    have hz : (0 : Int) ≤ (L : Int) * (codeR b).card := mul_nonneg (by omega) (by omega)
    omega
  exact {
    codeL := codeL
    codeR := codeR
    needL := needL
    needR := needR
    K := K
    L := L
    u := u
    v := v
    wL := fun a => ((K : Int) + (L : Int) * (codeL a).card - priceL a).toNat
    wR := fun b => ((K : Int) + (L : Int) * (codeR b).card - priceR b).toNat
    priceL := priceL
    priceR := priceR
    B := B
    nonneg := by omega
    largeL := by dsimp only [L]; omega
    largeK := by dsimp only [K]; push_cast; omega
    lowerL := fun a => (bl a).1
    lowerR := fun b => (br b).1
    weightL := fun a => Int.toNat_of_nonneg (wl a)
    weightR := fun b => Int.toNat_of_nonneg (wr b)
  }

theorem fromPrices_upperL
    (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l))
    (u : Fin k → Nat) (v : Fin l → Nat) (priceL : α → Int) (priceR : β → Int) (a : α) :
    priceL a ≤ (fromPrices codeL codeR needL needR u v priceL priceR).B := by
  have hh := priceBound_spec priceL a
  change priceL a ≤ ((priceBound priceL + priceBound priceR : Nat) : Int)
  omega

theorem fromPrices_upperR
    (codeL : α → Finset (Fin h)) (codeR : β → Finset (Fin h))
    (needL : α → Finset (Fin k)) (needR : β → Finset (Fin l))
    (u : Fin k → Nat) (v : Fin l → Nat) (priceL : α → Int) (priceR : β → Int) (b : β) :
    priceR b ≤ (fromPrices codeL codeR needL needR u v priceL priceR).B := by
  have hh := priceBound_spec priceR b
  change priceR b ≤ ((priceBound priceL + priceBound priceR : Nat) : Int)
  omega

end Lib1583Graph

namespace Lib1583Offers
open scoped BigOperators Classical
variable {h k l : Nat}
abbrev Table (h k : Nat) := Fin (2 ^ h) → Finset (Fin k) → Int × Nat
abbrev Copies (a : Table h k) := Σ label : Fin (2 ^ h) × Finset (Fin k), Fin ((a label.1 label.2).2)

def matched (a : Table h k) (b : Table h l) (X : Finset (Fin k))
    (Y : Finset (Fin l)) (target : Int) (p : Copies a × Copies b) : Prop :=
  p.1.1.1 = p.2.1.1 ∧ p.1.1.2 ⊆ X ∧ p.2.1.2 ⊆ Y ∧
    (a p.1.1.1 p.1.1.2).1 + (b p.2.1.1 p.2.1.2).1 = target

theorem positive_witness (a : Table h k) (b : Table h l)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int)
    (hp : 0 < ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
      if (a i U).1 + (b i V).1 = target then (a i U).2 * (b i V).2 else 0) :
    ∃ p : Copies a × Copies b, matched a b X Y target p := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hp
  obtain ⟨U, hU, hu⟩ := Finset.sum_pos_iff.mp hi
  obtain ⟨V, hV, hv⟩ := Finset.sum_pos_iff.mp hu
  by_cases he : (a i U).1 + (b i V).1 = target
  · simp only [if_pos he] at hv
    have ha : 0 < (a i U).2 := by
      by_contra hn
      have hz : (a i U).2 = 0 := by omega
      simp [hz] at hv
    have hb : 0 < (b i V).2 := by
      by_contra hn
      have hz : (b i V).2 = 0 := by omega
      simp [hz] at hv
    exact ⟨(⟨(i,U),⟨0,ha⟩⟩,⟨(i,V),⟨0,hb⟩⟩),rfl,
      Finset.mem_powerset.mp hU,Finset.mem_powerset.mp hV,he⟩
  · simp [he] at hv

theorem sum_subsets {n : Nat} (X : Finset (Fin n)) (f : Finset (Fin n) → Nat) :
    (∑ U, if U ⊆ X then f U else 0) = ∑ U ∈ X.powerset, f U := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext U
  simp

theorem matched_count (a : Table h k) (b : Table h l)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int) :
    Fintype.card {p : Copies a × Copies b // matched a b X Y target p} =
      ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        if (a i U).1 + (b i V).1 = target then (a i U).2 * (b i V).2 else 0 := by
  classical
  have hc := Lib1583Selector.copied_pair_count
    (fun s : Fin (2 ^ h) × Finset (Fin k) => (a s.1 s.2).2)
    (fun t : Fin (2 ^ h) × Finset (Fin l) => (b t.1 t.2).2)
    (fun s t => s.1 = t.1 ∧ s.2 ⊆ X ∧ t.2 ⊆ Y ∧ (a s.1 s.2).1 + (b t.1 t.2).1 = target)
  have eqc : Fintype.card {p : Copies a × Copies b // matched a b X Y target p} =
      Fintype.card {p : Copies a × Copies b // p.1.1.1 = p.2.1.1 ∧ p.1.1.2 ⊆ X ∧ p.2.1.2 ⊆ Y ∧
        (a p.1.1.1 p.1.1.2).1 + (b p.2.1.1 p.2.1.2).1 = target} := by
    apply Fintype.card_congr
    exact {
      toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [eqc]
  rw [hc]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ U, ∑ j, ∑ V, if i = j ∧ U ⊆ X ∧ V ⊆ Y ∧ (a i U).1 + (b j V).1 = target
      then (a i U).2 * (b j V).2 else 0) =
      ∑ U, if U ⊆ X then ∑ V, if V ⊆ Y then
        (if (a i U).1 + (b i V).1 = target then (a i U).2 * (b i V).2 else 0) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.sum_comm]
      by_cases hU : U ⊆ X
      · simp only [hU, true_and, if_true]
        apply Finset.sum_congr rfl
        intro V _
        rw [Finset.sum_eq_single i]
        · by_cases hV : V ⊆ Y <;> simp [hV]
        · intro j _ hji
          simp [Ne.symm hji]
        · simp
      · simp [hU]
    _ = _ := by
      rw [sum_subsets]
      apply Finset.sum_congr rfl
      intro U _
      exact sum_subsets Y _

end Lib1583Offers

namespace Lib1583Graph
open scoped BigOperators Classical

variable {h k l n : Nat} {α β : Type*}
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def deleted : Node h k l α β → Bool := Sum.elim (fun _ => true) (fun _ => false)

def leftSide : Node h k l α β → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
      (Sum.elim (fun _ => false) (fun _ => true)))))

theorem sideSep {codeL : α → Finset (Fin h)} {codeR : β → Finset (Fin h)}
    {needL : α → Finset (Fin k)} {needR : β → Finset (Fin l)}
    {x y : Node h k l α β} (he : Edge codeL codeR needL needR x y)
    (hx : deleted x = false) (hy : deleted y = false) : leftSide x = leftSide y := by
  cases he <;> simp_all [deleted, leftSide, cut, portL, portR, selL, selR, pad]

noncomputable def mark {γ : Type*} (e : γ ≃ Fin n) (b : γ → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b (e.symm i) = true)

theorem markMem {γ : Type*} (e : γ ≃ Fin n) (b : γ → Bool) (i : Fin n) :
    i ∈ mark e b ↔ b (e.symm i) = true := by simp [mark]

def readBack {γ : Type*} (e : γ ≃ Fin n) (C : Finset (Fin n)) (x : γ) : Bool :=
  decide (e x ∈ C)

theorem markBack {γ : Type*} (e : γ ≃ Fin n) (b : γ → Bool) :
    readBack e (mark e b) = b := by
  funext x
  cases hx : b x <;> simp [readBack, markMem, hx]

theorem backMark {γ : Type*} (e : γ ≃ Fin n) (C : Finset (Fin n)) :
    mark e (readBack e C) = C := by
  ext i
  simp [markMem, readBack]

theorem billBack (e : Node h k l α β ≃ Fin n) (w : Node h k l α β → Nat)
    (C : Finset (Fin n)) : C.sum (fun i => w (e.symm i)) = bill w (readBack e C) := by
  unfold bill
  rw [← Finset.sum_filter]
  simp only [readBack, decide_eq_true_eq]
  have eq : C = Finset.univ.filter (fun i => i ∈ C) := by ext; simp
  calc
    C.sum (fun i => w (e.symm i)) =
        (Finset.univ.filter (fun i => i ∈ C)).sum (fun i => w (e.symm i)) := by rw [← eq]
    _ = _ := by rw [Finset.sum_filter, ← e.sum_comp, Finset.sum_filter]; simp

noncomputable def edgeSet (e : Node h k l α β ≃ Fin n) (d : Pricing h k l α β) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun t => Edge d.codeL d.codeR d.needL d.needR (e.symm t.1) (e.symm t.2))

theorem coveredBack (e : Node h k l α β ≃ Fin n) (d : Pricing h k l α β)
    (C : Finset (Fin n)) :
    (∀ t ∈ edgeSet e d, t.1 ∈ C ∨ t.2 ∈ C) ↔
      Covers d.codeL d.codeR d.needL d.needR (readBack e C) := by
  constructor
  · intro hc x y he
    have hm : (e x, e y) ∈ edgeSet e d := by simp [edgeSet, he]
    simpa [readBack] using hc _ hm
  · intro hc t ht
    have he := (Finset.mem_filter.mp ht).2
    simpa [readBack] using hc _ _ he

def finFits (e : Node h k l α β ≃ Fin n) (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (C : Finset (Fin n)) : Prop :=
  (∀ t ∈ edgeSet e d, t.1 ∈ C ∨ t.2 ∈ C) ∧
    (∀ i, i ∈ X ↔ e (portL i) ∈ C) ∧ (∀ j, j ∈ Y ↔ e (portR j) ∈ C)

theorem fitsBack (e : Node h k l α β ≃ Fin n) (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (C : Finset (Fin n)) :
    finFits e d X Y C ↔ Fits d X Y (readBack e C) := by
  rw [finFits, Fits, coveredBack]
  constructor
  · rintro ⟨hc, hl, hr⟩
    refine ⟨hc, ?_, ?_⟩
    · intro i
      exact decide_eq_decide.mpr (hl i).symm
    · intro j
      exact decide_eq_decide.mpr (hr j).symm
  · rintro ⟨hc, hl, hr⟩
    refine ⟨hc, ?_, ?_⟩
    · intro i
      exact (decide_eq_decide.mp (hl i)).symm
    · intro j
      exact (decide_eq_decide.mp (hr j)).symm

theorem countBack (e : Node h k l α β ≃ Fin n) (d : Pricing h k l α β)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Nat) :
    Nat.card {C : Finset (Fin n) // finFits e d X Y C ∧
      C.sum (fun i => weights d.K d.L d.u d.v d.wL d.wR (e.symm i)) = target} =
      Nat.card {c : Node h k l α β → Bool // Fits d X Y c ∧ cost d c = target} := by
  classical
  apply Nat.card_congr
  apply Equiv.ofBijective (fun C : {C : Finset (Fin n) // finFits e d X Y C ∧
      C.sum (fun i => weights d.K d.L d.u d.v d.wL d.wR (e.symm i)) = target} =>
    (⟨readBack e C.val, (fitsBack e d X Y C.val).mp C.property.1,
      (billBack e _ C.val).symm.trans C.property.2⟩ :
        {c : Node h k l α β → Bool // Fits d X Y c ∧ cost d c = target}))
  constructor
  · intro C D hCD
    apply Subtype.ext
    have he := congrArg (fun c : {c : Node h k l α β → Bool // Fits d X Y c ∧ cost d c = target} =>
      mark e c.val) hCD
    simpa only [backMark] using he
  · intro c
    have hf : finFits e d X Y (mark e c.val) := by
      apply (fitsBack e d X Y _).mpr
      simpa only [markBack] using c.property.1
    have hb : (mark e c.val).sum (fun i => weights d.K d.L d.u d.v d.wL d.wR (e.symm i)) = target := by
      rw [billBack, markBack]
      exact c.property.2
    refine ⟨⟨mark e c.val, hf, hb⟩, ?_⟩
    apply Subtype.ext
    exact markBack e c.val

set_option maxHeartbeats 500000 in
theorem realizesOfTyped (d : Pricing h k l α β)
    (F N : Lib1583.Bits k → Lib1583.Bits l → Nat)
    (hlow : ∀ X Y c, Fits d X Y c → offset d + F X Y ≤ cost d c)
    (hcount : ∀ X Y,
      Nat.card {c : Node h k l α β → Bool // Fits d X Y c ∧ cost d c = offset d + F X Y} = N X Y) :
    Lib1583.Host h d.u d.v F N true := by
  classical
  let e := Fintype.equivFin (Node h k l α β)
  let ww : Node h k l α β → Nat := weights d.K d.L d.u d.v d.wL d.wR
  have dm : mark e deleted = Finset.univ.image (fun i : Fin h => e (cut i)) := by
    ext x
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [markMem, Equiv.symm_apply_apply]
    cases a <;> simp [cut, deleted]
  have dc : (mark e deleted).card = h := by
    rw [dm, Finset.card_image_of_injective]
    · simp
    · intro i j he
      exact Sum.inl.inj (e.injective he)
  refine ⟨_, offset d, edgeSet e d, (fun i => ww (e.symm i)),
    mark e deleted, mark e leftSide, ∅, ∅, (fun i => e (portL i)), (fun j => e (portR j)),
    dc.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    exact Sum.inl.inj (Sum.inr.inj (e.injective he))
  · intro i j he
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (e.injective he)))
  · intro i
    simp [markMem, portL, leftSide, deleted, ww, weights]
  · intro j
    simp [markMem, portR, leftSide, deleted, ww, weights]
  · intro t ht hD hD'
    simp only [markMem, Bool.not_eq_true] at hD hD' ⊢
    rw [sideSep (Finset.mem_filter.mp ht).2 hD hD']
  · intro _
    exact ⟨rfl, rfl⟩
  · intro X Y
    simp only [Finset.empty_subset, Finset.disjoint_empty_right, true_and]
    constructor
    · intro C hc
      have hf : finFits e d X Y C := ⟨hc.1, hc.2.1, hc.2.2⟩
      have hh := hlow X Y _ ((fitsBack e d X Y C).mp hf)
      calc
        offset d + F X Y ≤ cost d (readBack e C) := hh
        _ = C.sum (fun i => ww (e.symm i)) := (billBack e ww C).symm
    · have hc := (countBack e d X Y (offset d + F X Y)).trans (hcount X Y)
      calc
        N X Y = Nat.card {C : Finset (Fin (Fintype.card (Node h k l α β))) //
          finFits e d X Y C ∧ C.sum (fun i => ww (e.symm i)) = offset d + F X Y} := hc.symm
        _ = _ := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          apply congrArg Finset.card
          ext C
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, finFits]
          simp

end Lib1583Graph

namespace Lib1583Offers
open scoped BigOperators Classical
open Lib1583Graph
variable {h k l : Nat}

noncomputable def codeEquiv (h : Nat) : Fin (2 ^ h) ≃ Finset (Fin h) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Finset (Fin h)) = 2 ^ h)).symm

noncomputable def pricing (a : Table h k) (b : Table h l) (u : Fin k → Nat) (v : Fin l → Nat) :
    Pricing h k l (Copies a) (Copies b) :=
  fromPrices (fun x => codeEquiv h x.1.1) (fun y => codeEquiv h y.1.1)
    (fun x => x.1.2) (fun y => y.1.2) u v
    (fun x => (a x.1.1 x.1.2).1) (fun y => (b y.1.1 y.1.2).1)

theorem good_iff (a : Table h k) (b : Table h l) (u : Fin k → Nat) (v : Fin l → Nat)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int) (p : Copies a × Copies b) :
    Good (pricing a b u v) X Y target p ↔ matched a b X Y target p := by
  change (codeEquiv h p.1.1.1 = codeEquiv h p.2.1.1 ∧ _ ∧ _ ∧ _) ↔
    (p.1.1.1 = p.2.1.1 ∧ _ ∧ _ ∧ _)
  constructor
  · rintro ⟨he,hr⟩
    exact ⟨(codeEquiv h).injective he,hr⟩
  · rintro ⟨he,hr⟩
    exact ⟨congrArg (codeEquiv h) he,hr⟩

theorem target_upper (a : Table h k) (b : Table h l) (u : Fin k → Nat) (v : Fin l → Nat)
    (X : Finset (Fin k)) (Y : Finset (Fin l)) (target : Int)
    (hex : ∃ p, matched a b X Y target p) : target ≤ 2 * (pricing a b u v).B := by
  obtain ⟨p,hp⟩ := hex
  have hl := fromPrices_upperL (fun x : Copies a => codeEquiv h x.1.1)
    (fun y : Copies b => codeEquiv h y.1.1) (fun x => x.1.2) (fun y => y.1.2) u v
    (fun x => (a x.1.1 x.1.2).1) (fun y => (b y.1.1 y.1.2).1) p.1
  have hr := fromPrices_upperR (fun x : Copies a => codeEquiv h x.1.1)
    (fun y : Copies b => codeEquiv h y.1.1) (fun x => x.1.2) (fun y => y.1.2) u v
    (fun x => (a x.1.1 x.1.2).1) (fun y => (b y.1.1 y.1.2).1) p.2
  have he := hp.2.2.2
  change (a p.1.1.1 p.1.1.2).1 ≤ (pricing a b u v).B at hl
  change (b p.2.1.1 p.2.1.2).1 ≤ (pricing a b u v).B at hr
  omega

end Lib1583Offers

namespace Lib1583
open scoped BigOperators Classical
open Lib1583Graph Lib1583Offers

theorem inverse {k l h : Nat} (u : Fin k → Nat) (v : Fin l → Nat)
    (F N : Bits k → Bits l → Nat) (hN : ∀ X Y, 0 < N X Y)
    (ho : Offers h u v F N) : Host h u v F N true := by
  classical
  obtain ⟨a,b,data⟩ := ho
  let d := Lib1583Offers.pricing a b u v
  have upper (X : Bits k) (Y : Bits l) : red u v F X Y ≤ 2 * d.B := by
    apply target_upper a b u v X Y
    apply positive_witness
    rw [← (data X Y).2]
    exact hN X Y
  have lower (X : Bits k) (Y : Bits l) (p : Copies a) (q : Copies b)
      (he : d.codeL p = d.codeR q) (hX : d.needL p ⊆ X) (hY : d.needR q ⊆ Y) :
      red u v F X Y ≤ d.priceL p + d.priceR q := by
    have hi : p.1.1 = q.1.1 := (codeEquiv h).injective he
    have hp : 0 < (a p.1.1 p.1.2).2 := by have hh := p.2.isLt; omega
    have hq : 0 < (b q.1.1 q.1.2).2 := by have hh := q.2.isLt; omega
    have hh := (data X Y).1 p.1.1 p.1.2 (Finset.mem_powerset.mpr hX)
      q.1.2 (Finset.mem_powerset.mpr hY) hp (by simpa [hi] using hq)
    change red u v F X Y ≤ (a p.1.1 p.1.2).1 + (b q.1.1 q.1.2).1
    simpa [hi] using hh
  have eqGoal (X : Bits k) (Y : Bits l) :
      goal d X Y (red u v F X Y) = ((offset d + F X Y : Nat) : Int) := by
    change (offset d : Int) + ((X.sum u : Nat) : Int) + ((Y.sum v : Nat) : Int) +
      ((F X Y : Int) - ((X.sum u : Nat) : Int) - ((Y.sum v : Nat) : Int)) = _
    push_cast
    ring
  apply realizesOfTyped d F N
  · intro X Y c hc
    have hh := all_lower d X Y (red u v F X Y) (upper X Y) (lower X Y) c hc
    rw [eqGoal] at hh
    exact_mod_cast hh
  · intro X Y
    have hc := exact_count d X Y (red u v F X Y) (upper X Y) (lower X Y)
    rw [eqGoal] at hc
    have hcast : Nat.card {c : Node h k l (Copies a) (Copies b) → Bool //
        Fits d X Y c ∧ cost d c = offset d + F X Y} =
        Nat.card {c : Node h k l (Copies a) (Copies b) → Bool //
          Fits d X Y c ∧ (cost d c : Int) = ((offset d + F X Y : Nat) : Int)} := by
      apply Nat.card_congr
      exact {
        toFun := fun c => ⟨c.1,c.2.1,by exact_mod_cast c.2.2⟩
        invFun := fun c => ⟨c.1,c.2.1,by exact_mod_cast c.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [hcast, hc]
    have hgood : Nat.card {p : Copies a × Copies b // Good d X Y (red u v F X Y) p} =
        Nat.card {p : Copies a × Copies b // matched a b X Y (red u v F X Y) p} := by
      apply Nat.card_congr
      exact {
        toFun := fun p => ⟨p.1,(good_iff a b u v X Y _ p.1).mp p.2⟩
        invFun := fun p => ⟨p.1,(good_iff a b u v X Y _ p.1).mpr p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [hgood, Nat.card_eq_fintype_card, matched_count]
    exact (data X Y).2.symm

end Lib1583

namespace Lib1583

theorem forget_clean {k l h : Nat} {u : Fin k → Nat} {v : Fin l → Nat}
    {F N : Bits k → Bits l → Nat} (hh : Host h u v F N true) : Host h u v F N false := by
  obtain ⟨n, c, G, w, D, A, I, O, p, q, hd, hp, hq, hpl, hqr, hcut, _, hanswer⟩ := hh
  refine ⟨n, c, G, w, D, A, I, O, p, q, hd, hp, hq, hpl, hqr, hcut, ?_, hanswer⟩
  intro he
  cases he

theorem characterization {k l h : Nat} (u : Fin k → Nat) (v : Fin l → Nat)
    (F N : Bits k → Bits l → Nat) (hN : ∀ X Y, 0 < N X Y) :
    (Host h u v F N false ↔ Offers h u v F N) ∧
      (Offers h u v F N → Host h u v F N true) := by
  refine ⟨⟨forward u v F N hN, ?_⟩, inverse u v F N hN⟩
  intro ho
  exact forget_clean (inverse u v F N hN ho)

end Lib1583

end PEqualNP.Outside.L_lib_1583_aux

open PEqualNP.Outside.L_lib_1583_aux

theorem PEqualNP.Outside.L_lib_1583 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (k l h : Nat) (u : Fin k → Nat) (v : Fin l → Nat)
    (F N : Finset (Fin k) → Finset (Fin l) → Nat), (∀ X Y, 0 < N X Y) →
  let red := fun (X : Finset (Fin k)) (Y : Finset (Fin l)) =>
    (F X Y : Int) - ((X.sum u : Nat) : Int) - ((Y.sum v : Nat) : Int)
  let host := fun (clean : Bool) =>
    ∃ (n c : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (D A I O : Finset (Fin n))
      (p : Fin k → Fin n) (q : Fin l → Fin n),
      D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = u i) ∧
      (∀ j, q j ∉ A ∧ q j ∉ D ∧ w (q j) = v j) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
      (clean = true → I = ∅ ∧ O = ∅) ∧
      ∀ X Y,
        let fits := fun (C : Finset (Fin n)) => I ⊆ C ∧ Disjoint C O ∧
          (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
        (∀ C, fits C → c + F X Y ≤ C.sum w) ∧
        N X Y = (Finset.univ.filter (fun C => fits C ∧ C.sum w = c + F X Y)).card
  let offers := ∃ (a : Fin (2 ^ h) → Finset (Fin k) → Int × Nat)
    (b : Fin (2 ^ h) → Finset (Fin l) → Int × Nat),
    ∀ X Y,
      (∀ i, ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset,
        0 < (a i U).2 → 0 < (b i V).2 → red X Y ≤ (a i U).1 + (b i V).1) ∧
      N X Y = ∑ i, ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset,
        if (a i U).1 + (b i V).1 = red X Y then (a i U).2 * (b i V).2 else 0
  (host false ↔ offers) ∧ (offers → host true)
) := by
  intro k l h u v F N hN
  dsimp only
  have hall := Lib1583.characterization (h := h) u v F N hN
  dsimp only [Lib1583.Host, Lib1583.Offers, Lib1583.red, Lib1583.Bits] at hall
  have hfilter (α : Type) (p : α → Prop) (d : DecidablePred p) (s : Finset α) :
      @Finset.filter α p d s =
        @Finset.filter α p (fun x => Classical.propDecidable (p x)) s := by
    exact congrArg (fun e => @Finset.filter α p e s) (Subsingleton.elim _ _)
  simp only [hfilter] at hall
  convert hall using 1 <;> congr! <;> try simp only [decide_eq_decide]
  all_goals
    funext x y
    split_ifs with hp <;> simp only [hp, ite_true, ite_false]
