import Mathlib

namespace PEqualNP.Outside.L_lib_2550

open Finset
open scoped BigOperators

private def dot {E : Type} [Fintype E] (f : E → Bool) (w : E → Int) : Int :=
  ∑ e, if f e then w e else 0

private def tension {E V : Type} (s t : E → V) (q : V → Int) (e : E) : Int :=
  q (t e) - q (s e)

private inductive Walk {E V : Type} (s t : E → V) : V → V → List E → Prop
  | nil (v) : Walk s t v v []
  | cons (e) {v es} : Walk s t (t e) v es → Walk s t (s e) v (e :: es)

private theorem walk_append {E V : Type} {s t : E → V} {u v z : V} {a b : List E}
    (ha : Walk s t u v a) (hb : Walk s t v z b) : Walk s t u z (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons e _ ih => exact .cons e (ih hb)

private theorem walk_split {E V : Type} {s t : E → V} {u v : V} {a b : List E}
    (h : Walk s t u v (a ++ b)) : ∃ z, Walk s t u z a ∧ Walk s t z v b := by
  induction a generalizing u with
  | nil => exact ⟨u, .nil u, h⟩
  | cons e a ih =>
    cases h with
    | cons _ h =>
      obtain ⟨z, ha, hb⟩ := ih h
      exact ⟨z, .cons e ha, hb⟩

private theorem walk_sum {E V : Type} {s t : E → V} {u v : V} {a : List E}
    (h : Walk s t u v a) (q : V → Int) :
    (a.map (tension s t q)).sum = q v - q u := by
  induction h with
  | nil => simp
  | cons e _ ih => simp only [List.map_cons, List.sum_cons, ih, tension]; omega

private theorem repeat_split {E : Type} {l : List E} (h : ¬l.Nodup) :
    ∃ a b c e, l = a ++ e :: b ++ e :: c := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    by_cases he : e ∈ l
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem he
      exact ⟨[], b, c, e, rfl⟩
    · obtain ⟨a, b, c, x, rfl⟩ := ih (fun hn => h (List.nodup_cons.mpr ⟨he, hn⟩))
      exact ⟨e :: a, b, c, x, rfl⟩

private theorem remove_loop {E V : Type} {s t : E → V} {u v : V} {l : List E}
    (h : Walk s t u v l) (hn : ¬l.Nodup) (w : E → Int) :
    ∃ a b : List E, ∃ z, Walk s t u v a ∧ Walk s t z z b ∧
      a.length < l.length ∧ b.length < l.length ∧
      (l.map w).sum = (a.map w).sum + (b.map w).sum := by
  obtain ⟨a, b, c, e, rfl⟩ := repeat_split hn
  have h' : Walk s t u v (a ++ (e :: b) ++ (e :: c)) := by simpa using h
  obtain ⟨z, ha, ht⟩ := walk_split (a := a) (b := (e :: b) ++ (e :: c)) (by simpa using h')
  obtain ⟨z', hb, hc⟩ := walk_split ht
  have hz : z = s e := by cases hb; rfl
  have hz' : z' = s e := by cases hc; rfl
  subst z
  subst z'
  refine ⟨a ++ e :: c, e :: b, s e, walk_append ha hc, hb, ?_, ?_, ?_⟩
  · simp
  · simp; omega
  · simp; omega

private theorem walk_bounds {E V : Type} [Fintype E] {s t : E → V} (w : E → Int)
    (hc : ∀ z l, Walk s t z z l → l.Nodup → 0 ≤ (l.map w).sum) :
    ∀ l u v, Walk s t u v l →
      (-(∑ e, |w e|) ≤ (l.map w).sum) ∧ (u = v → 0 ≤ (l.map w).sum) := by
  classical
  intro l
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    intro u v hw
    by_cases hn : l.Nodup
    · constructor
      · rw [← List.sum_toFinset _ hn]
        calc
          -(∑ e, |w e|) ≤ -(∑ e ∈ l.toFinset, |w e|) :=
            neg_le_neg (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => abs_nonneg (w e)))
          _ ≤ ∑ e ∈ l.toFinset, w e := by
            rw [← sum_neg_distrib]
            exact sum_le_sum fun e _ => neg_abs_le (w e)
      · rintro rfl
        exact hc u l hw hn
    · obtain ⟨a, b, z, ha, hb, hla, hlb, heq⟩ := remove_loop hw hn w
      obtain ⟨h₁, h₂⟩ := ih a hla u v ha
      have h₃ := (ih b hlb z z hb).2 rfl
      rw [heq]
      exact ⟨by omega, fun h => by have := h₂ h; omega⟩

private theorem potentials {E V : Type} [Fintype E] {s t : E → V} (w : E → Int)
    (hc : ∀ z l, Walk s t z z l → l.Nodup → 0 ≤ (l.map w).sum) :
    ∃ q : V → Int, ∀ e, tension s t q e ≤ w e := by
  let P (v : V) (d : Int) := ∃ u l, Walk s t u v l ∧ (l.map w).sum = d
  have hm (v : V) : ∃ d, P v d ∧ ∀ d', P v d' → d ≤ d' := by
    refine Int.exists_least_of_bdd (P := P v) ?_ ⟨0, v, [], .nil v, rfl⟩
    refine ⟨-(∑ e, |w e|), ?_⟩
    rintro d ⟨u, l, hw, rfl⟩
    exact (walk_bounds w hc l u v hw).1
  choose q hq hmin using hm
  refine ⟨q, fun e => ?_⟩
  obtain ⟨u, l, hl, hd⟩ := hq (s e)
  have h := hmin (t e) (q (s e) + w e)
    ⟨u, l ++ [e], walk_append hl (.cons e (.nil _)), by simp [hd]⟩
  unfold tension
  omega

private def flip {E : Type} (f : E → Bool) (D : Finset E) [DecidableEq E] (e : E) : Bool :=
  if e ∈ D then !f e else f e

private def signed {E : Type} (f : E → Bool) (w : E → Int) (e : E) : Int :=
  if f e then -w e else w e

private theorem dot_flip {E : Type} [Fintype E] [DecidableEq E] (f : E → Bool)
    (D : Finset E) (w : E → Int) :
    dot (flip f D) w - dot f w = ∑ e ∈ D, signed f w e := by
  have hD : univ.filter (fun e => e ∈ D) = D := by ext; simp
  rw [dot, dot, ← sum_sub_distrib, ← hD, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ D <;> cases hf : f e <;> simp [flip, signed, he, hf]

private def resSrc {E V : Type} (f : E → Bool) (s t : E → V) (e : E) : V :=
  if f e then t e else s e

private theorem residual_tension {E V : Type} (f : E → Bool) (s t : E → V) (q : V → Int) :
    tension (resSrc f s t) (resSrc f t s) q = signed f (tension s t q) := by
  funext e
  cases he : f e <;> simp [tension, resSrc, signed, he]

private theorem optimum_potential {E V : Type} [Fintype E] (s t : E → V) (w : E → Int)
    (f : E → Bool) (h : ∀ g : E → Bool,
      (∀ q, dot g (tension s t q) = dot f (tension s t q)) → dot f w ≤ dot g w) :
    ∃ q : V → Int, ∀ e,
      (f e = true → w e ≤ tension s t q e) ∧ (f e = false → tension s t q e ≤ w e) := by
  classical
  have hc : ∀ z l, Walk (resSrc f s t) (resSrc f t s) z z l → l.Nodup →
      0 ≤ (l.map (signed f w)).sum := by
    intro z l hl hn
    have hb (q : V → Int) : dot (flip f l.toFinset) (tension s t q) = dot f (tension s t q) := by
      have he := dot_flip f l.toFinset (tension s t q)
      rw [← residual_tension, List.sum_toFinset _ hn, walk_sum hl, sub_self] at he
      omega
    have he := dot_flip f l.toFinset w
    rw [List.sum_toFinset _ hn] at he
    have hm := h _ hb
    change dot (flip f l.toFinset) w - dot f w = (l.map (signed f w)).sum at he
    omega
  obtain ⟨q, hq⟩ := potentials (signed f w) hc
  refine ⟨q, fun e => ?_⟩
  have he := hq e
  rw [residual_tension] at he
  constructor <;> intro hf <;> simp [signed, hf] at he ⊢ <;> omega

private theorem reduced_min {E : Type} [Fintype E] {w d : E → Int} {f : E → Bool}
    (h : ∀ e, (f e = true → w e ≤ d e) ∧ (f e = false → d e ≤ w e))
    (g : E → Bool) : dot f w - dot f d ≤ dot g w - dot g d := by
  simp only [dot, ← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  obtain ⟨h₁, h₂⟩ := h e
  cases hf : f e <;> cases hg : g e <;> simp [hf, hg] at * <;> omega

section Trees

variable {X : Type} [DecidableEq X]

private def Lam (C : Finset (Finset X)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

private def forest [Fintype X] (C : Finset (Finset X)) : Finset (Finset X) :=
  (C ∪ univ.image (fun i : X => ({i} : Finset X))).erase ∅

private theorem forest_nonempty [Fintype X] {C : Finset (Finset X)} {A : Finset X}
    (ha : A ∈ forest C) : A.Nonempty := by
  exact nonempty_iff_ne_empty.mpr (ne_of_mem_erase ha)

private theorem forest_leaf [Fintype X] (C : Finset (Finset X)) (i : X) :
    ({i} : Finset X) ∈ forest C := by simp [forest]

private theorem forest_mem [Fintype X] {C : Finset (Finset X)} {A : Finset X}
    (ha : A ∈ C) (hn : A.Nonempty) : A ∈ forest C := by
  exact mem_erase.mpr ⟨hn.ne_empty, mem_union_left _ ha⟩

private theorem leaf_lam (i : X) (A : Finset X) : {i} ⊆ A ∨ Disjoint ({i} : Finset X) A := by
  by_cases h : i ∈ A <;> simp [h]

private theorem forest_lam [Fintype X] {C : Finset (Finset X)} (h : Lam C) : Lam (forest C) := by
  intro A ha B hb
  simp only [forest, mem_erase, mem_union, mem_image, mem_univ, true_and] at ha hb
  rcases ha.2 with ha | ⟨i, rfl⟩
  · rcases hb.2 with hb | ⟨i, rfl⟩
    · exact h A ha B hb
    · rcases leaf_lam i A with hs | hd
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hd.symm)
  · rcases leaf_lam i B with hs | hd
    · exact Or.inl hs
    · exact Or.inr (Or.inr hd)

private def above (F : Finset (Finset X)) (A : Finset X) := F.filter (A ⊆ ·)

private def strictAbove (F : Finset (Finset X)) (A : Finset X) := (above F A).erase A

private theorem mem_strictAbove {F : Finset (Finset X)} {A B : Finset X} :
    B ∈ strictAbove F A ↔ B ≠ A ∧ B ∈ F ∧ A ⊆ B := by
  simp [strictAbove, above]

private noncomputable def parent (F : Finset (Finset X)) (A : Finset X) : Option (Finset X) :=
  if h : A ∈ F ∧ (strictAbove F A).Nonempty then
    some (Classical.choose (exists_min_image (strictAbove F A) card h.2)) else none

private def tip (F : Finset (Finset X)) (A : Finset X) : Option (Finset X) :=
  if A ∈ F then some A else none

private theorem parent_out {F : Finset (Finset X)} {A : Finset X} (ha : A ∉ F) :
    parent F A = none := by simp [parent, ha]

private theorem above_parent {F : Finset (Finset X)} {A : Finset X}
    (hF : Lam F) (ha : A ∈ F) (hn : A.Nonempty) :
    (parent F A = none ∧ above F A = {A}) ∨
      ∃ B ∈ F, parent F A = some B ∧ A ⊆ B ∧ B ≠ A ∧
        above F A = insert A (above F B) := by
  classical
  have hAa : A ∈ above F A := mem_filter.mpr ⟨ha, Subset.rfl⟩
  by_cases hs : (strictAbove F A).Nonempty
  · let h : A ∈ F ∧ (strictAbove F A).Nonempty := ⟨ha, hs⟩
    let B := Classical.choose (exists_min_image (strictAbove F A) card hs)
    have hB := Classical.choose_spec (exists_min_image (strictAbove F A) card hs)
    change B ∈ strictAbove F A ∧ _ at hB
    obtain ⟨hne, hb, hab⟩ := mem_strictAbove.mp hB.1
    refine Or.inr ⟨B, hb, by simp only [parent, dif_pos h]; rfl, hab, hne, ?_⟩
    ext D
    simp only [above, mem_filter, mem_insert]
    constructor
    · rintro ⟨hd, had⟩
      by_cases hda : D = A
      · exact Or.inl hda
      refine Or.inr ⟨hd, ?_⟩
      rcases hF B hb D hd with hbd | hdb | hdis
      · exact hbd
      · have hle := hB.2 D (mem_strictAbove.mpr ⟨hda, hd, had⟩)
        exact (eq_of_subset_of_card_le hdb hle).ge
      · obtain ⟨i, hi⟩ := hn
        exact False.elim ((disjoint_left.mp hdis) (hab hi) (had hi))
    · rintro (rfl | ⟨hd, hbd⟩)
      · exact ⟨ha, Subset.rfl⟩
      · exact ⟨hd, hab.trans hbd⟩
  · refine Or.inl ⟨by simp [parent, hs], ?_⟩
    ext D
    rw [mem_singleton]
    refine ⟨fun hd => ?_, fun he => he.symm ▸ hAa⟩
    by_contra hda
    exact hs ⟨D, mem_erase.mpr ⟨hda, hd⟩⟩

private theorem tree_telescope (F : Finset (Finset X)) (hF : Lam F)
    (hn : ∀ A ∈ F, Finset.Nonempty A) (q : Option (Finset X) → Int) (A : Finset X)
    (ha : A ∈ F) :
    ∑ B ∈ above F A, (q (some B) - q (parent F B)) = q (some A) - q none := by
  classical
  induction A using (measure (fun A => (above F A).card)).wf.induction with
  | h A ih =>
    rcases above_parent hF ha (hn A ha) with ⟨hp, hu⟩ | ⟨B, hb, hp, hsub, hne, hu⟩
    · rw [hu, sum_singleton, hp]
    · have hout : A ∉ above F B := by
        intro hm
        exact hne (Subset.antisymm (mem_filter.mp hm).2 hsub)
      have hlt : (above F B).card < (above F A).card := by rw [hu, card_insert_of_notMem hout]; omega
      rw [hu, sum_insert hout, hp, ih B hlt hb]
      omega

private def cut (A : Finset X) : Option (Finset X) → Int
  | none => 0
  | some B => if B ⊆ A then 1 else 0

private theorem cut_step {F : Finset (Finset X)} (hF : Lam F)
    (hn : ∀ B ∈ F, Finset.Nonempty B) {A B : Finset X} (ha : A ∈ F) :
    cut A (tip F B) - cut A (parent F B) = if B = A then 1 else 0 := by
  classical
  by_cases hb : B ∈ F
  · have ht : tip F B = some B := by simp [tip, hb]
    rcases above_parent hF hb (hn B hb) with ⟨hp, hu⟩ | ⟨D, hd, hp, hbd, hne, hu⟩
    · have hs : B ⊆ A ↔ B = A := by
        refine ⟨fun hs => ?_, fun he => he ▸ Subset.rfl⟩
        have hm : A ∈ above F B := mem_filter.mpr ⟨ha, hs⟩
        rw [hu, mem_singleton] at hm
        exact hm.symm
      simp [hp, ht, cut, hs]
    · rw [hp, ht]
      by_cases he : B = A
      · subst B
        have hns : ¬ D ⊆ A := fun hh => hne (Subset.antisymm hh hbd)
        simp [cut, hns]
      · have hs : B ⊆ A ↔ D ⊆ A := by
          refine ⟨fun hs => ?_, hbd.trans⟩
          have hm : A ∈ above F B := mem_filter.mpr ⟨ha, hs⟩
          rw [hu, mem_insert] at hm
          exact (mem_filter.mp (hm.resolve_left (Ne.symm he))).2
        simp [cut, hs, he]
  · have he : B ≠ A := fun h => hb (h.symm ▸ ha)
    simp [tip, hb, parent_out hb, cut, he]

end Trees

section Slots

variable {X : Type} [Fintype X] [DecidableEq X]

private abbrev Slot (X : Type) := Σ A : Finset X, Fin A.card

private def count (S A : Finset X) : Nat := (S ∩ A).card

private def chooseSlots (S : Finset X) (e : Slot X) : Bool := decide (e.2.val < count S e.1)

private def used (f : Slot X → Bool) (A : Finset X) : Nat :=
  (univ.filter (fun j : Fin A.card => f ⟨A, j⟩ = true)).card

private def bits (f : X → Bool) : Finset X := univ.filter (fun i => f i = true)

private def chooseBits (S : Finset X) (i : X) : Bool := decide (i ∈ S)

private theorem dot_bits (f : X → Bool) (q : X → Int) : dot f q = ∑ i ∈ bits f, q i := by
  simp [dot, bits, sum_filter]

private theorem bits_choose (S : Finset X) : bits (chooseBits S) = S := by
  ext i
  simp [bits, chooseBits]

private theorem count_le (S A : Finset X) : count S A ≤ A.card := card_le_card inter_subset_right

private theorem sum_initial {m c : Nat} (hc : c ≤ m) (d : Nat → Int) :
    (∑ j : Fin m, if j.val < c then d j.val else 0) = ∑ j ∈ range c, d j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < c then d j else 0), ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

private theorem used_choose (S A : Finset X) : used (chooseSlots S) A = count S A := by
  have h := sum_initial (count_le S A) (fun _ => (1 : Int))
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_range] at h
  exact_mod_cast (show (used (chooseSlots S) A : Int) = (count S A : Int) by
    simpa [used, chooseSlots] using h)

private theorem dot_by_count (f : Slot X → Bool) (d : Finset X → Int) :
    dot f (fun e => d e.1) = ∑ A, (used f A : Int) * d A := by
  rw [dot, Fintype.sum_sigma]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter]
  change (∑ _j ∈ univ.filter (fun j : Fin A.card => f ⟨A, j⟩ = true), d A) = _
  rw [sum_const, nsmul_eq_mul]
  rfl

private theorem side_pair (C : Finset (Finset X)) (hC : Lam C) (S : Finset X)
    (q : Option (Finset X) → Int) :
    dot (chooseSlots S) (fun e => q (tip (forest C) e.1) - q (parent (forest C) e.1)) =
      ∑ i ∈ S, (q (some {i}) - q none) := by
  classical
  let F := forest C
  change dot (chooseSlots S) (fun e => q (tip F e.1) - q (parent F e.1)) = _
  rw [dot_by_count _ (fun A => q (tip F A) - q (parent F A))]
  simp only [used_choose]
  have hc (A : Finset X) : count S A = (S.filter (· ∈ A)).card := by
    rw [filter_mem_eq_inter, count]
  simp_rw [hc, ← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← tree_telescope F (forest_lam hC) (fun _ => forest_nonempty) q {i} (forest_leaf C i)]
  rw [above, sum_filter]
  have hfilter : univ.filter (· ∈ F) = F := by ext A; simp
  calc
    _ = ∑ A, if A ∈ F then (if {i} ⊆ A then q (some A) - q (parent F A) else 0) else 0 := by
      apply sum_congr rfl
      intro A _
      by_cases hA : A ∈ F <;> by_cases hi : i ∈ A <;> simp [tip, hA, hi, parent_out]
    _ = _ := by rw [← sum_filter, hfilter]

private theorem cut_slot (C : Finset (Finset X)) (hC : Lam C) {A : Finset X}
    (ha : A ∈ forest C) (f : Slot X → Bool) :
    dot f (fun e => cut A (tip (forest C) e.1) - cut A (parent (forest C) e.1)) = used f A := by
  classical
  rw [dot_by_count _ (fun B => cut A (tip (forest C) B) - cut A (parent (forest C) B))]
  simp_rw [cut_step (forest_lam hC) (fun _ => forest_nonempty) ha, mul_ite, mul_one, mul_zero]
  simp

private def delta (C : Finset (Finset X)) (g : Finset X → Nat → Int) (A : Finset X) (j : Nat) :=
  if A ∈ C ∧ A.Nonempty then g A (j+1) - g A j else 0

private def value (C : Finset (Finset X)) (g : Finset X → Nat → Int) (S : Finset X) :=
  ∑ A ∈ C, (g A (count S A) - g A 0)

private def Convex (C : Finset (Finset X)) (g : Finset X → Nat → Int) : Prop :=
  ∀ A ∈ C, ∀ j : Nat, j+2 ≤ A.card →
    g A (j+1) - g A j ≤ g A (j+2) - g A (j+1)

private theorem sum_delta (g : Nat → Int) (m : Nat) :
    ∑ j ∈ range m, (g (j+1) - g j) = g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; omega

private theorem slot_value (C : Finset (Finset X)) (g : Finset X → Nat → Int) (S : Finset X) :
    dot (chooseSlots S) (fun e => delta C g e.1 e.2.val) = value C g S := by
  classical
  rw [dot, Fintype.sum_sigma]
  calc
    _ = ∑ A, if A ∈ C then g A (count S A) - g A 0 else 0 := by
      apply sum_congr rfl
      intro A _
      simp only [chooseSlots, decide_eq_true_eq]
      rw [sum_initial (count_le S A)]
      by_cases ha : A ∈ C
      · by_cases hn : A.Nonempty
        · simpa [delta, ha, hn] using sum_delta (g A) (count S A)
        · have he := not_nonempty_iff_eq_empty.mp hn
          subst A
          simp [count]
      · simp [delta, ha]
    _ = _ := by rw [← sum_filter]; simp [value]

private theorem delta_mono {C : Finset (Finset X)} {g : Finset X → Nat → Int}
    (h : Convex C g) (A : Finset X) {a b : Nat} (hab : a ≤ b) (hb : b < A.card) :
    delta C g A a ≤ delta C g A b := by
  by_cases ha : A ∈ C ∧ A.Nonempty
  · simp only [delta, if_pos ha]
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih => exact (ih (by omega)).trans (h A ha.1 b (by omega))
  · simp [delta, ha]

private theorem prefix_opt (C : Finset (Finset X)) (g : Finset X → Nat → Int)
    (h : Convex C g) (S : Finset X) (f : Slot X → Bool)
    (hf : ∀ A ∈ forest C, used f A = count S A) :
    dot (chooseSlots S) (fun e => delta C g e.1 e.2.val) ≤
      dot f (fun e => delta C g e.1 e.2.val) := by
  classical
  let b (A : Finset X) := delta C g A (count S A - 1)
  have heq : dot (chooseSlots S) (fun e => b e.1) = dot f (fun e => b e.1) := by
    simp only [dot_by_count, used_choose]
    apply sum_congr rfl
    intro A _
    by_cases hA : A ∈ C ∧ A.Nonempty
    · rw [hf A (forest_mem hA.1 hA.2)]
    · simp [b, delta, hA]
  have hm := reduced_min (w := fun e : Slot X => delta C g e.1 e.2.val)
    (d := fun e => b e.1) (f := chooseSlots S) (g := f) (by
      rintro ⟨A, j⟩
      constructor
      · simp only [chooseSlots, decide_eq_true_eq]
        intro hj
        have hc := count_le S A
        exact delta_mono h A (by omega) (by have := j.isLt; omega)
      · simp only [chooseSlots, decide_eq_false_iff_not]
        intro hj
        exact delta_mono h A (by omega) j.isLt)
  omega

end Slots

section Network

variable {X : Type} [Fintype X] [DecidableEq X]

private abbrev Edge (X : Type) := Slot X ⊕ (Slot X ⊕ X)
private abbrev Vertex (X : Type) := Option (Finset X) ⊕ Option (Finset X)

private def merge {Y : Type} (l r : Slot X → Y) (b : X → Y) : Edge X → Y :=
  Sum.elim l (Sum.elim r b)

private theorem dot_merge (l r : Slot X → Bool) (b : X → Bool)
    (u v : Slot X → Int) (w : X → Int) :
    dot (merge l r b) (merge u v w) = dot l u + dot r v + dot b w := by
  rw [dot, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change dot l u + (dot r v + dot b w) = _
  exact (add_assoc _ _ _).symm

private theorem dot_neg {E : Type} [Fintype E] (f : E → Bool) (d : E → Int) :
    dot f (fun e => -d e) = -dot f d := by
  simp only [dot, ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  cases f e <;> simp

private noncomputable def shell (C : Finset (Finset X)) (q : Option (Finset X) → Int) (e : Slot X) : Int :=
  q (tip (forest C) e.1) - q (parent (forest C) e.1)

private def bridge (q : Vertex X → Int) (i : X) := q (.inr (some {i})) - q (.inl (some {i}))

private noncomputable def source (L R : Finset (Finset X)) : Edge X → Vertex X :=
  merge (fun e => .inl (parent (forest L) e.1)) (fun e => .inr (tip (forest R) e.1))
    (fun i => .inl (some {i}))

private noncomputable def target (L R : Finset (Finset X)) : Edge X → Vertex X :=
  merge (fun e => .inl (tip (forest L) e.1)) (fun e => .inr (parent (forest R) e.1))
    (fun i => .inr (some {i}))

private theorem tension_split (L R : Finset (Finset X)) (q : Vertex X → Int) :
    tension (source L R) (target L R) q =
      merge (shell L (q ∘ Sum.inl)) (fun e => -shell R (q ∘ Sum.inr) e) (bridge q) := by
  funext e
  rcases e with e | e | i <;> simp [tension, source, target, shell, bridge, merge]

private def flow (S : Finset X) : Edge X → Bool :=
  merge (chooseSlots S) (chooseSlots S) (chooseBits S)

private def cost (L R : Finset (Finset X)) (g h : Finset X → Nat → Int) : Edge X → Int :=
  merge (fun e => delta L g e.1 e.2.val) (fun e => delta R h e.1 e.2.val) (fun _ => 0)

private theorem flow_cost (L R : Finset (Finset X)) (g h : Finset X → Nat → Int) (S : Finset X) :
    dot (flow S) (cost L R g h) = value L g S + value R h S := by
  rw [flow, cost, dot_merge, slot_value, slot_value]
  simp [dot]

private theorem flow_balance (L R : Finset (Finset X)) (hL : Lam L) (hR : Lam R)
    (S : Finset X) (q : Vertex X → Int) :
    dot (flow S) (tension (source L R) (target L R) q) =
      (S.card : Int) * (q (.inr none) - q (.inl none)) := by
  rw [flow, tension_split, dot_merge, dot_neg, dot_bits (chooseBits S), bits_choose]
  rw [show dot (chooseSlots S) (shell L (q ∘ Sum.inl)) =
    ∑ i ∈ S, (q (.inl (some {i})) - q (.inl none)) from side_pair L hL S _,
    show dot (chooseSlots S) (shell R (q ∘ Sum.inr)) =
    ∑ i ∈ S, (q (.inr (some {i})) - q (.inr none)) from side_pair R hR S _]
  rw [← sub_eq_add_neg, ← sum_sub_distrib, ← sum_add_distrib]
  have he (i : X) : (q (.inl (some {i})) - q (.inl none)) -
      (q (.inr (some {i})) - q (.inr none)) + bridge q i = q (.inr none) - q (.inl none) := by
    unfold bridge
    omega
  simp only [he, sum_const, nsmul_eq_mul]

private theorem decode (L R : Finset (Finset X)) (hL : Lam L) (hR : Lam R)
    (S : Finset X) (l r : Slot X → Bool) (b : X → Bool)
    (hb : ∀ q, dot (merge l r b) (tension (source L R) (target L R) q) =
      dot (flow S) (tension (source L R) (target L R) q)) :
    (bits b).card = S.card ∧ (∀ A ∈ forest L, used l A = count (bits b) A) ∧
      (∀ A ∈ forest R, used r A = count (bits b) A) := by
  have hz (f : Slot X → Bool) (C : Finset (Finset X)) : dot f (shell C (fun _ => 0)) = 0 := by
    simp [dot, shell]
  have hz' (f : Slot X → Bool) (C : Finset (Finset X)) : dot f (shell C (fun _ => 1)) = 0 := by
    simp [dot, shell]
  refine ⟨?_, ?_, ?_⟩
  · have he := hb (Sum.elim (fun _ => 0) (fun _ => 1))
    rw [flow_balance L R hL hR, tension_split, dot_merge, dot_neg, dot_bits b] at he
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, hz, hz', neg_zero, zero_add,
      bridge, sub_zero, sum_const, nsmul_eq_mul, mul_one] at he
    exact_mod_cast he
  · intro A ha
    let q : Vertex X → Int := Sum.elim (cut A) (fun _ => 0)
    have he := hb q
    rw [flow_balance L R hL hR, tension_split, dot_merge, dot_neg, dot_bits b] at he
    have hf : (q ∘ Sum.inl) = cut A := rfl
    have hg : (q ∘ Sum.inr) = fun _ => 0 := rfl
    have hbridge (i : X) : bridge q i = -(if i ∈ A then 1 else 0) := by simp [bridge, q, cut]
    rw [hf, hg, hz, show dot l (shell L (cut A)) = (used l A : Int) from cut_slot L hL ha l] at he
    have hsum : (∑ i ∈ bits b, (if i ∈ A then (1 : Int) else 0)) = count (bits b) A := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    simp only [hbridge, sum_neg_distrib, hsum, neg_zero, add_zero] at he
    change (used l A : Int) + -↑(count (bits b) A) = (S.card : Int) * (0 - 0) at he
    omega
  · intro A ha
    let q : Vertex X → Int := Sum.elim (fun _ => 0) (cut A)
    have he := hb q
    rw [flow_balance L R hL hR, tension_split, dot_merge, dot_neg, dot_bits b] at he
    have hf : (q ∘ Sum.inl) = fun _ => 0 := rfl
    have hg : (q ∘ Sum.inr) = cut A := rfl
    have hbridge (i : X) : bridge q i = if i ∈ A then 1 else 0 := by simp [bridge, q, cut]
    rw [hf, hg, hz, show dot r (shell R (cut A)) = (used r A : Int) from cut_slot R hR ha r] at he
    have hsum : (∑ i ∈ bits b, (if i ∈ A then (1 : Int) else 0)) = count (bits b) A := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    simp only [hbridge, hsum, zero_add] at he
    change -(used r A : Int) + ↑(count (bits b) A) = (S.card : Int) * (0 - 0) at he
    omega

private theorem flow_optimum (L R : Finset (Finset X)) (g h : Finset X → Nat → Int)
    (hL : Lam L) (hR : Lam R) (cg : Convex L g) (ch : Convex R h) (S : Finset X)
    (hS : ∀ T : Finset X, T.card = S.card → value L g S + value R h S ≤ value L g T + value R h T)
    (f : Edge X → Bool) (hf : ∀ q, dot f (tension (source L R) (target L R) q) =
      dot (flow S) (tension (source L R) (target L R) q)) :
    dot (flow S) (cost L R g h) ≤ dot f (cost L R g h) := by
  let l : Slot X → Bool := f ∘ Sum.inl
  let r : Slot X → Bool := f ∘ Sum.inr ∘ Sum.inl
  let b : X → Bool := f ∘ Sum.inr ∘ Sum.inr
  have he : merge l r b = f := by funext e; rcases e with e | e | i <;> rfl
  rw [← he] at hf ⊢
  obtain ⟨hk, hl, hr⟩ := decode L R hL hR S l r b hf
  have hleft := prefix_opt L g cg (bits b) l hl
  have hright := prefix_opt R h ch (bits b) r hr
  rw [slot_value] at hleft hright
  rw [flow_cost, cost, dot_merge]
  have hz : dot b (fun _ => 0) = 0 := by simp [dot]
  have hm := hS (bits b) hk
  omega

private theorem flow_prices (L R : Finset (Finset X)) (g h : Finset X → Nat → Int)
    (hL : Lam L) (hR : Lam R) (cg : Convex L g) (ch : Convex R h) (S : Finset X)
    (hS : ∀ T : Finset X, T.card = S.card → value L g S + value R h S ≤ value L g T + value R h T) :
    ∃ p : X → Int, ∀ T : Finset X, T.card = S.card →
      value L g S + (∑ i ∈ S, p i) ≤ value L g T + (∑ i ∈ T, p i) ∧
      value R h S - (∑ i ∈ S, p i) ≤ value R h T - (∑ i ∈ T, p i) := by
  obtain ⟨q, hq⟩ := optimum_potential (source L R) (target L R) (cost L R g h) (flow S)
    (flow_optimum L R g h hL hR cg ch S hS)
  rw [tension_split] at hq
  let u (i : X) := q (.inl (some {i}))
  let v (i : X) := q (.inr (some {i}))
  refine ⟨fun i => -u i, ?_⟩
  intro T ht
  have hl (U : Finset X) : dot (chooseSlots U) (shell L (q ∘ Sum.inl)) =
      (∑ i ∈ U, u i) - (U.card : Int) * q (.inl none) := by
    rw [show dot (chooseSlots U) (shell L (q ∘ Sum.inl)) = ∑ i ∈ U, (u i - q (.inl none)) from
      side_pair L hL U _, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hr (U : Finset X) : dot (chooseSlots U) (shell R (q ∘ Sum.inr)) =
      (∑ i ∈ U, v i) - (U.card : Int) * q (.inr none) := by
    rw [show dot (chooseSlots U) (shell R (q ∘ Sum.inr)) = ∑ i ∈ U, (v i - q (.inr none)) from
      side_pair R hR U _, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hb (U : Finset X) : dot (chooseBits U) (bridge q) = (∑ i ∈ U, v i) - ∑ i ∈ U, u i := by
    rw [dot_bits, bits_choose]
    simp only [bridge, sum_sub_distrib, u, v]
  have h₁ := reduced_min (g := chooseSlots T) (fun e => hq (Sum.inl e))
  have h₂ := reduced_min (g := chooseSlots T) (fun e => hq (Sum.inr (Sum.inl e)))
  have h₃ := reduced_min (g := chooseBits T) (fun i => hq (Sum.inr (Sum.inr i)))
  change dot (chooseSlots S) (fun e => delta L g e.1 e.2.val) - dot (chooseSlots S) (shell L (q ∘ Sum.inl)) ≤
    dot (chooseSlots T) (fun e => delta L g e.1 e.2.val) - dot (chooseSlots T) (shell L (q ∘ Sum.inl)) at h₁
  change dot (chooseSlots S) (fun e => delta R h e.1 e.2.val) - dot (chooseSlots S) (fun e => -shell R (q ∘ Sum.inr) e) ≤
    dot (chooseSlots T) (fun e => delta R h e.1 e.2.val) - dot (chooseSlots T) (fun e => -shell R (q ∘ Sum.inr) e) at h₂
  change dot (chooseBits S) (fun _ => 0) - dot (chooseBits S) (bridge q) ≤
    dot (chooseBits T) (fun _ => 0) - dot (chooseBits T) (bridge q) at h₃
  rw [slot_value, slot_value, hl, hl, ht] at h₁
  rw [slot_value, slot_value, dot_neg, dot_neg, hr, hr, ht] at h₂
  rw [hb, hb] at h₃
  have hz (U : Finset X) : dot (chooseBits U) (fun _ => 0) = 0 := by simp [dot]
  rw [hz, hz] at h₃
  simp only [sum_neg_distrib]
  exact ⟨by omega, by omega⟩

private def rawValue (L : Finset (Finset X)) (g : Finset X → Nat → Int) (S : Finset X) : Int :=
  ∑ A ∈ L, g A (S ∩ A).card

private theorem value_norm (L : Finset (Finset X)) (g : Finset X → Nat → Int) (S : Finset X) :
    value L g S = rawValue L g S - ∑ A ∈ L, g A 0 := by
  simp only [value, rawValue, count, sum_sub_distrib]

private theorem split_all (k : Nat) (hk : k ≤ Fintype.card X)
    (L R : Finset (Finset X)) (g h : Finset X → Nat → Int)
    (hL : Lam L) (hR : Lam R) (cg : Convex L g) (ch : Convex R h) :
    ∃ p : X → Int, ∀ S : Finset X,
      (S.card = k ∧ ∀ T : Finset X, T.card = k → value L g S + value R h S ≤ value L g T + value R h T) ↔
      (S.card = k ∧ ∀ T : Finset X, T.card = k → value L g S + (∑ i ∈ S, p i) ≤ value L g T + (∑ i ∈ T, p i)) ∧
      (S.card = k ∧ ∀ T : Finset X, T.card = k → value R h S - (∑ i ∈ S, p i) ≤ value R h T - (∑ i ∈ T, p i)) := by
  classical
  obtain ⟨U, hU, hkU⟩ := exists_subset_card_eq (s := (univ : Finset X)) (by simpa using hk)
  let candidates := (univ : Finset (Finset X)).filter (fun T => T.card = k)
  have hc : candidates.Nonempty := ⟨U, by simp [candidates, hkU]⟩
  obtain ⟨B, hB, hm⟩ := exists_min_image candidates (fun T => value L g T + value R h T) hc
  have hBk : B.card = k := (mem_filter.mp hB).2
  obtain ⟨p, hp⟩ := flow_prices L R g h hL hR cg ch B (fun T hT => hm T (by simp [candidates, hT, hBk]))
  refine ⟨p, ?_⟩
  intro S
  constructor
  · rintro ⟨hS, hs⟩
    obtain ⟨h₁, h₂⟩ := hp S (hS.trans hBk.symm)
    have he := hs B hBk
    constructor
    · refine ⟨hS, fun T hT => ?_⟩
      have ht := (hp T (hT.trans hBk.symm)).1
      omega
    · refine ⟨hS, fun T hT => ?_⟩
      have ht := (hp T (hT.trans hBk.symm)).2
      omega
  · rintro ⟨⟨hS, h₁⟩, ⟨_, h₂⟩⟩
    refine ⟨hS, fun T hT => ?_⟩
    have hl := h₁ T hT
    have hr := h₂ T hT
    omega

end Network

end PEqualNP.Outside.L_lib_2550

open PEqualNP.Outside.L_lib_2550

theorem PEqualNP.Outside.L_lib_2550 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, k ≤ n →
  let V := Fin n
  let SetV := Finset V
  let lam := fun C : Finset SetV => ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  let convex := fun (C : Finset SetV) (g : SetV → Nat → Int) =>
    ∀ A ∈ C, ∀ j : Nat, j+2 ≤ A.card →
      g A (j+1) - g A j ≤ g A (j+2) - g A (j+1)
  let val := fun (C : Finset SetV) (g : SetV → Nat → Int) (S : SetV) =>
    ∑ A ∈ C, g A (S ∩ A).card
  let opt := fun (cost : SetV → Int) (S : SetV) =>
    S.card = k ∧ ∀ T : SetV, T.card = k → cost S ≤ cost T
  ∀ (L R : Finset SetV) (g h : SetV → Nat → Int),
    lam L → lam R → convex L g → convex R h →
    let f := val L g
    let z := val R h
    ∃ p : V → Int, ∀ S : SetV,
      opt (fun T => f T + z T) S ↔
        opt (fun T => f T + ∑ i ∈ T, p i) S ∧ opt (fun T => z T - ∑ i ∈ T, p i) S := by
  intro n k hk V SetV lam convex val opt L R g h hL hR cg ch f z
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
  have e₁ (U W : Finset (Fin n)) :
      value L g U + value R h U ≤ value L g W + value R h W ↔
        rawValue L g U + rawValue R h U ≤ rawValue L g W + rawValue R h W := by
    simp only [value_norm]
    omega
  have e₂ (U W : Finset (Fin n)) (a b : Int) :
      value L g U + a ≤ value L g W + b ↔ rawValue L g U + a ≤ rawValue L g W + b := by
    simp only [value_norm]
    omega
  have e₃ (U W : Finset (Fin n)) (a b : Int) :
      value R h U - a ≤ value R h W - b ↔ rawValue R h U - a ≤ rawValue R h W - b := by
    simp only [value_norm]
    omega
  dsimp only [opt, f, z, val]
  simpa only [e₁, e₂, e₃, rawValue] using split_all k hk' L R g h hL hR cg ch
