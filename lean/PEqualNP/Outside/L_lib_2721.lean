import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_2721
open Finset
open scoped BigOperators

section Closure
variable {k : ℕ} (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)

private def rel (i j : Fin k) : Prop := β i < β j ∨ R i j

private def upper (X : Finset (Fin k)) : Prop :=
  ∀ i ∈ X, ∀ j, rel β R i j → j ∈ X

private noncomputable def closure (T : Finset (Fin k)) : Finset (Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun j => ∃ i ∈ T, rel β R i j)

private lemma mem_closure {T : Finset (Fin k)} {j : Fin k} :
    j ∈ closure β R T ↔ ∃ i ∈ T, rel β R i j := by
  classical
  simp [closure]

private def menu (t : ℚ) (X : Finset (Fin k)) : Prop :=
  (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧
  ∀ i j, R i j → i ∈ X → j ∈ X

private lemma rel_trans (hR : ∀ i j h, R i j → R j h → R i h)
    (ht : ∀ i j, R i j → β i = β j) {i j h : Fin k}
    (a : rel β R i j) (b : rel β R j h) : rel β R i h := by
  rcases a with a | a <;> rcases b with b | b
  · exact Or.inl (a.trans b)
  · exact Or.inl (a.trans_le (ht _ _ b).le)
  · exact Or.inl ((ht _ _ a).le.trans_lt b)
  · exact Or.inr (hR _ _ _ a b)

private lemma upper_closure (hR : ∀ i j h, R i j → R j h → R i h)
    (ht : ∀ i j, R i j → β i = β j) (T : Finset (Fin k)) :
    upper β R (closure β R T) := by
  intro j hj h hjh
  obtain ⟨i, hi, hij⟩ := (mem_closure β R).mp hj
  exact (mem_closure β R).mpr ⟨i,hi,rel_trans β R hR ht hij hjh⟩

private lemma closure_subset (hrefl : ∀ i, R i i) {T X : Finset (Fin k)}
    (hX : upper β R X) : closure β R T ⊆ X ↔ T ⊆ X := by
  constructor
  · intro h i hi
    exact h ((mem_closure β R).mpr ⟨i,hi,Or.inr (hrefl i)⟩)
  · intro h j hj
    obtain ⟨i,hi,hij⟩ := (mem_closure β R).mp hj
    exact hX i (h hi) j hij

private lemma bounded_switch (i : Fin k) :
    |β i| ≤ ∑ j : Fin k, |β j| :=
  single_le_sum (fun j _ => abs_nonneg (β j)) (mem_univ i)

private lemma empty_menu : menu β R (∑ i, |β i|) (∅ : Finset (Fin k)) := by
  refine ⟨?_, by simp, by simp⟩
  intro i hi
  exact False.elim ((not_lt_of_ge ((le_abs_self _).trans (bounded_switch β i))) hi)

-- The largest omitted switch gives a threshold whose ties permit the chosen upper set.
private lemma menu_of_upper {X : Finset (Fin k)} (hX : upper β R X) : ∃ t, menu β R t X := by
  classical
  let missing := (univ : Finset (Fin k)) \ X
  have hh (i : Fin k) : i ∈ missing ↔ i ∉ X := by simp [missing]
  have hc : ∀ i j, R i j → i ∈ X → j ∈ X :=
    fun i j hij hi => hX i hi j (Or.inr hij)
  by_cases hne : missing.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image missing β hne
    refine ⟨β j, ?_, ?_, hc⟩
    · intro i hi
      by_contra hni
      exact (not_lt_of_ge (hmax i ((hh i).mpr hni))) hi
    · intro i hi hmem
      exact (hh j).mp hj (hX i hmem j (Or.inl hi))
  · have all (i : Fin k) : i ∈ X := by
      by_contra hni
      exact hne ⟨i,(hh i).mpr hni⟩
    refine ⟨-(∑ i, |β i|), fun i _ => all i, ?_, hc⟩
    intro i hi
    have hk := (neg_le_neg (bounded_switch β i)).trans (neg_abs_le (β i))
    exact False.elim ((not_lt_of_ge hk) hi)

private lemma price_terms (w : Fin k → ℕ) {X : Finset (Fin k)} {t : ℚ}
    (hX : menu β R t X) :
    (∑ i, (w i : ℚ)*min 0 (t-β i)) = ∑ i ∈ X, (w i : ℚ)*(t-β i) := by
  have hsub : (∑ i ∈ X, (w i : ℚ)*min 0 (t-β i)) = ∑ i, (w i : ℚ)*min 0 (t-β i) := by
    apply sum_subset (subset_univ X)
    intro i _ hi
    have hle : β i ≤ t := le_of_not_gt (fun hiT => hi (hX.1 i hiT))
    rw [min_eq_left (sub_nonneg.mpr hle), mul_zero]
  rw [← hsub]
  refine sum_congr rfl ?_
  intro i hi
  have hle : t ≤ β i := le_of_not_gt (fun hlt => hX.2.1 i hlt hi)
  rw [min_eq_right (sub_nonpos.mpr hle)]

end Closure

section Counting
variable {α B : Type*} [Fintype α] [DecidableEq B]

private noncomputable def weight (key : α → B) (eligible : α → Prop) (f : α → ℚ) (b : B) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter fun i => eligible i ∧ key i = b).sum f

private lemma sum_weight (key : α → B) (eligible : α → Prop) (f : α → ℚ) (S : Finset B) :
    ∑ b ∈ S, weight key eligible f b =
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (univ.filter fun i => eligible i ∧ key i ∈ S).sum f := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let A : Finset α := univ.filter fun i => eligible i ∧ key i ∈ S
  have hmap : ∀ i ∈ A, key i ∈ S := by
    intro i hi
    exact (mem_filter.mp hi).2.2
  have hf (b : B) (hb : b ∈ S) :
      A.filter (fun i => key i = b) = univ.filter (fun i => eligible i ∧ key i = b) := by
    ext i
    simp only [A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨he, _⟩, hkey⟩
      exact ⟨he,hkey⟩
    · rintro ⟨he, rfl⟩
      exact ⟨⟨he,hb⟩,rfl⟩
  calc (∑ b ∈ S, weight key eligible f b) = ∑ b ∈ S, (A.filter (fun i => key i = b)).sum f := by
          apply sum_congr rfl
          intro b hb
          rw [hf b hb, weight]
    _ = A.sum f := sum_fiberwise_of_maps_to hmap f

end Counting

section Price
variable {k l : ℕ}
variable (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
variable (x w : Fin k → ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ)

private noncomputable def unpaid (X : Finset (Fin k)) : Finset (Fin l) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun a => ¬ N a ⊆ X)

private noncomputable def paid (X : Finset (Fin k)) : Finset (Fin l) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun a => (N a).Nonempty ∧ N a ⊆ X)

private lemma sum_partition (X : Finset (Fin k)) :
    (unpaid N X).sum u + (paid N X).sum u = (unpaid N ∅).sum u := by
  classical
  have hd : Disjoint (unpaid N X) (paid N X) := by
    apply disjoint_left.mpr
    intro a ha hb
    have ha' : ¬ N a ⊆ X := by simpa [unpaid] using ha
    have hb' : (N a).Nonempty ∧ N a ⊆ X := by simpa [paid] using hb
    exact ha' hb'.2
  have he : unpaid N X ∪ paid N X = unpaid N ∅ := by
    ext a
    simp only [mem_union, unpaid, paid, mem_filter, mem_univ, true_and, subset_empty]
    constructor
    · rintro (h | ⟨hne,_⟩)
      · rintro hnil
        exact h (by simp [hnil])
      · exact hne.ne_empty
    · intro hne
      by_cases h : N a ⊆ X
      · exact Or.inr ⟨nonempty_iff_ne_empty.mpr hne,h⟩
      · exact Or.inl h
  rw [← sum_union hd, he]

private def effective (i : Fin k) : ℚ := (x i : ℚ) + β i*(w i : ℚ)

private noncomputable def cost (t : ℚ) (X : Finset (Fin k)) : ℚ :=
  ((X.sum x : ℕ) : ℚ) + (((unpaid N X).sum u : ℕ) : ℚ) + t*((X.sum w : ℕ) : ℚ)

private def curve (c : ℕ) (t : ℚ) : ℚ := (c : ℚ) + ∑ i, (w i : ℚ)*min 0 (t-β i)

-- Compare with the empty menu to recover the cost of neighborhoods contained in X.
private lemma matched_price {c : ℕ}
    (h : ∀ t X, menu β R t X → cost x w N u t X = curve β w c t)
    {X : Finset (Fin k)} (hX : upper β R X) :
    (((paid N X).sum u : ℕ) : ℚ) = ∑ i ∈ X, effective β x w i := by
  obtain ⟨t,ht⟩ := menu_of_upper β R hX
  have hc : (((unpaid N ∅).sum u : ℕ) : ℚ) = c := by
    have hz := h (∑ i, |β i|) ∅ (empty_menu β R)
    unfold cost curve at hz
    rw [price_terms β R w (empty_menu β R)] at hz
    simpa using hz
  have hp := h t X ht
  unfold cost curve at hp
  rw [price_terms β R w ht] at hp
  have hterm : (∑ i ∈ X, (w i : ℚ)*(t-β i)) =
      t*((X.sum w : ℕ) : ℚ) - ∑ i ∈ X, β i*(w i : ℚ) := by
    calc
      _ = ∑ i ∈ X, (t*(w i : ℚ)-β i*(w i : ℚ)) := by
        apply sum_congr rfl
        intro i _
        rw [mul_sub, mul_comm (w i : ℚ) t, mul_comm (w i : ℚ) (β i)]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, Nat.cast_sum]
  rw [hterm] at hp
  have hparts : (((unpaid N X).sum u : ℕ) : ℚ) + (((paid N X).sum u : ℕ) : ℚ) = (c : ℚ) := by
    rw [← hc]
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ℚ)) (sum_partition N u X)
  have heff : (∑ i ∈ X, effective β x w i) = ((X.sum x : ℕ) : ℚ) + ∑ i ∈ X, β i*(w i : ℚ) := by
    unfold effective
    rw [sum_add_distrib, Nat.cast_sum]
  rw [heff]
  let leftCost : ℚ := (X.sum x : ℕ)
  let unpaidCost : ℚ := ((unpaid N X).sum u : ℕ)
  let paidCost : ℚ := ((paid N X).sum u : ℕ)
  let toll : ℚ := t * ((X.sum w : ℕ) : ℚ)
  let discount : ℚ := ∑ i ∈ X, β i * (w i : ℚ)
  change leftCost + unpaidCost + toll = (c : ℚ) + (toll - discount) at hp
  change unpaidCost + paidCost = (c : ℚ) at hparts
  change paidCost = leftCost + discount
  have hcancel : (leftCost + discount) + (unpaidCost + toll) =
      paidCost + (unpaidCost + toll) := by
    calc
      _ = (leftCost + unpaidCost + toll) + discount := by ac_rfl
      _ = ((c : ℚ) + (toll - discount)) + discount :=
        congrArg (fun q : ℚ => q + discount) hp
      _ = (c : ℚ) + toll := by rw [add_assoc, sub_add_cancel]
      _ = _ := by rw [← hparts]; ac_rfl
  exact (add_right_cancel hcancel).symm

-- Invert the subset sums by removing the largest term and using induction on cardinality.
private lemma inversion {m : ℕ} (isUpper : Finset (Fin m) → Prop)
    (A B : Finset (Fin m) → ℚ)
    (hzero : ∀ U, ¬ isUpper U → A U = 0 ∧ B U = 0)
    (hsum : ∀ U, isUpper U → (∑ T ∈ U.powerset, A T) = ∑ T ∈ U.powerset, B T)
    (U : Finset (Fin m)) : A U = B U := by
  classical
  have inductionStep : ∀ n : ℕ, ∀ V : Finset (Fin m), V.card = n → A V = B V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hcard
      by_cases hv : isUpper V
      · have hvp : V ∈ V.powerset := mem_powerset.mpr (Subset.rfl)
        have hsmall : (∑ T ∈ V.powerset.erase V, A T) = ∑ T ∈ V.powerset.erase V, B T := by
          apply sum_congr rfl
          intro T hT
          obtain ⟨hne, hsub⟩ := mem_erase.mp hT
          have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub,hne⟩)
          exact ih T.card (hlt.trans_le hcard.le) T rfl
        have he := hsum V hv
        rw [← sum_erase_add V.powerset A hvp, ← sum_erase_add V.powerset B hvp, hsmall] at he
        exact add_left_cancel he
      · obtain ⟨h1,h2⟩ := hzero V hv
        exact h1.trans h2.symm
  exact inductionStep U.card U rfl

private lemma zero_bucket {A B : Type*} [Fintype A] [DecidableEq B]
    (key : A → B) (elig : A → Prop) (f : A → ℚ) {b : B} (h : ∀ i, key i ≠ b) :
    weight key elig f b = 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold weight
  apply sum_eq_zero
  intro i hi
  exact False.elim (h i (mem_filter.mp hi).2.2)

private theorem mainResult {c : ℕ} (hrefl : ∀ i, R i i)
    (hR : ∀ i j z, R i j → R j z → R i z)
    (hTie : ∀ i j, R i j → β i = β j)
    (hm : ∀ t X, menu β R t X → cost x w N u t X = curve β w c t)
    (U : Finset (Fin k)) :
    weight (fun a => closure β R (N a)) (fun a => (N a).Nonempty) (fun a => (u a : ℚ)) U =
    weight (fun i => closure β R {i}) (fun _ => True) (effective β x w) U := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let A := weight (fun a => closure β R (N a)) (fun a => (N a).Nonempty) (fun a => (u a : ℚ))
  let B := weight (fun i => closure β R {i}) (fun _ => True) (effective β x w)
  change A U = B U
  apply inversion (upper β R) A B ?_ ?_ U
  · intro V h
    have forbidden (T : Finset (Fin k)) : closure β R T ≠ V := by
      intro hh
      exact h (hh ▸ upper_closure β R hR hTie T)
    exact ⟨zero_bucket _ _ _ (fun i => forbidden (N i)),
      zero_bucket _ _ _ (fun i => forbidden {i})⟩
  · intro V hV
    have leftFilter : (univ.filter fun a => (N a).Nonempty ∧
        closure β R (N a) ∈ V.powerset) = paid N V := by
      ext a
      simp only [paid, mem_filter, mem_univ, true_and, mem_powerset, closure_subset β R hrefl hV]
    have rightFilter : (univ.filter fun i => True ∧ closure β R {i} ∈ V.powerset) = V := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_powerset, closure_subset β R hrefl hV,
        singleton_subset_iff]
    calc (∑ T ∈ V.powerset, A T) = ∑ a ∈ paid N V, (u a : ℚ) := by
           unfold A
           rw [sum_weight, leftFilter]
      _ = ∑ i ∈ V, effective β x w i := by
         rw [← Nat.cast_sum]
         exact matched_price β R x w N u hm hV
      _ = ∑ T ∈ V.powerset, B T := by
         unfold B
         rw [sum_weight, rightFilter]

end Price

end PEqualNP.Outside.L_lib_2721


theorem PEqualNP.Outside.L_lib_2721 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j z, R i j → R j z → R i z) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let agrees := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) =>
    let price := fun (t : ℚ) (X : S) =>
      ((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
        t * ((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
  let close := fun T : S => Finset.univ.filter
    (fun j => ∃ i ∈ T, β i < β j ∨ R i j)
  ∀ (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ), agrees l N u →
    ∀ U : S,
      (((Finset.univ.filter (fun a => (N a).Nonempty ∧ close (N a) = U)).sum u : ℕ) : ℚ) =
        (Finset.univ.filter (fun i => close {i} = U)).sum h) := by
  intro k c x w β R _hw hrefl htrans htie
  dsimp only
  intro l N u ha U
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hm : ∀ t X, PEqualNP.Outside.L_lib_2721.menu β R t X →
      PEqualNP.Outside.L_lib_2721.cost x w N u t X = PEqualNP.Outside.L_lib_2721.curve β w c t :=
    fun t X h => (ha t X).2 h
  let close : Finset (Fin k) → Finset (Fin k) := fun T =>
    Finset.univ.filter (fun j => ∃ i ∈ T, β i < β j ∨ R i j)
  have hClose : PEqualNP.Outside.L_lib_2721.closure β R = close := by
    funext T
    ext j
    rw [PEqualNP.Outside.L_lib_2721.mem_closure]
    simp only [close, Finset.mem_filter, Finset.mem_univ, true_and,
      PEqualNP.Outside.L_lib_2721.rel]
  have he := PEqualNP.Outside.L_lib_2721.mainResult β R x w N u hrefl htrans htie hm U
  have hEffective : PEqualNP.Outside.L_lib_2721.effective β x w =
      (fun i => (x i : ℚ) + β i * (w i : ℚ)) := rfl
  rw [hEffective, hClose] at he
  simp only [PEqualNP.Outside.L_lib_2721.weight] at he
  change (((Finset.univ.filter (fun a => (N a).Nonempty ∧ close (N a) = U)).sum u : ℕ) : ℚ) =
    (Finset.univ.filter (fun i => close {i} = U)).sum (fun i => (x i : ℚ) + β i * (w i : ℚ))
  rw [Nat.cast_sum]
  convert he using 2 <;> ext i <;> simp only [Finset.mem_filter, true_and]
