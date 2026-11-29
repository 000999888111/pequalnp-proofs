import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2643
noncomputable section
open scoped Classical

abbrev Board (I : Type) := Finset (I × I)

def Rook {I : Type} (D : Board I) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

def survives {I : Type} (D : Board I) (z : I × I) : Board I :=
  D.filter (fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2)

def avoids {I : Type} [Fintype I] (z : I × I) (A : Board I) : Finset (Equiv.Perm I) :=
  Finset.univ.filter fun π => π z.1 = z.2 ∧ ∀ a ∈ A, π a.1 ≠ a.2

def cofactor {I : Type} [Fintype I] (D : Board I) (z : I × I) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm I => π z.1 = z.2 ∧
    ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card

theorem cofactor_eq_avoids {I : Type} [Fintype I] (D : Board I) (z : I × I) :
    cofactor D z = (avoids z (survives D z)).card := by
  unfold cofactor
  congr 1
  ext π
  simp only [avoids, survives, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpin, ha⟩
    exact ⟨hpin, fun a h => ha a h.1 h.2.1⟩
  · rintro ⟨hpin, ha⟩
    refine ⟨hpin, fun a hm hr he => ?_⟩
    have hc : a.2 ≠ z.2 := fun q => hr (π.injective (he.trans (q.trans hpin.symm)))
    exact ha a ⟨hm, hr, hc⟩ he

theorem Rook.mono {I : Type} {A B : Board I} (h : Rook B) (hAB : A ⊆ B) : Rook A :=
  fun a ha b hb => h a (hAB ha) b (hAB hb)

theorem Rook.row_injective {I : Type} {A : Board I} (h : Rook A) :
    Function.Injective (fun a : A => a.val.1) :=
  fun a b e => Subtype.ext (h a a.prop b b.prop (Or.inl e))

theorem Rook.col_injective {I : Type} {A : Board I} (h : Rook A) :
    Function.Injective (fun a : A => a.val.2) :=
  fun a b e => Subtype.ext (h a a.prop b b.prop (Or.inr e))

private theorem optionInjective {α β : Type} (pin : β) (f : α → β)
    (hf : Function.Injective f) (off : ∀ a, f a ≠ pin) :
    Function.Injective (fun a : Option α => a.elim pin f) := by
  intro a b eq
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (off b eq.symm).elim
  | some a =>
    cases b with
    | none => exact (off a eq).elim
    | some b => exact congrArg some (hf eq)

theorem avoids_eq_of_card_eq {I : Type} [Fintype I] (z : I × I)
    {A B : Board I} (ra : Rook A) (rb : Rook B)
    (oa : ∀ a ∈ A, a.1 ≠ z.1 ∧ a.2 ≠ z.2)
    (ob : ∀ a ∈ B, a.1 ≠ z.1 ∧ a.2 ≠ z.2) (hcard : A.card = B.card) :
    (avoids z A).card = (avoids z B).card := by
  let e := A.equivOfCardEq hcard
  obtain ⟨r, hr⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Option A => a.elim z.1 (fun a => a.val.1))
    (fun a : Option A => a.elim z.1 (fun a => (e a).val.1))
    (optionInjective z.1 _ ra.row_injective (fun a => (oa a a.prop).1))
    (optionInjective z.1 _ (rb.row_injective.comp e.injective) (fun a => (ob (e a) (e a).prop).1))
  obtain ⟨c, hc⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Option A => a.elim z.2 (fun a => a.val.2))
    (fun a : Option A => a.elim z.2 (fun a => (e a).val.2))
    (optionInjective z.2 _ ra.col_injective (fun a => (oa a a.prop).2))
    (optionInjective z.2 _ (rb.col_injective.comp e.injective) (fun a => (ob (e a) (e a).prop).2))
  have pr : r z.1 = z.1 := hr none
  have pc : c z.2 = z.2 := hc none
  have hr' (a : A) : r a.val.1 = (e a).val.1 := hr (some a)
  have hc' (a : A) : c a.val.2 = (e a).val.2 := hc (some a)
  apply Finset.card_equiv (Equiv.equivCongr r c)
  intro π
  simp only [avoids, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.equivCongr_apply_apply]
  have rfix : r.symm z.1 = z.1 := r.symm_apply_eq.mpr pr.symm
  have pin_iff : (c (π z.1) = z.2) ↔ π z.1 = z.2 := by
    calc
      c (π z.1) = z.2 ↔ c (π z.1) = c z.2 := by rw [pc]
      _ ↔ π z.1 = z.2 := c.apply_eq_iff_eq
  rw [rfix, pin_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h b hb
    let a := e.symm ⟨b, hb⟩
    have ha : e a = ⟨b, hb⟩ := e.apply_symm_apply _
    have row : r a.val.1 = b.1 := by rw [hr', ha]
    have col : c a.val.2 = b.2 := by rw [hc', ha]
    rw [← row, ← col, Equiv.symm_apply_apply, ne_eq, c.apply_eq_iff_eq]
    exact h a a.prop
  · intro h a ha
    let a' : A := ⟨a, ha⟩
    have hh := h (e a') (e a').prop
    change c (π (r.symm (e a').val.1)) ≠ (e a').val.2 at hh
    rw [← hr' a', ← hc' a', Equiv.symm_apply_apply, ne_eq, c.apply_eq_iff_eq] at hh
    exact hh

private theorem rotate_ne {m : ℕ} (h : 2 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  cases m with
  | zero => omega
  | succ m =>
    by_cases hl : i.val < m
    · intro he
      have hw := congrArg Fin.val he
      rw [finRotate_of_lt hl] at hw
      simp at hw
    · have hi : i = Fin.last m := Fin.ext (by simp; omega)
      rw [hi, finRotate_last]
      exact fun e => by have := congrArg Fin.val e; simp at this; omega

private theorem perm_away_pair {n : ℕ} (hn : 4 ≤ n) {i j : Fin n} (h : i ≠ j) :
    ∃ p : Equiv.Perm (Fin n), p i = i ∧ p j = j ∧
      ∀ k, k ≠ i → k ≠ j → p k ≠ k := by
  let P := fun x : Fin n => x = i ∨ x = j
  have cP : Fintype.card {x // P x} = 2 := Fintype.card_subtype_eq_or_eq_of_ne h
  have cQ : Fintype.card {x // ¬P x} = n - 2 := by
    rw [Fintype.card_subtype_compl P, cP, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq cQ
  let τ := (e.trans (finRotate (n - 2))).trans e.symm
  let p := Equiv.Perm.subtypeCongr (Equiv.refl {x // P x}) τ
  refine ⟨p, ?_, ?_, ?_⟩
  · exact Equiv.Perm.subtypeCongr.left_apply (Equiv.refl {x // P x}) τ (a := i) (Or.inl rfl)
  · exact Equiv.Perm.subtypeCongr.left_apply (Equiv.refl {x // P x}) τ (a := j) (Or.inr rfl)
  · intro k ki kj he
    have kn : ¬P k := fun q => q.elim ki kj
    have hEq : τ ⟨k, kn⟩ = ⟨k, kn⟩ :=
      Subtype.ext ((Equiv.Perm.subtypeCongr.right_apply _ _ kn).symm.trans he)
    have hRot : finRotate (n - 2) (e ⟨k, kn⟩) = e ⟨k, kn⟩ := by
      simpa [τ] using congrArg e hEq
    exact rotate_ne (by omega) _ hRot

theorem avoids_lt_of_subset {n : ℕ} (hn : 4 ≤ n) (z : Fin n × Fin n)
    {A B : Board (Fin n)} (rb : Rook B)
    (off : ∀ a ∈ B, a.1 ≠ z.1 ∧ a.2 ≠ z.2) (hAB : A ⊂ B) :
    (avoids z B).card < (avoids z A).card := by
  have subAB : A ⊆ B := hAB.1
  obtain ⟨b, hb, hnA⟩ : ∃ b ∈ B, b ∉ A := by
    have h := Finset.exists_of_ssubset hAB
    tauto
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Option B => a.elim z.1 (fun a => a.val.1))
    (fun a : Option B => a.elim z.2 (fun a => a.val.2))
    (optionInjective z.1 _ rb.row_injective (fun a => (off a a.prop).1))
    (optionInjective z.2 _ rb.col_injective (fun a => (off a a.prop).2))
  obtain ⟨τ, hi, hj, haway⟩ := perm_away_pair hn (off b hb).1.symm
  let pi := τ.trans p
  have pin : pi z.1 = z.2 := by
    change p (τ z.1) = z.2
    rw [hi]
    exact hp none
  have hit : pi b.1 = b.2 := by
    change p (τ b.1) = b.2
    rw [hj]
    exact hp (some ⟨b, hb⟩)
  have avoidsSmall : pi ∈ avoids z A := by
    simp only [avoids, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨pin, fun a ha eq => ?_⟩
    have hrow : a.1 ≠ b.1 := fun same => hnA (rb a (subAB ha) b hb (Or.inl same) ▸ ha)
    have hpA : p a.1 = a.2 := hp (some ⟨a, subAB ha⟩)
    exact haway a.1 (off a (subAB ha)).1 hrow (p.injective (eq.trans hpA.symm))
  have failsLarge : pi ∉ avoids z B := by
    simp only [avoids, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => h.2 b hb hit
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => failsLarge (e.symm ▸ avoidsSmall)⟩
  intro x hx
  simp only [avoids, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hx.1, fun a ha => hx.2 a (subAB ha)⟩

theorem survives_subset {I : Type} (D : Board I) (z : I × I) : survives D z ⊆ D :=
  Finset.filter_subset _ _

theorem mem_survives {I : Type} (D : Board I) (z a : I × I) :
    a ∈ survives D z ↔ a ∈ D ∧ a.1 ≠ z.1 ∧ a.2 ≠ z.2 :=
  Finset.mem_filter

theorem cofactor_eq_iff {n : ℕ} (hn : 4 ≤ n) (z : Fin n × Fin n)
    {D E : Board (Fin n)} (hd : Rook D) (he : Rook E) :
    cofactor D z = cofactor E z ↔ (survives D z).card = (survives E z).card := by
  rw [cofactor_eq_avoids, cofactor_eq_avoids]
  let A := survives D z
  let B := survives E z
  have rA : Rook A := hd.mono (survives_subset D z)
  have rB : Rook B := he.mono (survives_subset E z)
  have oa : ∀ a ∈ A, a.1 ≠ z.1 ∧ a.2 ≠ z.2 := fun a ha => ((mem_survives D z a).mp ha).2
  have ob : ∀ a ∈ B, a.1 ≠ z.1 ∧ a.2 ≠ z.2 := fun a ha => ((mem_survives E z a).mp ha).2
  have strict {A B : Board (Fin n)} (ra : Rook A) (rb : Rook B)
      (oa : ∀ a ∈ A, a.1 ≠ z.1 ∧ a.2 ≠ z.2)
      (ob : ∀ b ∈ B, b.1 ≠ z.1 ∧ b.2 ≠ z.2) (h : A.card < B.card) :
      (avoids z B).card < (avoids z A).card := by
    obtain ⟨S, sub, same⟩ := Finset.exists_subset_card_eq h.le
    have hsub : S ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun eq => h.ne (same.symm.trans (congrArg Finset.card eq))⟩
    have equal := avoids_eq_of_card_eq z ra (rb.mono sub) oa (fun a ha => ob a (sub ha)) same.symm
    exact equal ▸ avoids_lt_of_subset hn z rb ob hsub
  constructor
  · intro h
    rcases lt_trichotomy A.card B.card with lt | eq | gt
    · exact (ne_of_lt (strict rA rB oa ob lt) h.symm).elim
    · exact eq
    · exact (ne_of_lt (strict rB rA ob oa gt) h).elim
  · exact avoids_eq_of_card_eq z rA rB oa ob

end
end PEqualNP.Outside.L_lib_2643

namespace PEqualNP.Outside.L_lib_2643
noncomputable section
open scoped Classical BigOperators

def line {I : Type} (D : Board I) (proj : I × I → I) (i : I) : Board I :=
  D.filter (fun z => proj z = i)

def Forest {I : Type} (F : Board I) : Prop :=
  ∀ S : Board I, S ⊆ F → S.Nonempty →
    (∃ i : I, (line S Prod.fst i).card = 1) ∨
    (∃ j : I, (line S Prod.snd j).card = 1)

def Separates {I : Type} [Fintype I] (Q : Board I) : Prop :=
  ∀ D E : Board I, Rook D → Rook E →
    (∀ z ∈ Q, cofactor D z = cofactor E z) → D = E

theorem mem_line {I : Type} (D : Board I) (proj : I × I → I) (i : I) (z : I × I) :
    z ∈ line D proj i ↔ z ∈ D ∧ proj z = i := Finset.mem_filter

private theorem filter_card_int {α : Type} (D : Finset α) (p : α → Prop) [DecidablePred p] :
    ((D.filter p).card : ℤ) = ∑ a ∈ D, if p a then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter]
  simp

def mass {I : Type} (D : Board I) (proj : I × I → I) (i : I) : ℤ :=
  (line D proj i).card

def cell {I : Type} (D : Board I) (z : I × I) : ℤ := if z ∈ D then 1 else 0

private theorem cell_sum {I : Type} (D : Board I) (z : I × I) :
    cell D z = ∑ a ∈ D, if a = z then (1 : ℤ) else 0 := by
  simp [cell]

theorem survives_card {I : Type} (D : Board I) (z : I × I) :
    ((survives D z).card : ℤ) = D.card - mass D Prod.fst z.1 - mass D Prod.snd z.2 + cell D z := by
  rw [cell_sum]
  unfold survives mass line
  simp only [filter_card_int]
  rw [show (D.card : ℤ) = ∑ a ∈ D, (1 : ℤ) by simp]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hr : a.1 = z.1 <;> by_cases hc : a.2 = z.2 <;>
    simp [hr, hc, Prod.ext_iff]

theorem sum_mass {I : Type} [Fintype I] (D : Board I) (proj : I × I → I) :
    (∑ i, mass D proj i) = D.card := by
  simp only [mass, line, filter_card_int]
  rw [Finset.sum_comm]
  simp

private theorem sum_cell_row {I : Type} [Fintype I] (D : Board I) (i : I) :
    (∑ j, cell D (i,j)) = mass D Prod.fst i := by
  unfold mass line
  rw [filter_card_int]
  simp only [cell_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.1 = i <;> simp [Prod.ext_iff, ha]

private theorem sum_cell_col {I : Type} [Fintype I] (D : Board I) (j : I) :
    (∑ i, cell D (i,j)) = mass D Prod.snd j := by
  unfold mass line
  rw [filter_card_int]
  simp only [cell_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.2 = j <;> simp [Prod.ext_iff, ha]

private theorem off_line {I : Type} {D : Board I} (proj : I × I → I)
    (hinj : ∀ a ∈ D, ∀ b ∈ D, proj a = proj b → a = b) (z : I × I) :
    0 ≤ mass D proj (proj z) - cell D z ∧ mass D proj (proj z) - cell D z ≤ 1 := by
  have small : (line D proj (proj z)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨haD, hae⟩ := (mem_line D proj _ a).mp ha
    obtain ⟨hbD, hbe⟩ := (mem_line D proj _ b).mp hb
    exact hinj a haD b hbD (hae.trans hbe.symm))
  have top : mass D proj (proj z) ≤ 1 := by unfold mass; exact_mod_cast small
  have bottom : 0 ≤ mass D proj (proj z) := by simp [mass]
  by_cases h : z ∈ D
  · have pos : 0 < (line D proj (proj z)).card :=
      Finset.card_pos.mpr ⟨z, (mem_line D proj _ z).mpr ⟨h, rfl⟩⟩
    have pos' : 0 < mass D proj (proj z) := by unfold mass; exact_mod_cast pos
    simp [cell, h]
    omega
  · simpa [cell, h] using And.intro bottom top

def delta {I : Type} (D E : Board I) (z : I × I) : ℤ :=
  (survives D z).card - (survives E z).card

private theorem delta_formula {I : Type} (D E : Board I) (z : I × I) :
    delta D E z = ((D.card : ℤ) - E.card) -
      (mass D Prod.fst z.1 - mass E Prod.fst z.1) -
      (mass D Prod.snd z.2 - mass E Prod.snd z.2) + (cell D z - cell E z) := by
  unfold delta
  rw [survives_card, survives_card]
  ring

private theorem sum_delta_row {n : ℕ} (D E : Board (Fin n)) (i : Fin n) :
    (∑ j, delta D E (i,j)) = ((n : ℤ) - 1) *
      ((D.card : ℤ) - E.card - (mass D Prod.fst i - mass E Prod.fst i)) := by
  simp only [delta_formula, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_mass, sum_cell_row]
  ring

private theorem sum_delta_col {n : ℕ} (D E : Board (Fin n)) (j : Fin n) :
    (∑ i, delta D E (i,j)) = ((n : ℤ) - 1) *
      ((D.card : ℤ) - E.card - (mass D Prod.snd j - mass E Prod.snd j)) := by
  simp only [delta_formula, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_mass, sum_cell_col]
  ring

private theorem productBound {a b : ℤ} (ha : 2 ≤ a) (h : -1 ≤ a * b ∧ a * b ≤ 1) :
    b = 0 := by
  by_contra hb
  rcases lt_or_gt_of_ne hb with hl | hr
  · have hb' : b ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ -1 - b by omega)]
  · have hb' : 1 ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ b - 1 by omega)]

private theorem vanish_at_leaf {n : ℕ} (hn : 4 ≤ n) {M opposite d val : ℤ}
    (sum : ((n : ℤ) - 1) * M = val) (formula : val = M - opposite + d)
    (bounded : -1 ≤ d - opposite ∧ d - opposite ≤ 1) : val = 0 := by
  have eq : ((n : ℤ) - 2) * M = d - opposite := by linarith
  have hM := productBound (a := ((n : ℤ) - 2)) (b := M) (by omega) (eq ▸ bounded)
  simp [hM] at sum
  exact sum.symm

private theorem mem_support_delta {n : ℕ} (D E : Board (Fin n)) (z : Fin n × Fin n) :
    z ∈ (Finset.univ.filter fun p => delta D E p ≠ 0) ↔ delta D E z ≠ 0 := by simp

theorem delta_eq_zero_of_forest {n : ℕ} (hn : 4 ≤ n)
    {D E Q : Board (Fin n)} (hd : Rook D) (he : Rook E)
    (forest : Forest (Finset.univ \ Q)) (observed : ∀ z ∈ Q, delta D E z = 0) :
    ∀ z, delta D E z = 0 := by
  let S : Board (Fin n) := Finset.univ.filter fun p => delta D E p ≠ 0
  have sub : S ⊆ Finset.univ \ Q := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hq => (mem_support_delta D E z).mp hz (observed z hq)⟩
  have empty : ¬S.Nonempty := by
    intro nonempty
    rcases forest S sub nonempty with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨⟨a, j⟩, hlo⟩ := Finset.card_eq_one.mp hi
      have ha := (mem_line S Prod.fst i (a,j)).mp (hlo ▸ Finset.mem_singleton_self _)
      have hrow : a = i := ha.2
      subst a
      have sum : (∑ t, delta D E (i,t)) = delta D E (i,j) := by
        apply Finset.sum_eq_single j
        · intro t _ ht
          by_contra hnon
          have m : (i,t) ∈ line S Prod.fst i := (mem_line _ _ _ _).mpr ⟨(mem_support_delta D E _).mpr hnon, rfl⟩
          rw [hlo, Finset.mem_singleton] at m
          exact ht (congrArg Prod.snd m)
        · simp
      have boundD := off_line Prod.snd (fun a ha b hb eq => hd a ha b hb (Or.inr eq)) (i,j)
      have boundE := off_line Prod.snd (fun a ha b hb eq => he a ha b hb (Or.inr eq)) (i,j)
      have zero := vanish_at_leaf hn ((sum_delta_row D E i).symm.trans sum)
        (delta_formula D E (i,j)) (by constructor <;> linarith [boundD.1, boundD.2, boundE.1, boundE.2])
      exact ((mem_support_delta D E _).mp ha.1) zero
    · obtain ⟨⟨i, b⟩, hlo⟩ := Finset.card_eq_one.mp hj
      have hb := (mem_line S Prod.snd j (i,b)).mp (hlo ▸ Finset.mem_singleton_self _)
      have hcol : b = j := hb.2
      subst b
      have sum : (∑ t, delta D E (t,j)) = delta D E (i,j) := by
        apply Finset.sum_eq_single i
        · intro t _ ht
          by_contra hnon
          have m : (t,j) ∈ line S Prod.snd j := (mem_line _ _ _ _).mpr ⟨(mem_support_delta D E _).mpr hnon, rfl⟩
          rw [hlo, Finset.mem_singleton] at m
          exact ht (congrArg Prod.fst m)
        · simp
      have boundD := off_line Prod.fst (fun a ha b hb eq => hd a ha b hb (Or.inl eq)) (i,j)
      have boundE := off_line Prod.fst (fun a ha b hb eq => he a ha b hb (Or.inl eq)) (i,j)
      have form := delta_formula D E (i,j)
      have zero := vanish_at_leaf hn (opposite := mass D Prod.fst i - mass E Prod.fst i)
        (d := cell D (i,j) - cell E (i,j)) ((sum_delta_col D E j).symm.trans sum)
        (by linarith) (by constructor <;> linarith [boundD.1, boundD.2, boundE.1, boundE.2])
      exact ((mem_support_delta D E _).mp hb.1) zero
  intro z
  by_contra hnon
  exact empty ⟨z, (mem_support_delta D E z).mpr hnon⟩

theorem boards_eq_of_delta_zero {n : ℕ} (hn : 4 ≤ n) {D E : Board (Fin n)}
    (h : ∀ z, delta D E z = 0) : D = E := by
  let M : ℤ := D.card - E.card
  have hf : (n : ℤ) - 1 ≠ 0 := by omega
  have rows (i : Fin n) : mass D Prod.fst i - mass E Prod.fst i = M := by
    have s := sum_delta_row D E i
    simp only [h, Finset.sum_const_zero] at s
    have q := (mul_eq_zero.mp s.symm).resolve_left hf
    change M - _ = 0 at q
    omega
  have cols (j : Fin n) : mass D Prod.snd j - mass E Prod.snd j = M := by
    have s := sum_delta_col D E j
    simp only [h, Finset.sum_const_zero] at s
    have q := (mul_eq_zero.mp s.symm).resolve_left hf
    change M - _ = 0 at q
    omega
  have total : M = (n : ℤ) * M := by
    calc
      M = ∑ i, (mass D Prod.fst i - mass E Prod.fst i) := by
        simp [M, Finset.sum_sub_distrib, sum_mass]
      _ = (n : ℤ) * M := by simp [rows]
  have hM : M = 0 := by
    apply (mul_eq_zero.mp (show ((n : ℤ) - 1) * M = 0 by linarith)).resolve_left hf
  ext z
  have f := delta_formula D E z
  change delta D E z = M - _ - _ + _ at f
  rw [h z, rows, cols, hM] at f
  have equal : cell D z = cell E z := by omega
  by_cases hd : z ∈ D <;> by_cases he : z ∈ E <;> simp [cell, hd, he] at equal ⊢

theorem separates_of_forest {n : ℕ} (hn : 4 ≤ n) {Q : Board (Fin n)}
    (h : Forest (Finset.univ \ Q)) :
    Separates Q := by
  intro D E hd he observed
  apply boards_eq_of_delta_zero hn (delta_eq_zero_of_forest hn hd he h ?_)
  intro z hz
  have eq := (cofactor_eq_iff hn z hd he).mp (observed z hz)
  simp [delta, eq]

end
end PEqualNP.Outside.L_lib_2643

namespace PEqualNP.Outside.L_lib_2643
noncomputable section
open scoped Classical BigOperators
open SimpleGraph

def incidence {I : Type} (S : Board I) : SimpleGraph (I ⊕ I) where
  Adj x y := match x,y with
    | .inl i, .inr j => (i,j) ∈ S
    | .inr j, .inl i => (i,j) ∈ S
    | _, _ => False
  symm := ⟨fun {x y} => by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

private theorem neighbor_right {I : Type} {S : Board I} {x : I ⊕ I} {i : I}
    (h : (incidence S).Adj (.inl i) x) : ∃ j, x = .inr j := by
  cases x
  · exact False.elim h
  · exact ⟨_, rfl⟩

private theorem neighbor_left {I : Type} {S : Board I} {x : I ⊕ I} {j : I}
    (h : (incidence S).Adj (.inr j) x) : ∃ i, x = .inl i := by
  cases x
  · exact ⟨_, rfl⟩
  · exact False.elim h

private theorem acyclic_has_leaf {I : Type} [Fintype I] {S : Board I}
    (nonempty : S.Nonempty) (acyclic : (incidence S).IsAcyclic) :
    (∃ i : I, (line S Prod.fst i).card = 1) ∨
    (∃ j : I, (line S Prod.snd j).card = 1) := by
  obtain ⟨⟨i,j⟩, hs⟩ := nonempty
  let _ : Nonempty (I ⊕ I) := ⟨.inl i⟩
  have edge : (incidence S).Adj (.inl i) (.inr j) := hs
  obtain ⟨u, v, p, path, maximal⟩ := Walk.exists_isPath_forall_isPath_length_le_length (incidence S)
  have plen : 1 ≤ p.length := by simpa using maximal _ _ edge.toWalk edge.isPath_toWalk
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr plen
  have hsnd : (incidence S).Adj u p.snd := p.adj_snd hnil
  have unique (w : I ⊕ I) (adj : (incidence S).Adj u w) : w = p.snd := by
    apply acyclic.eq_snd_of_adj_start path adj
    by_contra outside
    have lt := maximal _ _ (p.cons adj.symm) (path.cons outside)
    simp at lt
  cases u with
  | inl r =>
    obtain ⟨c, he⟩ := neighbor_right hsnd
    left
    refine ⟨r, Finset.card_eq_one.mpr ⟨(r,c), ?_⟩⟩
    ext ⟨a,b⟩
    rw [mem_line, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, h⟩
      change a = r at h
      subst a
      have eq : Sum.inr b = Sum.inr c := (unique (.inr b) hm).trans he
      simpa using eq
    · intro eq
      rw [eq]
      have edge := hsnd
      rw [he] at edge
      exact ⟨edge, rfl⟩
  | inr c =>
    obtain ⟨r, he⟩ := neighbor_left hsnd
    right
    refine ⟨c, Finset.card_eq_one.mpr ⟨(r,c), ?_⟩⟩
    ext ⟨a,b⟩
    rw [mem_line, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, h⟩
      change b = c at h
      subst b
      have eq : Sum.inl a = Sum.inl r := (unique (.inl a) hm).trans he
      simpa using eq
    · intro eq
      rw [eq]
      have edge := hsnd
      rw [he] at edge
      exact ⟨edge, rfl⟩

private theorem mass_eq_of_nonempty_iff {I : Type} {D E : Board I} (proj : I × I → I) (i : I)
    (hd : ∀ a ∈ D, ∀ b ∈ D, proj a = proj b → a = b)
    (he : ∀ a ∈ E, ∀ b ∈ E, proj a = proj b → a = b)
    (same : (line D proj i).Nonempty ↔ (line E proj i).Nonempty) :
    mass D proj i = mass E proj i := by
  have small {A : Board I} (h : ∀ a ∈ A, ∀ b ∈ A, proj a = proj b → a = b) :
      (line A proj i).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨haa, hai⟩ := (mem_line A proj i a).mp ha
    obtain ⟨hbb, hbi⟩ := (mem_line A proj i b).mp hb
    exact h a haa b hbb (hai.trans hbi.symm)
  have ha := small hd
  have hb := small he
  have iff := Finset.card_pos.trans (same.trans Finset.card_pos.symm)
  have eq : (line D proj i).card = (line E proj i).card := by omega
  simp [mass, eq]

private theorem cycle_matchings {I J : Type} [Fintype I] [Nonempty J] {S : Board I}
    (vertex : J ↪ (I ⊕ I)) (next : Equiv.Perm J)
    (adjacent : ∀ k, (incidence S).Adj (vertex k) (vertex (next k)))
    (noDouble : ∀ k, next (next k) ≠ k) :
    ∃ D E : Board I, Rook D ∧ Rook E ∧ D ⊆ S ∧ E ⊆ S ∧ D ≠ E ∧
      (∀ i, mass D Prod.fst i = mass E Prod.fst i) ∧
      (∀ j, mass D Prod.snd j = mass E Prod.snd j) := by
  let D : Board I := Finset.univ.filter fun z =>
    ∃ k, vertex k = .inl z.1 ∧ vertex (next k) = .inr z.2
  let E : Board I := Finset.univ.filter fun z =>
    ∃ k, vertex k = .inr z.2 ∧ vertex (next k) = .inl z.1
  have dmem (z : I × I) : z ∈ D ↔ ∃ k, vertex k = .inl z.1 ∧ vertex (next k) = .inr z.2 := by simp [D]
  have emem (z : I × I) : z ∈ E ↔ ∃ k, vertex k = .inr z.2 ∧ vertex (next k) = .inl z.1 := by simp [E]
  have dr : Rook D := by
    intro a ha b hb same
    obtain ⟨j, j₁, j₂⟩ := (dmem a).mp ha
    obtain ⟨k, k₁, k₂⟩ := (dmem b).mp hb
    have jk : j = k := by
      rcases same with h | h
      · apply vertex.injective
        rw [j₁, k₁, h]
      · apply next.injective
        apply vertex.injective
        rw [j₂, k₂, h]
    subst k
    exact Prod.ext (Sum.inl.inj (j₁.symm.trans k₁)) (Sum.inr.inj (j₂.symm.trans k₂))
  have er : Rook E := by
    intro a ha b hb same
    obtain ⟨j, j₁, j₂⟩ := (emem a).mp ha
    obtain ⟨k, k₁, k₂⟩ := (emem b).mp hb
    have jk : j = k := by
      rcases same with h | h
      · apply next.injective
        apply vertex.injective
        rw [j₂, k₂, h]
      · apply vertex.injective
        rw [j₁, k₁, h]
    subst k
    exact Prod.ext (Sum.inl.inj (j₂.symm.trans k₂)) (Sum.inr.inj (j₁.symm.trans k₁))
  have ds : D ⊆ S := by
    intro z hz
    obtain ⟨j, h, h'⟩ := (dmem z).mp hz
    have a := adjacent j
    rw [h, h'] at a
    exact a
  have es : E ⊆ S := by
    intro z hz
    obtain ⟨j, h, h'⟩ := (emem z).mp hz
    have a := adjacent j
    rw [h, h'] at a
    exact a
  have rowD (i : I) : (line D Prod.fst i).Nonempty ↔ ∃ k, vertex k = .inl i := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m, eq⟩ := (mem_line D Prod.fst i z).mp hz
      obtain ⟨k, f, _⟩ := (dmem z).mp m
      exact ⟨k, f.trans (congrArg Sum.inl eq)⟩
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := neighbor_right (hk ▸ adjacent k)
      exact ⟨(i,j), (mem_line D Prod.fst i _).mpr ⟨(dmem _).mpr ⟨k, hk, hj⟩, rfl⟩⟩
  have rowE (i : I) : (line E Prod.fst i).Nonempty ↔ ∃ k, vertex k = .inl i := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m, eq⟩ := (mem_line E Prod.fst i z).mp hz
      obtain ⟨k, _, f⟩ := (emem z).mp m
      exact ⟨next k, f.trans (congrArg Sum.inl eq)⟩
    · rintro ⟨k, hk⟩
      have rel := adjacent (next.symm k)
      rw [next.apply_symm_apply, hk] at rel
      obtain ⟨j, hj⟩ := neighbor_right rel.symm
      exact ⟨(i,j), (mem_line E Prod.fst i _).mpr ⟨(emem _).mpr
        ⟨next.symm k, hj, (congrArg vertex (next.apply_symm_apply k)).trans hk⟩, rfl⟩⟩
  have colD (j : I) : (line D Prod.snd j).Nonempty ↔ ∃ k, vertex k = .inr j := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m, eq⟩ := (mem_line D Prod.snd j z).mp hz
      obtain ⟨k, _, f⟩ := (dmem z).mp m
      exact ⟨next k, f.trans (congrArg Sum.inr eq)⟩
    · rintro ⟨k, hk⟩
      have rel := adjacent (next.symm k)
      rw [next.apply_symm_apply, hk] at rel
      obtain ⟨i, hi⟩ := neighbor_left rel.symm
      exact ⟨(i,j), (mem_line D Prod.snd j _).mpr ⟨(dmem _).mpr
        ⟨next.symm k, hi, (congrArg vertex (next.apply_symm_apply k)).trans hk⟩, rfl⟩⟩
  have colE (j : I) : (line E Prod.snd j).Nonempty ↔ ∃ k, vertex k = .inr j := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨m, eq⟩ := (mem_line E Prod.snd j z).mp hz
      obtain ⟨k, f, _⟩ := (emem z).mp m
      exact ⟨k, f.trans (congrArg Sum.inr eq)⟩
    · rintro ⟨k, hk⟩
      obtain ⟨i, hi⟩ := neighbor_left (hk ▸ adjacent k)
      exact ⟨(i,j), (mem_line E Prod.snd j _).mpr ⟨(emem _).mpr ⟨k, hk, hi⟩, rfl⟩⟩
  have dnon : D.Nonempty := by
    obtain ⟨k⟩ := ‹Nonempty J›
    cases hv : vertex k with
    | inl i =>
      obtain ⟨z, h⟩ := (rowD i).mpr ⟨k, hv⟩
      exact ⟨z, ((mem_line _ _ _ _).mp h).1⟩
    | inr j =>
      obtain ⟨z, h⟩ := (colD j).mpr ⟨k, hv⟩
      exact ⟨z, ((mem_line _ _ _ _).mp h).1⟩
  refine ⟨D, E, dr, er, ds, es, ?_, ?_, ?_⟩
  · intro eq
    obtain ⟨z, hz⟩ := dnon
    obtain ⟨k, k₁, k₂⟩ := (dmem z).mp hz
    obtain ⟨l, l₁, l₂⟩ := (emem z).mp (eq ▸ hz)
    have e₁ : next l = k := vertex.injective (l₂.trans k₁.symm)
    have e₂ : next k = l := vertex.injective (k₂.trans l₁.symm)
    exact noDouble k (e₂ ▸ e₁)
  · intro i
    exact mass_eq_of_nonempty_iff Prod.fst i (fun a ha b hb e => dr a ha b hb (Or.inl e))
      (fun a ha b hb e => er a ha b hb (Or.inl e)) ((rowD i).trans (rowE i).symm)
  · intro j
    exact mass_eq_of_nonempty_iff Prod.snd j (fun a ha b hb e => dr a ha b hb (Or.inr e))
      (fun a ha b hb e => er a ha b hb (Or.inr e)) ((colD j).trans (colE j).symm)

private theorem matchings_of_cycle {I : Type} [Fintype I] {S : Board I} {u : I ⊕ I}
    (p : (incidence S).Walk u u) (cycle : p.IsCycle) :
    ∃ D E : Board I, Rook D ∧ Rook E ∧ D ⊆ S ∧ E ⊆ S ∧ D ≠ E ∧
      (∀ i, mass D Prod.fst i = mass E Prod.fst i) ∧
      (∀ j, mass D Prod.snd j = mass E Prod.snd j) := by
  have hlen := cycle.three_le_length
  let _ : NeZero p.length := ⟨by omega⟩
  let v : Fin p.length ↪ (I ⊕ I) :=
    ⟨fun k => p.getVert k.val, fun a b h => Fin.ext
      (cycle.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt a.isLt)
        (by simpa using Nat.le_sub_one_of_lt b.isLt) h)⟩
  let next := finRotate p.length
  apply cycle_matchings v next
  · intro k
    have hadj := p.adj_getVert_succ k.isLt
    have nval : (next k).val = (k.val + 1) % p.length := by
      rw [show next k = k + 1 from finRotate_apply k, Fin.add_def]
      simp [Nat.mod_eq_of_lt (show 1 < p.length by omega)]
    change (incidence S).Adj (p.getVert k.val) (p.getVert (next k).val)
    rw [nval]
    by_cases less : k.val + 1 < p.length
    · rwa [Nat.mod_eq_of_lt less]
    · have eq : k.val + 1 = p.length := by omega
      simp only [eq, Nat.mod_self, Walk.getVert_zero]
      simpa only [eq, Walk.getVert_length] using hadj
  · intro k eq
    have addeq : (k + 1) + 1 = k := by simpa only [next, finRotate_apply] using eq
    have two : (2 : Fin p.length) = 1 + 1 := by
      apply Fin.ext
      change 2 % p.length = (1 % p.length + 1 % p.length) % p.length
      simp [Nat.mod_eq_of_lt (show 1 < p.length by omega)]
    have eq₂ : (2 : Fin p.length) = 0 := by
      apply add_left_cancel (a := k)
      calc
        k + 2 = k + (1 + 1) := congrArg (k + ·) two
        _ = (k + 1) + 1 := (add_assoc ..).symm
        _ = k := addeq
        _ = k + 0 := (add_zero _).symm
    have bad := congrArg Fin.val eq₂
    change 2 % p.length = 0 % p.length at bad
    simp [Nat.mod_eq_of_lt (show 2 < p.length by omega)] at bad

theorem forest_of_separates {n : ℕ} (hn : 4 ≤ n) {Q : Board (Fin n)}
    (sep : Separates Q) : Forest (Finset.univ \ Q) := by
  intro S sub nonempty
  by_contra absent
  have notAcyclic : ¬ (incidence S).IsAcyclic := fun ac => absent (acyclic_has_leaf nonempty ac)
  obtain ⟨_, p, cycle⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp notAcyclic
  obtain ⟨D, E, dr, er, ds, es, different, rows, cols⟩ := matchings_of_cycle p cycle
  apply different
  apply sep D E dr er
  intro z hz
  have noD : z ∉ D := fun h => (Finset.mem_sdiff.mp (sub (ds h))).2 hz
  have noE : z ∉ E := fun h => (Finset.mem_sdiff.mp (sub (es h))).2 hz
  have total : (D.card : ℤ) = E.card := by
    rw [← sum_mass D Prod.fst, ← sum_mass E Prod.fst]
    exact Finset.sum_congr rfl (fun i _ => rows i)
  apply (cofactor_eq_iff hn z dr er).mpr
  have equal : ((survives D z).card : ℤ) = (survives E z).card := by
    rw [survives_card, survives_card, total, rows, cols]
    simp [cell, noD, noE]
  exact_mod_cast equal

end
end PEqualNP.Outside.L_lib_2643

namespace PEqualNP.Outside.L_lib_2643
noncomputable section
open scoped Classical

private theorem leaf_erasure {I : Type} (F : Board I) (proj : I × I → I) {i : I}
    (leaf : (line F proj i).card = 1) :
    ∃ z ∈ F, ((F.erase z).image proj).card < (F.image proj).card := by
  obtain ⟨z, singleton⟩ := Finset.card_eq_one.mp leaf
  have hz := (mem_line F proj i z).mp (singleton ▸ Finset.mem_singleton_self z)
  refine ⟨z, hz.1, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.image_subset_image (Finset.erase_subset _ _), ?_⟩)⟩
  intro eq
  have m : proj z ∈ F.image proj := Finset.mem_image.mpr ⟨z, hz.1, rfl⟩
  rw [← eq] at m
  obtain ⟨a, ha, hproj⟩ := Finset.mem_image.mp m
  have same : a ∈ line F proj i :=
    (mem_line F proj i a).mpr ⟨Finset.mem_of_mem_erase ha, hproj.trans hz.2⟩
  rw [singleton, Finset.mem_singleton] at same
  exact (Finset.ne_of_mem_erase ha) same

private theorem forest_card_used {I : Type} (F : Board I) :
    Forest F → F.Nonempty → F.card + 1 ≤ (F.image Prod.fst).card + (F.image Prod.snd).card := by
  refine Finset.strongInductionOn F ?_
  intro F ih forest nonempty
  have lift {z} (hz : z ∈ F)
      (drop : ((F.erase z).image Prod.fst).card + ((F.erase z).image Prod.snd).card <
        (F.image Prod.fst).card + (F.image Prod.snd).card) :
      F.card + 1 ≤ (F.image Prod.fst).card + (F.image Prod.snd).card := by
    have cardErase := Finset.card_erase_add_one hz
    by_cases hne : (F.erase z).Nonempty
    · have rest := ih _ (Finset.erase_ssubset hz)
        (fun S sub he => forest S (sub.trans (Finset.erase_subset _ _)) he) hne
      omega
    · have zero : (F.erase z).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have rowP := (nonempty.image Prod.fst).card_pos
      have colP := (nonempty.image Prod.snd).card_pos
      omega
  obtain ⟨i, leaf⟩ | ⟨j, leaf⟩ := forest F (fun _ ha => ha) nonempty
  · obtain ⟨z, hz, drop⟩ := leaf_erasure F Prod.fst leaf
    apply lift hz
    have colKeep : ((F.erase z).image Prod.snd).card ≤ (F.image Prod.snd).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
    omega
  · obtain ⟨z, hz, drop⟩ := leaf_erasure F Prod.snd leaf
    apply lift hz
    have rowKeep : ((F.erase z).image Prod.fst).card ≤ (F.image Prod.fst).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
    omega

private theorem forest_max {n : ℕ} (hn : 4 ≤ n) {F : Board (Fin n)} (forest : Forest F) :
    F.card + 1 ≤ 2 * n := by
  by_cases h : F.Nonempty
  · have used := forest_card_used F forest h
    have bound {I : Type} [Fintype I] (A : Board I) (p : I × I → I) :
        (A.image p).card ≤ Fintype.card I := Finset.card_le_univ _
    have cap := Nat.add_le_add (bound F Prod.fst) (bound F Prod.snd)
    have top : Fintype.card (Fin n) + Fintype.card (Fin n) = 2 * n := by simp [two_mul]
    exact used.trans (cap.trans_eq top)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    omega

private theorem cross_forest {n : ℕ} (pivot : Fin n) :
    Forest (Finset.univ \ ((Finset.univ.erase pivot) ×ˢ (Finset.univ.erase pivot))) := by
  intro S sub nonempty
  have cross : ∀ z ∈ S, z.1 = pivot ∨ z.2 = pivot := by
    intro z hz
    have h := (Finset.mem_sdiff.mp (sub hz)).2
    by_cases hr : z.1 = pivot
    · exact Or.inl hr
    · right
      by_contra hc
      exact h (by simp [Finset.mem_product, Finset.mem_erase, hr, hc])
  by_cases off : ∃ z ∈ S, z.1 ≠ pivot
  · obtain ⟨z, hz, hr⟩ := off
    left
    refine ⟨z.1, Finset.card_eq_one.mpr ⟨z, ?_⟩⟩
    ext a
    rw [mem_line, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, eq⟩
      have ah : a.1 ≠ pivot := fun h => hr (eq.symm.trans h)
      exact Prod.ext eq (((cross a ha).resolve_left ah).trans ((cross z hz).resolve_left hr).symm)
    · rintro rfl
      exact ⟨hz, rfl⟩
  · obtain ⟨z, hz⟩ := nonempty
    right
    refine ⟨z.2, Finset.card_eq_one.mpr ⟨z, ?_⟩⟩
    ext a
    rw [mem_line, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, eq⟩
      have sameRow {b : Fin n × Fin n} (hb : b ∈ S) : b.1 = pivot :=
        Classical.not_not.mp fun h => off ⟨b, hb, h⟩
      exact Prod.ext ((sameRow ha).trans (sameRow hz).symm) eq
    · rintro rfl
      exact ⟨hz, rfl⟩

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    (∀ Q : Board (Fin n), Separates Q ↔ Forest (Finset.univ \ Q)) ∧
    (∀ s : ℕ, (∃ Q : Board (Fin n), Q.card ≤ s ∧ Separates Q) ↔ (n - 1)^2 ≤ s) := by
  refine ⟨fun _ => ⟨forest_of_separates hn, separates_of_forest hn⟩, ?_⟩
  intro s
  constructor
  · rintro ⟨Q, size, sep⟩
    have maximum := forest_max hn (forest_of_separates hn sep)
    have total : (Finset.univ \ Q).card + Q.card = n * n := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    have hprod : (n - 1)^2 + (2 * n - 1) = n * n := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring
    omega
  · intro size
    let pivot : Fin n := ⟨0, by omega⟩
    refine ⟨(Finset.univ.erase pivot) ×ˢ (Finset.univ.erase pivot), ?_, ?_⟩
    · simpa [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ pivot), pow_two] using size
    · exact separates_of_forest hn (cross_forest pivot)

end
end PEqualNP.Outside.L_lib_2643

open PEqualNP.Outside.L_lib_2643 in
theorem PEqualNP.Outside.L_lib_2643 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let I := Fin n
  let B := Finset (I × I)
  let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
  let cofactor := fun (D : B) (z : I × I) => (Finset.univ.filter
    (fun π : Equiv.Perm I => π z.1 = z.2 ∧
      ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
  let separates := fun (Q : B) => ∀ D E : B, rook D → rook E →
    (∀ z ∈ Q, cofactor D z = cofactor E z) → D = E
  let forest := fun (F : B) => ∀ S : B, S ⊆ F → S.Nonempty →
    (∃ i : I, (S.filter (fun z => z.1 = i)).card = 1) ∨
    (∃ j : I, (S.filter (fun z => z.2 = j)).card = 1)
  (∀ Q : B, separates Q ↔ forest (Finset.univ \ Q)) ∧
  (∀ s : Nat, (∃ Q : B, Q.card ≤ s ∧ separates Q) ↔ (n-1)^2 ≤ s)) := by
  intro n hn I B rook₀ cofactor₀ separates₀ forest₀
  have cof : cofactor₀ = @cofactor I inferInstance := by
    funext D z
    dsimp only [cofactor₀, cofactor]
    congr 1
    ext π
    simp only [Finset.mem_filter]
  have sep : separates₀ = @Separates I inferInstance := by
    funext Q
    simp only [separates₀, Separates, rook₀, Rook, cof]
    rfl
  have forest : forest₀ = @Forest I := by
    funext F
    dsimp only [forest₀, Forest]
    have row (S : B) (i : I) (d : DecidablePred (fun z : I × I => z.1 = i)) :
        @Finset.filter _ _ d S = line S Prod.fst i := by
      ext z
      simp only [Finset.mem_filter, mem_line]
    have col (S : B) (j : I) (d : DecidablePred (fun z : I × I => z.2 = j)) :
        @Finset.filter _ _ d S = line S Prod.snd j := by
      ext z
      simp only [Finset.mem_filter, mem_line]
    simp only [row, col]
    rfl
  have complement (Q : B) :
      @SDiff.sdiff B (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) Finset.univ Q =
      @SDiff.sdiff (Board (Fin n)) (@Finset.instSDiff _ instDecidableEqProd) Finset.univ Q := by
    ext z
    have mem (d : DecidableEq (I × I)) :
        z ∈ @SDiff.sdiff B (@Finset.instSDiff _ d) Finset.univ Q ↔
          z ∈ (Finset.univ : B) ∧ z ∉ Q := @Finset.mem_sdiff _ d _ _ _
    exact (mem _).trans (mem _).symm
  simpa only [sep, forest, complement] using solution n hn
