import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2731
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
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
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

end
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
open scoped Classical
noncomputable def outsideRows {I : Type} (D : Board I) (j : I) : Finset I :=
  (D.filter (fun z => z.2≠j)).image Prod.fst
theorem replyAsErase {I : Type} [DecidableEq I] (D : Board I) (hD : Rook D) (i j : I) :
    (survives D (i,j)).card=((outsideRows D j).erase i).card := by
  classical
  have e : (survives D (i,j)).image Prod.fst=(outsideRows D j).erase i := by
    ext k
    simp only [outsideRows,Finset.mem_erase,Finset.mem_image,Finset.mem_filter,mem_survives]
    constructor
    · rintro ⟨a,⟨ha,row,col⟩,rfl⟩
      exact ⟨row,a,⟨ha,col⟩,rfl⟩
    · rintro ⟨ne,a,⟨ha,col⟩,rfl⟩
      exact ⟨a,⟨ha,ne,col⟩,rfl⟩
  rw [← e,Finset.card_image_of_injOn]
  intro a ha b hb eq
  exact hD a (survives_subset _ _ ha) b (survives_subset _ _ hb) (Or.inl eq)
theorem eraseEquation {I : Type} [DecidableEq I] (S : Finset I) (i : I) :
    ((S.erase i).card : ℤ)=S.card-(if i∈S then (1 : ℤ) else 0) := by
  by_cases h : i∈S
  · have e := Finset.card_erase_add_one h
    simp only [if_pos h]
    omega
  · simp [h]
theorem eraseReadings {n : Nat} (hn : 4≤n) (q : Fin n) (S T : Finset (Fin n))
    (eq : ∀ i,i≠q → (S.erase i).card=(T.erase i).card) : S=T := by
  classical
  let idx := (Finset.univ : Finset (Fin n)).erase q
  let v (A : Finset (Fin n)) (i : Fin n) : ℤ := if i∈A then 1 else 0
  have sum (A : Finset (Fin n)) : ∑ i∈idx,v A i=(A.card : ℤ)-v A q := by
    have h := Finset.sum_erase_add (s:=Finset.univ) (f:=v A) (Finset.mem_univ q)
    have all : ∑ i,v A i=(A.card : ℤ) := by simp [v,← Finset.sum_filter]
    change ∑ i∈idx,v A i+v A q=∑ i,v A i at h
    rw [all] at h
    omega
  have diff (i : Fin n) (hi : i∈idx) : (S.card : ℤ)-v S i=T.card-v T i := by
    have e := congrArg (fun x : Nat => (x : ℤ)) (eq i (Finset.mem_erase.mp hi).1)
    simpa only [eraseEquation,v] using e
  have h := Finset.sum_congr rfl diff
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sum] at h
  have len : (idx.card : ℤ)=n-1 := by simp [idx,Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1≤n)]
  have bound (A : Finset (Fin n)) : 0≤v A q ∧ v A q≤1 := by simp [v]; split <;> omega
  have a := bound S
  have b := bound T
  have card : S.card=T.card := by
    rw [len] at h
    by_contra neq
    rcases lt_or_gt_of_ne neq with lt|gt
    · have inc : (1 : ℤ)≤(T.card : ℤ)-S.card := by omega
      have prod := mul_le_mul_of_nonneg_left inc (by omega : (0 : ℤ)≤n-2)
      nlinarith
    · have inc : (1 : ℤ)≤(S.card : ℤ)-T.card := by omega
      have prod := mul_le_mul_of_nonneg_left inc (by omega : (0 : ℤ)≤n-2)
      nlinarith
  have flag (i) : v S i=v T i := by
    by_cases e : i=q
    · subst i
      rw [card] at h
      omega
    · have d := diff i (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)
      rw [card] at d
      omega
  ext i
  have h := flag i
  by_cases hs : i∈S <;> by_cases ht : i∈T <;> simp [v,hs,ht] at h ⊢
theorem openingColumn {n : Nat} (hn : 4≤n) (D E : Board (Fin n)) (hD : Rook D) (hE : Rook E)
    (q j : Fin n) (readings : ∀ i,i≠q → cofactor D (i,j)=cofactor E (i,j)) :
    outsideRows D j=outsideRows E j := by
  apply eraseReadings hn q
  intro i hi
  rw [← replyAsErase D hD i j,← replyAsErase E hE i j]
  exact (cofactor_eq_iff hn _ hD hE).mp (readings i hi)
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
noncomputable def decodeReply {n : Nat} (z : Fin n × Fin n) (a : Nat) : Nat := by
  classical
  exact if h : ∃ E : Board (Fin n),Rook E ∧ cofactor E z=a then (survives (Classical.choose h) z).card else 0
theorem decodeCorrect {n : Nat} (hn : 4≤n) (D : Board (Fin n)) (rd : Rook D) (z : Fin n × Fin n) :
    decodeReply z (cofactor D z)=(survives D z).card := by
  classical
  have h : ∃ E : Board (Fin n),Rook E ∧ cofactor E z=cofactor D z := ⟨D,rd,rfl⟩
  unfold decodeReply
  rw [dif_pos h]
  exact (cofactor_eq_iff hn z (Classical.choose_spec h).1 rd).mp (Classical.choose_spec h).2
def translated {n : Nat} (decode : (Fin n × Fin n) → Nat → Nat) (policy : List Nat → Fin n × Fin n) :
    List Nat → List Nat
  | [] => []
  | a::h => let t := translated decode policy h; decode (policy t) a :: t
theorem runTranslate {n : Nat} (hn : 4≤n) (policy : List Nat → Fin n × Fin n) (D : Board (Fin n))
    (rd : Rook D) (k : Nat) :
    translated decodeReply policy (((fun h => cofactor D (policy (translated decodeReply policy h)) :: h)^[k]) []) =
      ((fun h => (survives D (policy h)).card :: h)^[k]) [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [translated,decodeCorrect hn D rd,ih]
theorem querySimulation {n : Nat} (hn : 4≤n) (k : Nat) (policy : List Nat → Fin n × Fin n)
    (good : ∀ D E : Board (Fin n),Rook D → Rook E →
      ((fun h => (survives D (policy h)).card :: h)^[k]) [] =
      ((fun h => (survives E (policy h)).card :: h)^[k]) [] → D=E) :
    ∃ ask : List Nat → Fin n × Fin n, ∀ D E : Board (Fin n),Rook D → Rook E →
      ((fun h => cofactor D (ask h) :: h)^[k]) [] =
      ((fun h => cofactor E (ask h) :: h)^[k]) [] → D=E := by
  refine ⟨fun h => policy (translated decodeReply policy h),?_⟩
  intro D E rd re eq
  apply good D E rd re
  rw [← runTranslate hn policy D rd,← runTranslate hn policy E re]
  exact congrArg (translated decodeReply policy) eq
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem offsetReadings {I : Type} [Fintype I] [DecidableEq I] (hn : 3≤Fintype.card I)
    (q : I) (S T : Finset I) (size : S.card=T.card) (u v : ℤ)
    (readings : ∀ i,i≠q → u-(if i∈S then (1:ℤ) else 0)=v-(if i∈T then 1 else 0)) :
    u=v ∧ S=T := by
  classical
  let f (A : Finset I) (i : I) : ℤ := if i∈A then 1 else 0
  let K := (Finset.univ : Finset I).erase q
  have sum (A : Finset I) : ∑ i∈K,f A i=(A.card : ℤ)-f A q := by
    have h := Finset.sum_erase_add (s:=Finset.univ) (f:=f A) (Finset.mem_univ q)
    have all : ∑ i,f A i=(A.card : ℤ) := by simp [f]
    change ∑ i∈K,f A i+f A q=∑ i,f A i at h
    rw [all] at h
    omega
  have d (i) (hi : i∈K) : u-f S i=v-f T i := readings i (Finset.mem_erase.mp hi).1
  have h := Finset.sum_congr rfl d
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sum,size] at h
  have k : 2≤K.card := by simp [K,Finset.card_erase_of_mem]; omega
  have bound (A : Finset I) : 0≤f A q ∧ f A q≤1 := by simp [f]; split <;> omega
  have b := bound S
  have c := bound T
  have offset : u=v := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have prod := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ)≤v-u) (by positivity : (0 : ℤ)≤K.card)
      nlinarith
    · have prod := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ)≤u-v) (by positivity : (0 : ℤ)≤K.card)
      nlinarith
  refine ⟨offset,?_⟩
  subst v
  ext i
  have e : f S i=f T i := by
    by_cases eq : i=q
    · subst i; omega
    · have hh := d i (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩); omega
  by_cases hs : i∈S <;> by_cases ht : i∈T <;> simp [f,hs,ht] at e ⊢
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
def can {D Q : Type} (read : D → Q → Nat) : Nat → (D → Prop) → Prop
  | 0,P => ∀ a b,P a → P b → a=b
  | k+1,P => ∃ z,∀ v,can read k (fun d => P d ∧ read d z=v)
theorem canMono {D Q : Type} {read : D → Q → Nat} {k} {P S : D → Prop} (sub : ∀ d,S d → P d)
    (w : can read k P) : can read k S := by
  induction k generalizing P S with
  | zero => exact fun a b ha hb => w a b (sub _ ha) (sub _ hb)
  | succ k ih =>
    obtain ⟨z,h⟩ := w
    exact ⟨z,fun v => ih (fun d h => ⟨sub d h.1,h.2⟩) (h v)⟩
theorem canPad {D Q : Type} [Nonempty Q] {read : D → Q → Nat} {k m} {P : D → Prop}
    (w : can read k P) (le : k ≤ m) : can read m P := by
  induction le with
  | refl => exact w
  | step _ ih => exact ⟨Classical.choice inferInstance,fun _ => canMono (fun _ h => h.1) ih⟩
theorem canBatch {D Q : Type} [Nonempty Q] [DecidableEq Q] {read : D → Q → Nat} (s : Finset Q) (k : Nat)
    (P : D → Prop) (cont : ∀ a,P a → can read k (fun b => P b ∧ ∀ z∈s,read b z=read a z)) :
    can read (s.card+k) P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    simp only [Finset.card_empty,zero_add]
    by_cases ex : ∃ a,P a
    · obtain ⟨a,ha⟩ := ex
      exact canMono (fun _ hb => ⟨hb,by simp⟩) (cont a ha)
    · exact canPad (k:=0) (fun a _ ha _ => (ex ⟨a,ha⟩).elim) (Nat.zero_le k)
  | @insert z s hz ih =>
    rw [Finset.card_insert_of_notMem hz,Nat.succ_add]
    refine ⟨z,fun v => ih (fun a => P a ∧ read a z=v) ?_⟩
    intro a ha
    apply canMono _ (cont a ha.1)
    rintro b ⟨⟨pb,rz⟩,matchS⟩
    refine ⟨pb,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with e|h
    · exact e ▸ rz.trans ha.2.symm
    · exact matchS _ h
def history {D Q : Type} (read : D → Q → Nat) (ask : List Nat → Q) (a : D) (k : Nat) :=
  ((fun h => read a (ask h)::h)^[k]) []
theorem policyOfCan {D Q : Type} [Nonempty Q] {read : D → Q → Nat} {k} {P : D → Prop} (w : can read k P) :
    ∃ ask : List Nat → Q, ∀ a b,P a → P b → history read ask a k=history read ask b k → a=b := by
  classical
  induction k generalizing P with
  | zero => exact ⟨fun _ => Classical.choice inferInstance,fun a b ha hb _ => w a b ha hb⟩
  | succ k ih =>
    obtain ⟨z,after⟩ := w
    choose policy good using fun v => ih (after v)
    let ask (h : List Nat) := if e : h=[] then z else policy (h.getLast e) h.dropLast
    have run (a : D) (j : Nat) : history read ask a (j+1)=history read (policy (read a z)) a j ++ [read a z] := by
      induction j with
      | zero => simp [history,ask]
      | succ j h =>
        change ((fun h => read a (ask h)::h)^[j+1+1]) []=_
        rw [Function.iterate_succ_apply']
        change read a (ask (history read ask a (j+1)))::history read ask a (j+1)=_
        rw [h]
        let t := history read (policy (read a z)) a j
        have query : ask (t++[read a z])=policy (read a z) t := by simp [ask]
        change read a (ask (t++[read a z]))::(t++[read a z])=_
        rw [query]
        simp [history,Function.iterate_succ_apply',t]
    refine ⟨ask,fun a b ha hb eq => ?_⟩
    rw [run,run] at eq
    have first : read a z=read b z := by simpa using congrArg List.getLast? eq
    have tr := congrArg List.dropLast eq
    exact good _ a b ⟨ha,rfl⟩ ⟨hb,first.symm⟩ (by simpa [first] using tr)
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem matchSearch {D I J : Type} [DecidableEq I] [DecidableEq J] [Nonempty (I × J)]
    (read : D → (I × J) → Nat) (pick : D → I → J)
    (S : Finset I) (T : Finset J) (sz : S.card=T.card) (P : D → Prop)
    (into : ∀ d,P d → ∀ i∈S,pick d i∈T) (one : ∀ d,P d → ∀ i∈S,∀ j∈S,pick d i=pick d j → i=j)
    (cell : ∀ d e,P d → P e → ∀ i∈S,∀ j∈T,read d (i,j)=read e (i,j) → (pick d i=j ↔ pick e i=j))
    (decode : ∀ d e,P d → P e → (∀ i∈S,pick d i=pick e i) → d=e) :
    can read (S.card.choose 2) P := by
  classical
  induction S using Finset.induction_on generalizing T P with
  | empty =>
    exact fun d e a b => decode d e a b (by simp)
  | @insert i S hi ih =>
    have ts : S.card+1=T.card := by simpa [hi] using sz
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<T.card by omega)
    let probes := (T.erase j).image (fun v => (i,v))
    have ps : probes.card=S.card := by
      rw [show probes.card=(T.erase j).card from Finset.card_image_of_injective _ (fun a b e => congrArg Prod.snd e),
        Finset.card_erase_of_mem hj,← ts]
      omega
    have ii : i∈insert i S := Finset.mem_insert_self _ _
    have inc {u} (hu : u∈S) : u∈insert i S := Finset.mem_insert_of_mem hu
    have bd : (insert i S).card.choose 2 = probes.card+S.card.choose 2 := by
      rw [Finset.card_insert_of_notMem hi,ps,Nat.choose_succ_succ _ 1,Nat.choose_one_right]
    rw [bd]
    apply canBatch
    intro a ha
    let C d := P d ∧ ∀ z∈probes,read d z=read a z
    have fix {d} (hd : C d) : pick d i=pick a i := by
      have localEq (c) (hc : c∈T) (nc : c≠j) : pick d i=c ↔ pick a i=c :=
        cell d a hd.1 ha i ii c hc (hd.2 _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨nc,hc⟩)))
      by_cases nx : pick d i=j
      · by_contra diff
        have ny : pick a i≠j := fun e => diff (nx.trans e.symm)
        exact diff ((localEq _ (into a ha i ii) ny).mpr rfl)
      · exact ((localEq _ (into d hd.1 i ii) nx).mp rfl).symm
    have occupied := into a ha i ii
    apply ih (T.erase (pick a i)) (by rw [Finset.card_erase_of_mem occupied,← ts]; omega) C
    · intro d hd u hu
      apply Finset.mem_erase.mpr
      refine ⟨?_,into d hd.1 u (inc hu)⟩
      intro e
      have same := one d hd.1 u (inc hu) i ii (e.trans (fix hd).symm)
      exact hi (same ▸ hu)
    · intro d hd u hu v hv
      exact one d hd.1 u (inc hu) v (inc hv)
    · intro d e hd he u hu v hv
      exact cell d e hd.1 he.1 u (inc hu) v (Finset.mem_erase.mp hv).2
    · intro d e hd he eq
      apply decode d e hd.1 he.1
      intro u hu
      rcases Finset.mem_insert.mp hu with same|rest
      · exact same ▸ (fix hd).trans (fix he).symm
      · exact eq u rest
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
open scoped Classical
noncomputable def piece {I : Type} (D : Board I) (j : I) := D.filter (fun z => z.2≠j)
noncomputable def cols {I : Type} (D : Board I) (j : I) := (piece D j).image Prod.snd
noncomputable def anchor {I : Type} (D : Board I) (j : I) := (D.filter (fun z => z.2=j)).image Prod.fst
noncomputable def chosen {I : Type} (D : Board I) (j i : I) :=
  if h : ∃ y,y≠j ∧ (i,y)∈D then Classical.choose h else j
noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0
theorem rowInfo {I : Type} (D : Board I) (j i : I) :
    i∈outsideRows D j ↔ ∃ y,y≠j ∧ (i,y)∈D := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,mem,e⟩ := Finset.mem_image.mp h
    exact e ▸ ⟨b,(Finset.mem_filter.mp mem).2,(Finset.mem_filter.mp mem).1⟩
  · rintro ⟨y,neq,hit⟩
    exact Finset.mem_image.mpr ⟨(i,y),Finset.mem_filter.mpr ⟨hit,neq⟩,rfl⟩
theorem colInfo {I : Type} (D : Board I) (j y : I) : y∈cols D j ↔ y≠j ∧ ∃ i,(i,y)∈D := by
  classical
  constructor
  · intro h
    obtain ⟨⟨i,c⟩,mem,e⟩ := Finset.mem_image.mp h
    exact e ▸ ⟨(Finset.mem_filter.mp mem).2,i,(Finset.mem_filter.mp mem).1⟩
  · rintro ⟨neq,i,h⟩
    exact Finset.mem_image.mpr ⟨(i,y),Finset.mem_filter.mpr ⟨h,neq⟩,rfl⟩
theorem anchorInfo {I : Type} (D : Board I) (j i : I) : i∈anchor D j ↔ (i,j)∈D := by
  classical
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,mem,e⟩ := Finset.mem_image.mp h
    have a : u=i := e
    have b : v=j := (Finset.mem_filter.mp mem).2
    exact a ▸ b ▸ (Finset.mem_filter.mp mem).1
  · intro h
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
theorem chosenSpec {I : Type} (D : Board I) (j i : I) (h : i∈outsideRows D j) :
    chosen D j i≠j ∧ (i,chosen D j i)∈D := by
  have ex := (rowInfo _ _ _).mp h
  simpa [chosen,ex] using Classical.choose_spec ex
theorem chosenInto {I : Type} (D : Board I) (j i : I) (h : i∈outsideRows D j) :
    chosen D j i∈cols D j := (colInfo _ _ _).mpr ⟨(chosenSpec _ _ _ h).1,_,(chosenSpec _ _ _ h).2⟩
theorem chosenOne {I : Type} (D : Board I) (rd : Rook D) (j i u : I)
    (h : i∈outsideRows D j) (g : u∈outsideRows D j) (e : chosen D j i=chosen D j u) : i=u :=
  congrArg Prod.fst (rd _ (chosenSpec _ _ _ h).2 _ (chosenSpec _ _ _ g).2 (Or.inr e))
theorem cellInfo {I : Type} (D : Board I) (rd : Rook D) (j i y : I) (ne : y≠j) :
    (i,y)∈D ↔ i∈outsideRows D j ∧ chosen D j i=y := by
  constructor
  · intro h
    have hi := (rowInfo _ _ _).mpr (show ∃ b,b≠j ∧ (i,b)∈D from ⟨y,ne,h⟩)
    exact ⟨hi,congrArg Prod.snd (rd _ (chosenSpec _ _ _ hi).2 _ h (Or.inl rfl))⟩
  · rintro ⟨hi,e⟩
    exact e ▸ (chosenSpec _ _ _ hi).2
theorem decodeBoard {I : Type} (D E : Board I) (rd : Rook D) (re : Rook E) (j : I)
    (r : outsideRows D j=outsideRows E j) (a : anchor D j=anchor E j)
    (f : ∀ i∈outsideRows D j,chosen D j i=chosen E j i) : D=E := by
  classical
  ext ⟨i,y⟩
  by_cases e : y=j
  · subst y
    rw [← anchorInfo D,← anchorInfo E,a]
  · rw [cellInfo D rd _ _ _ e,cellInfo E re _ _ _ e,← r]
    exact and_congr_right (fun h => by rw [f i h])
theorem rookSizes {I : Type} (D : Board I) (rd : Rook D) (j : I) :
    (outsideRows D j).card=(cols D j).card ∧ D.card=(outsideRows D j).card+(anchor D j).card ∧
    (anchor D j).card≤1 ∧ Disjoint (outsideRows D j) (anchor D j) := by
  classical
  have inj (A : Board I) (sub : A⊆D) : (A.image Prod.fst).card=A.card ∧ (A.image Prod.snd).card=A.card :=
    ⟨Finset.card_image_of_injOn (fun _ hx _ hy e => rd _ (sub hx) _ (sub hy) (Or.inl e)),
      Finset.card_image_of_injOn (fun _ hx _ hy e => rd _ (sub hx) _ (sub hy) (Or.inr e))⟩
  have g := inj (piece D j) (Finset.filter_subset _ _)
  have h := inj (D.filter (fun z => z.2=j)) (Finset.filter_subset _ _)
  refine ⟨g.1.trans g.2.symm,?_,?_,?_⟩
  · change D.card=((piece D j).image Prod.fst).card+_
    rw [g.1,anchor,h.1]
    exact (Finset.card_filter_add_card_filter_not (s:=D) (fun z => z.2=j)).symm.trans (Nat.add_comm _ _)
  · apply Finset.card_le_one.mpr
    intro x hx y hy
    exact congrArg Prod.fst (rd _ ((anchorInfo _ _ _).mp hx) _ ((anchorInfo _ _ _).mp hy) (Or.inr rfl))
  · apply Finset.disjoint_left.mpr
    intro i hi ha
    obtain ⟨y,ne,hy⟩ := (rowInfo _ _ _).mp hi
    exact ne (congrArg Prod.snd (rd _ hy _ ((anchorInfo _ _ _).mp ha) (Or.inl rfl)))
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
open scoped Classical
theorem countBit {I : Type} (D : Board I) (rd : Rook D) (j y : I) (ne : y≠j) :
    ((anchor D y).card : ℤ)=bit (y∈cols D j) := by
  classical
  have bound := (rookSizes D rd y).2.2.1
  by_cases h : y∈cols D j
  · obtain ⟨i,hi⟩ := ((colInfo _ _ _).mp h).2
    have pos := Finset.card_pos.mpr (show (anchor D y).Nonempty from ⟨i,(anchorInfo _ _ _).mpr hi⟩)
    simp only [bit,if_pos h]
    omega
  · have emp : anchor D y=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => h ((colInfo _ _ _).mpr ⟨ne,i,(anchorInfo _ _ _).mp hi⟩))
    simp [emp,bit,h]
theorem outsideEq {I : Type} (D : Board I) (rd : Rook D) (j i y : I) (ne : y≠j) :
    i∈outsideRows D y ↔ i∈anchor D j ∨ i∈outsideRows D j ∧ chosen D j i≠y := by
  classical
  rw [rowInfo]
  constructor
  · rintro ⟨v,nv,hv⟩
    by_cases eq : v=j
    · exact Or.inl ((anchorInfo _ _ _).mpr (eq ▸ hv))
    · obtain ⟨hi,f⟩ := (cellInfo D rd _ _ _ eq).mp hv
      exact Or.inr ⟨hi,f ▸ nv⟩
  · rintro (ha|⟨hi,no⟩)
    · exact ⟨j,ne.symm,(anchorInfo _ _ _).mp ha⟩
    · exact ⟨_,no,(chosenSpec _ _ _ hi).2⟩
theorem readLinear {I : Type} [DecidableEq I] (D : Board I) (rd : Rook D) (j i y : I) (ne : y≠j) :
    ((survives D (i,y)).card : ℤ)=(outsideRows D j).card+(anchor D j).card-bit (y∈cols D j)-
      bit (i∈anchor D j ∨ i∈outsideRows D j ∧ chosen D j i≠y) := by
  classical
  rw [replyAsErase D rd,eraseEquation]
  have h := countBit D rd j y ne
  have a := (rookSizes D rd j).2.1
  have b := (rookSizes D rd y).2.1
  have e : bit (i∈outsideRows D y)=bit (i∈anchor D j ∨ i∈outsideRows D j ∧ chosen D j i≠y) := by simp [bit,outsideEq D rd j i y ne]
  rw [← e]
  by_cases hy : i∈outsideRows D y <;> simp only [bit,hy,ite_true,ite_false] at * <;> omega
theorem readOff {I : Type} [DecidableEq I] (D : Board I) (rd : Rook D) (j i y : I) (ne : y≠j) (off : i∉outsideRows D j) :
    ((survives D (i,y)).card : ℤ)=(outsideRows D j).card+((anchor D j).card-bit (i∈anchor D j))-bit (y∈cols D j) := by
  rw [readLinear D rd j i y ne]
  simp only [off,false_and,or_false]
  ring
theorem readOn {I : Type} [DecidableEq I] (D : Board I) (rd : Rook D) (j i y : I) (ne : y≠j) (on : i∈outsideRows D j) :
    ((survives D (i,y)).card : ℤ)=(outsideRows D j).card+(anchor D j).card-bit (y∈cols D j)-1+bit (chosen D j i=y) := by
  have off : i∉anchor D j := Finset.disjoint_left.mp (rookSizes D rd j).2.2.2 on
  rw [readLinear D rd j i y ne]
  by_cases e : chosen D j i=y <;> simp [bit,off,on,e] <;> ring
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem offsetDomain {I : Type} [DecidableEq I] (K : Finset I) (size : 3≤K.card) (q : I) (hq : q∈K)
    (A B : Finset I) (a : A⊆K) (b : B⊆K) (ab : A.card=B.card) (u v : ℤ)
    (reads : ∀ i∈K,i≠q → u-bit (i∈A)=v-bit (i∈B)) : u=v ∧ A=B := by
  classical
  let lift (S : Finset I) := Finset.univ.filter (fun i : ↥K => i.val∈S)
  have mem (S) (i : ↥K) : i∈lift S ↔ i.val∈S := by simp [lift]
  have image (S : Finset I) (sub : S⊆K) : (lift S).image Subtype.val=S := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (mem S i).mp hi
    · intro h
      exact Finset.mem_image.mpr ⟨⟨x,sub h⟩,(mem _ _).mpr h,rfl⟩
  have sz (S) (sub : S⊆K) : (lift S).card=S.card := by
    exact (Finset.card_image_of_injective (lift S) Subtype.val_injective).symm.trans (congrArg Finset.card (image S sub))
  obtain ⟨off,eq⟩ := offsetReadings (I:=↥K) (by simpa using size) ⟨q,hq⟩ (lift A) (lift B)
    ((sz A a).trans (ab.trans (sz B b).symm)) u v (by
      intro i ne
      have h := reads i.val i.property (fun e => ne (Subtype.ext e))
      by_cases ha : i.val∈A <;> by_cases hb : i.val∈B <;> simpa [bit,lift,ha,hb] using h)
  exact ⟨off,(image A a).symm.trans ((congrArg (Finset.image Subtype.val) eq).trans (image B b))⟩
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem matchOffset {D I J : Type} [DecidableEq I] [DecidableEq J] [Nonempty (I × J)]
    (read : D → (I × J) → Nat) (pick : D → I → J) (code : D → ℤ)
    (S : Finset I) (T : Finset J) (sz : S.card=T.card) (large : 3≤S.card) (P : D → Prop)
    (into : ∀ d,P d → ∀ i∈S,pick d i∈T) (one : ∀ d,P d → ∀ i∈S,∀ j∈S,pick d i=pick d j → i=j)
    (cell : ∀ d,P d → ∀ i∈S,∀ j∈T,(read d (i,j) : ℤ)=code d+bit (pick d i=j))
    (decode : ∀ d e,P d → P e → code d=code e → (∀ i∈S,pick d i=pick e i) → d=e) :
    can read (S.card.choose 2) P := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  let probes := (T.erase j).image (fun y => (i,y))
  have ps : probes.card=(S.erase i).card := by
    rw [show probes.card=(T.erase j).card from Finset.card_image_of_injective _ (fun a b e => congrArg Prod.snd e),
      Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi,sz]
  have budget : S.card.choose 2=probes.card+(S.erase i).card.choose 2 := by
    rw [ps,← Finset.card_erase_add_one hi,Nat.choose_succ_succ _ 1,Nat.choose_one_right]
  rw [budget]
  apply canBatch
  intro a ha
  let C d := P d ∧ ∀ z∈probes,read d z=read a z
  have fix (d) (hd : C d) : code d=code a ∧ pick d i=pick a i := by
    have h := offsetDomain T (by omega) j hj {pick d i} {pick a i}
      (Finset.singleton_subset_iff.mpr (into _ hd.1 _ hi)) (Finset.singleton_subset_iff.mpr (into _ ha _ hi))
      (by simp) (-(code d)) (-(code a)) (by
        intro y hy ne
        have e := congrArg (fun v : Nat => (v : ℤ)) (hd.2 _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne,hy⟩)))
        change (read d (i,y) : ℤ)=read a (i,y) at e
        rw [cell d hd.1 i hi y hy,cell a ha i hi y hy] at e
        simp only [Finset.mem_singleton,eq_comm (a:=y)]
        omega)
    exact ⟨neg_inj.mp h.1,Finset.singleton_injective h.2⟩
  apply matchSearch read pick (S.erase i) (T.erase (pick a i)) (by
    rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem (into a ha i hi),sz]) C
  · intro d hd x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => ne (one d hd.1 x mem i hi (e.trans (fix d hd).2.symm)),into d hd.1 x mem⟩
  · intro d hd u hu v hv
    exact one d hd.1 u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
  · intro d e hd he x hx y hy eq
    have r := congrArg (fun z : Nat => (z : ℤ)) eq
    change (read d (x,y) : ℤ)=read e (x,y) at r
    have xm := (Finset.mem_erase.mp hx).2
    have ym := (Finset.mem_erase.mp hy).2
    rw [cell d hd.1 x xm y ym,cell e he.1 x xm y ym,(fix d hd).1,(fix e he).1] at r
    by_cases f : pick d x=y <;> by_cases g : pick e x=y <;> simp [bit,f,g] at r ⊢
  · intro d e hd he same
    apply decode d e hd.1 he.1 ((fix d hd).1.trans (fix e he).1.symm)
    intro x hx
    by_cases xi : x=i
    · exact xi ▸ (fix d hd).2.trans (fix e he).2.symm
    · exact same x (Finset.mem_erase.mpr ⟨xi,hx⟩)
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
noncomputable abbrev oracle {I : Type} (D : Board I) (z : I × I) := (survives D z).card
theorem finishRook {I : Type} [DecidableEq I] [Nonempty I] (j : I) (S T : Finset I) (sz : S.card=T.card)
    (P : Board I → Prop) (ok : ∀ D,P D → Rook D ∧ outsideRows D j=S ∧ cols D j=T)
    (known : ∀ D E,P D → P E → (anchor D j).card=(anchor E j).card → anchor D j=anchor E j)
    (extra : 3≤S.card ∨ ∀ D E,P D → P E → (anchor D j).card=(anchor E j).card) :
    can oracle (S.card.choose 2) P := by
  classical
  let f (D : Board I) := chosen D j
  let code (D : Board I) : ℤ := S.card+(anchor D j).card-2
  have into D (hd : P D) i (hi : i∈S) : f D i∈T := by
    rw [← (ok D hd).2.2]
    exact chosenInto D j i ((ok D hd).2.1.symm ▸ hi)
  have one D (hd : P D) i (hi : i∈S) u (hu : u∈S) : f D i=f D u → i=u :=
    chosenOne D (ok D hd).1 j i u ((ok D hd).2.1.symm ▸ hi) ((ok D hd).2.1.symm ▸ hu)
  have cell D (hd : P D) i (hi : i∈S) y (hy : y∈T) :
      (oracle D (i,y) : ℤ)=code D+bit (f D i=y) := by
    have cy : y∈cols D j := (ok D hd).2.2.symm ▸ hy
    have h := readOn D (ok D hd).1 j i y ((colInfo D j y).mp cy).1 ((ok D hd).2.1.symm ▸ hi)
    rw [(ok D hd).2.1,show bit (y∈cols D j)=1 by simp [bit,cy]] at h
    change (_ : ℤ)= (S.card+(anchor D j).card-2)+bit (chosen D j i=y)
    rw [show (oracle D (i,y) : ℤ)=_ from h]
    ring
  have decode D E (hd : P D) (he : P E) (cc : code D=code E) (hit : ∀ i∈S,f D i=f E i) : D=E := by
    have c : (anchor D j).card=(anchor E j).card := by unfold code at cc; omega
    apply decodeBoard _ _ (ok D hd).1 (ok E he).1 j ((ok D hd).2.1.trans (ok E he).2.1.symm) (known D E hd he c)
    simpa [(ok D hd).2.1,f] using hit
  rcases extra with large|small
  · exact matchOffset oracle f code S T sz large P into one cell decode
  · have equal D E (hd : P D) (he : P E) : code D=code E := by simp [code,small D E hd he]
    apply matchSearch oracle f S T sz P into one _ (fun D E hd he => decode D E hd he (equal _ _ hd he))
    intro D E hd he i hi y hy h
    have eq := congrArg (fun z : Nat => (z : ℤ)) h
    change (oracle D (i,y) : ℤ)=(oracle E (i,y) : ℤ) at eq
    rw [cell _ hd _ hi _ hy,cell _ he _ hi _ hy,equal _ _ hd he] at eq
    by_cases d : f D i=y <;> by_cases e : f E i=y <;> simp [bit,d,e] at eq ⊢
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem lastMember {I : Type} [DecidableEq I] (K A B : Finset I) (q : I) (a : A⊆K) (b : B⊆K)
    (size : A.card=B.card) (seen : ∀ x∈K,x≠q → (x∈A ↔ x∈B)) : A=B := by
  classical
  have eq : A.erase q=B.erase q := by
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨ne,h⟩; exact ⟨ne,(seen x (a h) ne).mp h⟩
    · rintro ⟨ne,h⟩; exact ⟨ne,(seen x (b h) ne).mpr h⟩
  have e := congrArg Finset.card eq
  ext x
  by_cases xq : x=q
  · subst x
    have h := congrArg (fun z : Finset I => (z.card : ℤ)) eq
    change ((A.erase q).card : ℤ)=(B.erase q).card at h
    rw [eraseEquation,eraseEquation,size] at h
    by_cases ha : q∈A <;> by_cases hb : q∈B <;> simp [ha,hb] at h ⊢ <;> omega
  · constructor
    · intro h; exact (seen x (a h) xq).mp h
    · intro h; exact (seen x (b h) xq).mpr h
theorem anchorKnown {I : Type} [DecidableEq I] (K A B : Finset I) (q : I) (a : A⊆K) (b : B⊆K)
    (size : A.card=B.card) (seen : ∀ x∈K,x≠q → (A.card : ℤ)-bit (x∈A)=B.card-bit (x∈B)) : A=B := by
  apply lastMember K A B q a b size
  intro x hx ne
  have e := seen x hx ne
  rw [size] at e
  by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp [bit,ha,hb] at e ⊢ <;> omega
theorem anchorAll {I : Type} [DecidableEq I] (K A B : Finset I) (q : I) (hq : q∈K) (large : 3≤K.card)
    (a : A⊆K) (b : B⊆K) (sa : A.card≤1) (sb : B.card≤1)
    (seen : ∀ x∈K,x≠q → (A.card : ℤ)-bit (x∈A)=B.card-bit (x∈B)) : A=B := by
  classical
  apply anchorKnown K A B q a b _ seen
  have impossible (C : Finset I) (cs : C.card≤1) (all : ∀ x∈K.erase q,x∈C) : False := by
    have e := Finset.card_le_card (show K.erase q⊆C from all)
    rw [Finset.card_erase_of_mem hq] at e
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have ea : A=∅ := Finset.card_eq_zero.mp (by omega)
    have ss : B.card=1 := by omega
    apply impossible B sb
    intro x hx
    have h := seen x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
    by_contra miss
    simp [ea,ss,bit,miss] at h
  · have eb : B=∅ := Finset.card_eq_zero.mp (by omega)
    have ss : A.card=1 := by omega
    apply impossible A sa
    intro x hx
    have h := seen x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
    by_contra miss
    simp [eb,ss,bit,miss] at h
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem thirdStage {n : Nat} (hn : 5≤n) (j i y : Fin n) (yj : y≠j) (S T : Finset (Fin n))
    (sz : S.card=T.card) (iOff : i∉S) (room : S.card+2≤n) (P : Board (Fin n) → Prop)
    (ok : ∀ D,P D → Rook D ∧ outsideRows D j=S ∧ cols D j=T)
    (offset : ∀ D E,P D → P E → ((anchor D j).card : ℤ)-bit (i∈anchor D j)=(anchor E j).card-bit (i∈anchor E j)) :
    can oracle (n-S.card-2+S.card.choose 2) P := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let K := Sᶜ
  have ks : K.card=n-S.card := by simp [K,Finset.card_compl]
  have ki : i∈K := Finset.mem_compl.mpr iOff
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<(K.erase i).card by rw [Finset.card_erase_of_mem ki,ks]; omega)
  obtain ⟨qi,qmem⟩ := Finset.mem_erase.mp hq
  let B := (K.erase q).erase i
  let probes := B.image (fun x => (x,y))
  have ps : probes.card=n-S.card-2 := by
    rw [show probes.card=B.card from Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
    simp [B,Finset.card_erase_of_mem,ki,qmem,qi.symm,ks]; omega
  rw [← ps]
  apply canBatch
  intro a ha
  let C d := P d ∧ ∀ z∈probes,oracle d z=oracle a z
  have sub D (h : P D) : anchor D j⊆K := by
    intro x hx
    apply Finset.mem_compl.mpr
    intro hit
    exact Finset.disjoint_left.mp (rookSizes D (ok D h).1 j).2.2.2 ((ok D h).2.1.symm ▸ hit) hx
  have read D (hd : C D) x (hx : x∈K) (ne : x≠q) :
      ((anchor D j).card : ℤ)-bit (x∈anchor D j)=(anchor a j).card-bit (x∈anchor a j) := by
    by_cases xi : x=i
    · exact xi ▸ offset D a hd.1 ha
    · have xb : x∈B := Finset.mem_erase.mpr ⟨xi,Finset.mem_erase.mpr ⟨ne,hx⟩⟩
      have e := congrArg (fun v : Nat => (v : ℤ)) (hd.2 _ (Finset.mem_image_of_mem _ xb))
      change ((survives D (x,y)).card : ℤ)=(survives a (x,y)).card at e
      have off : x∉S := Finset.mem_compl.mp hx
      rw [readOff D (ok D hd.1).1 j x y yj (by simpa [(ok D hd.1).2.1] using off),
        readOff a (ok a ha).1 j x y yj (by simpa [(ok a ha).2.1] using off),
        (ok D hd.1).2.1,(ok a ha).2.1,(ok D hd.1).2.2,(ok a ha).2.2] at e
      omega
  have cmp D E (hd : C D) (he : C E) x (hx : x∈K) (ne : x≠q) :=
    (read D hd x hx ne).trans (read E he x hx ne).symm
  apply finishRook j S T sz C (fun D hd => ok D hd.1)
  · intro D E hd he cs
    exact anchorKnown K _ _ q (sub _ hd.1) (sub _ he.1) cs (cmp D E hd he)
  · by_cases large : 3≤K.card
    · right
      intro D E hd he
      exact congrArg Finset.card (anchorAll K _ _ q qmem large (sub _ hd.1) (sub _ he.1)
        (rookSizes D (ok D hd.1).1 j).2.2.1 (rookSizes E (ok E he.1).1 j).2.2.1 (cmp D E hd he))
    · exact Or.inl (by omega)
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem secondStage {n : Nat} (hn : 5≤n) (j : Fin n) (S : Finset (Fin n)) (room : S.card+2≤n)
    (P : Board (Fin n) → Prop) (ok : ∀ D,P D → Rook D ∧ outsideRows D j=S) :
    can oracle ((n-2)+(n-S.card-2+S.card.choose 2)) P := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let K := (Finset.univ : Finset (Fin n)).erase j
  have ks : K.card=n-1 := by simp [K,Finset.card_erase_of_mem]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<K.card by omega)
  obtain ⟨i,ih⟩ := Finset.card_pos.mp (show 0<Sᶜ.card by rw [Finset.card_compl,Fintype.card_fin]; omega)
  have iOff := Finset.mem_compl.mp ih
  let probes := (K.erase y).image (fun x => (i,x))
  have ps : probes.card=n-2 := by
    rw [show probes.card=(K.erase y).card from Finset.card_image_of_injective _ (fun a b eq => congrArg Prod.snd eq),
      Finset.card_erase_of_mem hy,ks]
    omega
  rw [← ps]
  apply canBatch
  intro a ha
  let C d := P d ∧ ∀ z∈probes,oracle d z=oracle a z
  let off D : ℤ := (anchor D j).card-bit (i∈anchor D j)
  have sub D : cols D j⊆K := fun c h => Finset.mem_erase.mpr ⟨((colInfo D j c).mp h).1,Finset.mem_univ _⟩
  have sz D (h : P D) : S.card=(cols D j).card := (ok D h).2 ▸ (rookSizes D (ok D h).1 j).1
  have info D (hd : C D) : off D=off a ∧ cols D j=cols a j := by
    apply offsetDomain K (by omega) y hy _ _ (sub _) (sub _) ((sz D hd.1).symm.trans (sz a ha)) (off D) (off a)
    intro c hc ne
    have mem : (i,c)∈probes := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne,hc⟩)
    have e := congrArg (fun z : Nat => (z : ℤ)) (hd.2 _ mem)
    change ((survives D (i,c)).card : ℤ)=(survives a (i,c)).card at e
    have cj := (Finset.mem_erase.mp hc).1
    rw [readOff D (ok D hd.1).1 j i c cj (by simpa [(ok D hd.1).2] using iOff),
      readOff a (ok a ha).1 j i c cj (by simpa [(ok a ha).2] using iOff),(ok D hd.1).2,(ok a ha).2] at e
    unfold off
    omega
  exact thirdStage hn j i y (Finset.mem_erase.mp hy).1 S (cols a j) (sz a ha) iOff room C
    (fun D hd => ⟨(ok D hd.1).1,(ok D hd.1).2,(info D hd).2⟩)
    (fun D E hd he => (info D hd).1.trans (info E he).1.symm)
theorem queryBudget {n a : Nat} (hn : 5≤n) (ha : a+2≤n) :
    (n-1)+(n-2)+(n-a-2)+a.choose 2 ≤ n.choose 2 := by
  rw [Nat.choose_two_right,Nat.choose_two_right]
  have mul : (a : ℤ)*((a:ℤ)-3) ≤ ((n:ℤ)-2)*((n:ℤ)-5) := by
    by_cases sm : a≤3
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans (mul_nonneg (by omega) (by omega))
    · exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have prod (k : Nat) : (k*(k-1) : ℤ) = ((k*(k-1) : Nat) : ℤ) := by
    cases k with
    | zero => simp
    | succ k => simp
  have bound : a*(a-1)+2*((n-1)+(n-2)+(n-a-2)) ≤ n*(n-1) := by
    apply Int.ofNat_le.mp
    push_cast
    have a1 := prod a
    have n1 := prod n
    push_cast at a1 n1
    have n2 : ((n-2 : Nat) : ℤ)=(n:ℤ)-2 := by omega
    have n3 : ((n-a-2 : Nat) : ℤ)=(n:ℤ)-a-2 := by omega
    have n4 : ((n-1 : Nat) : ℤ)=(n:ℤ)-1 := by omega
    nlinarith
  omega
end PEqualNP.Outside.L_lib_2731

namespace PEqualNP.Outside.L_lib_2731
theorem winning {n : Nat} (hn : 5≤n) : can (oracle (I:=Fin n)) (n.choose 2) Rook := by
  classical
  let j : Fin n := ⟨0,by omega⟩
  letI : Nonempty (Fin n) := ⟨j⟩
  let K := (Finset.univ : Finset (Fin n)).erase j
  let probes := K.image (fun x => (x,j))
  have ks : K.card=n-1 := by simp [K,Finset.card_erase_of_mem]
  have ps : probes.card=n-1 := (Finset.card_image_of_injective K (fun _ _ e => congrArg Prod.fst e)).trans ks
  have total : probes.card+(n-1).choose 2=n.choose 2 := by
    have h := Nat.choose_succ_succ (n-1) 1
    rw [Nat.choose_one_right] at h
    simpa [ps,Nat.sub_add_cancel (by omega : 1≤n)] using h.symm
  rw [← total]
  apply canBatch
  intro a ra
  let S := outsideRows a j
  let P (D : Board (Fin n)) := Rook D ∧ ∀ z∈probes,oracle D z=oracle a z
  have ok D (h : P D) : Rook D ∧ outsideRows D j=S := by
    refine ⟨h.1,eraseReadings (by omega) j _ _ ?_⟩
    intro i ne
    rw [← replyAsErase D h.1 i j,← replyAsErase a ra i j]
    exact h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩))
  have colsSub D : cols D j⊆K := fun x hx => Finset.mem_erase.mpr ⟨((colInfo _ _ _).mp hx).1,Finset.mem_univ _⟩
  have sz D (hd : P D) : S.card=(cols D j).card := (ok D hd).2 ▸ (rookSizes D hd.1 j).1
  have sBound : S.card≤n-1 := by
    rw [← ks,(rookSizes a ra j).1]
    exact Finset.card_le_card (colsSub a)
  by_cases dense : S.card=n-1
  · rw [← dense]
    apply finishRook j S K (dense.trans ks.symm) P
    · intro D hd
      exact ⟨hd.1,(ok D hd).2,Finset.eq_of_subset_of_card_le (colsSub D) (by rw [ks,← sz D hd,dense])⟩
    · intro D E hd he sizes
      have sub F (hf : P F) : anchor F j⊆Sᶜ := by
        intro x hx
        exact Finset.mem_compl.mpr (fun hit => Finset.disjoint_left.mp (rookSizes F hf.1 j).2.2.2 ((ok F hf).2.symm ▸ hit) hx)
      have cap : Sᶜ.card=1 := by rw [Finset.card_compl,Fintype.card_fin,dense]; omega
      by_cases emp : (anchor D j).card=0
      · exact (Finset.card_eq_zero.mp emp).trans (Finset.card_eq_zero.mp (sizes.symm.trans emp)).symm
      · have d := Finset.eq_of_subset_of_card_le (sub D hd) (by omega)
        have e := Finset.eq_of_subset_of_card_le (sub E he) (by omega)
        exact d.trans e.symm
    · exact Or.inl (by omega)
  · have room : S.card+2≤n := by omega
    have bound := queryBudget hn room
    rw [← total,ps] at bound
    exact canPad (secondStage hn j S room P ok) (by omega)
end PEqualNP.Outside.L_lib_2731

open PEqualNP.Outside.L_lib_2731 in
theorem PEqualNP.Outside.L_lib_2731 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let I := Fin n
  let B := Finset (I × I)
  let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
  let cnt := fun (D : B) (z : I × I) => (Finset.univ.filter
    (fun π : Equiv.Perm I => π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
  ∃ ask : List Nat → I × I,
    let transcript := fun (D : B) =>
      ((fun h : List Nat => cnt D (ask h) :: h)^[n.choose 2]) []
    ∀ D E : B, rook D → rook E → transcript D = transcript E → D = E) := by
  classical
  intro n hn I B rook cnt
  have cof : cnt = @cofactor I inferInstance := by
    funext D z
    dsimp only [cnt,cofactor]
    congr 1
    ext π
    simp only [Finset.mem_filter]
  rw [cof]
  obtain ⟨policy,good⟩ : ∃ policy : List Nat → I × I,∀ D E : Board I,Rook D → Rook E →
      ((fun h => (survives D (policy h)).card :: h)^[n.choose 2]) [] =
      ((fun h => (survives E (policy h)).card :: h)^[n.choose 2]) [] → D=E := by
    letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    exact policyOfCan (winning hn)
  exact querySimulation (by omega) _ policy good
