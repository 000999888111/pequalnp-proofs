import PEqualNP.Library.Helpers.GraphSampleDistance
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import PEqualNP.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace PEqualNP.Outside.L_meta_60496

namespace Score

open scoped BigOperators

abbrev Word (n : Nat) := Finset (Fin n)

def without {n : Nat} (i : Fin n) : Finset (Word n) :=
  Finset.univ.filter fun x => i ∉ x

def pairMargin {n : Nat} (w : Word n → Nat) (i : Fin n) : Nat :=
  (without i).sum fun x => min (w x) (w (insert i x))

lemma partition_missing {n : Nat} (i b : Fin n) (h : i ≠ b) :
    without b = ((without b).filter (fun x => i ∉ x)) ∪
      (((without b).filter (fun x => i ∉ x)).image (insert i)) := by
  classical
  ext x
  simp only [without, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · intro hb
    by_cases hi : i ∈ x
    · exact Or.inr ⟨x.erase i, ⟨by simp [hb], by simp⟩, Finset.insert_erase hi⟩
    · exact Or.inl ⟨hb, hi⟩
  · rintro (⟨hb, _⟩ | ⟨y, ⟨hb, _⟩, rfl⟩)
    · exact hb
    · simpa [h, Ne.symm h] using hb

lemma sum_missing {n : Nat} (i b : Fin n) (h : i ≠ b) (f : Word n → Nat) :
    (without b).sum f = ((without b).filter (fun x => i ∉ x)).sum
      (fun x => f x + f (insert i x)) := by
  classical
  let D := (without b).filter (fun x => i ∉ x)
  change (without b).sum f = D.sum (fun x => f x + f (insert i x))
  have hd : Disjoint D (D.image (insert i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz'
    exact (Finset.mem_filter.mp hz).2 (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (D : Set (Word n)) := by
    intro x hx y hy eq
    have e := congrArg (fun z : Word n => z.erase i) eq
    simpa only [Finset.erase_insert (Finset.mem_filter.mp hx).2,
      Finset.erase_insert (Finset.mem_filter.mp hy).2] using e
  calc
    (without b).sum f = (D ∪ D.image (insert i)).sum f := by
      exact congrArg (fun A : Finset (Word n) => A.sum f) (partition_missing i b h)
    _ = D.sum (fun x => f x + f (insert i x)) := by
      rw [Finset.sum_union hd, Finset.sum_image inj, Finset.sum_add_distrib]

lemma pair_dominance {n : Nat} (w : Word n → Nat) (b : Fin n) (t : Nat)
    (balance : ∀ x : Word n, b ∉ x → w x + w (insert b x) = t) (i : Fin n) :
    pairMargin w b ≤ pairMargin w i := by
  classical
  by_cases h : i = b
  · simp [h]
  unfold pairMargin
  rw [sum_missing i b h, sum_missing b i (Ne.symm h)]
  have s : ((without b).filter fun x => i ∉ x) = ((without i).filter fun x => b ∉ x) := by
    ext x
    simp [without, and_comm]
  rw [←s]
  apply Finset.sum_le_sum
  intro x hx
  have bi : b ∉ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have bn : b ∉ insert i x := by simp [bi, h, Ne.symm h]
  have hl := balance x bi
  have hr := balance (insert i x) bn
  have c : insert b (insert i x) = insert i (insert b x) := by
    rw [Finset.insert_comm]
  rw [←c]
  omega

lemma sum_all_pairs {n : Nat} (i : Fin n) (f : Word n → Nat) :
    (∑ x, f x) = (without i).sum (fun x => f x + f (insert i x)) := by
  classical
  have un : (Finset.univ : Finset (Word n)) = without i ∪ (without i).image (insert i) := by
    ext x
    simp only [without, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, true_iff]
    by_cases hx : i ∈ x
    · exact Or.inr ⟨x.erase i, by simp, Finset.insert_erase hx⟩
    · exact Or.inl hx
  have dis : Disjoint (without i) ((without i).image (insert i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz'
    exact (Finset.mem_filter.mp hz).2 (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (without i : Set (Word n)) := by
    intro x hx y hy e
    have ee := congrArg (fun z : Word n => z.erase i) e
    simpa only [Finset.erase_insert (Finset.mem_filter.mp hx).2,
      Finset.erase_insert (Finset.mem_filter.mp hy).2] using ee
  rw [un, Finset.sum_union dis, Finset.sum_image inj, Finset.sum_add_distrib]

lemma pair_survives_iff {n : Nat} (w : Word n → Nat) (i : Fin n) (D : Nat) :
    (∀ lost : Word n → Nat, (∑ x, lost x) < D →
      ∃ x : Word n, i ∉ x ∧ lost x < w x ∧ lost (insert i x) < w (insert i x)) ↔
    D ≤ pairMargin w i := by
  classical
  constructor
  · intro valid
    by_contra! h
    let lost (x : Word n) : Nat := if i ∈ x then
      (if w (x.erase i) ≤ w x then 0 else w x)
      else (if w x ≤ w (insert i x) then w x else 0)
    have low (x : Word n) (hx : i ∉ x) :
        lost x = if w x ≤ w (insert i x) then w x else 0 := by simp [lost, hx]
    have high (x : Word n) (hx : i ∉ x) :
        lost (insert i x) = if w x ≤ w (insert i x) then 0 else w (insert i x) := by
      simp [lost, Finset.erase_insert hx]
    have budget : (∑ x, lost x) = pairMargin w i := by
      rw [sum_all_pairs i lost]
      apply Finset.sum_congr rfl
      intro x hm
      have hx : i ∉ x := (Finset.mem_filter.mp hm).2
      rw [low x hx, high x hx]
      split <;> omega
    obtain ⟨x,hx,l,r⟩ := valid lost (budget.trans_lt h)
    rw [low x hx] at l
    rw [high x hx] at r
    split at l <;> simp_all
  · intro h lost small
    by_contra! fail
    have bound : pairMargin w i ≤ ∑ x, lost x := by
      rw [sum_all_pairs i lost]
      apply Finset.sum_le_sum
      intro x hx
      have no : lost x < w x → w (insert i x) ≤ lost (insert i x) :=
        fail x (Finset.mem_filter.mp hx).2
      by_cases hh : lost x < w x
      · have a := no hh
        omega
      · omega
    omega

lemma robust_pairs {n : Nat} (w : Word n → Nat) (b : Fin n) (t D : Nat)
    (balance : ∀ x : Word n, b ∉ x → w x + w (insert b x) = t) :
    (∀ lost : Word n → Nat, (∑ x, lost x) < D → ∀ i : Fin n,
      ∃ x : Word n, i ∉ x ∧ lost x < w x ∧ lost (insert i x) < w (insert i x)) ↔
    D ≤ pairMargin w b := by
  constructor
  · intro h
    exact (pair_survives_iff w b D).mp (fun lost ht => h lost ht b)
  · intro h lost ht i
    exact (pair_survives_iff w i D).mpr (h.trans (pair_dominance w b t balance i)) lost ht


open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable section

def bit {n : Nat} (i : Fin n) (x : Word n) : Bool := decide (i∈x)
def inv {n : Nat} (i : Fin n) (x : Word n) : Bool := !(bit i x)
def need (n : Nat) : Finset (Word n → Bool) := Finset.univ.image inv
def raw (n : Nat) : Finset (Word n → Bool) :=
    {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
def bank {n : Nat} (S : Word n) := (raw n ∪ S.image inv).toList
def fitsAt {n : Nat} (A : Finset (Word n)) (S : Word n) (p : Nat) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (bank S).length C ∧
    C.output < (bank S).length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need n,
    ∃ j < (bank S).length+C.size, ∀ x ∈ A,
      (C.wires ((bank S).map (fun g => g x))).getD j false = f x

def keeps {n : Nat} (A : Finset (Word n)) :=
  ∀ S p, fitsAt A S p ↔ (∀ i, i∈S) ∧ n-S.card ≤ p

def fitsU {n : Nat} (A : Finset (Word n)) (S : Word n) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (bank S).length C ∧
    C.output < (bank S).length+C.size ∧ ∀ f ∈ need n,
    ∃ j < (bank S).length+C.size, ∀ x ∈ A,
      (C.wires ((bank S).map (fun g => g x))).getD j false = f x

lemma full_fit {n : Nat} (A : Finset (Word n)) (p : Nat) : fitsAt A Finset.univ p := by
  have h0 : (fun _ : Word n => false) ∈ (bank (Finset.univ : Word n)) := by
    simp [bank, raw]
  obtain ⟨j,hj,_⟩ := List.mem_iff_getElem.mp h0
  refine ⟨⟨[],j⟩, by simp [Monotone2],by simp [NestedCover.ReadsBack], ?_,?_,?_⟩
  · simpa [Circuit.size] using hj
  · simp [Circuit.size]
  intro f hf
  have h : f ∈ bank (Finset.univ : Word n) := by
    simpa [bank,need] using (show f ∈ raw n ∨ f ∈ need n from Or.inr hf)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  refine ⟨i,by simpa [Circuit.size] using hi,?_⟩
  intro x hx
  change (((bank (Finset.univ : Word n)).map (fun g => g x))).getD i false = f x
  have li : i < ((bank (Finset.univ : Word n)).map (fun g => g x)).length := by simpa
  rw [List.getD_eq_getElem _ _ li, List.getElem_map, eq]

lemma keeps_iff_uniform {n : Nat} (A : Finset (Word n)) :
    keeps A ↔ ∀ S : Word n, fitsU A S ↔ ∀ i, i∈S := by
  have full (S : Word n) : (∀ i, i ∈ S) ↔ S=Finset.univ := by
    constructor
    · intro h; ext i; simp [h i]
    · rintro rfl i; simp
  constructor
  · intro K S
    constructor
    · rintro ⟨C,hm,hr,ho,hw⟩
      exact ((K S C.size).mp ⟨C,hm,hr,ho,le_rfl,hw⟩).1
    · intro h
      rw [full S] at h
      subst S
      obtain ⟨C,hm,hr,ho,_,hw⟩ := full_fit A 0
      exact ⟨C,hm,hr,ho,hw⟩
  · intro K S p
    constructor
    · rintro ⟨C,hm,hr,ho,_,hw⟩
      have h := (K S).mp ⟨C,hm,hr,ho,hw⟩
      refine ⟨h,?_⟩
      rw [full S] at h
      simp [h]
    · rintro ⟨h,_⟩
      rw [full S] at h
      subst S
      exact full_fit A p

lemma keeps_iff_pairs {n : Nat} (A : Finset (Word n)) :
    keeps A ↔ ∀ i : Fin n, ∃ x ∈ A, i ∉ x ∧ insert i x ∈ A := by
  rw [keeps_iff_uniform]
  have prop (V : Word n) : (∀ e ∈ (∅ : Finset (Fin n × Fin n)), e.1∈V ↔ e.2∈V) ↔
    ∀ i j : Fin n, id i=id j → (i∈V ↔ j∈V) := by simp
  have inv_eq (i : Fin n) : (fun x : Word n => decide (i∉x)) = inv i := by
    funext x
    by_cases h : i∈x <;> simp [inv,bit,h]
  have hneg (i : Fin n) : (fun x : Word n => decide (i∉x)) ∈ need n := by
    rw [inv_eq]
    exact Finset.mem_image_of_mem inv (Finset.mem_univ i)
  have I := (PEqualNP.GraphSeedSamples.criterion n n ∅ id (fun x => ⟨x,rfl⟩) prop (need n) hneg).1 A
  simp only [Finset.image_empty, Finset.union_empty, id_eq] at I
  have block (i : Fin n) : Finset.univ.filter (fun j : Fin n => j = i) = {i} := by ext j; simp
  have bi : (fun (i : Fin n) (x : Word n) => decide (i∈x)) = @bit n := by
    funext i x; by_cases h : i ∈ x <;> simp [bit,h]
  have iv : (fun (i : Fin n) (x : Word n) => !decide (i∈x)) = @inv n := by
    funext i x; by_cases h : i ∈ x <;> simp [inv,bit,h]
  simp only [block, bi] at I
  unfold fitsU bank raw
  rw [←iv]
  simpa [Finset.disjoint_singleton_right,
    Finset.union_singleton, exists_eq_right] using I


open scoped BigOperators

def valid {n : Nat} (D : Nat) (w : Word n → Nat) : Prop :=
  ∀ lost : Word n → Nat, (∑ x, lost x) < D →
    keeps (Finset.univ.filter (fun x => lost x < w x))

lemma valid_iff {n : Nat} (w : Word n → Nat) (b : Fin n) (t D : Nat)
    (balance : ∀ x : Word n, b ∉ x → w x + w (insert b x) = t) :
    valid D w ↔ D ≤ pairMargin w b := by
  have eq := robust_pairs w b t D balance
  unfold valid
  simp only [keeps_iff_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  simpa [and_comm, and_left_comm, and_assoc] using eq

variable {n P K : Nat}

def lo (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) (j : Fin P) : Word n := row j

def hi (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) (j : Fin P) : Word n :=
  insert b (lo b row j)

def block (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) (c : Finset (Fin P)) : Finset (Word n) :=
  c.image (lo b row) ∪ (Finset.univ \ c).image (hi b row)

def weight (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) (x : Word n) : Nat :=
  (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block b row (Finset.univ.filter (fun j => i ∈ F j)))).card

lemma lo_inj (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) : Function.Injective (lo b row) :=
  fun _ _ h => row.injective (Subtype.ext h)

lemma hi_inj (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) : Function.Injective (hi b row) := by
  intro i j hj
  have H : (hi b row i).erase b = (hi b row j).erase b := congrArg (fun z : Word n => z.erase b) hj
  apply lo_inj b row
  have pi : b ∉ lo b row i := (row i).property
  have pj : b ∉ lo b row j := (row j).property
  simpa only [hi, Finset.erase_insert pi, Finset.erase_insert pj] using H

lemma lo_mem_block (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (c : Finset (Fin P)) (j : Fin P) : lo b row j ∈ block b row c ↔ j ∈ c := by
  classical
  simp only [block,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (⟨u,hu,eq⟩|⟨u,hu,eq⟩)
    · exact lo_inj b row eq ▸ hu
    · have bad : b ∈ lo b row j := eq ▸ Finset.mem_insert_self _ _
      exact ((row j).property bad).elim
  · exact fun h => Or.inl ⟨j,h,rfl⟩

lemma hi_mem_block (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (c : Finset (Fin P)) (j : Fin P) : hi b row j ∈ block b row c ↔ j ∉ c := by
  classical
  simp only [block,Finset.mem_union,Finset.mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨u,hu,eq⟩|⟨u,hu,eq⟩)
    · have bad : b ∈ lo b row u := eq.symm ▸ Finset.mem_insert_self _ _
      exact ((row u).property bad).elim
    · exact hi_inj b row eq ▸ hu
  · exact fun h => Or.inr ⟨j,h,rfl⟩

lemma lo_weight (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) (j : Fin P) :
    weight b row F H (lo b row j) = (F j \ H).card := by
  classical
  unfold weight
  congr 1
  ext i
  simp [lo_mem_block,and_comm]

lemma hi_weight (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) (j : Fin P) :
    weight b row F H (hi b row j) = ((Finset.univ \ H) \ F j).card := by
  classical
  unfold weight
  congr 1
  ext i
  simp [hi_mem_block]

lemma weight_total (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) (x : Word n) (hb : b ∉ x) :
    weight b row F H x + weight b row F H (insert b x) = K - H.card := by
  classical
  obtain ⟨j,hj⟩ := row.surjective ⟨x,hb⟩
  have e : lo b row j = x := congrArg Subtype.val hj
  rw [←e,lo_weight,show insert b (lo b row j) = hi b row j from rfl,hi_weight]
  let U := (Finset.univ : Finset (Fin K)) \ H
  have s : F j \ H ⊆ U := by intro i hi; simpa [U] using (Finset.mem_sdiff.mp hi).2
  have v : U \ F j = U \ (F j \ H) := by ext i; simp [U]; tauto
  rw [show (Finset.univ \ H) \ F j = U \ (F j \ H) from v, Finset.card_sdiff_of_subset s]
  have le := Finset.card_le_card s
  have cardU : U.card = K - H.card := by simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ H)]
  omega

lemma margin_reindex (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) (w : Word n → Nat) :
    pairMargin w b = ∑ j : Fin P, min (w (lo b row j)) (w (hi b row j)) := by
  classical
  have cov : Finset.univ.image (lo b row) = without b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, without, Finset.mem_filter]
    constructor
    · rintro ⟨j,rfl⟩
      exact (row j).property
    · intro hx
      obtain ⟨j,hj⟩ := row.surjective ⟨x,hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  unfold pairMargin
  rw [←cov, Finset.sum_image (lo_inj b row).injOn]
  rfl

def score (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) : Nat :=
  ((Finset.Icc 1 (K*P)).filter (fun d => valid d (weight b row F H))).card

lemma score_eq_margin (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) :
    score b row F H = pairMargin (weight b row F H) b := by
  classical
  let w := weight b row F H
  let M := pairMargin w b
  have B : M ≤ K*P := by
    rw [show M = pairMargin w b from rfl, margin_reindex b row w]
    calc
      _ ≤ ∑ j : Fin P, K := by
        apply Finset.sum_le_sum
        intro j _
        exact (min_le_left _ _).trans ((Finset.card_le_univ _).trans (by simp))
      _ = K*P := by simp [Nat.mul_comm]
  have Hc : (Finset.Icc 1 (K*P)).filter (fun d => valid d w) = Finset.Icc 1 M := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc,
      valid_iff w b (K-H.card) d (weight_total b row F H)]
    change (1 ≤ d ∧ d ≤ K*P) ∧ d ≤ M ↔ 1 ≤ d ∧ d ≤ M
    omega
  change ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card = M
  rw [Hc, Nat.card_Icc]
  omega

lemma margin_by_counts (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) :
    score b row F H = ∑ j : Fin P,
      min ((F j).card - (F j ∩ H).card) (K-H.card-((F j).card - (F j ∩ H).card)) := by
  classical
  rw [score_eq_margin, margin_reindex]
  apply Finset.sum_congr rfl
  intro j _
  let w := weight b row F H
  have Hc : (F j \ H).card = (F j).card - (F j ∩ H).card := by
    have v := Finset.card_sdiff_add_card_inter (F j) H
    omega
  have htotal := weight_total b row F H (lo b row j) (row j).property
  change w (lo b row j) + w (hi b row j) = K-H.card at htotal
  have first : w (lo b row j) = (F j).card - (F j ∩ H).card := (lo_weight b row F H j).trans Hc
  have second : w (hi b row j) = K-H.card-((F j).card - (F j ∩ H).card) := by omega
  rw [show weight b row F H = w from rfl, first, second]

def rowBank {k : Nat} (A : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))) : Prop :=
  (∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅

def dayTerm (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) (j : Fin P) : Nat :=
  min ((F j).card - (F j ∩ H).card) (K-H.card-((F j).card - (F j ∩ H).card))

lemma combine_score {k : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))) (bankF : rowBank A F)
    (H : Finset (Fin (2*k+1))) (v : Nat) (inc : Fin P → Prop) [DecidablePred inc]
    (law : ∀ j ∈ A, dayTerm F H j + (if inc j then 1 else 0) = v) :
    score b row F H + (A.filter inc).card = v * A.card := by
  classical
  let N := A.filter inc
  have first : score b row F H = A.sum (dayTerm F H) := by
    rw [margin_by_counts]
    change Finset.univ.sum (dayTerm F H) = _
    exact Finset.sum_subset (Finset.subset_univ A) (by
      intro j _ hj
      simp [dayTerm,bankF.2 j hj]) |>.symm
  have second : N.card = A.sum (fun j => if inc j then 1 else 0) := by
    rw [←Finset.sum_filter]
    simp [N]
  rw [first,show (A.filter inc).card = N.card from rfl,second,←Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ A, v := Finset.sum_congr rfl law
    _ = v*A.card := by simp [Nat.mul_comm]

lemma score_empty_bank {k : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))) (bankF : rowBank A F) :
    score b row F ∅ = k*A.card := by
  have h := combine_score b row A F bankF ∅ k (fun _ => False) (by
    intro j hj
    have hc := bankF.1 j hj
    simp [dayTerm,hc]
    omega)
  simpa using h

lemma score_single_bank {k : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))) (bankF : rowBank A F)
    (i : Fin (2*k+1)) :
    score b row F {i} + (A.filter (fun j => i ∈ F j)).card = k*A.card := by
  apply combine_score b row A F bankF {i} k (fun j => i ∈ F j)
  intro j hj
  have hc := bankF.1 j hj
  by_cases hi : i ∈ F j
  · have e : F j ∩ {i} = {i} := by ext x; simp [Finset.mem_inter,eq_comm (a:=x), hi]
    have hp := Finset.card_le_card (Finset.singleton_subset_iff.mpr hi)
    simp [dayTerm,hc,e,hi] at *
    omega
  · have e : F j ∩ {i} = ∅ := by ext x; simp [Finset.mem_inter,eq_comm (a:=x), hi]
    simp [dayTerm,hc,e,hi]
    omega

lemma score_pair_bank {k : Nat} (hk : 2 ≤ k)
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))) (bankF : rowBank A F)
    (H : Finset (Fin (2*k+1))) (hH : H.card = 2) :
    score b row F H + (A.filter (fun j => H ⊆ F j)).card = (k-1)*A.card := by
  apply combine_score b row A F bankF H (k-1) (fun j => H ⊆ F j)
  intro j hj
  have hc := bankF.1 j hj
  have hr : (F j ∩ H).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hH.le
  by_cases incl : H ⊆ F j
  · have e : F j ∩ H = H := Finset.inter_eq_right.mpr incl
    simp [dayTerm,hc,e,hH,incl]
    omega
  · have ne : (F j ∩ H).card ≠ 2 := by
      intro h
      have eq : F j ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      apply incl
      rw [←eq]
      exact Finset.inter_subset_left
    simp [dayTerm,hc,hH,incl]
    omega

end
end Score

namespace Score

open scoped BigOperators


lemma score_by_incidence {n P k : Nat}
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))) (bankF : rowBank A F)
    (H : Finset (Fin (2*k+1))) (hH : H.card ≤ k) :
    score b row F H = ∑ j ∈ A,
      min (k - (F j ∩ H).card) (k+1-H.card+(F j ∩ H).card) := by
  classical
  rw [margin_by_counts]
  rw [←Finset.sum_subset (Finset.subset_univ A)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hc := bankF.1 j hj
    have hi : (F j ∩ H).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hc
    have hj : (F j ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
    simp only [hc]
    congr 1 <;> omega
  · intro j _ hj
    simp [bankF.2 j hj]

end Score

namespace Score

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators
noncomputable section


def postedInput {n : Nat} (S : Word n) : List (Word n → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let raw : Finset (Word n → Bool) := {fun _ => false,fun _ => true} ∪
    Finset.univ.image (fun (i : Fin n) (x : Word n) => decide (i ∈ x))
  (raw ∪ S.image (fun (i : Fin n) (x : Word n) => !decide (i ∈ x))).toList

def postedNeed (n : Nat) : Finset (Word n → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.image (fun (i : Fin n) (x : Word n) => !decide (i ∈ x))

def postedValid {n : Nat} (d : Nat) (w : Word n → Nat) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ lost : Word n → Nat, (∑ x, lost x) < d →
  ∀ S : Word n, ∀ p : Nat,
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (postedInput S).length C ∧
      C.output < (postedInput S).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ postedNeed n,
        ∃ j < (postedInput S).length + C.size,
          ∀ x ∈ (Finset.univ.filter (fun x => lost x < w x)),
            (C.wires ((postedInput S).map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p

lemma postedBit_eq {n : Nat} (i : Fin n) (x : Word n) :
    @decide (i∈x) (Classical.propDecidable _) = bit i x := by
  unfold bit
  by_cases h : i ∈ x <;> simp [h]

lemma postedInput_eq {n : Nat} (S : Word n) : postedInput S = bank S := by
  classical
  unfold postedInput bank raw inv
  simp only [postedBit_eq]
  congr 1
  ext f
  simp

lemma postedNeed_eq (n : Nat) : postedNeed n = need n := by
  classical
  unfold postedNeed need inv
  simp only [postedBit_eq]
  ext f
  simp

lemma postedValid_eq {n : Nat} (d : Nat) (w : Word n → Nat) : postedValid d w = valid d w := by
  classical
  apply propext
  unfold postedValid valid keeps fitsAt
  simp only [postedInput_eq, postedNeed_eq, Finset.mem_filter, Finset.mem_univ, true_and]

abbrev postedWeight {n P K : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) (x : Word n) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
  let block := fun c : Finset (Fin P) => c.image (fun j => (row j).val) ∪
    (Finset.univ \ c).image (fun j => insert b (row j).val)
  (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card

lemma postedWeight_eq {n P K : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) : postedWeight b row F H = weight b row F H := by
  classical
  funext x
  unfold postedWeight weight block lo hi
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, lo]
  have insert_eq (j : Fin P) :
      @insert (Fin n) (Word n) (@Finset.instInsert _ (fun a b => Classical.propDecidable (a=b))) b (row j).val =
        insert b (row j).val := by
    ext y
    simp only [Finset.mem_insert]
  simp only [insert_eq]

abbrev postedScore {n P K : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((Finset.Icc 1 (K*P)).filter (fun d => postedValid d (postedWeight b row F H))).card

lemma postedScore_eq {n P K : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) : postedScore b row F H = score b row F H := by
  classical
  unfold postedScore score
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, postedValid_eq, postedWeight_eq]

end
end Score

namespace Readout

lemma central_choose_strict (m : Nat) (hm : 2 ≤ m) :
    (2*m-2).choose (m-2) < (2*m-2).choose (m-1) := by
  have hp : 0 < (2*m-2).choose (m-2) := Nat.choose_pos (by omega)
  have hr := Nat.choose_succ_right_eq (2*m-2) (m-2)
  have hs : m-2+1 = m-1 := by omega
  rw [hs] at hr
  have ht : (2*m-2)-(m-2) = m := by omega
  rw [ht] at hr
  by_contra hn
  have hle : (2*m-2).choose (m-1) ≤ (2*m-2).choose (m-2) := Nat.le_of_not_gt hn
  have hmul := Nat.mul_le_mul_right (m-1) hle
  have he : m = (m-1)+1 := by omega
  have hr' : (2*m-2).choose (m-1) * (m-1) =
      (2*m-2).choose (m-2) * ((m-1)+1) := by simpa only [←he] using hr
  nlinarith

lemma central_choose_pos (m : Nat) : 0 < (2*m).choose m :=
  Nat.choose_pos (by omega)


lemma odd_threshold_sum (m : Nat) (hm : 0 < m) :
    (∑ j ∈ Finset.range (2*m+1),
      ((-1 : ℤ)^j * ((2*m).choose j : ℤ)) * (if j < m then 1 else -1)) =
      2 * (-1 : ℤ)^(m-1) * ((2*m-1).choose (m-1) : ℤ) := by
  let f (j : Nat) : ℤ := (-1)^j * ((2*m).choose j : ℤ)
  have htotal : (∑ j ∈ Finset.range (2*m+1), f j) = 0 := by
    simpa [f] using (Int.alternating_sum_range_choose_of_ne (n:=2*m) (by omega))
  have hpartial : (∑ j ∈ Finset.range m, f j) =
      (-1 : ℤ)^(m-1) * ((2*m-1).choose (m-1) : ℤ) := by
    have e1 : m-1+1=m := by omega
    have e2 : 2*m-1+1=2*m := by omega
    simpa only [e1,e2,f] using (Int.alternating_sum_range_choose_eq_choose (n:=2*m-1) (m:=m-1))
  have hfilter : (Finset.range (2*m+1)).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ j ∈ Finset.range (2*m+1),
        (2 * (if j < m then f j else 0) - f j) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j < m <;> simp [f,h] <;> ring
    _ = 2 * (∑ j ∈ Finset.range (2*m+1), if j < m then f j else 0) -
        (∑ j ∈ Finset.range (2*m+1), f j) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * (∑ j ∈ Finset.range m, f j) - 0 := by
      rw [←Finset.sum_filter, hfilter, htotal]
    _ = _ := by rw [hpartial]; ring


lemma even_threshold_sum (m : Nat) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range (2*m),
      ((-1 : ℤ)^j * ((2*m-1).choose j : ℤ)) *
      (if j < m-1 then 1 else if j=m-1 then 0 else -1)) =
      2 * (-1 : ℤ)^(m-2) * ((2*m-2).choose (m-2) : ℤ) +
      (-1 : ℤ)^(m-1) * ((2*m-1).choose (m-1) : ℤ) := by
  let f (j : Nat) : ℤ := (-1)^j * ((2*m-1).choose j : ℤ)
  have htotal : (∑ j ∈ Finset.range (2*m), f j) = 0 := by
    have he : 2*m-1+1=2*m := by omega
    simpa only [f,he] using
      (Int.alternating_sum_range_choose_of_ne (n:=2*m-1) (by omega))
  have hpartial : (∑ j ∈ Finset.range (m-1), f j) =
      (-1 : ℤ)^(m-2) * ((2*m-2).choose (m-2) : ℤ) := by
    have e1 : m-2+1=m-1 := by omega
    have e2 : 2*m-2+1=2*m-1 := by omega
    simpa only [e1,e2,f] using
      (Int.alternating_sum_range_choose_eq_choose (n:=2*m-2) (m:=m-2))
  have hfilter : (Finset.range (2*m)).filter (fun j => j < m-1) = Finset.range (m-1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hmid : (∑ j ∈ Finset.range (2*m), if j=m-1 then f j else 0) = f (m-1) := by
    simp [Finset.sum_ite_eq', show m-1 < 2*m by omega]
  calc
    _ = ∑ j ∈ Finset.range (2*m),
        (2 * (if j < m-1 then f j else 0) - f j +
          (if j=m-1 then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h1 : j < m-1
      · simp [f,h1,show j ≠ m-1 by omega] <;> ring
      · by_cases h2 : j = m-1 <;> simp [f,h1,h2] <;> ring
    _ = 2 * (∑ j ∈ Finset.range (2*m), if j < m-1 then f j else 0) -
        (∑ j ∈ Finset.range (2*m), f j) +
        (∑ j ∈ Finset.range (2*m), if j=m-1 then f j else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * (∑ j ∈ Finset.range (m-1), f j) - 0 + f (m-1) := by
      rw [←Finset.sum_filter, hfilter, htotal, hmid]
    _ = _ := by rw [hpartial]; simp [f]; ring


lemma even_threshold_sum_ne_zero (m : Nat) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range (2*m),
      ((-1 : ℤ)^j * ((2*m-1).choose j : ℤ)) *
      (if j < m-1 then 1 else if j=m-1 then 0 else -1)) ≠ 0 := by
  let a : ℤ := ((2*m-2).choose (m-2) : Nat)
  let b : ℤ := ((2*m-2).choose (m-1) : Nat)
  have hab : a < b := by
    change (((2*m-2).choose (m-2) : Nat) : ℤ) <
      (((2*m-2).choose (m-1) : Nat) : ℤ)
    exact_mod_cast central_choose_strict m hm
  have hc : ((2*m-1).choose (m-1) : ℤ) = a+b := by
    have e1 : 2*m-2+1=2*m-1 := by omega
    have e2 : m-2+1=m-1 := by omega
    change (((2*m-1).choose (m-1) : Nat) : ℤ) =
      (((2*m-2).choose (m-2) : Nat) : ℤ) +
      (((2*m-2).choose (m-1) : Nat) : ℤ)
    exact_mod_cast (show (2*m-1).choose (m-1) =
        (2*m-2).choose (m-2) + (2*m-2).choose (m-1) by
      simpa only [e1,e2] using Nat.choose_succ_succ' (2*m-2) (m-2))
  have hs : (-1 : ℤ)^(m-1) = -(-1 : ℤ)^(m-2) := by
    have e : m-1=m-2+1 := by omega
    rw [e,pow_succ]
    ring
  have hpow : (-1 : ℤ)^(m-2) ≠ 0 := pow_ne_zero _ (by decide)
  intro hz
  rw [even_threshold_sum m hm, hc, hs] at hz
  have hproduct : (-1 : ℤ)^(m-2) * (a-b) = 0 := by nlinarith [hz]
  exact (mul_ne_zero hpow (by omega)) hproduct

lemma odd_threshold_sum_ne_zero (m : Nat) (hm : 0 < m) :
    (∑ j ∈ Finset.range (2*m+1),
      ((-1 : ℤ)^j * ((2*m).choose j : ℤ)) * (if j < m then 1 else -1)) ≠ 0 := by
  rw [odd_threshold_sum m hm]
  have hp : 0 < (((2*m-1).choose (m-1) : Nat) : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : m-1 ≤ 2*m-1))
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2:ℤ) ≠ 0)
    (pow_ne_zero _ (by decide))) (ne_of_gt hp)


def lossTerm (h k j : Nat) : Nat := min (k-j) (k+1-h+j)

lemma odd_loss_step (m k j : Nat) (hk : 2*m+1 ≤ k) (hj : j < 2*m+1) :
    (lossTerm (2*m+1) k (j+1) : ℤ) - (lossTerm (2*m+1) k j : ℤ) =
      if j < m then 1 else -1 := by
  unfold lossTerm
  by_cases h : j < m
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    omega

lemma even_loss_step (m k j : Nat) (hm : 2 ≤ m) (hk : 2*m ≤ k) (hj : j < 2*m) :
    (lossTerm (2*m) k (j+1) : ℤ) - (lossTerm (2*m) k j : ℤ) =
      if j < m-1 then 1 else if j=m-1 then 0 else -1 := by
  unfold lossTerm
  by_cases h1 : j < m-1
  · simp only [if_pos h1]
    omega
  · by_cases h2 : j = m-1
    · simp only [if_neg h1, if_pos h2]
      omega
    · simp only [if_neg h1, if_neg h2]
      omega


def altTop (n : Nat) (f : Nat → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (-1 : ℤ)^j * (n.choose j : ℤ) * f j

lemma altTop_succ (n : Nat) (f : Nat → ℤ) :
    altTop (n+1) f = altTop n f - altTop n (fun j => f (j+1)) := by
  let a (j : Nat) : ℤ := (-1)^j * (n.choose j : ℤ) * f (j+1)
  let b (j : Nat) : ℤ := (-1)^j * (n.choose (j+1) : ℤ) * f (j+1)
  have hb : (∑ j ∈ Finset.range (n+1), b j) = ∑ j ∈ Finset.range n, b j := by
    rw [Finset.sum_range_succ]
    have h : n.choose (n+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [b,h]
  have hleft : altTop (n+1) f = f 0 -
      (∑ j ∈ Finset.range (n+1), a j) - (∑ j ∈ Finset.range (n+1), b j) := by
    unfold altTop
    rw [Finset.sum_range_succ']
    have hc (j : Nat) : ((n+1).choose (j+1) : ℤ) =
        (n.choose j : ℤ) + (n.choose (j+1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ' n j
    simp only [pow_succ, hc, pow_zero, Int.one_mul]
    have hterm (j : Nat) :
        (-1 : ℤ)^j * -1 * ((n.choose j : ℤ) + (n.choose (j+1) : ℤ)) * f (j+1) =
          -a j - b j := by simp [a,b]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp [Nat.choose_zero_succ]
    ring
  have hright : altTop n f = f 0 - (∑ j ∈ Finset.range (n+1), b j) := by
    rw [hb]
    unfold altTop
    rw [Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, Int.one_mul]
    have hterm (j : Nat) :
        (-1 : ℤ)^j * -1 * (n.choose (j+1) : ℤ) * f (j+1) = -b j := by
      simp [b]
    simp_rw [hterm, Finset.sum_neg_distrib]
    simp [Nat.choose_zero_succ]
    ring
  rw [hleft, hright]
  change _ = (f 0 - ∑ j ∈ Finset.range (n+1), b j) -
    (∑ j ∈ Finset.range (n+1), a j)
  ring


lemma altTop_succ_difference (n : Nat) (f : Nat → ℤ) :
    altTop (n+1) f = -altTop n (fun j => f (j+1) - f j) := by
  rw [altTop_succ]
  unfold altTop
  rw [←Finset.sum_sub_distrib, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma odd_top_nonzero (m k : Nat) (hm : 0 < m) (hk : 2*m+1 ≤ k) :
    altTop (2*m+1) (fun j => (lossTerm (2*m+1) k j : ℤ)) ≠ 0 := by
  have hd := altTop_succ_difference (2*m) (fun j => (lossTerm (2*m+1) k j : ℤ))
  have hsum : altTop (2*m)
      (fun j => (lossTerm (2*m+1) k (j+1) : ℤ) - (lossTerm (2*m+1) k j : ℤ)) =
      ∑ j ∈ Finset.range (2*m+1),
        ((-1 : ℤ)^j * ((2*m).choose j : ℤ)) * (if j < m then 1 else -1) := by
    unfold altTop
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [odd_loss_step m k j hk (Finset.mem_range.mp hj)]
  rw [hd, hsum]
  exact neg_ne_zero.mpr (odd_threshold_sum_ne_zero m hm)

lemma even_top_nonzero (m k : Nat) (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    altTop (2*m) (fun j => (lossTerm (2*m) k j : ℤ)) ≠ 0 := by
  have he : 2*m = (2*m-1)+1 := by omega
  have htop : altTop (2*m) (fun j => (lossTerm (2*m) k j : ℤ)) =
      altTop ((2*m-1)+1) (fun j => (lossTerm (2*m) k j : ℤ)) :=
    congrArg (fun q => altTop q (fun j => (lossTerm (2*m) k j : ℤ))) he
  have hd := altTop_succ_difference (2*m-1) (fun j => (lossTerm (2*m) k j : ℤ))
  have hsum : altTop (2*m-1)
      (fun j => (lossTerm (2*m) k (j+1) : ℤ) - (lossTerm (2*m) k j : ℤ)) =
      ∑ j ∈ Finset.range (2*m),
        ((-1 : ℤ)^j * ((2*m-1).choose j : ℤ)) *
          (if j < m-1 then 1 else if j=m-1 then 0 else -1) := by
    unfold altTop
    have hN : 2*m-1+1=2*m := by omega
    rw [hN]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [even_loss_step m k j hm hk (Finset.mem_range.mp hj)]
  rw [htop, hd, hsum]
  exact neg_ne_zero.mpr (even_threshold_sum_ne_zero m hm)


lemma top_one (k : Nat) (hk : 1 ≤ k) :
    altTop 1 (fun j => (lossTerm 1 k j : ℤ)) = 1 := by
  simp [altTop, Finset.sum_range_succ, lossTerm]
  omega

lemma top_two (k : Nat) (hk : 2 ≤ k) :
    altTop 2 (fun j => (lossTerm 2 k j : ℤ)) = -1 := by
  simp [altTop, Finset.sum_range_succ, lossTerm]
  omega


lemma top_nonzero (h k : Nat) (hh : 0 < h) (hk : h ≤ k) :
    altTop h (fun j => (lossTerm h k j : ℤ)) ≠ 0 := by
  by_cases hp : h % 2 = 0
  · let m := h / 2
    have heq : h = 2*m := by dsimp [m]; omega
    by_cases hm : m = 1
    · have h2 : h = 2 := by omega
      simpa only [h2] using (show altTop 2 (fun j => (lossTerm 2 k j : ℤ)) ≠ 0 by
        rw [top_two k (by omega)]; decide)
    · have hm2 : 2 ≤ m := by omega
      simpa only [heq] using even_top_nonzero m k hm2 (by omega)
  · let m := h / 2
    have heq : h = 2*m+1 := by dsimp [m]; omega
    by_cases hm : m = 0
    · have h1 : h = 1 := by omega
      simpa only [h1] using (show altTop 1 (fun j => (lossTerm 1 k j : ℤ)) ≠ 0 by
        rw [top_one k (by omega)]; decide)
    · have hm1 : 0 < m := by omega
      simpa only [heq] using odd_top_nonzero m k hm1 (by omega)


def deltaPow (f : Nat → ℤ) : Nat → ℤ
  | 0 => f 0
  | n+1 => deltaPow (fun j => f (j+1) - f j) n

lemma deltaPow_altTop (f : Nat → ℤ) (n : Nat) :
    deltaPow f n = (-1 : ℤ)^n * altTop n f := by
  induction n generalizing f with
  | zero => simp [deltaPow,altTop]
  | succ n ih =>
    rw [deltaPow, ih (fun j => f (j+1)-f j), altTop_succ_difference]
    simp [pow_succ]

lemma binomial_sum_succ (n : Nat) (f : Nat → ℤ) :
    (∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℤ) * f j) =
      (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * f j) +
      (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * f (j+1)) := by
  have htail : (∑ j ∈ Finset.range (n+1), (n.choose (j+1) : ℤ) * f (j+1)) =
      ∑ j ∈ Finset.range n, (n.choose (j+1) : ℤ) * f (j+1) := by
    rw [Finset.sum_range_succ]
    have h : n.choose (n+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h]
  rw [Finset.sum_range_succ']
  have h (j : Nat) : ((n+1).choose (j+1) : ℤ) =
        (n.choose j : ℤ) + (n.choose (j+1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ' n j
  simp_rw [h, add_mul, Finset.sum_add_distrib]
  rw [htail]
  have hfirst : (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * f j) =
      (∑ j ∈ Finset.range n, (n.choose (j+1) : ℤ) * f (j+1)) + f 0 :=
    by simpa using (Finset.sum_range_succ' (fun j => (n.choose j : ℤ) * f j) n)
  rw [hfirst]
  simp [Nat.choose_zero_succ]
  ring

lemma newton_expansion (f : Nat → ℤ) (n : Nat) :
    f n = ∑ s ∈ Finset.range (n+1), (n.choose s : ℤ) * deltaPow f s := by
  induction n generalizing f with
  | zero => simp [deltaPow]
  | succ n ih =>
    have hf := ih f
    have hdelta := ih (fun j => f (j+1)-f j)
    rw [binomial_sum_succ]
    have hstep (j : Nat) : deltaPow f (j+1) =
        deltaPow (fun v => f (v+1)-f v) j := rfl
    simp_rw [hstep]
    rw [←hf, ←hdelta]
    ring

lemma deltaPow_loss_nonzero (h k : Nat) (hh : 0 < h) (hk : h ≤ k) :
    deltaPow (fun j => (lossTerm h k j : ℤ)) h ≠ 0 := by
  rw [deltaPow_altTop]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (top_nonzero h k hh hk)


lemma powerset_newton {α : Type*} [DecidableEq α] (T : Finset α) (f : Nat → ℤ) :
    f T.card = ∑ S ∈ T.powerset, deltaPow f S.card := by
  rw [Finset.sum_powerset_apply_card]
  simpa only [nsmul_eq_mul] using newton_expansion f T.card

lemma score_occ_bridge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset β) (F : β → Finset α) (H : Finset α) (f : Nat → ℤ) :
    (∑ j ∈ A, f ((F j ∩ H).card)) =
      ∑ S ∈ H.powerset, deltaPow f S.card *
        ((A.filter (fun j => S ⊆ F j)).card : ℤ) := by
  classical
  have hsplit (j : β) :
      (∑ S ∈ H.powerset, if S ⊆ F j then deltaPow f S.card else 0) =
      ∑ S ∈ (F j ∩ H).powerset, deltaPow f S.card := by
    have hfilter : (H.powerset.filter (fun S => S ⊆ F j)) = (F j ∩ H).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨sh,sf⟩
        exact Finset.subset_inter sf sh
      · intro h
        exact ⟨h.trans Finset.inter_subset_right, h.trans Finset.inter_subset_left⟩
    rw [←Finset.sum_filter, hfilter]
  calc
    _ = ∑ j ∈ A, (∑ S ∈ H.powerset,
        if S ⊆ F j then deltaPow f S.card else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsplit, ←powerset_newton]
    _ = ∑ S ∈ H.powerset, (∑ j ∈ A,
        if S ⊆ F j then deltaPow f S.card else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring


lemma score_occ_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset β) (F G : β → Finset α) (H : Finset α) (f : Nat → ℤ)
    (lower : ∀ S, S ⊆ H → S ≠ H →
      (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card)
    (top : deltaPow f H.card ≠ 0) :
    (∑ j ∈ A, f ((F j ∩ H).card)) = (∑ j ∈ A, f ((G j ∩ H).card)) ↔
      (A.filter (fun j => H ⊆ F j)).card = (A.filter (fun j => H ⊆ G j)).card := by
  classical
  rw [score_occ_bridge A F H f, score_occ_bridge A G H f]
  let U := H.powerset
  let qF (S : Finset α) : ℤ :=
    deltaPow f S.card * ((A.filter (fun j => S ⊆ F j)).card : ℤ)
  let qG (S : Finset α) : ℤ :=
    deltaPow f S.card * ((A.filter (fun j => S ⊆ G j)).card : ℤ)
  have hmem : H ∈ U := Finset.mem_powerset.mpr (Finset.Subset.rfl)
  have hproper : (U.erase H).sum qF = (U.erase H).sum qG := by
    apply Finset.sum_congr rfl
    intro S hs
    have hne : S ≠ H := (Finset.mem_erase.mp hs).1
    have hsub : S ⊆ H := Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2
    simp only [qF,qG, lower S hsub hne]
  change U.sum qF = U.sum qG ↔ _
  rw [←Finset.sum_erase_add U qF hmem, ←Finset.sum_erase_add U qG hmem, hproper]
  constructor
  · intro eq
    have heq : qF H = qG H := add_left_cancel eq
    have castEq : ((A.filter (fun j => H ⊆ F j)).card : ℤ) =
        ((A.filter (fun j => H ⊆ G j)).card : ℤ) := by
      exact mul_left_cancel₀ top heq
    exact_mod_cast castEq
  · intro h
    rw [show qF H = qG H by simp [qF,qG,h]]

end Readout

namespace Score
open scoped BigOperators

lemma bank_score_occ_iff {n P k : Nat}
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin (2*k+1)))
    (hf : rowBank A F) (hg : rowBank A G)
    (H : Finset (Fin (2*k+1))) (hpos : 0 < H.card) (hH : H.card ≤ k)
    (lower : ∀ S, S ⊆ H → S ≠ H →
      (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card) :
    score b row F H = score b row G H ↔
      (A.filter (fun j => H ⊆ F j)).card =
        (A.filter (fun j => H ⊆ G j)).card := by
  classical
  have hfval : (score b row F H : ℤ) =
      ∑ j ∈ A, (Readout.lossTerm H.card k ((F j ∩ H).card) : ℤ) := by
    rw [score_by_incidence b row A F hf H hH]
    simp only [Nat.cast_sum]
    rfl
  have hgval : (score b row G H : ℤ) =
      ∑ j ∈ A, (Readout.lossTerm H.card k ((G j ∩ H).card) : ℤ) := by
    rw [score_by_incidence b row A G hg H hH]
    simp only [Nat.cast_sum]
    rfl
  have bridge := Readout.score_occ_iff A F G H
      (fun z => (Readout.lossTerm H.card k z : ℤ)) lower
      (Readout.deltaPow_loss_nonzero H.card k hpos hH)
  rw [←hfval, ←hgval] at bridge
  exact_mod_cast bridge

end Score

namespace Score

lemma before_incidence_counts {n P k r : Nat} (hr : r ≤ k)
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin (2*k+1)))
    (hf : rowBank A F) (hg : rowBank A G)
    (before : ∀ S : Finset (Fin (2*k+1)), S.card < r → score b row F S = score b row G S)
    (S : Finset (Fin (2*k+1))) (hS : S.card < r) :
    (A.filter (fun j => S ⊆ F j)).card =
      (A.filter (fun j => S ⊆ G j)).card := by
  classical
  have aux (q : Nat) : ∀ T : Finset (Fin (2*k+1)), T.card = q → q < r →
      (A.filter (fun j => T ⊆ F j)).card =
        (A.filter (fun j => T ⊆ G j)).card := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro T hcard hqr
      by_cases hz : T.card = 0
      · have he : T = ∅ := Finset.card_eq_zero.mp hz
        simp [he]
      · have hpos : 0 < T.card := by omega
        have lower : ∀ U, U ⊆ T → U ≠ T →
            (A.filter (fun j => U ⊆ F j)).card =
              (A.filter (fun j => U ⊆ G j)).card := by
          intro U hsub hne
          have hlt : U.card < T.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
          exact ih U.card (by omega) U rfl (by omega)
        exact (bank_score_occ_iff b row A F G hf hg T hpos (by omega) lower).mp
          (before T (by omega))
  exact aux S.card S rfl hS

lemma before_score_iff_occ {n P k r : Nat} (hr : r ≤ k)
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin (2*k+1)))
    (hf : rowBank A F) (hg : rowBank A G)
    (before : ∀ S : Finset (Fin (2*k+1)), S.card < r → score b row F S = score b row G S)
    (H : Finset (Fin (2*k+1))) (hH : H.card = r) (hpos : 0 < r) :
    score b row F H = score b row G H ↔
      (A.filter (fun j => H ⊆ F j)).card =
        (A.filter (fun j => H ⊆ G j)).card := by
  apply bank_score_occ_iff b row A F G hf hg H (by omega) (by omega)
  intro S hsub hne
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  exact before_incidence_counts hr b row A F G hf hg before S (by omega)

end Score

namespace ScratchTensorTrade60496
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def moment (f : Finset α → ℤ) (R : Finset α) : ℤ :=
  ∑ T : Finset α, if R ⊆ T then f T else 0

def vanishes (f : Finset α → ℤ) (r : ℕ) : Prop :=
  ∀ R : Finset α, R.card < r → moment f R = 0

def tensor (f : Finset α → ℤ) (g : Finset β → ℤ) (T : Finset (α ⊕ β)) : ℤ :=
  f T.toLeft * g T.toRight

def split : Finset (α ⊕ β) ≃ Finset α × Finset β where
  toFun T := (T.toLeft, T.toRight)
  invFun p := p.1.disjSum p.2
  left_inv T := Finset.toLeft_disjSum_toRight
  right_inv p := by simp

theorem moment_tensor (f : Finset α → ℤ) (g : Finset β → ℤ) (R : Finset (α ⊕ β)) :
    moment (tensor f g) R = moment f R.toLeft * moment g R.toRight := by
  classical
  unfold moment
  calc
    _ = ∑ p : Finset α × Finset β,
      (if R.toLeft ⊆ p.1 then f p.1 else 0) * (if R.toRight ⊆ p.2 then g p.2 else 0) := by
      apply Fintype.sum_equiv split
      intro T
      change (if R ⊆ T then tensor f g T else 0) = _
      have eq : R ⊆ T ↔ R.toLeft ⊆ T.toLeft ∧ R.toRight ⊆ T.toRight := by
        constructor
        · exact fun h => ⟨Finset.toLeft_subset_toLeft h, Finset.toRight_subset_toRight h⟩
        · rintro ⟨h₁,h₂⟩
          simpa only [Finset.toLeft_disjSum_toRight] using Finset.disjSum_mono h₁ h₂
      by_cases h₁ : R.toLeft ⊆ T.toLeft <;> by_cases h₂ : R.toRight ⊆ T.toRight <;>
        simp [tensor,split,eq,h₁,h₂]
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

theorem vanishes_tensor (f : Finset α → ℤ) (g : Finset β → ℤ) {r s : ℕ}
    (hf : vanishes f r) (hg : vanishes g s) : vanishes (tensor f g) (r+s) := by
  intro R hR
  rw [moment_tensor]
  have hpart := Finset.card_toLeft_add_card_toRight (u := R)
  by_cases hsmall : R.toLeft.card < r
  · rw [hf _ hsmall, zero_mul]
  · rw [hg _ (by omega), mul_zero]

def concentrated (f : Finset α → ℤ) (k : ℕ) : Prop :=
  ∀ T, f T ≠ 0 → T.card = k

theorem concentrated_tensor (f : Finset α → ℤ) (g : Finset β → ℤ) {r s : ℕ}
    (hf : concentrated f r) (hg : concentrated g s) : concentrated (tensor f g) (r+s) := by
  intro T hT
  have hL : f T.toLeft ≠ 0 := fun h => hT (by simp [tensor,h])
  have hR : g T.toRight ≠ 0 := fun h => hT (by simp [tensor,h])
  rw [← Finset.card_toLeft_add_card_toRight (u := T), hf _ hL, hg _ hR]

theorem moment_full (f : Finset α → ℤ) {r : ℕ} (hf : concentrated f r)
    (R : Finset α) (hR : R.card = r) : moment f R = f R := by
  unfold moment
  rw [Finset.sum_eq_single R]
  · simp
  · intro T _ hTR
    by_cases hs : R ⊆ T
    · have hzero : f T = 0 := by
        by_contra hne
        exact hTR (Finset.eq_of_subset_of_card_le hs (by rw [hf _ hne,hR])).symm
      simp [hs,hzero]
    · simp [hs]
  · simp

theorem full_tensor_moment (f : Finset α → ℤ) (g : Finset β → ℤ) {r s : ℕ}
    (hf : concentrated f r) (hg : concentrated g s) (R : Finset (α ⊕ β))
    (hR : R.card = r+s) : moment (tensor f g) R = tensor f g R :=
  moment_full _ (concentrated_tensor f g hf hg) R hR

def volume (f : Finset α → ℤ) : ℕ := ∑ T : Finset α, (f T).natAbs

theorem volume_tensor (f : Finset α → ℤ) (g : Finset β → ℤ) :
    volume (tensor f g) = volume f * volume g := by
  unfold volume
  calc
    _ = ∑ p : Finset α × Finset β, (f p.1).natAbs * (g p.2).natAbs := by
      apply Fintype.sum_equiv split
      intro T
      simp [tensor, split, Int.natAbs_mul]
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

def unitSigned (f : Finset α → ℤ) : Prop := ∀ T, f T = 0 ∨ f T = 1 ∨ f T = -1

theorem unitSigned_tensor (f : Finset α → ℤ) (g : Finset β → ℤ)
    (hf : unitSigned f) (hg : unitSigned g) : unitSigned (tensor f g) := by
  intro T
  rcases hf T.toLeft with h₁ | h₁ | h₁ <;> rcases hg T.toRight with h₂ | h₂ | h₂ <;>
    simp [tensor,h₁,h₂]

def positive (f : Finset α → ℤ) : Finset (Finset α) := Finset.univ.filter (fun T => f T = 1)
def negative (f : Finset α → ℤ) : Finset (Finset α) := Finset.univ.filter (fun T => f T = -1)

theorem sign_counts (f : Finset α → ℤ) (h : unitSigned f)
    (hr : vanishes f 1) : volume f = 2 * (positive f).card ∧ (positive f).card = (negative f).card := by
  have mass : (∑ T : Finset α, f T) = 0 := by simpa [moment] using hr ∅ (by simp)
  have vol_eq : volume f = (positive f).card + (negative f).card := by
    unfold volume positive negative
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    rcases h T with hT | hT | hT <;> simp [hT]
  have mass_eq : (∑ T : Finset α, f T) = ((positive f).card : ℤ) - ((negative f).card : ℤ) := by
    unfold positive negative
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    rcases h T with hT | hT | hT <;> simp [hT]
  omega


def transport (e : α ≃ β) (f : Finset α → ℤ) (T : Finset β) : ℤ :=
  f (e.symm.finsetCongr T)

theorem moment_transport (e : α ≃ β) (f : Finset α → ℤ) (R : Finset β) :
    moment (transport e f) R = moment f (e.symm.finsetCongr R) := by
  classical
  unfold moment
  apply Fintype.sum_equiv e.symm.finsetCongr
  intro T
  simp only [transport, Equiv.finsetCongr_apply, Finset.map_subset_map]

theorem volume_transport (e : α ≃ β) (f : Finset α → ℤ) :
    volume (transport e f) = volume f := by
  apply Fintype.sum_equiv e.symm.finsetCongr
  intro T
  rfl

theorem unitSigned_transport (e : α ≃ β) (f : Finset α → ℤ) (h : unitSigned f) :
    unitSigned (transport e f) := fun T => h (e.symm.finsetCongr T)

theorem concentrated_transport (e : α ≃ β) (f : Finset α → ℤ) (k : ℕ) (h : concentrated f k) :
    concentrated (transport e f) k := by
  intro T ht
  simpa [Equiv.finsetCongr_apply] using h _ ht

theorem vanishes_transport (e : α ≃ β) (f : Finset α → ℤ) (r : ℕ) (h : vanishes f r) :
    vanishes (transport e f) r := by
  intro R hR
  rw [moment_transport]
  exact h _ (by simpa [Equiv.finsetCongr_apply] using hR)

end ScratchTensorTrade60496

namespace ScratchBowtie60496

def plus : Finset (Finset (Fin 5)) := {{0,1}, {0,2}, {3,4}}
def minus : Finset (Finset (Fin 5)) := {{1,2}, {0,3}, {0,4}}

private theorem plus_size : plus.card = 3 := by decide
private theorem minus_size : minus.card = 3 := by decide
private theorem disjoint_signs : Disjoint plus minus := by decide
private theorem edges_size : ∀ e : Finset (Fin 5), e ∈ plus ∪ minus → e.card = 2 := by decide

private theorem low_moments : ∀ H : Finset (Fin 5), H.card < 2 →
    (plus.filter (fun e => H ⊆ e)).card = (minus.filter (fun e => H ⊆ e)).card := by
  decide

private def shared (i j : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun k => ({i,k} : Finset (Fin 5)) ∈ plus ∪ minus ∧
    ({j,k} : Finset (Fin 5)) ∈ plus ∪ minus)

private theorem shared_small : ∀ i j : Fin 5, i ≠ j → (shared i j).card ≤ 1 := by
  decide

private theorem no_square (i j k l : Fin 5) (hij : i ≠ j) (hkl : k ≠ l)
    (ik : ({i,k} : Finset (Fin 5)) ∈ plus ∪ minus)
    (il : ({i,l} : Finset (Fin 5)) ∈ plus ∪ minus)
    (jk : ({j,k} : Finset (Fin 5)) ∈ plus ∪ minus) :
    ({j,l} : Finset (Fin 5)) ∉ plus ∪ minus := by
  intro jl
  have hs : ({k,l} : Finset (Fin 5)) ⊆ shared i j := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ik,jk⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,il,jl⟩
  have hcard := Finset.card_le_card hs
  have h2 : ({k,l} : Finset (Fin 5)).card = 2 := by simp [hkl]
  have hsmall := shared_small i j hij
  omega

end ScratchBowtie60496

namespace ScratchTensorBowtie60496
open scoped BigOperators
open ScratchTensorTrade60496

def seed (R : Finset (Fin 5)) : ℤ :=
  if R ∈ ScratchBowtie60496.plus then 1 else if R ∈ ScratchBowtie60496.minus then -1 else 0

def pair (R : Finset (Fin 2)) : ℤ := if R = {0} then 1 else if R = {1} then -1 else 0

theorem seed_weight : concentrated seed 2 := by unfold concentrated; decide
theorem seed_vanishes : vanishes seed 2 := by unfold vanishes; decide
theorem seed_volume : volume seed = 6 := by decide
theorem seed_signed : unitSigned seed := by unfold unitSigned; decide

theorem pair_weight : concentrated pair 1 := by unfold concentrated; decide
theorem pair_vanishes : vanishes pair 1 := by unfold vanishes; decide
theorem pair_volume : volume pair = 2 := by decide
theorem pair_signed : unitSigned pair := by unfold unitSigned; decide

def width (m : ℕ) : ℕ := 5 + 2*m

private theorem width_succ (m : ℕ) : width m + 2 = width (m+1) := by simp [width, Nat.mul_add, Nat.add_assoc]

def layer : (m : ℕ) → Finset (Fin (width m)) → ℤ
  | 0 => seed
  | m+1 => transport (finSumFinEquiv.trans (finCongr (width_succ m))) (tensor (layer m) pair)

theorem layer_properties (m : ℕ) :
    concentrated (layer m) (2+m) ∧ vanishes (layer m) (2+m) ∧
    unitSigned (layer m) ∧ volume (layer m) = 6*2^m := by
  induction m with
  | zero => exact ⟨seed_weight,seed_vanishes,seed_signed,seed_volume⟩
  | succ m ih =>
    obtain ⟨hw,hv,hs,hc⟩ := ih
    simp only [layer,volume_transport,volume_tensor,hc,pair_volume,pow_succ, Nat.mul_assoc]
    refine ⟨concentrated_transport _ _ _ (concentrated_tensor _ _ (r := 2+m) (s := 1) hw pair_weight),
      vanishes_transport _ _ _ (vanishes_tensor _ _ (r := 2+m) (s := 1) hv pair_vanishes),
      unitSigned_transport _ _ (unitSigned_tensor _ _ hs pair_signed), trivial⟩

theorem layer_sign_counts (m : ℕ) : (positive (layer m)).card = 3*2^m ∧
      (negative (layer m)).card = 3*2^m := by
  obtain ⟨_,hv,hs,hc⟩ := layer_properties m
  have hv' : vanishes (layer m) 1 := fun R hR => hv R (by omega)
  obtain ⟨hvol,hn⟩ := sign_counts _ hs hv'
  rw [hc] at hvol
  omega

end ScratchTensorBowtie60496


namespace ScratchNoBox60496
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def row {r : ℕ} (e : (Fin r × Bool) ↪ α) (s : Fin r → Bool) : Finset α :=
  Finset.univ.image (fun i => e (i,s i))

def BoxFree (G : Finset α → Prop) (r : ℕ) : Prop :=
  ¬ ∃ e : (Fin r × Bool) ↪ α, ∀ s, G (row e s)

private theorem row_iff {r : ℕ} (e : (Fin r × Bool) ↪ α) (s : Fin r → Bool) (z : α) :
    z ∈ row e s ↔ ∃ i, e (i,s i) = z := by
  simp [row]

private def rightBit : α ⊕ β → Bool
  | .inl _ => false
  | .inr _ => true

private abbrev inRight (q : α ⊕ β) : Prop := rightBit q = true

private theorem card_right {r : ℕ} (e : (Fin r × Bool) ↪ (α ⊕ β)) (s : Fin r → Bool) :
    (row e s).toRight.card = (Finset.univ.filter fun i => inRight (e (i,s i))).card := by
  classical
  have hm : (row e s).toRight.map Function.Embedding.inr = (row e s).filter inRight := by
    ext z
    cases z <;> simp [inRight,rightBit]
  rw [← Finset.card_map Function.Embedding.inr,hm,row,Finset.filter_image]
  exact Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj (e.injective h)).1)

private theorem same_part {r : ℕ} (e : (Fin r × Bool) ↪ (α ⊕ β))
    (hc : ∀ s, (row e s).toRight.card = 1) (i : Fin r) :
    inRight (e (i,false)) ↔ inRight (e (i,true)) := by
  classical
  let s0 : Fin r → Bool := fun _ => false
  let s1 : Fin r → Bool := Function.update s0 i true
  let P (s : Fin r → Bool) := Finset.univ.filter (fun j => inRight (e (j,s j)))
  have h0 : (P s0).card = 1 := (card_right e s0).symm.trans (hc s0)
  have h1 : (P s1).card = 1 := (card_right e s1).symm.trans (hc s1)
  have he : (P s0).erase i = (P s1).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [P,s1,Function.update_of_ne hj,hj]
  have hi : (i ∈ P s0) ↔ (i ∈ P s1) := by
    by_cases ha : i ∈ P s0 <;> by_cases hb : i ∈ P s1
    · simp [ha,hb]
    · have hh := Finset.card_erase_of_mem ha
      rw [he, Finset.erase_eq_of_notMem hb, h1,h0] at hh
      omega
    · have hh := Finset.card_erase_of_mem hb
      rw [← he, Finset.erase_eq_of_notMem ha, h0,h1] at hh
      omega
    · simp [ha,hb]
  simpa [P,s0,s1] using hi

private theorem pivot {r : ℕ} (e : (Fin r × Bool) ↪ (α ⊕ β))
    (hc : ∀ s, (row e s).toRight.card = 1) :
    ∃ i : Fin r, ∀ j b, inRight (e (j,b)) ↔ j = i := by
  classical
  let s0 : Fin r → Bool := fun _ => false
  have hh := (card_right e s0).symm.trans (hc s0)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
  refine ⟨i,fun j b => ?_⟩
  have hj := Finset.ext_iff.mp hi j
  have h0 : inRight (e (j,false)) ↔ j = i := by simpa [s0] using hj
  cases b
  · exact h0
  · exact (same_part e hc j).symm.trans h0

 theorem free_add_pair (G : Finset α → Prop) {r : ℕ} (hg : BoxFree G r) :
    BoxFree (fun T : Finset (α ⊕ β) => G T.toLeft ∧ T.toRight.card = 1) (r+1) := by
  classical
  rintro ⟨e,he⟩
  obtain ⟨i,hi⟩ := pivot e (fun s => (he s).2)
  have hleft (j : Fin r) (b : Bool) : ∃ a, e (i.succAbove j,b) = Sum.inl a := by
    have hn : ¬ inRight (e (i.succAbove j,b)) := fun h => Fin.succAbove_ne _ _ ((hi _ _).mp h)
    generalize hz : e (i.succAbove j,b) = z at hn ⊢
    cases z with
    | inl a => exact ⟨a,rfl⟩
    | inr b => exact (hn rfl).elim
  choose val hval using hleft
  let d : (Fin r × Bool) ↪ α := ⟨fun w => val w.1 w.2, by
    rintro ⟨j,b⟩ ⟨k,c⟩ h
    have h' : e (i.succAbove j,b) = e (i.succAbove k,c) := by rw [hval,hval]; exact congrArg Sum.inl h
    obtain ⟨hjk,hbc⟩ := Prod.mk.inj (e.injective h')
    have h'' := Fin.succAbove_right_injective hjk
    subst k
    subst c
    rfl⟩
  apply hg
  refine ⟨d, fun s => ?_⟩
  let lift : Fin (r+1) → Bool := fun j => if h : ∃ k, i.succAbove k = j then s (Classical.choose h) else false
  have hl (j : Fin r) : lift (i.succAbove j) = s j := by
    unfold lift
    split
    · rename_i h
      rw [Fin.succAbove_right_injective (Classical.choose_spec h)]
    · rename_i h
      exact (h ⟨j,rfl⟩).elim
  have eq : row d s = (row e lift).toLeft := by
    ext a
    simp only [Finset.mem_toLeft, row_iff]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨i.succAbove j, ?_⟩
      rw [hl,hval]
      exact congrArg Sum.inl hj
    · rintro ⟨j,hj⟩
      have hj' : j ≠ i := by
        intro h
        have hright := (hi j (lift j)).mpr h
        rw [hj] at hright
        exact Bool.false_ne_true hright
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hj'
      rw [hl,hval] at hj
      exact ⟨k,Sum.inl.inj hj⟩
  rw [eq]
  exact (he lift).1

theorem free_transport (G : Finset α → Prop) {r : ℕ} (hg : BoxFree G r) (e : α ≃ β) :
    BoxFree (fun T : Finset β => G (e.symm.finsetCongr T)) r := by
  rintro ⟨p,hp⟩
  apply hg
  refine ⟨p.trans e.symm.toEmbedding, fun s => ?_⟩
  have he : row (p.trans e.symm.toEmbedding) s = e.symm.finsetCongr (row p s) := by
    simp [row, Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  rw [he]
  exact hp s

end ScratchNoBox60496

namespace ScratchTensorBowtie60496
open ScratchTensorTrade60496 ScratchNoBox60496

private theorem row_two (e : (Fin 2 × Bool) ↪ Fin 5) (s : Fin 2 → Bool) :
    row e s = {e (0,s 0), e (1,s 1)} := by
  have h : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  simp [row,h]

private theorem seed_in_edges (R : Finset (Fin 5)) (h : seed R ≠ 0) :
    R ∈ ScratchBowtie60496.plus ∪ ScratchBowtie60496.minus := by
  by_cases hp : R ∈ ScratchBowtie60496.plus
  · exact Finset.mem_union_left _ hp
  · apply Finset.mem_union_right
    by_contra hm
    exact h (by simp [seed,hp,hm])

theorem seed_no_box : BoxFree (fun R => seed R ≠ 0) 2 := by
  rintro ⟨e,he⟩
  have hh (b c : Bool) : ({e (0,b),e (1,c)} : Finset (Fin 5)) ∈
      ScratchBowtie60496.plus ∪ ScratchBowtie60496.minus := by
    let s (i : Fin 2) := if i = 0 then b else c
    simpa [row_two,s] using seed_in_edges _ (he s)
  have h0 : e (0,false) ≠ e (0,true) := fun h => Bool.false_ne_true (Prod.mk.inj (e.injective h)).2
  have h1 : e (1,false) ≠ e (1,true) := fun h => Bool.false_ne_true (Prod.mk.inj (e.injective h)).2
  exact ScratchBowtie60496.no_square _ _ _ _ h0 h1 (hh false false) (hh false true)
    (hh true false) (hh true true)

theorem layer_no_box (m : ℕ) : BoxFree (fun R => layer m R ≠ 0) (2+m) := by
  induction m with
  | zero => exact seed_no_box
  | succ m ih =>
    have hp := free_add_pair (β := Fin 2) (fun R => layer m R ≠ 0) ih
    have htrans := free_transport _ hp (finSumFinEquiv.trans (finCongr (width_succ m)))
    rintro ⟨e,he⟩
    apply htrans
    refine ⟨e,fun s => ?_⟩
    let T := (finSumFinEquiv.trans (finCongr (width_succ m))).symm.finsetCongr (row e s)
    have hn : tensor (layer m) pair T ≠ 0 := he s
    change layer m T.toLeft ≠ 0 ∧ T.toRight.card = 1
    exact ⟨fun h => hn (by simp [tensor,h]), pair_weight _ (fun h => hn (by simp [tensor,h]))⟩

end ScratchTensorBowtie60496
namespace ScratchTensorTrade60496
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def delta (B T : Finset α) : ℤ := if T = B then 1 else 0

theorem delta_moment (B R : Finset α) : moment (delta B) R = if R ⊆ B then 1 else 0 := by
  unfold moment
  rw [Finset.sum_eq_single B]
  · simp [delta]
  · intro T _ h
    simp [delta,h]
  · simp

theorem delta_weight (B : Finset α) : concentrated (delta B) B.card := by
  intro T hT
  by_cases h : T = B
  · rw [h]
  · exact (hT (by simp [delta,h])).elim

theorem delta_volume (B : Finset α) : volume (delta B) = 1 := by
  unfold volume
  rw [Finset.sum_eq_single B]
  · simp [delta]
  · intro T _ h
    simp [delta,h]
  · simp

theorem delta_signed (B : Finset α) : unitSigned (delta B) := by
  intro T
  by_cases h : T = B <;> simp [delta,h]

end ScratchTensorTrade60496

namespace ScratchNoBox60496
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
 theorem free_add_empty (G : Finset α → Prop) {r : ℕ} (hg : BoxFree G r) :
    BoxFree (fun T : Finset (α ⊕ β) => G T.toLeft ∧ T.toRight = ∅) r := by
  classical
  rintro ⟨e,he⟩
  have left (w : Fin r × Bool) : ∃ a, e w = Sum.inl a := by
    have hm : e w ∈ row e (fun _ => w.2) := (row_iff _ _ _).mpr ⟨w.1, by cases w; rfl⟩
    generalize hh : e w = z at hm ⊢
    cases z with
    | inl a => exact ⟨a,rfl⟩
    | inr b =>
      have hb : b ∈ (row e (fun _ => w.2)).toRight := Finset.mem_toRight.mpr hm
      rw [(he _).2] at hb
      exact (Finset.notMem_empty _ hb).elim
  choose a ha using left
  let p : (Fin r × Bool) ↪ α := ⟨a, by
    intro w z h
    exact e.injective (by rw [ha,ha,h])⟩
  apply hg
  refine ⟨p, fun s => ?_⟩
  have eq : row p s = (row e s).toLeft := by
    ext v
    simp only [Finset.mem_toLeft, row_iff,ha,Sum.inl.injEq]
    rfl
  rw [eq]
  exact (he s).1


end ScratchNoBox60496

namespace ScratchTensorBowtie60496
open ScratchTensorTrade60496 ScratchNoBox60496

variable {β : Type*} [Fintype β] [DecidableEq β]

def padded (m : ℕ) (B : Finset β) : Finset (Fin (width m) ⊕ β) → ℤ :=
  tensor (layer m) (delta B)

theorem padded_properties (m : ℕ) (B : Finset β) :
    concentrated (padded m B) (2+m+B.card) ∧ vanishes (padded m B) (2+m) ∧
    (positive (padded m B)).card = 3*2^m ∧ (negative (padded m B)).card = 3*2^m := by
  obtain ⟨hw,hv,hs,hc⟩ := layer_properties m
  have hvan : vanishes (padded m B) (2+m) := by
    apply vanishes_tensor (r := 2+m) (s := 0) _ _ hv
    intro R hR
    omega
  have hvol : volume (padded m B) = 6*2^m := by
    rw [padded,volume_tensor,hc,delta_volume,mul_one]
  have ⟨hcnt,hsigns⟩ := sign_counts (padded m B)
    (unitSigned_tensor _ _ hs (delta_signed B))
    (fun R hR => hvan R (by omega))
  rw [hvol] at hcnt
  refine ⟨concentrated_tensor _ _ hw (delta_weight B),hvan,?_⟩
  omega

theorem padded_top (m : ℕ) (B : Finset β) (R : Finset (Fin (width m) ⊕ β)) (hR : R.card = 2+m) :
    moment (padded m B) R = if R.toRight = ∅ then layer m R.toLeft else 0 := by
  obtain ⟨hw,hv,_,_⟩ := layer_properties m
  have hc := Finset.card_toLeft_add_card_toRight (u := R)
  rw [padded,moment_tensor,delta_moment]
  by_cases h : R.toRight = ∅
  · rw [h,if_pos (Finset.empty_subset _),if_pos rfl,mul_one]
    exact moment_full _ hw _ (by simp [h,hR] at hc; exact hc)
  · have hpos : 0 < R.toRight.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    rw [hv _ (by omega),zero_mul,if_neg h]

theorem padded_no_box (m : ℕ) (B : Finset β) :
    BoxFree (fun R => moment (padded m B) R ≠ 0) (2+m) := by
  rintro ⟨e,he⟩
  apply free_add_empty (β := β) _ (layer_no_box m)
  refine ⟨e,fun s => ?_⟩
  have hc : (row e s).card = 2+m := by
    unfold row
    rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj (e.injective h)).1)]
    simp
  have hn : moment (padded m B) (row e s) ≠ 0 := he s
  rw [padded_top _ _ _ hc] at hn
  by_cases h : (row e s).toRight = ∅
  · exact ⟨by simpa [h] using hn,h⟩
  · simp [h] at hn

end ScratchTensorBowtie60496

namespace ScratchTensorBowtie60496
open ScratchTensorTrade60496 ScratchNoBox60496
open scoped BigOperators

def fixed (d : ℕ) : Finset (Fin (2*d)) :=
  Finset.univ.map (Fin.castLEEmb (by omega : d ≤ 2*d))

theorem fixed_card (d : ℕ) : (fixed d).card = d := by
  simp [fixed]

private theorem total_width (m d : ℕ) : width m + 2*d = 2*(2+m+d)+1 := by
  unfold width
  omega

def label (m d : ℕ) : Fin (width m) ⊕ Fin (2*d) ≃ Fin (2*(2+m+d)+1) :=
  finSumFinEquiv.trans (finCongr (total_width m d))

def witness (m d : ℕ) : Finset (Fin (2*(2+m+d)+1)) → ℤ :=
  transport (label m d) (padded m (fixed d))

theorem witness_weights (m d : ℕ) : concentrated (witness m d) (2+m+d) ∧ vanishes (witness m d) (2+m) := by
  obtain ⟨a,b,_,_⟩ := padded_properties m (fixed d)
  rw [fixed_card] at a
  exact ⟨concentrated_transport _ _ _ a, vanishes_transport _ _ _ b⟩

theorem witness_counts (m d : ℕ) : unitSigned (witness m d) ∧
    (positive (witness m d)).card = 3*2^m ∧ (negative (witness m d)).card = 3*2^m := by
  obtain ⟨_,hv,hs,hc⟩ := layer_properties m
  have hu : unitSigned (witness m d) := unitSigned_transport _ _ (unitSigned_tensor _ _ hs (delta_signed _))
  have hv' : vanishes (witness m d) 1 := fun R hR => (witness_weights m d).2 R (by omega)
  have hvol : volume (witness m d) = 6*2^m := by
    simp only [witness, volume_transport, padded, volume_tensor, hc, delta_volume, mul_one]
  obtain ⟨hcnt,hbal⟩ := sign_counts _ hu hv'
  rw [hvol] at hcnt
  exact ⟨hu, by omega, by omega⟩

theorem witness_no_box (m d : ℕ) : BoxFree (fun R => moment (witness m d) R ≠ 0) (2+m) := by
  have h := free_transport _ (padded_no_box m (fixed d)) (label m d)
  simpa only [witness,moment_transport] using h

private theorem layer_card_support (m : ℕ) :
    ((Finset.univ : Finset (Finset (Fin (width m)))).filter (fun S => layer m S ≠ 0)).card = 6*2^m := by
  obtain ⟨_,_,hs,hv⟩ := layer_properties m
  rw [← hv]
  unfold volume
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rcases hs S with h | h | h <;> simp [h]

private def top (m d : ℕ) : Finset (Finset (Fin (2*(2+m+d)+1))) :=
  Finset.univ.filter (fun H => H.card = 2+m ∧ moment (witness m d) H ≠ 0)

private def insertCore (m d : ℕ) (S : Finset (Fin (width m))) : Finset (Fin (2*(2+m+d)+1)) :=
  (label m d).finsetCongr (S.disjSum (∅ : Finset (Fin (2*d))))

private theorem top_eq_image (m d : ℕ) :
    top m d = (Finset.univ.filter (fun S => layer m S ≠ 0)).image (insertCore m d) := by
  ext H
  let R := (label m d).symm.finsetCongr H
  have hcard : R.card = H.card := by simp [R,Equiv.finsetCongr_apply]
  have hmem : H ∈ top m d ↔ H.card = 2+m ∧ moment (padded m (fixed d)) R ≠ 0 := by
    simp [top,witness,moment_transport,R]
  rw [hmem]
  constructor
  · rintro ⟨hh,hn⟩
    have ht := padded_top m (fixed d) R (hcard.trans hh)
    have hR : R.toRight = ∅ := by
      by_contra h
      exact hn (by simpa only [if_neg h] using ht)
    have hl : layer m R.toLeft ≠ 0 := by
      rw [ht, if_pos hR] at hn
      exact hn
    refine Finset.mem_image.mpr ⟨R.toLeft,by simpa using hl,?_⟩
    change (label m d).finsetCongr (R.toLeft.disjSum ∅) = H
    rw [← hR,Finset.toLeft_disjSum_toRight]
    exact (label m d).finsetCongr.apply_symm_apply H
  · intro hh
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hh
    have hs : layer m S ≠ 0 := (Finset.mem_filter.mp hS).2
    have hsc : S.card = 2+m := (layer_properties m).1 _ hs
    have heq : R = S.disjSum (∅ : Finset (Fin (2*d))) := (label m d).finsetCongr.symm_apply_apply _
    have hrc : R.card = 2+m := by simp [heq,hsc]
    refine ⟨hcard.symm.trans hrc,?_⟩
    rw [padded_top _ _ _ hrc,heq,Finset.toRight_disjSum,Finset.toLeft_disjSum,if_pos rfl]
    exact hs

theorem top_size (m d : ℕ) : (top m d).card = 6*2^m := by
  rw [top_eq_image, Finset.card_image_of_injective]
  · exact layer_card_support m
  · intro S T h
    obtain ⟨he,_⟩ := Finset.disjSum_inj.mp ((label m d).finsetCongr.injective h)
    exact he

end ScratchTensorBowtie60496

namespace ScratchRealizeTradeRows60496
open scoped BigOperators

variable {J α : Type*} [DecidableEq J] [DecidableEq α]

noncomputable def count (A : Finset J) (F : J → Finset α) (H : Finset α) : ℕ :=
  (A.filter (fun j => H ⊆ F j)).card

def isBank (A : Finset J) (k : ℕ) (F : J → Finset α) : Prop :=
  (∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅

private theorem count_int (A : Finset J) (F : J → Finset α) (H : Finset α) :
    (count A F H : ℤ) = ∑ j ∈ A, if H ⊆ F j then (1 : ℤ) else 0 := by
  simp only [count, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem realize (A : Finset J) (p n : Finset (Finset α)) (k : ℕ) (T₀ : Finset α)
    (h₀ : T₀.card = k) (hp : ∀ T ∈ p, (T : Finset α).card = k)
    (hn : ∀ T ∈ n, (T : Finset α).card = k) (hc : p.card = n.card) (ha : p.card ≤ A.card) :
    ∃ F G : J → Finset α, isBank A k F ∧ isBank A k G ∧
      ∀ H : Finset α, (count A F H : ℤ) - count A G H =
        ((p.filter (fun T => H ⊆ T)).card : ℤ) - (n.filter (fun T => H ⊆ T)).card := by
  classical
  obtain ⟨D,hDA,hD⟩ := Finset.exists_subset_card_eq ha
  let ep : D ≃ p := Fintype.equivOfCardEq (by simpa using hD)
  let en : D ≃ n := Fintype.equivOfCardEq (by simpa using hD.trans hc)
  let extend (V : Finset (Finset α)) (e : D ≃ V) (j : J) : Finset α :=
    if h : j ∈ D then (e ⟨j,h⟩).val else if j ∈ A then T₀ else ∅
  have hBank (V : Finset (Finset α)) (e : D ≃ V) (hV : ∀ T ∈ V, (T : Finset α).card = k) :
      isBank A k (extend V e) := by
    constructor
    · intro j hj
      by_cases hd : j ∈ D
      · simpa [extend,hd] using hV _ (e ⟨j,hd⟩).property
      · simp [extend,hd,hj,h₀]
    · intro j hj
      have hd : j ∉ D := fun h => hj (hDA h)
      simp [extend, hd,hj]
  refine ⟨extend p ep, extend n en, hBank p ep hp, hBank n en hn, ?_⟩
  intro H
  let χ (T : Finset α) : ℤ := if H ⊆ T then 1 else 0
  have hsum (V : Finset (Finset α)) (e : D ≃ V) :
      (∑ j ∈ D, χ (extend V e j)) = ((V.filter (fun T => H ⊆ T)).card : ℤ) := by
    rw [← Finset.sum_coe_sort]
    calc
      _ = ∑ T : V, χ T.val := by
        apply Fintype.sum_equiv e
        intro j
        simp [extend,j.property]
      _ = _ := by
        rw [Finset.sum_coe_sort]
        simp only [χ, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [count_int,count_int]
  change (∑ j ∈ A, χ (extend p ep j)) - (∑ j ∈ A, χ (extend n en j)) = _
  rw [←Finset.sum_sub_distrib]
  have eq := Finset.sum_subset (f := fun j => χ (extend p ep j) - χ (extend n en j)) hDA
    (fun j hj hd => by simp [extend,hd,hj])
  rw [← eq, Finset.sum_sub_distrib, hsum,hsum]

end ScratchRealizeTradeRows60496

namespace ScratchTensorBowtie60496
open ScratchTensorTrade60496 ScratchRealizeTradeRows60496 ScratchNoBox60496
open scoped BigOperators

private theorem moment_signed_counts {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → ℤ) (hs : unitSigned f) (H : Finset α) :
    moment f H = (((positive f).filter (fun T => H ⊆ T)).card : ℤ) -
      (((negative f).filter (fun T => H ⊆ T)).card : ℤ) := by
  unfold moment positive negative
  simp only [Finset.filter_filter,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rcases hs T with h | h | h <;> by_cases he : H ⊆ T <;> simp [h,he]

theorem sharp_incidence {J : Type*} [DecidableEq J] (A : Finset J) (m d : ℕ)
    (hA : 3*2^m ≤ A.card) :
    ∃ F G : J → Finset (Fin (2*(2+m+d)+1)),
      isBank A (2+m+d) F ∧ isBank A (2+m+d) G ∧
      (∀ H, H.card < 2+m → count A F H = count A G H) ∧
      (((Finset.univ.filter (fun H => H.card = 2+m ∧ count A F H ≠ count A G H)).card) = 6*2^m) ∧
      BoxFree (fun H => count A F H ≠ count A G H) (2+m) := by
  classical
  let f := witness m d
  obtain ⟨hs,hp,hn⟩ := witness_counts m d
  obtain ⟨hw,hv⟩ := witness_weights m d
  have hpos : 0 < (positive f).card := by
    rw [show (positive f).card = 3*2^m from hp]
    positivity
  obtain ⟨T₀,hT₀⟩ := Finset.card_pos.mp hpos
  have pos_w (T) (h : T ∈ positive f) : (T : Finset (Fin (2*(2+m+d)+1))).card = 2+m+d := by
    apply hw
    have ht : f T = 1 := (Finset.mem_filter.mp h).2
    change f T ≠ 0
    rw [ht]
    decide
  have neg_w (T) (h : T ∈ negative f) : (T : Finset (Fin (2*(2+m+d)+1))).card = 2+m+d := by
    apply hw
    have ht : f T = -1 := (Finset.mem_filter.mp h).2
    change f T ≠ 0
    rw [ht]
    decide
  obtain ⟨F,G,hF,hG,hm⟩ := realize A (positive f) (negative f) _ T₀ (pos_w T₀ hT₀) pos_w neg_w
    (hp.trans hn.symm) (hp.trans_le hA)
  have he (H) : (count A F H : ℤ) - count A G H = moment f H := (hm H).trans (moment_signed_counts f hs H).symm
  have hne (H) : count A F H ≠ count A G H ↔ moment f H ≠ 0 := by
    rw [← he,sub_ne_zero]
    simp
  refine ⟨F,G,hF,hG,?_,?_,?_⟩
  · intro H hH
    have hc := hv H hH
    by_contra h
    exact ((hne H).mp h) hc
  · have eq : (Finset.univ.filter (fun H => H.card = 2+m ∧ count A F H ≠ count A G H)) = top m d := by
      ext H
      simp [top,hne,f]
    rw [eq,top_size]
  · rintro ⟨e,he⟩
    exact witness_no_box m d ⟨e,fun s => (hne _).mp (he s)⟩

end ScratchTensorBowtie60496

namespace Readout

open scoped BigOperators

section Hamming
variable {J : Type} [Fintype J] [DecidableEq J]

def disagreement (f g : J → ℕ) : Finset J := Finset.univ.filter (fun j => f j ≠ g j)

def errors (f y : J → ℕ) : ℕ := (disagreement f y).card

lemma errors_triangle (f g y : J → ℕ) : errors f g ≤ errors f y + errors g y := by
  classical
  apply le_trans (Finset.card_le_card (t:=disagreement f y ∪ disagreement g y) ?_) (Finset.card_union_le _ _)
  intro j hj
  simp only [disagreement,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union] at hj ⊢
  by_cases h : f j = y j
  · exact Or.inr (fun hg => hj (h.trans hg.symm))
  · exact Or.inl h

lemma errors_midpoint (f g : J → ℕ) (t : ℕ) (h : errors f g ≤ 2*t) :
    ∃ y : J → ℕ, errors f y ≤ t ∧ errors g y ≤ t := by
  classical
  let D := disagreement f g
  change D.card ≤ 2*t at h
  obtain ⟨S,hSD,hS⟩ := Finset.exists_subset_card_eq (s:=D) (min_le_left D.card t)
  let y (j : J) := if j ∈ S then f j else g j
  have left : disagreement f y = D \ S := by
    ext j
    simp only [y,disagreement,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    by_cases hj : j ∈ S <;> simp [hj,D,disagreement]
  have right : disagreement g y = S := by
    ext j
    by_cases hj : j ∈ S
    · have hd : f j ≠ g j := (Finset.mem_filter.mp (hSD hj)).2
      simp [y,disagreement,hj,hd.symm]
    · simp [y,disagreement,hj]
  refine ⟨y,?_,?_⟩
  · unfold errors
    rw [left,Finset.card_sdiff_of_subset hSD,hS]
    omega
  · unfold errors
    rw [right,hS]
    omega

lemma common_reports_iff (f g : J → ℕ) (t : ℕ) :
    (∃ y : J → ℕ, errors f y ≤ t ∧ errors g y ≤ t) ↔ errors f g ≤ 2*t := by
  constructor
  · rintro ⟨y,hy,hy'⟩
    have h := errors_triangle f g y
    omega
  · exact errors_midpoint f g t
end Hamming

section Queries
variable {L : Type} [DecidableEq L]

def hits (Q : List L) (V : Finset L) :=
  ((Finset.univ : Finset (Fin Q.length)).filter (fun j => Q.get j ∈ V)).card

noncomputable def repeated (E : Finset L) (m : L → ℕ) : List L :=
  E.toList.flatMap (fun e => List.replicate (m e) e)

lemma hits_countP (Q : List L) (V : Finset L) : hits Q V = Q.countP (fun e => decide (e ∈ V)) := by
  have eq := List.countP_ofFn Q.get (fun e => decide (e ∈ V))
  rw [List.ofFn_get] at eq
  rw [eq]
  unfold hits
  apply congrArg Finset.card
  ext i
  simp

lemma repeat_mem (E : Finset L) (m : L → ℕ) (e : L) (h : e ∈ repeated E m) : e ∈ E := by
  obtain ⟨h, hh, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
  exact Finset.mem_toList.mp hh

lemma hits_repeated (E V : Finset L) (m : L → ℕ) :
    hits (repeated E m) V = ∑ e ∈ E, if e ∈ V then m e else 0 := by
  rw [hits_countP,repeated,List.countP_flatMap]
  simp only [Function.comp_def,List.countP_replicate,decide_eq_true_eq]
  exact Finset.sum_map_toList _ _

lemma singleton_repeated (E : Finset L) (m : L → ℕ) (e : L) (he : e ∈ E) :
    hits (repeated E m) {e} = m e := by
  simp [hits_repeated,he]

lemma repeated_counterexample (E D : Finset L) (Dsub : D ⊆ E) (boxes : Set (Finset L))
    (bx : ∀ B ∈ boxes, B ⊆ E ∧ ∃ e ∈ B, e ∉ D) (a t : ℕ)
    (budget : a * D.card ≤ 2*t) :
    ∃ Q : List L, (∀ e ∈ Q, e ∈ E) ∧ (∀ e ∈ E, a ≤ hits Q {e}) ∧
      (∀ B ∈ boxes, 2*t < hits Q B) ∧ hits Q D ≤ 2*t := by
  classical
  let m (e : L) := if e ∈ D then a else max a (2*t+1)
  let Q := repeated E m
  refine ⟨Q,repeat_mem E m,?_,?_,?_⟩
  · intro e he
    rw [singleton_repeated E m e he]
    by_cases hd : e ∈ D <;> simp [m,hd]
  · intro B hb
    obtain ⟨BE,e,hB,hD⟩ := bx B hb
    have hi : e ∈ E := BE hB
    have hbound : m e ≤ ∑ x ∈ E, if x ∈ B then m x else 0 := by
      simpa [hB] using (Finset.single_le_sum (f:=fun x : L => if x ∈ B then m x else 0)
        (fun x _ => Nat.zero_le _) hi)
    change _ < hits (repeated E m) B
    rw [hits_repeated]
    have huge : 2*t < m e := by
      have mid : 2*t+1 ≤ max a (2*t+1) := le_max_right _ _
      simp only [m,if_neg hD]
      omega
    exact huge.trans_le hbound
  · change hits (repeated E m) D ≤ 2*t
    rw [hits_repeated,←Finset.sum_filter]
    have eqf : E.filter (fun e => e ∈ D) = D := by
      ext e
      exact ⟨fun he => (Finset.mem_filter.mp he).2,fun he => Finset.mem_filter.mpr ⟨Dsub he,he⟩⟩
    rw [eqf]
    calc
      _ = ∑ e ∈ D, a := by apply Finset.sum_congr rfl; intro e he; simp [m,he]
      _ ≤ _ := by simpa [Nat.mul_comm] using budget
lemma hits_mono (Q : List L) {V W : Finset L} (h : V ⊆ W) : hits Q V ≤ hits Q W :=
  Finset.card_le_card (fun _ hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩)

lemma hits_eq_sum (Q : List L) (V : Finset L) : hits Q V = ∑ e ∈ V, hits Q {e} := by
  classical
  unfold hits
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mem_singleton]
  simpa only [eq_comm] using (Finset.sum_ite_eq' V (Q.get j) (fun _ => (1 : ℕ))).symm

lemma hits_disagreement (Q : List L) (E : Finset L) (hQ : ∀ e ∈ Q, e ∈ E) (f g : L → ℕ) :
    hits Q (E.filter (fun e => f e ≠ g e)) = errors (f ∘ Q.get) (g ∘ Q.get) := by
  classical
  unfold hits errors disagreement
  apply congrArg Finset.card
  ext j
  have hj : Q.get j ∈ E := hQ _ (List.get_mem Q j)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_def,hj]

lemma recover_of_box_or_large (E : Finset L) (boxes : Set (Finset L))
    (Q : List L) (hQ : ∀ e ∈ Q, e ∈ E) (f g : L → ℕ) (y : Fin Q.length → ℕ)
    (a t N : ℕ) (hr : a*N > 2*t) (hq : ∀ e ∈ E, a ≤ hits Q {e})
    (hb : ∀ B ∈ boxes, 2*t < hits Q B)
    (hedge : let D := E.filter (fun e => f e ≠ g e)
      D.Nonempty → (∃ B ∈ boxes, B ⊆ D) ∨ N ≤ D.card)
    (hf : errors (f ∘ Q.get) y ≤ t) (hg : errors (g ∘ Q.get) y ≤ t) :
    ∀ e ∈ E, f e = g e := by
  classical
  let D := E.filter (fun e => f e ≠ g e)
  have ht := errors_triangle (f ∘ Q.get) (g ∘ Q.get) y
  have hD : hits Q D ≤ 2*t := by
    rw [hits_disagreement Q E hQ f g]
    omega
  intro e he
  by_contra hne
  rcases hedge ⟨e,Finset.mem_filter.mpr ⟨he,hne⟩⟩ with ⟨B,hbox,hsub⟩ | hlarge
  · exact (not_lt_of_ge (hits_mono Q hsub |>.trans hD)) (hb B hbox)
  · have hcost : a * D.card ≤ hits Q D := by
      rw [hits_eq_sum]
      calc
        a * D.card = ∑ e ∈ D, a := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun d hd => hq d (Finset.mem_filter.mp hd).1)
    have hh := (Nat.mul_le_mul_left a hlarge).trans (hcost.trans hD)
    omega

end Queries

end Readout

open scoped BigOperators

namespace ScratchAffineBox60496

private def sign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  revert a b
  decide

private def char {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (f : U →ₗ[ZMod 2] ZMod 2) : AddChar U ℤ where
  toFun x := sign (f x)
  map_zero_eq_one' := by simp [sign]
  map_add_eq_mul' x y := by rw [map_add, sign_add]

private theorem char_injective {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] :
    Function.Injective (char (U := U)) := by
  intro f g heq
  ext x
  have hx := congrArg (fun c : AddChar U ℤ => c x) heq
  change sign (f x) = sign (g x) at hx
  exact (by decide : ∀ a b : ZMod 2, sign a = sign b → a = b) (f x) (g x) hx

private theorem orth {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] (f g : U →ₗ[ZMod 2] ZMod 2) :
    (∑ x : U, sign (f x) * sign (g x)) =
      if f = g then (Fintype.card U : ℤ) else 0 := by
  classical
  have heq : f + g = 0 ↔ f = g := by
    constructor
    · intro h
      ext x
      have hx := LinearMap.congr_fun h x
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (f x) (g x) hx
    · intro h
      subst g
      ext x
      simp only [LinearMap.add_apply, LinearMap.zero_apply]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) (f x)
  have hz : char (U := U) (0 : U →ₗ[ZMod 2] ZMod 2) = 0 := by
    ext x
    simp [char, sign]
  calc
    (∑ x : U, sign (f x) * sign (g x)) = ∑ x : U, char (f + g) x := by
      apply Finset.sum_congr rfl
      intro x _
      change sign (f x) * sign (g x) = sign ((f + g) x)
      rw [LinearMap.add_apply, sign_add]
    _ = if char (f + g) = 0 then (Fintype.card U : ℤ) else 0 := AddChar.sum_eq_ite _
    _ = if f = g then (Fintype.card U : ℤ) else 0 := by
      simp only [← hz, char_injective.eq_iff, heq]

section
variable {U I : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] [Fintype I]

private theorem weighted (f : I → U →ₗ[ZMod 2] ZMod 2) (a : I → ZMod 2)
    (m : U →ₗ[ZMod 2] ZMod 2) :
    (∑ x : U, sign (m x) * ∑ i : I, sign (a i + (f i) x)) =
      (Fintype.card U : ℤ) * ∑ i : I, if f i = m then sign (a i) else 0 := by
  classical
  calc
    _ = ∑ i : I, sign (a i) * ∑ x : U, sign (m x) * sign (f i x) := by
      simp only [Finset.mul_sum, sign_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [orth]
      by_cases h : f i = m
      · subst m
        simp [mul_comm]
      · simp [h,Ne.symm h]

private theorem signed_weight (f : I → U →ₗ[ZMod 2] ZMod 2) (a : I → ZMod 2)
    (k : ℕ) (hw : ∀ x, ((Finset.univ : Finset I).filter
       (fun i => a i + (f i) x = 1)).card = k) (x : U) :
    (∑ i : I, sign (a i + (f i) x)) = (Fintype.card I : ℤ) - 2*k := by
  classical
  have hs (b : ZMod 2) : sign b = 1 - 2 * (if b = 1 then (1 : ℤ) else 0) := by
    revert b
    decide
  simp only [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one, ← Finset.sum_filter, hw]

 theorem has_mate (f : I → U →ₗ[ZMod 2] ZMod 2) (a : I → ZMod 2)
    (k : ℕ) (hw : ∀ x, ((Finset.univ : Finset I).filter
      (fun i => a i + (f i) x = 1)).card = k) (i₀ : I) (hi₀ : f i₀ ≠ 0) :
    ∃ j, f j = f i₀ ∧ a j ≠ a i₀ := by
  classical
  let m := f i₀
  have h0 : (∑ x : U, sign (m x)) = 0 := by
    simpa [sign, show m ≠ 0 from hi₀] using orth m 0
  have hz : (∑ x : U, sign (m x) * ∑ i : I, sign (a i + (f i) x)) = 0 := by
    simp only [signed_weight f a k hw, ← Finset.sum_mul, h0, zero_mul]
  rw [weighted] at hz
  have hc : (Fintype.card U : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt Fintype.card_pos
  have hbal := (mul_eq_zero.mp hz).resolve_left hc
  by_contra! hn
  have hsum : (∑ i : I, if f i = m then sign (a i) else 0) =
      (((Finset.univ : Finset I).filter (fun i => f i = m)).card : ℤ) * sign (a i₀) := by
    rw [← Finset.sum_filter]
    calc
      _ = ∑ i ∈ (Finset.univ : Finset I).filter (fun i => f i = m), sign (a i₀) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hn i (Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  have hpos : 0 < ((Finset.univ : Finset I).filter (fun i => f i = m)).card :=
    Finset.card_pos.mpr ⟨i₀, by simp [m]⟩
  have hsne (b : ZMod 2) : sign b ≠ 0 := by simp [sign]; split <;> decide
  have hcard : (((Finset.univ : Finset I).filter (fun i => f i = m)).card : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpos
  rw [hsum] at hbal
  exact (mul_ne_zero hcard (hsne _)) hbal
end

section Select
variable {U I : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] [Fintype I]



private theorem pair_of_basis {r : ℕ} (f : I → U →ₗ[(ZMod 2)] (ZMod 2)) (a : I → (ZMod 2))
    (k : ℕ) (hw : ∀ x, ((Finset.univ : Finset I).filter
      (fun i => a i + f i x = 1)).card = k)
    (b : Module.Basis (Fin r) (ZMod 2) (Module.Dual (ZMod 2) U)) (hb : ∀ i, b i ∈ Set.range f) :
    ∃ p : (Fin r × Bool) ↪ I, ∀ s : Fin r → Bool,
      ∃! x : U, ∀ i, a (p (i,s i)) + f (p (i,s i)) x = 1 := by
  classical
  letI : Module.Finite (ZMod 2) U := Module.Finite.of_finite
  choose idx hidx using hb
  have hn (i : Fin r) : f (idx i) ≠ 0 := by rw [hidx]; exact b.ne_zero i
  choose mate hm hdiff using fun i => has_mate f a k hw (idx i) (hn i)
  let choosePair (w : Fin r × Bool) := if w.2 then mate w.1 else idx w.1
  have hf (w : Fin r × Bool) : f (choosePair w) = b w.1 := by
    rcases w with ⟨i,d⟩
    cases d <;> simp [choosePair, hm, hidx]
  have inj : Function.Injective choosePair := by
    rintro ⟨i,d⟩ ⟨j,e⟩ h
    have hij : i = j := b.injective (by simpa only [hf] using congrArg f h)
    subst j
    have hde : d = e := by
      cases d <;> cases e <;> try rfl
      · exact (hdiff i (congrArg a h.symm)).elim
      · exact (hdiff i (congrArg a h)).elim
    subst e
    rfl
  refine ⟨⟨choosePair,inj⟩, ?_⟩
  intro s
  let v (i : Fin r) : (ZMod 2) := 1 - a (choosePair (i,s i))
  let g : Module.Dual (ZMod 2) (Module.Dual (ZMod 2) U) := b.constr (ZMod 2) v
  let x := (Module.evalEquiv (ZMod 2) U).symm g
  have hx (i : Fin r) : b i x = v i := by
    change b i ((Module.evalEquiv (ZMod 2) U).symm g) = v i
    rw [Module.apply_evalEquiv_symm_apply]
    exact b.constr_basis (ZMod 2) v i
  refine ⟨x, ?_, ?_⟩
  · intro i
    show a (choosePair (i,s i)) + f (choosePair (i,s i)) x = 1
    rw [hf, hx]
    simp [v]
  · intro y hy
    apply (Module.evalEquiv (ZMod 2) U).injective
    apply b.ext
    intro i
    change b i y = b i x
    rw [hx]
    specialize hy i
    change a (choosePair (i,s i)) + f (choosePair (i,s i)) y = 1 at hy
    rw [hf] at hy
    dsimp [v]
    linear_combination hy

private theorem reindex_basis {r : ℕ} {J : Type*} [Finite J]
    (f : I → U →ₗ[(ZMod 2)] (ZMod 2)) (b : Module.Basis J (ZMod 2) (Module.Dual (ZMod 2) U))
    (hr : Module.finrank (ZMod 2) U = r) (hb : Set.range b ⊆ Set.range f) :
    ∃ c : Module.Basis (Fin r) (ZMod 2) (Module.Dual (ZMod 2) U), ∀ i, c i ∈ Set.range f := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  have hcard : Fintype.card J = r := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, hr]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨b.reindex e, fun i => hb ?_⟩
  exact ⟨e.symm i, by simp⟩

theorem exists_pairs {r : ℕ} (f : I → U →ₗ[(ZMod 2)] (ZMod 2)) (a : I → (ZMod 2)) (k : ℕ)
    (hw : ∀ x, ((Finset.univ : Finset I).filter (fun i => a i + f i x = 1)).card = k)
    (hinj : Function.Injective fun x i => f i x)
    (hr : Module.finrank (ZMod 2) U = r) :
    ∃ p : (Fin r × Bool) ↪ I, ∀ s : Fin r → Bool,
      ∃! x : U, ∀ i, a (p (i,s i)) + f (p (i,s i)) x = 1 := by
  classical
  letI : Module.Finite (ZMod 2) U := Module.Finite.of_finite
  have hsp : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    apply hx
    apply hinj
    funext i
    simpa using h (f i) ⟨i,rfl⟩
  haveI : Finite (Module.Dual (ZMod 2) U) := Finite.of_injective
    (fun g : Module.Dual (ZMod 2) U => (g : U → (ZMod 2))) DFunLike.coe_injective
  let b := Module.Basis.ofSpan (le_of_eq hsp.symm)
  obtain ⟨c,hc⟩ := reindex_basis f b hr (Module.Basis.ofSpan_subset _)
  exact pair_of_basis f a k hw c hc
end Select

end ScratchAffineBox60496

namespace ScratchFlatBridge60496

variable {α U : Type*} [DecidableEq α] [Fintype α]
  [AddCommGroup U] [Module (ZMod 2) U] [Fintype U]

def container (H : Finset α) : Finset (Finset α) :=
  Finset.univ.filter (fun T => H ⊆ T)

 def box {r : ℕ} (e : (Fin r × Bool) ↪ α) : Finset (Finset α) :=
  Finset.univ.image (fun s : Fin r → Bool => Finset.univ.image (fun i : Fin r => e (i,s i)))

theorem flat_forces_box {r k : ℕ} (f : Finset α → ℤ) (S : Finset (Finset α))
    (hodd : ∀ H : Finset (Finset α), ((H ∩ S).card : ZMod 2) ≠ 0 → ∑ T ∈ H, f T ≠ 0)
    (hw : ∀ T ∈ S, (T : Finset α).card = k) (p : U ≃ S)
    (a : α → ZMod 2) (g : α → U →ₗ[ZMod 2] ZMod 2)
    (ha : ∀ x i, i ∈ (p x).val ↔ a i + g i x = 1)
    (hr : Module.finrank (ZMod 2) U = r) :
    ∃ e : (Fin r × Bool) ↪ α, ∀ H ∈ box e, ∑ T ∈ container H, f T ≠ 0 := by
  classical
  have hw' (x : U) : (Finset.univ.filter (fun i => a i + g i x = 1)).card = k := by
    have eq : (Finset.univ.filter (fun i => a i + g i x = 1)) = (p x).val := by
      ext i
      simp [ha]
    rw [eq]; exact hw _ (p x).property
  have hg : Function.Injective fun x i => g i x := by
    intro x y hxy
    apply p.injective
    apply Subtype.ext
    ext i
    simp only [ha, congrFun hxy i]
  obtain ⟨e,he⟩ := ScratchAffineBox60496.exists_pairs g a k hw' hg hr
  refine ⟨e, ?_⟩
  intro H hH
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hH
  obtain ⟨x, hx, ux⟩ := he s
  let C := container (Finset.univ.image (fun i : Fin r => e (i,s i)))
  have hcontains (y : U) : (p y).val ∈ C ↔ ∀ i, a (e (i,s i)) + g (e (i,s i)) y = 1 := by
    simp [C,container,Finset.image_subset_iff,ha]
  have eq : C ∩ S = {(p x).val} := by
    ext T
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hTc,hTs⟩
      let y := p.symm ⟨T,hTs⟩
      have hy : p y = ⟨T,hTs⟩ := p.apply_symm_apply _
      have hyc : (p y).val ∈ C := by rw [hy]; exact hTc
      have hxy : y = x := ux y ((hcontains y).mp hyc)
      exact congrArg Subtype.val ((congrArg p hxy).symm.trans hy).symm
    · rintro rfl
      exact ⟨(hcontains x).mpr hx, (p x).property⟩
  apply hodd C
  rw [eq, Finset.card_singleton]
  decide

end ScratchFlatBridge60496

namespace Readout
open Score
open ScratchRealizeTradeRows60496

abbrev Loss (k : ℕ) := Finset (Fin (2*k+1))

def testSet (k r : ℕ) : Finset (Loss k) := Finset.univ.powersetCard r

lemma testSet_mem {k r : ℕ} {H : Loss k} : H ∈ testSet k r ↔ H.card = r := by simp [testSet]

lemma box_subset_tests {k r : ℕ} (e : (Fin r × Bool) ↪ Fin (2*k+1)) :
    ScratchFlatBridge60496.box e ⊆ testSet k r := by
  classical
  intro H hH
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hH
  rw [testSet_mem, Finset.card_image_of_injective _ (fun i j eq => (Prod.mk.inj (e.injective eq)).1)]
  simp

lemma counts_imply_before {n P k r : ℕ} (hr : r ≤ k)
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Loss k) (hF : rowBank A F) (hG : rowBank A G)
    (low : ∀ S, S.card < r → count A F S = count A G S) :
    ∀ H, H.card < r → score b row F H = score b row G H := by
  classical
  intro H hH
  by_cases h0 : H.card = 0
  · have hE : H = ∅ := Finset.card_eq_zero.mp h0
    subst H
    rw [score_by_incidence b row A F hF ∅ (by simp),score_by_incidence b row A G hG ∅ (by simp)]
    simp
  · apply (bank_score_occ_iff b row A F G hF hG H (Nat.pos_of_ne_zero h0) (by omega) ?_).mpr
    · exact low H hH
    · intro S hsub hne
      exact low S (lt_trans (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)) hH)

lemma sharp_pairs {J : Type*} [DecidableEq J] {k r : ℕ} (h2 : 2 ≤ r) (hr : r ≤ k)
    (A : Finset J) (hA : 3*2^(r-2) ≤ A.card) :
    ∃ F G : J → Loss k,
      isBank A k F ∧ isBank A k G ∧ (∀ H, H.card < r → count A F H = count A G H) ∧
      ((testSet k r).filter (fun H => count A F H ≠ count A G H)).card = 3*2^(r-1) ∧
      ScratchNoBox60496.BoxFree (fun H => count A F H ≠ count A G H) r := by
  let m := r-2
  let d := k-r
  have er : r = 2+m := by omega
  have ek : k = 2+m+d := by omega
  obtain ⟨F,G,hF,hG,hlo,hsize,hbox⟩ := ScratchTensorBowtie60496.sharp_incidence A m d hA
  have hs (F G : J → Loss (2+m+d)) : ((testSet (2+m+d) (2+m)).filter
      (fun H => count A F H ≠ count A G H)) =
      Finset.univ.filter (fun H => H.card = 2+m ∧ count A F H ≠ count A G H) := by
    ext H
    simp [testSet_mem]
  rw [er,ek]
  refine ⟨F,G,hF,hG,hlo,?_,hbox⟩
  rw [hs,hsize,show 2+m-1 = m+1 by omega,pow_succ]
  omega

lemma sharp_counterexample {n P k r : ℕ} (h2 : 2 ≤ r) (hr : r ≤ k)
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) (A : Finset (Fin P)) (a t : ℕ)
    (hwide : 3*2^(r-2) ≤ A.card) (hfault : a*(3*2^(r-1)) ≤ 2*t) :
    ∃ Q : List (Loss k),
      (∀ H ∈ Q, H ∈ testSet k r) ∧
      (∀ H ∈ testSet k r, a ≤ hits Q {H}) ∧
      (∀ e : (Fin r × Bool) ↪ Fin (2*k+1), 2*t < hits Q (ScratchFlatBridge60496.box e)) ∧
      ∃ F G : Fin P → Loss k, rowBank A F ∧ rowBank A G ∧
        (∀ H, H.card < r → score b row F H = score b row G H) ∧
        ∃ y : Fin Q.length → ℕ, errors (score b row F ∘ Q.get) y ≤ t ∧
          errors (score b row G ∘ Q.get) y ≤ t ∧
          ∃ H ∈ testSet k r, score b row F H ≠ score b row G H := by
  classical
  obtain ⟨F,G,hF,hG,hlo,hsize,hbox⟩ := sharp_pairs h2 hr A hwide
  have hb := counts_imply_before hr b row A F G hF hG hlo
  let D := (testSet k r).filter (fun H => score b row F H ≠ score b row G H)
  have heq : D = (testSet k r).filter (fun H => count A F H ≠ count A G H) := by
    ext H
    simp only [D, Finset.mem_filter]
    by_cases h : H ∈ testSet k r
    · simp only [h,true_and]
      apply not_congr
      exact before_score_iff_occ hr b row A F G hF hG hb H (testSet_mem.mp h) (by omega)
    · simp [h]
  have hcard : D.card = 3*2^(r-1) := heq ▸ hsize
  let boxes : Set (Finset (Loss k)) := Set.range (ScratchFlatBridge60496.box (r := r))
  have bx : ∀ B ∈ boxes, B ⊆ testSet k r ∧ ∃ e ∈ B, e ∉ D := by
    rintro B ⟨e,rfl⟩
    refine ⟨box_subset_tests e,?_⟩
    by_contra! h
    apply hbox
    refine ⟨e,fun s => ?_⟩
    have hm : ScratchNoBox60496.row e s ∈ ScratchFlatBridge60496.box e :=
      Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    have hd := h _ hm
    rw [heq] at hd
    exact (Finset.mem_filter.mp hd).2
  obtain ⟨Q,hQ,hQfreq,hQbox,hQD⟩ := repeated_counterexample (testSet k r) D
    (Finset.filter_subset _ _) boxes bx a t (by rw [hcard]; exact hfault)
  have herr := (hits_disagreement Q (testSet k r) hQ (score b row F) (score b row G)).symm ▸ hQD
  obtain ⟨y,hyf,hyg⟩ := errors_midpoint _ _ _ herr
  have posD : 0 < D.card := by rw [hcard]; positivity
  obtain ⟨H,hH⟩ := Finset.card_pos.mp posD
  have hHd := Finset.mem_filter.mp hH
  exact ⟨Q,hQ,hQfreq,fun e => hQbox _ ⟨e,rfl⟩,F,G,hF,hG,hb,y,hyf,hyg,H,hHd.1,hHd.2⟩

end Readout

namespace BankTrade

open scoped BigOperators

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def rowTrade (A : Finset J) (F G : J → Finset V) (T : Finset V) : ℤ :=
  ((A.filter (fun j => F j = T)).card : ℤ) -
    ((A.filter (fun j => G j = T)).card : ℤ)

def rowSupport (A : Finset J) (F G : J → Finset V) : Finset (Finset V) :=
  Finset.univ.filter (fun T => rowTrade A F G T ≠ 0)

lemma rowTrade_vanish (A : Finset J) (F G : J → Finset V) (T : Finset V)
    (hF : T ∉ A.image F) (hG : T ∉ A.image G) : rowTrade A F G T = 0 := by
  have emptyF : A.filter (fun j => F j = T) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hF (Finset.mem_image.mpr ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩)
  have emptyG : A.filter (fun j => G j = T) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hG (Finset.mem_image.mpr ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩)
  simp [rowTrade,emptyF,emptyG]

lemma rowSupport_card_le (A : Finset J) (F G : J → Finset V) :
    (rowSupport A F G).card ≤ 2 * A.card := by
  have hsubset : rowSupport A F G ⊆ A.image F ∪ A.image G := by
    intro T hT
    by_contra h
    have hF : T ∉ A.image F := fun hmem => h (Finset.mem_union_left _ hmem)
    have hG : T ∉ A.image G := fun hmem => h (Finset.mem_union_right _ hmem)
    exact (Finset.mem_filter.mp hT).2 (rowTrade_vanish A F G T hF hG)
  have hcard := Finset.card_le_card hsubset
  have hU := Finset.card_union_le (A.image F) (A.image G)
  have hAF : (A.image F).card ≤ A.card := Finset.card_image_le
  have hAG : (A.image G).card ≤ A.card := Finset.card_image_le
  omega

lemma fiber_sum (A : Finset J) (F : J → Finset V) (S : Finset V) :
    (∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => S ⊆ T),
      ((A.filter (fun j => F j = T)).card : ℤ)) =
      ((A.filter (fun j => S ⊆ F j)).card : ℤ) := by
  classical
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => S ⊆ T),
        ∑ j ∈ A, if F j = T then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [←Finset.sum_filter]
      simp
    _ = ∑ j ∈ A, ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => S ⊆ T),
        if F j = T then (1 : ℤ) else 0 := Finset.sum_comm
    _ = ∑ j ∈ A, if S ⊆ F j then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.sum_ite_eq',eq_comm]
    _ = _ := by
      rw [←Finset.sum_filter]
      simp

lemma rowTrade_moment (A : Finset J) (F G : J → Finset V) (S : Finset V) :
    (∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => S ⊆ T),
      rowTrade A F G T) =
      ((A.filter (fun j => S ⊆ F j)).card : ℤ) -
      ((A.filter (fun j => S ⊆ G j)).card : ℤ) := by
  simp only [rowTrade,Finset.sum_sub_distrib, fiber_sum]



lemma incidence_supersets (A : Finset J) (F : J → Finset V) (k r : Nat)
    (hf : ∀ j ∈ A, (F j).card = k) (S : Finset V) (hs : S.card ≤ r) :
    (∑ H ∈ ((Finset.univ : Finset V).powersetCard r).filter (fun H => S ⊆ H),
      (A.filter (fun j => H ⊆ F j)).card) =
      (k-S.card).choose (r-S.card) * (A.filter (fun j => S ⊆ F j)).card := by
  classical
  let E := (Finset.univ : Finset V).powersetCard r
  have inner (j : J) (hj : j ∈ A) :
      (∑ H ∈ E.filter (fun H => S ⊆ H), if H ⊆ F j then 1 else 0) =
        if S ⊆ F j then (k-S.card).choose (r-S.card) else 0 := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one]
    by_cases hS : S ⊆ F j
    · rw [if_pos hS]
      have e : (E.filter (fun H => S ⊆ H)).filter (fun H => H ⊆ F j) =
          ((F j).powersetCard r).filter (fun H => S ⊆ H) := by
        ext H
        simp [E, and_comm, and_left_comm, and_assoc]
      rw [e, Finset.card_filter_powersetCard_subset S (F j) r hS hs, hf j hj]
      rfl
    · rw [if_neg hS]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro H hH
      have hp1 : S ⊆ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      have hp2 : H ⊆ F j := (Finset.mem_filter.mp hH).2
      exact hS (hp1.trans hp2)
  calc
    _ = ∑ H ∈ E.filter (fun H => S ⊆ H),
        ∑ j ∈ A, if H ⊆ F j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro H hH
      rw [←Finset.sum_filter]
      simp
    _ = ∑ j ∈ A, ∑ H ∈ E.filter (fun H => S ⊆ H),
        if H ⊆ F j then 1 else 0 := Finset.sum_comm
    _ = ∑ j ∈ A, if S ⊆ F j then (k-S.card).choose (r-S.card) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact inner j hj
    _ = _ := by
      rw [←Finset.sum_filter]
      simp [Nat.mul_comm]


def subsetTrade (A : Finset J) (F G : J → Finset V) (H : Finset V) : ℤ :=
  ((A.filter (fun j => H ⊆ F j)).card : ℤ) -
    ((A.filter (fun j => H ⊆ G j)).card : ℤ)

lemma subsetTrade_lower_zero (A : Finset J) (F G : J → Finset V)
    (k r : Nat) (hf : ∀ j ∈ A, (F j).card = k)
    (hg : ∀ j ∈ A, (G j).card = k)
    (lower : ∀ S : Finset V, S.card < r →
      (A.filter (fun j => S ⊆ F j)).card = (A.filter (fun j => S ⊆ G j)).card)
    (S : Finset V) (hS : S.card < r) :
    (∑ H ∈ ((Finset.univ : Finset V).powersetCard r).filter (fun H => S ⊆ H),
      subsetTrade A F G H) = 0 := by
  classical
  let E := ((Finset.univ : Finset V).powersetCard r).filter (fun H => S ⊆ H)
  have hF := incidence_supersets A F k r hf S (by omega)
  have hG := incidence_supersets A G k r hg S (by omega)
  have hl := lower S hS
  change (∑ H ∈ E, subsetTrade A F G H) = 0
  simp only [subsetTrade, Finset.sum_sub_distrib]
  rw [←Nat.cast_sum, ←Nat.cast_sum]
  change ((∑ H ∈ ((Finset.univ : Finset V).powersetCard r).filter (fun H => S ⊆ H),
      (A.filter (fun j => H ⊆ F j)).card : Nat) : ℤ) -
    ((∑ H ∈ ((Finset.univ : Finset V).powersetCard r).filter (fun H => S ⊆ H),
      (A.filter (fun j => H ⊆ G j)).card : Nat) : ℤ) = 0
  rw [hF,hG,hl]
  ring

end BankTrade

namespace Readout
open Score BankTrade
open scoped BigOperators

abbrev ibox {k r : ℕ} (e : (Fin r × Bool) ↪ Fin (2*k+1)) := ScratchFlatBridge60496.box e

private def measuredTrade {k P : ℕ} (r : ℕ) (A : Finset (Fin P)) (F G : Fin P → Loss k)
    (H : Loss k) : ℤ := if H ∈ testSet k r then subsetTrade A F G H else 0

private theorem measured_off_layer {k P : ℕ} (r : ℕ) (A : Finset (Fin P)) (F G : Fin P → Loss k)
    (H : Loss k) (hn : measuredTrade r A F G H ≠ 0) : H.card = r := by
  by_cases h : H ∈ testSet k r
  · exact testSet_mem.mp h
  · simp [measuredTrade,h] at hn

private theorem measured_low {k P r : ℕ} (A : Finset (Fin P)) (F G : Fin P → Loss k)
    (hF : rowBank A F) (hG : rowBank A G)
    (low : ∀ S : Loss k, S.card < r → (A.filter (fun j => S ⊆ F j)).card =
          (A.filter (fun j => S ⊆ G j)).card) (S : Loss k) (hS : S.card < r) :
    ∑ H ∈ ScratchFlatBridge60496.container S, measuredTrade r A F G H = 0 := by
  classical
  have eq : (∑ H ∈ ScratchFlatBridge60496.container S, measuredTrade r A F G H) =
      ∑ H ∈ (testSet k r).filter (fun H => S ⊆ H), subsetTrade A F G H := by
    have hfilt : (testSet k r).filter (fun H => S ⊆ H) =
        Finset.univ.filter (fun H => S ⊆ H ∧ H ∈ testSet k r) := by
      ext H
      simp [and_comm]
    rw [hfilt]
    simp only [ScratchFlatBridge60496.container, measuredTrade, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro H _
    by_cases h : S ⊆ H <;> by_cases h' : H ∈ testSet k r <;> simp [h,h']
  rw [eq]
  exact subsetTrade_lower_zero A F G k r hF.1 hG.1 low S hS

private theorem row_weight {k P : ℕ} (A : Finset (Fin P)) (F G : Fin P → Loss k)
    (hF : rowBank A F) (hG : rowBank A G) (T : Loss k) (h : rowTrade A F G T ≠ 0) : T.card = k := by
  by_cases hf : T ∈ A.image F
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    exact hF.1 j hj
  · by_cases hg : T ∈ A.image G
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      exact hG.1 j hj
    · exact (h (rowTrade_vanish A F G T hf hg)).elim

def SmallTradeBox (k r : ℕ) : Prop :=
  ∀ (f : Loss k → ℤ) (w : ℕ),
    (∀ T, f T ≠ 0 → T.card = w) → (∃ T, f T ≠ 0) →
    (∀ S : Loss k, S.card < r → ∑ T ∈ ScratchFlatBridge60496.container S, f T = 0) →
    ((Finset.univ.filter fun T => f T ≠ 0).card < 3*2^(r-1)) →
    ∃ e : (Fin r × Bool) ↪ Fin (2*k+1),
      ∀ H ∈ ibox e, ∑ T ∈ ScratchFlatBridge60496.container H, f T ≠ 0

 def typedRecovers {n P k : ℕ} (r : ℕ) (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (Q : List (Loss k)) (t : ℕ) : Prop :=
    ∀ F G : Fin P → Loss k, rowBank A F → rowBank A G →
      (∀ H, H.card < r → score b row F H = score b row G H) →
      ∀ y : Fin Q.length → ℕ, errors (score b row F ∘ Q.get) y ≤ t →
        errors (score b row G ∘ Q.get) y ≤ t →
        ∀ H ∈ testSet k r, score b row F H = score b row G H

 theorem typed_limit {n P k r : ℕ} (h2 : 2 ≤ r) (hr : r ≤ k) (small : SmallTradeBox k r)
    (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x}) (A : Finset (Fin P)) (a t : ℕ) :
    ((∀ Q : List (Loss k), (∀ H ∈ Q, H ∈ testSet k r) →
      (∀ H ∈ testSet k r, a ≤ hits Q {H}) →
      (∀ e : (Fin r × Bool) ↪ Fin (2*k+1), 2*t < hits Q (ibox e)) →
      typedRecovers r b row A Q t) ↔
      A.card < 3*2^(r-2) ∨ 2*t < a*(3*2^(r-1))) := by
  classical
  constructor
  · intro h
    by_contra! bad
    obtain ⟨Q,hQ,hfreq,hbox,F,G,hF,hG,hb,y,hyf,hyg,H,hH,hne⟩ :=
      sharp_counterexample h2 hr b row A a t bad.1 bad.2
    exact hne (h Q hQ hfreq hbox F G hF hG hb y hyf hyg H hH)
  · intro h Q hQ hfreq hbox F G hF hG hbefore y hyf hyg H hH
    by_contra hne
    let D := (testSet k r).filter (fun H => score b row F H ≠ score b row G H)
    have hDmem : H ∈ D := Finset.mem_filter.mpr ⟨hH,hne⟩
    have herror := errors_triangle (score b row F ∘ Q.get) (score b row G ∘ Q.get) y
    have hcost : hits Q D ≤ 2*t := by
      rw [hits_disagreement Q (testSet k r) hQ (score b row F) (score b row G)]
      omega
    have nobox (e : (Fin r × Bool) ↪ Fin (2*k+1)) (he : ibox e ⊆ D) : False :=
      (not_lt_of_ge ((hits_mono Q he).trans hcost)) (hbox e)
    have low := before_incidence_counts hr b row A F G hF hG hbefore
    have eqocc (T : Loss k) (hT : T ∈ testSet k r) :=
      before_score_iff_occ hr b row A F G hF hG hbefore T (testSet_mem.mp hT) (by omega)
    have hdiv : 2*(3*2^(r-2)) = 3*2^(r-1) := by
      rw [show r-1 = r-2+1 by omega,pow_succ]
      omega
    rcases h with hwidth | hbudget
    · let f := rowTrade A F G
      have moment (T : Loss k) : (∑ U ∈ ScratchFlatBridge60496.container T, f U) =
          ((A.filter (fun j => T ⊆ F j)).card : ℤ) - (A.filter (fun j => T ⊆ G j)).card :=
        rowTrade_moment A F G T
      have nf : ∃ T, f T ≠ 0 := by
        by_contra! z
        have nz := moment H
        rw [show (∑ U ∈ ScratchFlatBridge60496.container H, f U) = 0 by simp [z]] at nz
        have h' := (sub_eq_zero.mp nz.symm)
        exact hne ((eqocc H hH).mpr (by exact_mod_cast h'))
      obtain ⟨e,he⟩ := small f k (row_weight A F G hF hG) nf
        (fun T hT => by rw [moment,low T hT,sub_self]) (by
          change (rowSupport A F G).card < _
          have hle := rowSupport_card_le A F G
          omega)
      apply nobox e
      intro T hT
      have ht := box_subset_tests e hT
      have hz := he T hT
      rw [moment,sub_ne_zero] at hz
      exact Finset.mem_filter.mpr ⟨ht, fun hn => hz (by exact_mod_cast (eqocc T ht).mp hn)⟩
    · have hDs : D.card < 3*2^(r-1) := by
        by_contra! big
        have hcount : a*D.card ≤ hits Q D := by
          rw [hits_eq_sum]
          calc
            a*D.card = ∑ T ∈ D, a := by simp [Nat.mul_comm]
            _ ≤ _ := Finset.sum_le_sum (fun T hT => hfreq T (Finset.mem_filter.mp hT).1)
        exact (not_lt_of_ge ((Nat.mul_le_mul_left a big).trans (hcount.trans hcost))) hbudget
      let f := measuredTrade r A F G
      have support_eq : Finset.univ.filter (fun T => f T ≠ 0) = D := by
        ext T
        by_cases ht : T ∈ testSet k r
        · have zz := not_congr (eqocc T ht)
          have hft : f T = ((A.filter (fun j => T ⊆ F j)).card : ℤ) -
              ((A.filter (fun j => T ⊆ G j)).card : ℤ) := by
            change (if T ∈ testSet k r then subsetTrade A F G T else 0) = _
            rw [if_pos ht]
            rfl
          simp only [D, Finset.mem_filter,Finset.mem_univ,true_and,ht,hft,sub_ne_zero]
          exact_mod_cast zz.symm
        · simp [D,f,measuredTrade,ht]
      have nf : ∃ T, f T ≠ 0 := by
        have ht : H ∈ Finset.univ.filter (fun T => f T ≠ 0) := support_eq ▸ hDmem
        exact ⟨H,(Finset.mem_filter.mp ht).2⟩
      obtain ⟨e,he⟩ := small f r (measured_off_layer _ _ _ _) nf (measured_low A F G hF hG low)
        (support_eq ▸ hDs)
      apply nobox e
      intro T hT
      have hTc := testSet_mem.mp (box_subset_tests e hT)
      have hn := he T hT
      rw [← support_eq]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro hz
      apply hn
      apply Finset.sum_eq_zero
      intro U hU
      have hsub : T ⊆ U := (Finset.mem_filter.mp hU).2
      by_contra hun
      have huc := measured_off_layer _ _ _ _ U hun
      have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hun (eq ▸ hz)

end Readout

namespace Readout
open Score

noncomputable def postedHits {L : Type} (Q : List L) (V : Finset L) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card

noncomputable def postedBox {k r : ℕ} (e : (Fin r × Bool) ↪ Fin (2*k+1)) : Finset (Loss k) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.image (fun s : Fin r → Bool => Finset.univ.image (fun i : Fin r => e (i,s i)))

noncomputable def postedErrors {L : Type} (Q : List L) (f : L → ℕ) (y : Fin Q.length → ℕ) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun j : Fin Q.length => f (Q.get j) ≠ y j)).card

private theorem postedHits_eq {L : Type} [DecidableEq L] (Q : List L) (V : Finset L) :
    postedHits Q V = hits Q V := by
  unfold postedHits hits
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]

private theorem postedBox_eq {k r : ℕ} (e : (Fin r × Bool) ↪ Fin (2*k+1)) : postedBox e = ibox e := by
  unfold postedBox ibox ScratchFlatBridge60496.box
  have h (s : Fin r → Bool) :
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable;
        Finset.univ.image (fun i : Fin r => e (i,s i))) =
        Finset.univ.image (fun i : Fin r => e (i,s i)) := by
    ext i
    simp only [Finset.mem_image]
  ext H
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s,hs,he⟩
    exact ⟨s,Finset.mem_univ _,(h s).symm.trans he⟩
  · rintro ⟨s,hs,he⟩
    refine ⟨s,?_,(h s).trans he⟩
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    exact Finset.mem_univ s

private theorem postedErrors_eq {L : Type} (Q : List L) (f : L → ℕ) (y : Fin Q.length → ℕ) :
    postedErrors Q f y = errors (f ∘ Q.get) y := by
  unfold postedErrors errors disagreement
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Function.comp_def]

end Readout

set_option maxHeartbeats 2000000 in
open Readout Score in
theorem posted_conditional_60496 (small : ∀ k r, 2 ≤ r → SmallTradeBox k r) : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k r : Nat, 2 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let box := fun e : (Fin r × Bool) ↪ Fin K =>
          Finset.univ.image (fun s : Fin r → Bool =>
            Finset.univ.image (fun i : Fin r => e (i, s i)))
        let hits := fun (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K))) =>
          (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card
        let errors := fun (F : Fin P → Finset (Fin K)) (Q : List (Finset (Fin K)))
            (y : Fin Q.length → Nat) =>
          (Finset.univ.filter (fun j : Fin Q.length => score F (Q.get j) ≠ y j)).card
        let recovers := fun (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (t : Nat) =>
          ∀ F G, bank A F → bank A G → before F G → ∀ y : Fin Q.length → Nat,
            errors F Q y ≤ t → errors G Q y ≤ t → ∀ H ∈ E, score F H = score G H
        ∀ (A : Finset (Fin P)) (a t : Nat), 0 < a →
          ((∀ Q : List (Finset (Fin K)), (∀ H ∈ Q, H ∈ E) →
            (∀ H ∈ E, a ≤ hits Q {H}) →
            (∀ e : (Fin r × Bool) ↪ Fin K, 2*t < hits Q (box e)) →
            recovers A Q t) ↔
            A.card < 3*2^(r-2) ∨ 2*t < a*(3*2^(r-1)))) := by
  classical
  intro n
  dsimp only
  intro b row k r h2 hr A a t ha
  change ((∀ Q : List (Loss k), (∀ H ∈ Q, H ∈ testSet k r) →
    (∀ H ∈ testSet k r, a ≤ postedHits Q {H}) →
    (∀ e : (Fin r × Bool) ↪ Fin (2*k+1), 2*t < postedHits Q (postedBox e)) →
    ∀ F G : Fin (2^(n-1)) → Loss k, rowBank A F → rowBank A G →
      (∀ H, H.card < r → postedScore b row F H = postedScore b row G H) →
      ∀ y : Fin Q.length → ℕ, postedErrors Q (postedScore b row F) y ≤ t →
        postedErrors Q (postedScore b row G) y ≤ t →
        ∀ H ∈ testSet k r, postedScore b row F H = postedScore b row G H) ↔ _)
  have scoreFun (F : Fin (2^(n-1)) → Loss k) : postedScore b row F = score b row F :=
    funext (postedScore_eq b row F)
  simp only [postedHits_eq,postedBox_eq,postedErrors_eq,scoreFun,postedScore_eq]
  exact typed_limit h2 hr (small k r h2) b row A a t

open scoped BigOperators


namespace BinaryMomentGap

variable {α : Type*} [Fintype α] [DecidableEq α]

def coord (i : α) (T : Finset α) : ZMod 2 := if i ∈ T then 1 else 0

def monomial (R T : Finset α) : ZMod 2 := if R ⊆ T then 1 else 0

def affine (c : ZMod 2) (I : Finset α) (T : Finset α) : ZMod 2 :=
  c + ∑ i ∈ I, coord i T

def moment (f : Finset α → ZMod 2) (R : Finset α) : ZMod 2 :=
  ∑ T : Finset α, f T * monomial R T

def ZeroMoments (f : Finset α → ZMod 2) (r : ℕ) : Prop :=
  ∀ R : Finset α, R.card < r → moment f R = 0

private theorem coord_mul_monomial (i : α) (R T : Finset α) :
    coord i T * monomial R T = monomial (insert i R) T := by
  simp only [coord, monomial, Finset.insert_subset_iff]
  by_cases hi : i ∈ T <;> by_cases hR : R ⊆ T <;> simp [hi, hR]

private theorem moment_coord (f : Finset α → ZMod 2) (i : α) (R : Finset α) :
    (∑ T : Finset α, f T * coord i T * monomial R T) =
      moment f (insert i R) := by
  unfold moment
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_assoc, coord_mul_monomial]

private theorem moment_affine (f : Finset α → ZMod 2)
    (c : ZMod 2) (I R : Finset α) :
    (∑ T : Finset α, (f T * affine c I T) * monomial R T) =
      c * moment f R + ∑ i ∈ I, moment f (insert i R) := by
  classical
  calc
    _ = (∑ T : Finset α, c * (f T * monomial R T)) +
        ∑ T : Finset α, ∑ i ∈ I, f T * coord i T * monomial R T := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T _
      simp only [affine, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      ring
    _ = c * moment f R + ∑ i ∈ I, moment f (insert i R) := by
      rw [← Finset.mul_sum]
      have hswap : (∑ T : Finset α, ∑ i ∈ I, f T * coord i T * monomial R T) =
          ∑ i ∈ I, ∑ T : Finset α, f T * coord i T * monomial R T :=
        Finset.sum_comm
      rw [hswap]
      simp only [moment, moment_coord]



theorem zeroMoments_affine_slice (f : Finset α → ZMod 2)
    (c : ZMod 2) (I : Finset α) (r : ℕ)
    (hf : ZeroMoments f (r + 1)) :
    ZeroMoments (fun T => f T * affine c I T) r := by
  intro R hR
  change (∑ T : Finset α,
    (f T * affine c I T) * monomial R T) = 0
  rw [moment_affine]
  have hbase : moment f R = 0 := hf R (by omega)
  have hstep (i : α) : moment f (insert i R) = 0 := by
    apply hf
    have hb := Finset.card_insert_le i R
    omega
  simp [hbase, hstep]

private theorem zmod_two_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl


def support (f : Finset α → ZMod 2) : Finset (Finset α) :=
  Finset.univ.filter (fun T => f T ≠ 0)

theorem two_support_points (f : Finset α → ZMod 2) (r : ℕ)
    (hf : ZeroMoments f (r + 1)) (hnonzero : ∃ T, f T ≠ 0) :
    ∃ T U, f T ≠ 0 ∧ f U ≠ 0 ∧ T ≠ U := by
  obtain ⟨T, hT⟩ := hnonzero
  have hsum : (∑ U : Finset α, f U) = 0 := by
    have h := hf ∅ (by simp)
    simpa [moment, monomial] using h
  by_contra hno
  have hz (U : Finset α) (hneq : U ≠ T) : f U = 0 := by
    by_contra hU
    exact hno ⟨T, U, hT, hU, hneq.symm⟩
  have heq : (∑ U : Finset α, f U) = f T := by
    apply Finset.sum_eq_single T
    · intro U _ hneq
      exact hz U hneq
    · simp
  exact hT (heq.symm.trans hsum)

theorem affine_singleton_zero (i : α) (T : Finset α) :
    affine 0 {i} T = if i ∈ T then 1 else 0 := by
  simp only [affine, Finset.sum_singleton, zero_add, coord]

theorem affine_singleton_one (i : α) (T : Finset α) :
    affine 1 {i} T = if i ∈ T then 0 else 1 := by
  by_cases hi : i ∈ T <;> simp [affine, coord, hi] <;> decide

theorem support_coord_one (f : Finset α → ZMod 2) (i : α) :
    support (fun T => f T * affine 0 {i} T) =
      (support f).filter (fun T => i ∈ T) := by
  ext T
  by_cases hi : i ∈ T <;> simp [support, affine_singleton_zero, hi]

theorem support_coord_zero (f : Finset α → ZMod 2) (i : α) :
    support (fun T => f T * affine 1 {i} T) =
      (support f).filter (fun T => i ∉ T) := by
  ext T
  by_cases hi : i ∈ T <;> simp [support, affine_singleton_one, hi]

theorem support_coord_partition (f : Finset α → ZMod 2) (i : α) :
    (support (fun T => f T * affine 0 {i} T)).card +
      (support (fun T => f T * affine 1 {i} T)).card = (support f).card := by
  rw [support_coord_one, support_coord_zero]
  exact Finset.card_filter_add_card_filter_not (s := support f) (fun T => i ∈ T)


theorem zeroMoments_of_int (w : Finset α → ℤ) (r : ℕ)
    (hw : ∀ R : Finset α, R.card < r →
      (∑ T : Finset α, if R ⊆ T then w T else 0) = 0) :
    ZeroMoments (fun T => (w T : ZMod 2)) r := by
  intro R hR
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) (hw R hR)
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero] at hc
  simpa [moment, monomial, mul_ite] using hc


theorem minimum_support (r : ℕ) (f : Finset α → ZMod 2)
    (hf : ZeroMoments f r) (hnonzero : ∃ T, f T ≠ 0) :
    2 ^ r ≤ (support f).card := by
  induction r generalizing f with
  | zero =>
      obtain ⟨T, hT⟩ := hnonzero
      have hmem : T ∈ support f := by simp [support, hT]
      have hpos : 0 < (support f).card := Finset.card_pos.mpr ⟨T, hmem⟩
      simpa using hpos
  | succ r ih =>
      obtain ⟨T, U, hT, hU, hTU⟩ := two_support_points f r hf hnonzero
      have hsep : ∃ i : α, (i ∈ T) ≠ (i ∈ U) := by
        by_contra hnone
        apply hTU
        ext i
        have hi : ¬ ((i ∈ T) ≠ (i ∈ U)) := by
          intro h
          exact hnone ⟨i, h⟩
        tauto
      obtain ⟨i, hi⟩ := hsep
      have hnon1 : ∃ V, f V * affine 0 {i} V ≠ 0 := by
        by_cases ht : i ∈ T
        · exact ⟨T, by simpa [affine_singleton_zero, ht] using hT⟩
        · have hu : i ∈ U := by tauto
          exact ⟨U, by simpa [affine_singleton_zero, hu] using hU⟩
      have hnon0 : ∃ V, f V * affine 1 {i} V ≠ 0 := by
        by_cases ht : i ∈ T
        · have hu : i ∉ U := by tauto
          exact ⟨U, by simpa [affine_singleton_one, hu] using hU⟩
        · exact ⟨T, by simpa [affine_singleton_one, ht] using hT⟩
      have h1 := ih (fun V => f V * affine 0 {i} V)
        (zeroMoments_affine_slice f 0 {i} r hf) hnon1
      have h0 := ih (fun V => f V * affine 1 {i} V)
        (zeroMoments_affine_slice f 1 {i} r hf) hnon0
      have hpartition := support_coord_partition f i
      rw [pow_succ]
      omega



theorem dual_as_coordinate_mask
    (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ I : Finset α, ∀ T : Finset α,
      φ (fun i => coord i T) = affine 0 I T := by
  classical
  let e (i : α) : α → ZMod 2 := fun j => if i = j then 1 else 0
  let I : Finset α := Finset.univ.filter (fun i => φ (e i) = 1)
  have hc (i : α) : φ (e i) = if i ∈ I then 1 else 0 := by
    rcases zmod_two_zero_or_one (φ (e i)) with hz | ho
    · simp [I, hz]
    · simp [I, ho]
  refine ⟨I, fun T => ?_⟩
  change φ (fun i => coord i T) = affine 0 I T
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [affine, zero_add]
  calc
    (∑ i : α, coord i T • φ (e i)) =
        ∑ i : α, if i ∈ I then coord i T else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hc i]
          by_cases hi : i ∈ I <;> simp [hi, smul_eq_mul]
    _ = ∑ i ∈ I, coord i T := by
      simp only [← Finset.sum_filter]
      simp

def boolVectorEquiv : Finset α ≃ (α → ZMod 2) where
  toFun T i := coord i T
  invFun x := Finset.univ.filter (fun i => x i = 1)
  left_inv T := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ T <;> simp [coord, hi]
  right_inv x := by
    funext i
    rcases zmod_two_zero_or_one (x i) with h | h
    · simp [coord, h]
    · simp [coord, h]



theorem minimum_support_dual_slice (r : ℕ) (f : Finset α → ZMod 2)
    (hf : ZeroMoments f (r + 1))
    (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2)
    (hnonzero : ∃ T, f T * (c + φ (fun i => coord i T)) ≠ 0) :
    2 ^ r ≤ (support (fun T => f T *
      (c + φ (fun i => coord i T)))).card := by
  obtain ⟨I, hI⟩ := dual_as_coordinate_mask φ
  have heq : (fun T => f T * (c + φ (fun i => coord i T))) =
      (fun T => f T * affine c I T) := by
    funext T
    rw [hI T]
    simp only [affine, zero_add]
  have hnonzero' : ∃ T, f T * affine c I T ≠ 0 := by
    obtain ⟨T, hT⟩ := hnonzero
    refine ⟨T, ?_⟩
    rw [← congrFun heq T]
    exact hT
  rw [heq]
  exact minimum_support r _ (zeroMoments_affine_slice f c I r hf) hnonzero'

end BinaryMomentGap

namespace BooleanCosetSeparation

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def coset (U : Submodule (ZMod 2) V) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x - a ∈ U)

theorem coset_card (U : Submodule (ZMod 2) V) (a : V) [Fintype U] :
    (coset U a).card = Fintype.card U := by
  classical
  let e : U ≃ {x : V // x - a ∈ U} := {
    toFun := fun u => ⟨a + (u : V), by simpa [add_comm] using u.property⟩
    invFun := fun x => ⟨x.1 - a, x.2⟩
    left_inv := by intro u; apply Subtype.ext; dsimp; abel
    right_inv := by intro x; apply Subtype.ext; dsimp; abel
  }
  have heq := Fintype.card_congr e
  simpa only [coset, Fintype.card_subtype] using heq.symm

theorem eq_coset_of_card_and_parallel
    (U : Submodule (ZMod 2) V) [Fintype U] (B : Finset V) (b : V)
    (hcard : B.card = Fintype.card U)
    (hparallel : ∀ y ∈ B, y - b ∈ U) :
    B = coset U b := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simpa only [coset, Finset.mem_filter, Finset.mem_univ, true_and] using hparallel y hy
  · rw [coset_card, ← hcard]

private theorem mem_span_one_binary (d z : V) :
    z ∈ Submodule.span (ZMod 2) ({d} : Set V) ↔ z = 0 ∨ z = d := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · left; exact zero_smul (ZMod 2) d
    · right; exact one_smul (ZMod 2) d
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private theorem mem_sup_span_one_binary (U : Submodule (ZMod 2) V)
    (d z : V) :
    z ∈ U ⊔ Submodule.span (ZMod 2) ({d} : Set V) ↔
      z ∈ U ∨ z - d ∈ U := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, heq⟩
    rcases (mem_span_one_binary d w).mp hw with hw0 | hwd
    · left
      rw [hw0, add_zero] at heq
      exact heq ▸ hu
    · right
      have he : z - d = u := by rw [← heq, hwd]; abel
      exact he.symm ▸ hu
  · rintro (hz | hz)
    · exact ⟨z, hz, 0, by simp, by simp⟩
    · refine ⟨z - d, hz, d, Submodule.subset_span (by simp), ?_⟩
      abel

theorem coset_bot (a : V) : coset (⊥ : Submodule (ZMod 2) V) a = {a} := by
  classical
  ext x
  simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and,
    Submodule.mem_bot, Finset.mem_singleton]
  exact sub_eq_zero

theorem union_parallel_cosets (U : Submodule (ZMod 2) V) (a b : V) :
    coset U a ∪ coset U b =
      coset (U ⊔ Submodule.span (ZMod 2) ({b - a} : Set V)) a := by
  classical
  ext x
  simp only [coset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_sup_span_one_binary]
  have he : x - a - (b - a) = x - b := by abel
  rw [he]



theorem slice_lower_bound_on_parallel_complement
    (U : Submodule (ZMod 2) V) (S A B : Finset V) (a : V)
    (cut : Module.Dual (ZMod 2) V) (c₀ : ZMod 2) (h : ℕ)
    (hA : A = coset U a) (hS : S = A ∪ B)
    (hcutA : ∀ x ∈ A, cut x = 1 + c₀)
    (hcutB : ∀ x ∈ B, cut x = c₀)
    (hminS : ∀ φ : Module.Dual (ZMod 2) V, ∀ c : ZMod 2,
      (S.filter (fun x => φ x = c)).Nonempty →
        h ≤ (S.filter (fun x => φ x = c)).card)
    (φ : Module.Dual (ZMod 2) V)
    (hvan : ∀ u ∈ U, φ u = 0) (c : ZMod 2)
    (hnon : (B.filter (fun x => φ x = c)).Nonempty) :
    h ≤ (B.filter (fun x => φ x = c)).card := by
  classical
  have hconst (x : V) (hx : x ∈ A) : φ x = φ a := by
    rw [hA] at hx
    have hu : x - a ∈ U := (Finset.mem_filter.mp hx).2
    have hz := hvan (x - a) hu
    simpa only [map_sub, sub_eq_zero] using hz
  by_cases hsame : c = φ a
  · let ψ : Module.Dual (ZMod 2) V := φ + cut
    have hEq : S.filter (fun x => ψ x = c + c₀) =
        B.filter (fun x => φ x = c) := by
      ext x
      simp only [Finset.mem_filter]
      rw [hS, Finset.mem_union]
      constructor
      · rintro ⟨hx, hψ⟩
        rcases hx with hx | hx
        · have hax := hconst x hx
          have hcx := hcutA x hx
          exfalso
          have hh : φ a + (1 + c₀) = c + c₀ := by
            simpa [ψ, hax, hcx] using hψ
          rw [hsame] at hh
          exact (by decide : ∀ v w : ZMod 2, v + (1+w) ≠ v + w) (φ a) c₀ hh
        · refine ⟨hx, ?_⟩
          have hcx := hcutB x hx
          have hh : φ x + c₀ = c + c₀ := by simpa [ψ, hcx] using hψ
          exact add_right_cancel hh
      · rintro ⟨hx, hφx⟩
        refine ⟨Or.inr hx, ?_⟩
        simp [ψ, hcutB x hx, hφx]
    rw [← hEq] at hnon ⊢
    exact hminS ψ (c + c₀) hnon
  · have hEq : S.filter (fun x => φ x = c) =
        B.filter (fun x => φ x = c) := by
      ext x
      simp only [Finset.mem_filter]
      rw [hS, Finset.mem_union]
      constructor
      · rintro ⟨hx, hφx⟩
        rcases hx with hx | hx
        · exact (hsame (hφx.symm.trans (hconst x hx))).elim
        · exact ⟨hx, hφx⟩
      · rintro ⟨hx, hφx⟩
        exact ⟨Or.inr hx, hφx⟩
    rw [← hEq] at hnon ⊢
    exact hminS φ c hnon



theorem same_coset_of_small_hyperplane_slices
    (U : Submodule (ZMod 2) V) (B : Finset V) (h : ℕ)
    (hB : B.Nonempty) (hsmall : B.card < 2 * h)
    (hslice : ∀ φ : Module.Dual (ZMod 2) V,
      (∀ u ∈ U, φ u = 0) → ∀ c : ZMod 2,
      (B.filter (fun x => φ x = c)).Nonempty →
        h ≤ (B.filter (fun x => φ x = c)).card) :
    ∃ b ∈ B, ∀ y ∈ B, y - b ∈ U := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨b, hb, ?_⟩
  intro y hy
  by_contra hnot
  obtain ⟨φ, hφnonzero, hφU⟩ :=
    U.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hvan (u : V) (hu : u ∈ U) : φ u = 0 := by
    have hh : φ u ∈ U.map φ := ⟨u, hu, rfl⟩
    rw [hφU] at hh
    simpa using hh
  have hneq : φ b ≠ φ y := by
    intro heq
    apply hφnonzero
    rw [map_sub, heq, sub_self]
  let B₀ := B.filter (fun x => φ x = φ b)
  let B₁ := B.filter (fun x => φ x = φ y)
  have h₀ : h ≤ B₀.card := hslice φ hvan (φ b) ⟨b, by simp [B₀, hb]⟩
  have h₁ : h ≤ B₁.card := hslice φ hvan (φ y) ⟨y, by simp [B₁, hy]⟩
  have hdisjoint : Disjoint B₀ B₁ := by
    apply Finset.disjoint_left.mpr
    intro x hx₀ hx₁
    have hbx : φ x = φ b := (Finset.mem_filter.mp hx₀).2
    have hyx : φ x = φ y := (Finset.mem_filter.mp hx₁).2
    exact hneq (hbx.symm.trans hyx)
  have hsubset : B₀ ∪ B₁ ⊆ B := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcards : B₀.card + B₁.card ≤ B.card := by
    rw [← Finset.card_union_of_disjoint hdisjoint]
    exact Finset.card_le_card hsubset
  omega


theorem extend_coset_from_small_complement
    (U : Submodule (ZMod 2) V) (S A B : Finset V) (a : V)
    (cut : Module.Dual (ZMod 2) V) (c₀ : ZMod 2) (h : ℕ)
    (hU : Nat.card U = h)
    (hA : A = coset U a) (hS : S = A ∪ B)
    (hdisj : Disjoint A B)
    (hcutA : ∀ x ∈ A, cut x = 1 + c₀)
    (hcutB : ∀ x ∈ B, cut x = c₀)
    (hminB : h ≤ B.card) (hBne : B.Nonempty)
    (hsmall : S.card < 3 * h)
    (hminS : ∀ φ : Module.Dual (ZMod 2) V, ∀ c : ZMod 2,
      (S.filter (fun x => φ x = c)).Nonempty →
        h ≤ (S.filter (fun x => φ x = c)).card) :
    ∃ W : Submodule (ZMod 2) V,
      S = coset W a ∧ Nat.card W = 2 * h := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  have hU' : Fintype.card U = h := by rw [Fintype.card_eq_nat_card, hU]
  have hAc : A.card = h := by
    rw [hA, coset_card, ← Nat.card_eq_fintype_card]
    exact hU
  have hSc : S.card = A.card + B.card := by
    rw [hS, Finset.card_union_of_disjoint hdisj]
  have hBc : B.card < 2 * h := by omega
  obtain ⟨b, hb, hparallel⟩ := same_coset_of_small_hyperplane_slices U B h
    hBne hBc (fun φ hvan c hnon =>
      slice_lower_bound_on_parallel_complement U S A B a cut c₀ h hA hS
        hcutA hcutB hminS φ hvan c hnon)
  have hBsubset : B ⊆ coset U b := by
    intro x hx
    simpa only [coset, Finset.mem_filter, Finset.mem_univ, true_and] using
      hparallel x hx
  have hBcard : B.card = Fintype.card U := by
    have hc : B.card ≤ (coset U b).card := Finset.card_le_card hBsubset
    rw [coset_card, hU'] at hc
    omega
  have hBeq := eq_coset_of_card_and_parallel U B b hBcard hparallel
  let W : Submodule (ZMod 2) V :=
    U ⊔ Submodule.span (ZMod 2) ({b - a} : Set V)
  letI : Fintype W := Fintype.ofFinite W
  have hW : S = coset W a := by
    rw [hS, hA, hBeq]
    exact union_parallel_cosets U a b
  refine ⟨W, hW, ?_⟩
  rw [Nat.card_eq_fintype_card, ← coset_card W a, ← hW, hSc, hAc,
    hBcard, hU']
  omega

end BooleanCosetSeparation

namespace BinarySecondWeight

open BinaryMomentGap BooleanCosetSeparation

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem support_affine_filter
    (f : Finset α → ZMod 2)
    (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    support (fun T => f T * ((1 + c) + φ (boolVectorEquiv T))) =
      (support f).filter (fun T => φ (boolVectorEquiv T) = c) := by
  ext T
  have hiff : ((1 + c) + φ (boolVectorEquiv T) ≠ 0) ↔
      φ (boolVectorEquiv T) = c :=
    (by decide : ∀ a b : ZMod 2, (1 + a + b ≠ 0) ↔ b = a) c _
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [mul_ne_zero, hiff]

private theorem image_filter_support (f : Finset α → ZMod 2)
    (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    ((support f).image boolVectorEquiv).filter (fun x => φ x = c) =
      ((support f).filter (fun T => φ (boolVectorEquiv T) = c)).image
        boolVectorEquiv := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hc⟩
    exact ⟨T, ⟨hT, hc⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hc⟩, rfl⟩
    exact ⟨⟨T, hT, rfl⟩, hc⟩



theorem minimum_image_dual_slice (r : ℕ) (f : Finset α → ZMod 2)
    (hf : ZeroMoments f (r + 1))
    (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2)
    (hnon : (((support f).image boolVectorEquiv).filter
      (fun x => φ x = c)).Nonempty) :
    2 ^ r ≤ (((support f).image boolVectorEquiv).filter
      (fun x => φ x = c)).card := by
  have hnon' : ∃ T, f T * ((1 + c) + φ (boolVectorEquiv T)) ≠ 0 := by
    obtain ⟨x, hx⟩ := hnon
    obtain ⟨T, hT, hTx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    have hc : φ (boolVectorEquiv T) = c := by
      rw [hTx]
      exact (Finset.mem_filter.mp hx).2
    refine ⟨T, mul_ne_zero ?_ ?_⟩
    · exact (Finset.mem_filter.mp hT).2
    · exact (by decide : ∀ a b : ZMod 2, b = a → (1+a)+b ≠ 0) c _ hc
  have heval (T : Finset α) :
      (boolVectorEquiv T : α → ZMod 2) = (fun i => coord i T) := rfl
  have hnon'' : ∃ T, f T * ((1 + c) + φ (fun i => coord i T)) ≠ 0 := by
    simpa only [heval] using hnon'
  have hbound := minimum_support_dual_slice r f hf φ (1 + c) hnon''
  have hfun : (fun T => f T * ((1 + c) + φ (fun i => coord i T))) =
      (fun T => f T * ((1 + c) + φ (boolVectorEquiv T))) := by
    funext T
    rw [heval T]
  rw [hfun, support_affine_filter] at hbound
  rw [image_filter_support]
  rw [Finset.card_image_of_injective _ boolVectorEquiv.injective]
  exact hbound

private theorem base (f : Finset α → ZMod 2)
    (hf : ZeroMoments f 1) (hne : ∃ T, f T ≠ 0)
    (hsmall : (support f).card < 3) :
    ∃ (a : α → ZMod 2) (U : Submodule (ZMod 2) (α → ZMod 2)),
      (support f).image boolVectorEquiv = coset U a ∧ Nat.card U = 2 := by
  classical
  have hlo := minimum_support 1 f hf hne
  have hsize : (support f).card = 2 := by norm_num at hlo; omega
  obtain ⟨T, S, hTS, hpair⟩ := Finset.card_eq_two.mp hsize
  let a : α → ZMod 2 := boolVectorEquiv T
  let b : α → ZMod 2 := boolVectorEquiv S
  let U : Submodule (ZMod 2) (α → ZMod 2) :=
    ⊥ ⊔ Submodule.span (ZMod 2) ({b - a} : Set (α → ZMod 2))
  letI : Fintype U := Fintype.ofFinite U
  have hab : a ≠ b := boolVectorEquiv.injective.ne hTS
  have hcoset : coset U a = {a, b} := by
    rw [← union_parallel_cosets (⊥ : Submodule (ZMod 2) (α → ZMod 2)) a b]
    simp only [coset_bot, Finset.union_singleton]
    exact Finset.pair_comm _ _
  refine ⟨a, U, ?_, ?_⟩
  · rw [hpair]
    simpa [a, b, hcoset] using (Finset.image_pair boolVectorEquiv T S)
  · rw [Nat.card_eq_fintype_card, ← coset_card U a, hcoset]
    simp [hab]

private theorem image_support_cut (f : Finset α → ZMod 2)
    (i : α) (v : ZMod 2) :
    (support (fun T => f T * affine v {i} T)).image boolVectorEquiv =
      (((support f).image boolVectorEquiv).filter (fun x => x i = 1 + v)) := by
  have hiff (T : Finset α) :
      f T * affine v {i} T ≠ 0 ↔ f T ≠ 0 ∧ coord i T = 1 + v := by
    have haff : affine v {i} T = v + coord i T := by
      simp only [affine, Finset.sum_singleton]
    rw [haff]
    exact mul_ne_zero_iff.trans (and_congr_right (fun _ =>
      (by decide : ∀ a b : ZMod 2, a + b ≠ 0 ↔ b = 1 + a) v _))
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, support,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hft, hc⟩ := (hiff T).mp hT
    exact ⟨⟨T, hft, rfl⟩, hc⟩
  · rintro ⟨⟨T, hft, hTx⟩, hx⟩
    refine ⟨T, (hiff T).mpr ⟨hft, ?_⟩, hTx⟩
    rw [← hTx] at hx
    change coord i T = 1 + v at hx
    exact hx

private theorem image_support_cut_nonempty (f : Finset α → ZMod 2)
    (i : α) (v : ZMod 2)
    (hne : ∃ T, f T * affine v {i} T ≠ 0) :
    (((support f).image boolVectorEquiv).filter
      (fun x => x i = 1 + v)).Nonempty := by
  rw [← image_support_cut]
  obtain ⟨T, hT⟩ := hne
  refine ⟨boolVectorEquiv T, Finset.mem_image.mpr ⟨T, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩

private theorem extend_from_small_slice (s : ℕ) (f g : Finset α → ZMod 2)
    (hf : ZeroMoments f (s + 2))
    (hsmall : (support f).card < 3 * 2 ^ (s + 1))
    (hInd : ∀ w : Finset α → ZMod 2, ZeroMoments w (s + 1) →
      (∃ T, w T ≠ 0) → (support w).card < 3 * 2 ^ s →
      ∃ (a : α → ZMod 2) (U : Submodule (ZMod 2) (α → ZMod 2)),
        (support w).image boolVectorEquiv = coset U a ∧ Nat.card U = 2 ^ (s+1))
    (cut : Module.Dual (ZMod 2) (α → ZMod 2)) (c₀ : ZMod 2)
    (hg : ZeroMoments g (s + 1)) (hgne : ∃ T, g T ≠ 0)
    (hgsmall : (support g).card < 3 * 2 ^ s)
    (hgimage : (support g).image boolVectorEquiv =
      (((support f).image boolVectorEquiv).filter
        (fun x => cut x = 1 + c₀)))
    (hBne : (((support f).image boolVectorEquiv).filter
      (fun x => cut x = c₀)).Nonempty) :
    ∃ (a : α → ZMod 2) (U : Submodule (ZMod 2) (α → ZMod 2)),
      (support f).image boolVectorEquiv = coset U a ∧ Nat.card U = 2 ^ (s+2) := by
  classical
  obtain ⟨a, U, hcoset, hU⟩ := hInd g hg hgne hgsmall
  let S : Finset (α → ZMod 2) := (support f).image boolVectorEquiv
  let A : Finset (α → ZMod 2) := S.filter (fun x => cut x = 1 + c₀)
  let B : Finset (α → ZMod 2) := S.filter (fun x => cut x = c₀)
  have hA : A = coset U a := hgimage.symm.trans hcoset
  have hS : S = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases (by decide : ∀ v w : ZMod 2, v = 1+w ∨ v=w) (cut x) c₀ with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | hx) <;> exact hx.1
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have ha : cut x = 1+c₀ := (Finset.mem_filter.mp hxA).2
    have hb : cut x = c₀ := (Finset.mem_filter.mp hxB).2
    exact (by decide : ∀ t : ZMod 2, 1+t ≠ t) c₀ (ha.symm.trans hb)
  have hcutA (x : α → ZMod 2) (hx : x ∈ A) : cut x = 1+c₀ :=
    (Finset.mem_filter.mp hx).2
  have hcutB (x : α → ZMod 2) (hx : x ∈ B) : cut x = c₀ :=
    (Finset.mem_filter.mp hx).2
  have hminB : 2 ^ (s+1) ≤ B.card :=
    minimum_image_dual_slice (s+1) f hf cut c₀ hBne
  have hminS (φ : Module.Dual (ZMod 2) (α → ZMod 2)) (c : ZMod 2)
      (hnon : (S.filter (fun x => φ x = c)).Nonempty) :
      2 ^ (s+1) ≤ (S.filter (fun x => φ x = c)).card :=
    minimum_image_dual_slice (s+1) f hf φ c hnon
  have hsmallS : S.card < 3 * 2 ^ (s+1) := by
    change ((support f).image boolVectorEquiv).card < 3 * 2 ^ (s+1)
    rw [Finset.card_image_of_injective _ boolVectorEquiv.injective]
    exact hsmall
  obtain ⟨W, hW, hWcard⟩ := extend_coset_from_small_complement U S A B a
    cut c₀ (2^(s+1)) hU hA hS hdisj hcutA hcutB hminB hBne hsmallS hminS
  refine ⟨a, W, hW, ?_⟩
  simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hWcard



theorem second_weight (s : ℕ) (f : Finset α → ZMod 2)
    (hf : ZeroMoments f (s + 1)) (hne : ∃ T, f T ≠ 0)
    (hsmall : (support f).card < 3 * 2 ^ s) :
    ∃ (a : α → ZMod 2) (U : Submodule (ZMod 2) (α → ZMod 2)),
      (support f).image boolVectorEquiv = coset U a ∧
        Nat.card U = 2 ^ (s+1) := by
  induction s generalizing f with
  | zero =>
      exact base f hf hne (by simpa using hsmall)
  | succ s ih =>
      have hf' : ZeroMoments f (s + 2) := by simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hf
      have hsmall' : (support f).card < 3 * 2 ^ (s+1) := by
        simpa [Nat.succ_eq_add_one] using hsmall
      obtain ⟨T, S, hT, hS, hTS⟩ := two_support_points f (s+1) hf' hne
      have hsep : ∃ i : α, (i ∈ T) ≠ (i ∈ S) := by
        by_contra hno
        apply hTS
        ext i
        have hi : ¬((i ∈ T) ≠ (i ∈ S)) := by
          intro h
          exact hno ⟨i, h⟩
        tauto
      obtain ⟨i, hi⟩ := hsep
      let g₀ : Finset α → ZMod 2 := fun V => f V * affine 0 {i} V
      let g₁ : Finset α → ZMod 2 := fun V => f V * affine 1 {i} V
      have hn₀ : ∃ V, g₀ V ≠ 0 := by
        by_cases ht : i ∈ T
        · exact ⟨T, by simpa [g₀, affine_singleton_zero, ht] using hT⟩
        · have hs : i ∈ S := by tauto
          exact ⟨S, by simpa [g₀, affine_singleton_zero, hs] using hS⟩
      have hn₁ : ∃ V, g₁ V ≠ 0 := by
        by_cases ht : i ∈ T
        · have hs : i ∉ S := by tauto
          exact ⟨S, by simpa [g₁, affine_singleton_one, hs] using hS⟩
        · exact ⟨T, by simpa [g₁, affine_singleton_one, ht] using hT⟩
      have hm₀ : ZeroMoments g₀ (s+1) :=
        zeroMoments_affine_slice f 0 {i} (s+1) hf'
      have hm₁ : ZeroMoments g₁ (s+1) :=
        zeroMoments_affine_slice f 1 {i} (s+1) hf'
      have hpart : (support g₀).card + (support g₁).card = (support f).card :=
        support_coord_partition f i
      have hsmall'': (support f).card < 6 * 2 ^ s := by
        convert hsmall' using 1
        rw [pow_succ]
        ring
      have hchoice : (support g₀).card < 3 * 2 ^ s ∨
          (support g₁).card < 3 * 2 ^ s := by omega
      let cut : Module.Dual (ZMod 2) (α → ZMod 2) := LinearMap.proj i
      rcases hchoice with h₀ | h₁
      · have himage : (support g₀).image boolVectorEquiv =
            (((support f).image boolVectorEquiv).filter
              (fun x => cut x = 1 + (0 : ZMod 2))) := by
          ext x
          have hh := Finset.ext_iff.mp (image_support_cut f i 0) x
          simpa [g₀, cut, support] using hh
        have hBne : (((support f).image boolVectorEquiv).filter
            (fun x => cut x = (0 : ZMod 2))).Nonempty := by
          obtain ⟨x, hx⟩ := image_support_cut_nonempty f i 1 hn₁
          obtain ⟨hmem, hxi⟩ := Finset.mem_filter.mp hx
          refine ⟨x, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
          change x i = 0
          have hone : (1 : ZMod 2) + 1 = 0 := by decide
          simpa only [hone] using hxi
        exact extend_from_small_slice s f g₀ hf' hsmall' ih cut 0
          hm₀ hn₀ h₀ himage hBne
      · have himage : (support g₁).image boolVectorEquiv =
            (((support f).image boolVectorEquiv).filter
              (fun x => cut x = 1 + (1 : ZMod 2))) := by
          ext x
          have hh := Finset.ext_iff.mp (image_support_cut f i 1) x
          simpa [g₁, cut, support] using hh
        have hBne : (((support f).image boolVectorEquiv).filter
            (fun x => cut x = (1 : ZMod 2))).Nonempty := by
          obtain ⟨x, hx⟩ := image_support_cut_nonempty f i 0 hn₀
          obtain ⟨hmem, hxi⟩ := Finset.mem_filter.mp hx
          refine ⟨x, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
          change x i = 1
          simpa only [add_zero] using hxi
        exact extend_from_small_slice s f g₁ hf' hsmall' ih cut 1
          hm₁ hn₁ h₁ himage hBne

end BinarySecondWeight
namespace ScratchCosetParameter60496
open BinaryMomentGap BooleanCosetSeparation ScratchFlatBridge60496
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem dim_of_card (U : Submodule (ZMod 2) (α → (ZMod 2))) {r : ℕ}
    (hc : Nat.card U = 2^r) : Module.finrank (ZMod 2) U = r := by
  letI : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := (ZMod 2)),ZMod.card] at hc
  exact Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hc

theorem coset_forces_box {k r : ℕ} (f : Finset α → ℤ) (S : Finset (Finset α))
    (hodd : ∀ H : Finset (Finset α), ((H ∩ S).card : (ZMod 2)) ≠ 0 → ∑ T ∈ H, f T ≠ 0)
    (hw : ∀ T ∈ S, (T : Finset α).card = k)
    (a : α → (ZMod 2)) (U : Submodule (ZMod 2) (α → (ZMod 2)))
    (he : S.image boolVectorEquiv = coset U a) (hc : Nat.card U = 2^r) :
    ∃ e : (Fin r × Bool) ↪ α, ∀ H ∈ box e, ∑ T ∈ container H, f T ≠ 0 := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  have mem (T : Finset α) : T ∈ S ↔ boolVectorEquiv T - a ∈ U := by
    have eq : boolVectorEquiv T ∈ S.image boolVectorEquiv ↔ T ∈ S :=
      by
        constructor
        · intro h
          obtain ⟨x,hx,hxT⟩ := Finset.mem_image.mp h
          exact boolVectorEquiv.injective hxT ▸ hx
        · intro hT
          exact Finset.mem_image.mpr ⟨T,hT,rfl⟩
    rw [he] at eq
    simpa only [coset, Finset.mem_filter,Finset.mem_univ,true_and] using eq.symm
  let p : U ≃ S := {
    toFun := fun u => ⟨boolVectorEquiv.symm (a + u.val), (mem _).mpr (by
      rw [Equiv.apply_symm_apply]
      simpa [add_comm] using u.property)⟩
    invFun := fun T => ⟨boolVectorEquiv T.val - a, (mem _).mp T.property⟩
    left_inv := by intro u; apply Subtype.ext; change _ - a = _; rw [Equiv.apply_symm_apply]; abel
    right_inv := by
      intro T
      apply Subtype.ext
      change boolVectorEquiv.symm (a + (boolVectorEquiv T.val - a)) = _
      rw [show a + (boolVectorEquiv T.val - a) = boolVectorEquiv T.val by abel,Equiv.symm_apply_apply] }
  let g (i : α) : U →ₗ[(ZMod 2)] (ZMod 2) := (LinearMap.proj i).comp U.subtype
  refine flat_forces_box f S hodd hw p a g ?_ (dim_of_card U hc)
  intro u i
  change i ∈ boolVectorEquiv.symm (a + u.val) ↔ _
  simp [boolVectorEquiv,g,Pi.add_apply]

end ScratchCosetParameter60496

namespace ScratchPrimitive60496
open scoped BigOperators

variable {α ι : Type*} [Fintype α]

noncomputable def moments (V : ι → Finset α) (f : α → ℤ) : Prop :=
  ∀ i, ∑ x ∈ V i, f x = 0

private theorem half_eq (a : ℤ) (h : a % 2 = 0) : a = 2 * (a / 2) := by
  omega

private theorem half_moments (V : ι → Finset α) (f : α → ℤ)
    (hm : moments V f) (he : ∀ x, f x % 2 = 0) : moments V fun x => f x / 2 := by
  intro i
  have eq : 2 * (∑ x ∈ V i, f x / 2) = 0 := by
    rw [Finset.mul_sum, ← hm i]
    exact Finset.sum_congr rfl (fun x _ => (half_eq (f x) (he x)).symm)
  change (∑ x ∈ V i, f x / 2) = 0
  omega

private theorem half_strict (f : α → ℤ) (he : ∀ x, f x % 2 = 0) (x₀ : α)
    (hn : f x₀ ≠ 0) : (∑ x : α, (f x / 2).natAbs) < ∑ x : α, (f x).natAbs := by
  classical
  have heq (x : α) : (f x).natAbs = 2 * (f x / 2).natAbs := by
    have h := congrArg Int.natAbs (half_eq (f x) (he x))
    rw [Int.natAbs_mul] at h
    exact h
  apply Finset.sum_lt_sum
  · intro x hx
    rw [heq]
    omega
  · refine ⟨x₀, Finset.mem_univ _, ?_⟩
    have hp : 0 < (f x₀).natAbs := Int.natAbs_pos.mpr hn
    rw [heq] at hp ⊢
    omega

theorem primitive (V : ι → Finset α) (f : α → ℤ) (hm : moments V f)
    (hn : ∃ x, f x ≠ 0) :
    ∃ g : α → ℤ, (∃ x, g x % 2 ≠ 0) ∧ moments V g ∧
      (∀ x, g x = 0 ↔ f x = 0) ∧
      (∀ H : Finset α, (∑ x ∈ H, g x = 0) ↔ (∑ x ∈ H, f x = 0)) := by
  classical
  generalize hnrm : (∑ x : α, (f x).natAbs) = N
  induction N using Nat.strong_induction_on generalizing f with
  | ind N ih =>
    by_cases ho : ∃ x, f x % 2 ≠ 0
    · exact ⟨f, ho, hm, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · push Not at ho
      obtain ⟨x₀,hx₀⟩ := hn
      let q (x : α) := f x / 2
      have hq (x : α) : f x = 2 * q x := half_eq (f x) (ho x)
      have hneq : q x₀ ≠ 0 := by intro h; exact hx₀ (by simp [hq, h])
      have hlt : (∑ x : α, (q x).natAbs) < N := by
        rw [← hnrm]
        exact half_strict f ho x₀ hx₀
      obtain ⟨g, hodd, hgm, hgs, hsum⟩ := ih _ hlt q (half_moments V f hm ho) ⟨x₀,hneq⟩ rfl
      refine ⟨g, hodd, hgm, fun x => (hgs x).trans ?_, fun H => (hsum H).trans ?_⟩
      · have eq := hq x
        omega
      · have eq : (∑ x ∈ H, f x) = 2 * ∑ x ∈ H, q x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun x _ => hq x)
        omega

private theorem bit_sign (a : ZMod 2) : (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by
  revert a
  decide

 theorem cast_sum_card_odd (H : Finset α) (f : α → ℤ) :
    ((H.filter (fun x => (f x : ZMod 2) ≠ 0)).card : ZMod 2) =
      ((∑ x ∈ H, f x : ℤ) : ZMod 2) := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Int.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one, bit_sign]

theorem primitive_odd_support [DecidableEq α] (V : ι → Finset α) (f : α → ℤ) (hm : moments V f)
    (hn : ∃ x, f x ≠ 0) :
    ∃ S : Finset α, S.Nonempty ∧ (∀ x ∈ S, f x ≠ 0) ∧
      (∀ i, (((V i ∩ S).card : ℕ) : ZMod 2) = 0) ∧
      (∀ H : Finset α, ((H ∩ S).card : ZMod 2) ≠ 0 → ∑ x ∈ H, f x ≠ 0) := by
  classical
  obtain ⟨g, ⟨x₀,hx₀⟩, hgm, hgs, hsum⟩ := primitive V f hm hn
  let S := (Finset.univ : Finset α).filter (fun x => (g x : ZMod 2) ≠ 0)
  have he (H : Finset α) : H ∩ S = H.filter (fun x => (g x : ZMod 2) ≠ 0) := by
    ext x
    simp [S]
  refine ⟨S, ⟨x₀, ?_⟩, ?_, ?_, ?_⟩
  · simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    intro h
    exact hx₀ (Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (g x₀) 2).mp h))
  · intro x hx hf
    exact (Finset.mem_filter.mp hx).2 (by simp [(hgs x).mpr hf])
  · intro i
    rw [he, cast_sum_card_odd, hgm i, Int.cast_zero]
  · intro H h hf
    exact h (by rw [he, cast_sum_card_odd, (hsum H).mpr hf, Int.cast_zero])

end ScratchPrimitive60496
namespace ScratchIntegerBinaryBridge60496
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def containsFinset (R : Finset α) : Finset (Finset α) :=
  Finset.univ.filter fun T => R ⊆ T

theorem binary_of_integer (f : Finset α → ℤ) (r : ℕ)
    (hf : ∀ R : Finset α, R.card < r → ∑ T ∈ containsFinset R, f T = 0)
    (hn : ∃ T, f T ≠ 0) :
    ∃ S : Finset (Finset α), S.Nonempty ∧ (∀ T ∈ S, f T ≠ 0) ∧
      BinaryMomentGap.ZeroMoments (fun T => if T ∈ S then 1 else 0) r ∧
      (∀ H : Finset (Finset α), ((H ∩ S).card : ZMod 2) ≠ 0 → ∑ T ∈ H, f T ≠ 0) := by
  classical
  let V (R : {R : Finset α // R.card < r}) := containsFinset R.val
  have hV : ScratchPrimitive60496.moments V f := fun R => hf R.val R.property
  obtain ⟨S,hs,hsub,hmod,hnz⟩ := ScratchPrimitive60496.primitive_odd_support V f hV hn
  refine ⟨S,hs,hsub,?_,hnz⟩
  intro R hR
  have eq : BinaryMomentGap.moment (fun T => if T ∈ S then 1 else 0) R =
      ((containsFinset R ∩ S).card : ZMod 2) := by
    have hfilter : containsFinset R ∩ S = Finset.univ.filter (fun T => R ⊆ T ∧ T ∈ S) := by
      ext T
      simp [containsFinset]
    rw [hfilter, Finset.card_eq_sum_ones, Nat.cast_sum]
    unfold BinaryMomentGap.moment
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    simp only [BinaryMomentGap.monomial, Finset.mem_inter, containsFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one]
    by_cases hT : T ∈ S <;> by_cases hRT : R ⊆ T <;> simp [hT,hRT]
  rw [eq]
  exact hmod ⟨R,hR⟩

end ScratchIntegerBinaryBridge60496

namespace ScratchCosetParameter60496
open BinaryMomentGap BooleanCosetSeparation ScratchFlatBridge60496 ScratchIntegerBinaryBridge60496
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def SecondWeight (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (s : ℕ) (f : Finset α → (ZMod 2)), ZeroMoments f (s+1) → (∃ T, f T ≠ 0) →
    (support f).card < 3*2^s →
    ∃ (a : α → (ZMod 2)) (U : Submodule (ZMod 2) (α → (ZMod 2))),
      (support f).image boolVectorEquiv = coset U a ∧ Nat.card U = 2^(s+1)

theorem small_trade_box (sw : SecondWeight α) {r k : ℕ} (h2 : 2 ≤ r) (f : Finset α → ℤ)
    (hw : ∀ T, f T ≠ 0 → T.card = k) (hn : ∃ T, f T ≠ 0)
    (hm : ∀ H : Finset α, H.card < r → ∑ T ∈ container H, f T = 0)
    (hs : ((Finset.univ.filter fun T => f T ≠ 0).card < 3*2^(r-1))) :
    ∃ e : (Fin r × Bool) ↪ α, ∀ H ∈ box e, ∑ T ∈ container H, f T ≠ 0 := by
  classical
  obtain ⟨S,hS,hsub,hbin,hodd⟩ := binary_of_integer f r hm hn
  let g : Finset α → (ZMod 2) := fun T => if T ∈ S then 1 else 0
  have he : support g = S := by
    ext T
    by_cases ht : T ∈ S <;> simp [support,g,ht]
  obtain ⟨T,hT⟩ := hS
  have hnz : ∃ T, g T ≠ 0 := ⟨T,by simp [g,hT]⟩
  have hSle : S.card ≤ (Finset.univ.filter (fun T => f T ≠ 0)).card := by
    apply Finset.card_le_card
    intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub T hT⟩
  have hR : r-1+1 = r := by omega
  obtain ⟨a,U,hcos,hcard⟩ := sw (r-1) g (hR.symm ▸ hbin) hnz (by rw [he]; omega)
  rw [he] at hcos
  exact coset_forces_box f S hodd (fun T hT => hw T (hsub T hT)) a U hcos (hR ▸ hcard)

end ScratchCosetParameter60496

open Readout in
theorem small_of_binary_60496
    (h : ∀ k : ℕ, ScratchCosetParameter60496.SecondWeight (Fin (2*k+1))) :
    ∀ k r, 2 ≤ r → SmallTradeBox k r := by
  intro k r h2 f w hwt hne hlow hsmall
  exact ScratchCosetParameter60496.small_trade_box (h k) h2 f hwt hne hlow hsmall
end PEqualNP.Outside.L_meta_60496

open PEqualNP.Outside.L_meta_60496 in
theorem PEqualNP.Outside.L_meta_60496 : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k r : Nat, 2 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let box := fun e : (Fin r × Bool) ↪ Fin K =>
          Finset.univ.image (fun s : Fin r → Bool =>
            Finset.univ.image (fun i : Fin r => e (i, s i)))
        let hits := fun (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K))) =>
          (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card
        let errors := fun (F : Fin P → Finset (Fin K)) (Q : List (Finset (Fin K)))
            (y : Fin Q.length → Nat) =>
          (Finset.univ.filter (fun j : Fin Q.length => score F (Q.get j) ≠ y j)).card
        let recovers := fun (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (t : Nat) =>
          ∀ F G, bank A F → bank A G → before F G → ∀ y : Fin Q.length → Nat,
            errors F Q y ≤ t → errors G Q y ≤ t → ∀ H ∈ E, score F H = score G H
        ∀ (A : Finset (Fin P)) (a t : Nat), 0 < a →
          ((∀ Q : List (Finset (Fin K)), (∀ H ∈ Q, H ∈ E) →
            (∀ H ∈ E, a ≤ hits Q {H}) →
            (∀ e : (Fin r × Bool) ↪ Fin K, 2*t < hits Q (box e)) →
            recovers A Q t) ↔
            A.card < 3*2^(r-2) ∨ 2*t < a*(3*2^(r-1)))) := by
  exact posted_conditional_60496 (small_of_binary_60496 (fun _ => BinarySecondWeight.second_weight))
