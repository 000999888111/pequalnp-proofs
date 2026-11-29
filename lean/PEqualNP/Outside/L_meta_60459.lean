import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PEqualNP.Library.Helpers.GraphSampleDistance
import Mathlib.Data.Finset.Powerset
import PEqualNP.Defs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace PEqualNP.Outside.L_meta_60459_aux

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
open scoped BigOperators

variable {V J : Type} [Fintype V] [DecidableEq V]

def allPairs : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2

lemma pairs_through (F : Finset V) (i : V) (hi : i ∈ F) :
    (allPairs.filter (fun e => i ∈ e ∧ e ⊆ F)) = (F.erase i).image (fun v => {i,v}) := by
  classical
  ext e
  simp only [allPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨h2, he, sub⟩
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨b,⟨ne.symm, sub (by simp)⟩,rfl⟩
    · exact ⟨a,⟨ne, sub (by simp)⟩,Finset.pair_comm _ _⟩
  · rintro ⟨v,⟨ne,hv⟩,rfl⟩
    refine ⟨Finset.card_eq_two.mpr ⟨i,v,ne.symm,rfl⟩, Finset.mem_insert_self _ _, ?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hv

lemma pair_image_inj (F : Finset V) (i : V) : Set.InjOn (fun v : V => ({i,v} : Finset V)) (F.erase i) := by
  intro a ha b hb eq
  have ea : a ≠ i := Finset.ne_of_mem_erase ha
  change ({i,a} : Finset V) = {i,b} at eq
  have h : a ∈ ({i,b} : Finset V) := by
    rw [←eq]; simp
  simpa [ea] using h

lemma pairs_through_count (F : Finset V) (i : V) (hi : i ∈ F) :
    (allPairs.filter (fun e => i ∈ e ∧ e ⊆ F)).card = F.card-1 := by
  rw [pairs_through F i hi, Finset.card_image_of_injOn (pair_image_inj F i), Finset.card_erase_of_mem hi]

lemma incident_sum [DecidableEq J] (A : Finset J) (F : J → Finset V) (k : Nat)
    (h : ∀ j ∈ A, (F j).card = k) (i : V) :
    (∑ e ∈ allPairs.filter (fun e => i ∈ e), (A.filter (fun j => e ⊆ F j)).card) =
      (k-1) * (A.filter (fun j => i ∈ F j)).card := by
  classical
  calc
    _ = ∑ e ∈ allPairs.filter (fun e => i ∈ e), ∑ j ∈ A, if e ⊆ F j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ j ∈ A, ∑ e ∈ allPairs.filter (fun e => i ∈ e), if e ⊆ F j then 1 else 0 := Finset.sum_comm
    _ = ∑ j ∈ A, if i ∈ F j then k-1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one]
      rw [Finset.filter_filter]
      by_cases hi : i ∈ F j
      · rw [if_pos hi,pairs_through_count _ _ hi,h j hj]; simp
      · rw [if_neg hi]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have cond := (Finset.mem_filter.mp he).2
        exact hi (cond.2 cond.1)
    _ = (k-1) * (A.filter (fun j => i ∈ F j)).card := by
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]

noncomputable def occ [DecidableEq J] (A : Finset J) (F : J → Finset V) (e : Finset V) : Nat :=
  (A.filter (fun j => e ⊆ F j)).card

noncomputable def col (e : Finset V) : V → ℚ := fun i => if i ∈ e then 1 else 0

lemma colsum_zero [DecidableEq J] (A : Finset J) (F G : J → Finset V) (k : Nat)
    (hF : ∀ j ∈ A, (F j).card = k) (hG : ∀ j ∈ A, (G j).card = k)
    (deg : ∀ i : V, (A.filter (fun j => i ∈ F j)).card = (A.filter (fun j => i ∈ G j)).card) :
    (∑ e ∈ allPairs, ((occ A F e : ℚ) - (occ A G e : ℚ)) • col e) = 0 := by
  classical
  funext i
  have sums : (∑ e ∈ allPairs.filter (fun e => i ∈ e), occ A F e) =
              (∑ e ∈ allPairs.filter (fun e => i ∈ e), occ A G e) := by
    unfold occ
    rw [incident_sum A F k hF i, incident_sum A G k hG i, deg i]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, col, mul_ite, mul_one, mul_zero]
  rw [←Finset.sum_filter, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact_mod_cast sums

lemma choose_columns [DecidableEq J] (A : Finset J) (G : J → Finset V) (k : Nat)
    (hG : ∀ j ∈ A, (G j).card = k) (Q : Finset (Finset V)) (hq : Q ⊆ allPairs) :
    let U := allPairs \ Q
    ∃ X ⊆ U, X.card = U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset V)))) ∧
      ∀ F : J → Finset V, (∀ j ∈ A, (F j).card = k) →
        (∀ i : V, (A.filter (fun j => i ∈ F j)).card = (A.filter (fun j => i ∈ G j)).card) →
        (∀ e ∈ Q ∪ X, occ A F e = occ A G e) →
        ∀ e ∈ allPairs, occ A F e = occ A G e := by
  classical
  let U : Finset (Finset V) := allPairs \ Q
  change ∃ X ⊆ U, X.card = U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset V)))) ∧ _
  obtain ⟨S, hSU, _, hs, hi⟩ := exists_linearIndepOn_extension (K:=ℚ) (v:=col)
    (linearIndepOn_empty ℚ col) (Set.empty_subset (U : Set (Finset V)))
  have fin : S.Finite := (Finset.finite_toSet U).subset hSU
  let B := fin.toFinset
  have hBS : (B : Set (Finset V)) = S := by simp [B]
  have hBU : B ⊆ U := by intro u hu; exact hSU (hBS ▸ (Finset.mem_coe.mpr hu))
  have ind : LinearIndepOn ℚ col (B : Set (Finset V)) := hBS ▸ hi
  have sps : Submodule.span ℚ (col '' (B : Set (Finset V))) =
      Submodule.span ℚ (col '' (U : Set (Finset V))) := by
    rw [hBS]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hSU)) (Submodule.span_le.mpr hs)
  have cardB : B.card = Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset V)))) := by
    rw [←sps]
    have img : col '' (B : Set (Finset V)) = Set.range (fun e : B => col (e : Finset V)) := by
      ext e; simp
    rw [img]
    simpa using (finrank_span_eq_card ind).symm
  refine ⟨U \ B,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset hBU,cardB],?_⟩
  intro F hF deg agree e he
  let d (e : Finset V) : ℚ := (occ A F e : ℚ) - (occ A G e : ℚ)
  have stuck (a : Finset V) (ha : a ∈ allPairs) (haB : a ∉ B) : occ A F a = occ A G a := by
    apply agree
    by_cases qa : a ∈ Q
    · exact Finset.mem_union_left _ qa
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,qa⟩,haB⟩)
  have full : (∑ a ∈ allPairs, d a • col a) = 0 := colsum_zero A F G k hF hG deg
  have eq : ∑ a ∈ B, d a • col a = ∑ a ∈ allPairs, d a • col a := by
    apply Finset.sum_subset (hBU.trans Finset.sdiff_subset)
    intro a ha hB
    simp [d, stuck a ha hB]
  by_cases eh : e ∈ B
  · have dz : d e = 0 := (linearIndepOn_iff'.mp ind) B d (Set.Subset.rfl) (eq.trans full) e eh
    exact_mod_cast (sub_eq_zero.mp dz)
  · exact stuck e he eh

noncomputable section
open Classical

lemma before_degree {n P k : Nat} (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin (2*k+1)))
    (hf : rowBank A F) (hg : rowBank A G)
    (before : ∀ H : Finset (Fin (2*k+1)), H.card < 2 → score b row F H = score b row G H)
    (i : Fin (2*k+1)) : (A.filter (fun j => i ∈ F j)).card = (A.filter (fun j => i ∈ G j)).card := by
  have h := before {i} (by simp)
  have hF := score_single_bank b row A F hf i
  have hG := score_single_bank b row A G hg i
  omega

lemma score_iff_occ {n P k : Nat} (hk : 2 ≤ k) (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin (2*k+1)))
    (hf : rowBank A F) (hg : rowBank A G) (e : Finset (Fin (2*k+1))) (he : e ∈ allPairs) :
    score b row F e = score b row G e ↔ occ A F e = occ A G e := by
  have h2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  have f := score_pair_bank hk b row A F hf e h2
  have g := score_pair_bank hk b row A G hg e h2
  unfold occ
  omega

lemma count_rank_upper {n P k : Nat} (hk : 2 ≤ k) (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (G : Fin P → Finset (Fin (2*k+1))) (hg : rowBank A G)
    (Q : Finset (Finset (Fin (2*k+1)))) (hQ : Q ⊆ allPairs) :
    let U := allPairs \ Q
    ∃ X ⊆ U, X.card = U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin (2*k+1)))))) ∧
      ∀ F : Fin P → Finset (Fin (2*k+1)), rowBank A F →
        (∀ H : Finset (Fin (2*k+1)), H.card < 2 → score b row F H = score b row G H) →
        (∀ H ∈ Q ∪ X, score b row F H = score b row G H) →
        ∀ H ∈ allPairs, score b row F H = score b row G H := by
  classical
  obtain ⟨X, hX, hcard, pin⟩ := choose_columns A G k hg.1 Q hQ
  refine ⟨X,hX,hcard,?_⟩
  intro F hF before agrees H hH
  apply (score_iff_occ hk b row A F G hF hg H hH).mpr
  apply pin F hF.1 (before_degree b row A F G hF hg before) _ H hH
  intro e he
  have eE : e ∈ allPairs := Finset.mem_union.mp he |>.elim (fun h => hQ h) (fun h => (Finset.mem_sdiff.mp (hX h)).1)
  exact (score_iff_occ hk b row A F G hF hg e eE).mp (agrees e he)

end
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux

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
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux.Rank
noncomputable section
open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

def edgeRel (U : Finset (Finset α)) (i j : α) : Prop := ({i,j} : Finset α) ∈ U
abbrev Component (U : Finset (Finset α)) := Quotient (Relation.EqvGen.setoid (edgeRel U))

def rep (U : Finset (Finset α)) (c : Component U) : α := Quotient.out c

def kernel (U : Finset (Finset α)) : Submodule ℚ (α → ℚ) := by
  refine { carrier := {z | ∀ i j, edgeRel U i j → z i + z j = 0},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro z w hz hw i j h
    simp only [Pi.add_apply]
    have a := hz i j h
    have b := hw i j h
    linarith
  · intro i j h; simp
  · intro a z hz i j h
    simp only [Pi.smul_apply, smul_eq_mul]
    have a0 := hz i j h
    linear_combination a * a0

theorem edge_class_eq (U : Finset (Finset α)) (i j : α) (h : edgeRel U i j) :
    (Quotient.mk _ i : Component U) = Quotient.mk _ j :=
  Quotient.sound (Relation.EqvGen.rel i j h)

theorem rep_connected (U : Finset (Finset α)) (i : α) :
    Relation.EqvGen (edgeRel U) (rep U (Quotient.mk _ i : Component U)) i := by
  have h : (Quotient.mk _ (rep U (Quotient.mk _ i : Component U)) : Component U) =
      Quotient.mk _ i := by
    simpa only [rep] using (Quotient.out_eq (Quotient.mk _ i : Component U))
  exact Quotient.exact h

theorem vanish_iff (U : Finset (Finset α)) (z : kernel U)
    {i j : α} (hij : Relation.EqvGen (edgeRel U) i j) :
    (z : α → ℚ) i = 0 ↔ z.val j = 0 := by
  induction hij with
  | rel i j h =>
    have hsum := z.property i j h
    constructor <;> intro hzero <;> linarith
  | refl i => exact Iff.rfl
  | symm i j h ih => exact ih.symm
  | trans i j k h g ih ig => exact ih.trans ig

def support (U : Finset (Finset α)) (c : Component U) (z : kernel U) : kernel U :=
  ⟨fun i => if (Quotient.mk _ i : Component U) = c then z.val i else 0, by
    intro i j he
    have hij := edge_class_eq U i j he
    by_cases hc : (Quotient.mk _ i : Component U) = c
    · have hd : (Quotient.mk _ j : Component U) = c := hij.symm.trans hc
      simpa only [hc, hd, ↓reduceIte] using z.property i j he
    · have hd : (Quotient.mk _ j : Component U) ≠ c := fun h => hc (hij.trans h)
      simp only [hc, hd, ↓reduceIte, add_zero]
  ⟩

theorem support_root (U : Finset (Finset α)) (c : Component U) (z : kernel U) :
    (support U c z : α → ℚ) (rep U c) = z.val (rep U c) := by
  simp [support, rep, Quotient.out_eq]

def active (U : Finset (Finset α)) (c : Component U) : Prop :=
  ∃ z : kernel U, z.val (rep U c) ≠ 0

theorem equal_iff (U : Finset (Finset α)) (z w : kernel U)
    {i j : α} (hij : Relation.EqvGen (edgeRel U) i j) :
    z.val i = w.val i ↔ z.val j = w.val j := by
  induction hij with
  | rel i j h =>
    have hz := z.property i j h
    have hw := w.property i j h
    constructor <;> intro heq <;> linarith
  | refl i => exact Iff.rfl
  | symm i j h ih => exact ih.symm
  | trans i j k h g ih ig => exact ih.trans ig

abbrev ActiveComp (U : Finset (Finset α)) := {c : Component U // active U c}

def coords (U : Finset (Finset α)) : kernel U →ₗ[ℚ] (ActiveComp U → ℚ) where
  toFun z c := z.val (rep U c.val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem coords_injective (U : Finset (Finset α)) : Function.Injective (coords U) := by
  intro z w h
  apply Subtype.ext
  funext i
  let c : Component U := Quotient.mk _ i
  have hconn : Relation.EqvGen (edgeRel U) (rep U c) i := rep_connected U i
  by_cases ha : active U c
  · have hroot : z.val (rep U c) = w.val (rep U c) :=
      congrFun h ⟨c, ha⟩
    exact (equal_iff U z w hconn).mp hroot
  · have hzz : z.val (rep U c) = 0 := by
      by_contra hz
      exact ha ⟨z,hz⟩
    have hww : w.val (rep U c) = 0 := by
      by_contra hw
      exact ha ⟨w,hw⟩
    exact ((vanish_iff U z hconn).mp hzz).trans ((vanish_iff U w hconn).mp hww).symm

def witness (U : Finset (Finset α)) (c : ActiveComp U) : kernel U :=
  Classical.choose c.property

theorem witness_nonzero (U : Finset (Finset α)) (c : ActiveComp U) :
    (witness U c).val (rep U c.val) ≠ 0 := Classical.choose_spec c.property

def basisVector (U : Finset (Finset α)) (c : ActiveComp U) : kernel U :=
  support U c.val (witness U c)

theorem basisVector_at (U : Finset (Finset α)) (c d : ActiveComp U) :
    (basisVector U c).val (rep U d.val) =
      if c = d then (witness U c).val (rep U c.val) else 0 := by
  change (if (Quotient.mk _ (rep U d.val) : Component U) = c.val then
      (witness U c).val (rep U d.val) else 0) = _
  rw [show (Quotient.mk _ (rep U d.val) : Component U) = d.val from Quotient.out_eq _]
  by_cases h : c = d
  · subst d; simp
  · have h' : d.val ≠ c.val := fun he => h (Subtype.ext he.symm)
    simp [h,h']

theorem coords_surjective (U : Finset (Finset α)) : Function.Surjective (coords U) := by
  intro f
  let z : kernel U := ∑ c : ActiveComp U,
    (f c / (witness U c).val (rep U c.val)) • basisVector U c
  refine ⟨z, ?_⟩
  funext d
  change (coords U z) d = f d
  dsimp only [z]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  change (∑ c : ActiveComp U,
    (f c / (witness U c).val (rep U c.val)) *
      (basisVector U c).val (rep U d.val)) = f d
  simp only [basisVector_at, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact div_mul_cancel₀ (f d) (witness_nonzero U d)

noncomputable def kernelEquiv (U : Finset (Finset α)) :
    kernel U ≃ₗ[ℚ] (ActiveComp U → ℚ) :=
  LinearEquiv.ofBijective (coords U) ⟨coords_injective U, coords_surjective U⟩

theorem finrank_kernel_eq_active (U : Finset (Finset α)) :
    Module.finrank ℚ (kernel U) = Fintype.card (ActiveComp U) := by
  rw [LinearEquiv.finrank_eq (kernelEquiv U)]
  simp

def bip (U : Finset (Finset α)) (c : Component U) : Prop :=
  ∃ S : Finset α, ∀ i j, (Quotient.mk _ i : Component U) = c →
    (Quotient.mk _ j : Component U) = c →
    edgeRel U i j → (i ∈ S ↔ j ∉ S)

theorem active_implies_bip (U : Finset (Finset α)) (c : Component U)
    (ha : active U c) : bip U c := by
  obtain ⟨z, hr⟩ := ha
  refine ⟨Finset.univ.filter (fun i => 0 < z.val i), ?_⟩
  intro i j hci hcj he
  have hrc : (Quotient.mk _ (rep U c) : Component U) = c := Quotient.out_eq c
  have hconn : Relation.EqvGen (edgeRel U) (rep U c) i :=
    Quotient.exact (hrc.trans hci.symm)
  have hni : z.val i ≠ 0 := by
    intro hzero
    exact hr ((vanish_iff U z hconn).2 hzero)
  have hsum := z.property i j he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; linarith
  · intro h
    by_contra bad
    apply hni
    push Not at bad h
    linarith

theorem bip_implies_active (U : Finset (Finset α)) (c : Component U)
    (hb : bip U c) : active U c := by
  obtain ⟨S, hs⟩ := hb
  let z : α → ℚ := fun i =>
    if (Quotient.mk _ i : Component U) = c then (if i ∈ S then 1 else -1) else 0
  have hz : z ∈ kernel U := by
    intro i j he
    have hij := edge_class_eq U i j he
    by_cases hc : (Quotient.mk _ i : Component U) = c
    · have hd : (Quotient.mk _ j : Component U) = c := hij.symm.trans hc
      have hflip := hs i j hc hd he
      by_cases hi : i ∈ S
      · have hj : j ∉ S := hflip.mp hi
        simp [z,hc,hd,hi,hj]
      · have hj : j ∈ S := by
          by_contra hn
          exact hi (hflip.mpr hn)
        simp [z,hc,hd,hi,hj]
    · have hd : (Quotient.mk _ j : Component U) ≠ c := fun h => hc (hij.trans h)
      simp [z,hc,hd]
  refine ⟨⟨z,hz⟩, ?_⟩
  have hroot : (Quotient.mk _ (rep U c) : Component U) = c := Quotient.out_eq c
  by_cases h : rep U c ∈ S <;> simp [z,hroot,h]

theorem active_iff_bip (U : Finset (Finset α)) (c : Component U) :
    active U c ↔ bip U c :=
  ⟨active_implies_bip U c, bip_implies_active U c⟩

theorem finrank_kernel_eq_bip (U : Finset (Finset α)) :
    Module.finrank ℚ (kernel U) = Fintype.card {c : Component U // bip U c} := by
  convert finrank_kernel_eq_active U using 1
  exact Fintype.card_congr
    { toFun := fun c => ⟨c.val, (active_iff_bip U c.val).mpr c.property⟩
      invFun := fun c => ⟨c.val, (active_iff_bip U c.val).mp c.property⟩
      left_inv := by intro c; cases c; rfl
      right_inv := by intro c; cases c; rfl }

def incidenceMatrix (U : Finset (Finset α)) : Matrix U α ℚ :=
  fun e i => if i ∈ e.val then 1 else 0

theorem incidence_pair (U : Finset (Finset α)) (z : α → ℚ)
    (i j : α) (hne : i ≠ j) (he : ({i,j} : Finset α) ∈ U) :
    ((incidenceMatrix U).toLin' z) (⟨{i,j},he⟩ : U) = z i + z j := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    incidenceMatrix, Finset.sum_ite]
  rw [show (Finset.univ.filter (fun x : α => x = i ∨ x = j)) = ({i,j} : Finset α)
      from by ext x; simp]
  simp [hne]

theorem incidence_ker_eq (U : Finset (Finset α))
    (hU : ∀ e ∈ U, e.card = 2) :
    (incidenceMatrix U).toLin'.ker = kernel U := by
  ext z
  constructor
  · intro hz i j he
    have hcard := hU {i,j} he
    have hne : i ≠ j := by
      intro h; subst j; simp at hcard
    have hh := congrFun (LinearMap.mem_ker.mp hz) (⟨{i,j},he⟩ : U)
    simpa only [Pi.zero_apply, incidence_pair U z i j hne he] using hh
  · intro hz
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨i,j,hne,heq⟩ := Finset.card_eq_two.mp (hU e.val e.property)
    have he : ({i,j} : Finset α) ∈ U := heq ▸ e.property
    have ee : e = (⟨{i,j},he⟩ : U) := Subtype.ext heq
    rw [ee, incidence_pair U z i j hne he]
    exact hz i j he

theorem incidence_row_rank (U : Finset (Finset α))
    (hU : ∀ e ∈ U, e.card = 2) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (incidenceMatrix U).row)) =
      Fintype.card α - Fintype.card {c : Component U // bip U c} := by
  let M := incidenceMatrix U
  have hrange : M.rank = Module.finrank ℚ (LinearMap.range M.toLin') := by
    rw [Matrix.rank, Matrix.toLin'_apply']
  have hrow : M.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range M.row)) :=
    Matrix.rank_eq_finrank_span_row M
  have hnull := M.toLin'.finrank_range_add_finrank_ker
  rw [incidence_ker_eq U hU, finrank_kernel_eq_bip U,
    Module.finrank_fintype_fun_eq_card] at hnull
  dsimp only [M] at hrange hrow hnull ⊢
  omega

def componentSet (U : Finset (Finset α)) (c : Component U) : Finset α :=
  Finset.univ.filter (fun i => (Quotient.mk _ i : Component U) = c)

def parts (U : Finset (Finset α)) : Finset (Finset α) :=
  Finset.univ.image (fun i : α =>
    Finset.univ.filter (fun j : α => Relation.EqvGen (edgeRel U) i j))

def bipPart (U : Finset (Finset α)) (V : Finset α) : Prop :=
  ∃ S : Finset α, ∀ i ∈ V, ∀ j ∈ V, edgeRel U i j → (i ∈ S ↔ j ∉ S)

theorem componentSet_mk (U : Finset (Finset α)) (i : α) :
    componentSet U (Quotient.mk _ i : Component U) =
      Finset.univ.filter (fun j : α => Relation.EqvGen (edgeRel U) i j) := by
  ext j
  simp only [componentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact Quotient.exact h.symm
  · intro h; exact (Quotient.sound h).symm

theorem componentSet_injective (U : Finset (Finset α)) :
    Function.Injective (componentSet U) := by
  intro c d h
  have hc : rep U c ∈ componentSet U c := by
    simp [componentSet, rep, Quotient.out_eq]
  have hd : rep U c ∈ componentSet U d := h ▸ hc
  simpa [componentSet, rep, Quotient.out_eq] using hd

theorem parts_eq_image (U : Finset (Finset α)) :
    parts U = Finset.univ.image (componentSet U) := by
  ext V
  simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Quotient.mk _ i, componentSet_mk U i⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    exact ⟨i, (componentSet_mk U i).symm⟩

theorem bip_iff_bipPart (U : Finset (Finset α)) (c : Component U) :
    bip U c ↔ bipPart U (componentSet U c) := by
  simp only [bip, bipPart, componentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨S, fun i hi j hj h => hS i j hi hj h⟩
  · rintro ⟨S,hS⟩
    exact ⟨S, fun i j hi hj h => hS i hi j hj h⟩

theorem bip_parts_card (U : Finset (Finset α)) :
    ((parts U).filter (bipPart U)).card =
      Fintype.card {c : Component U // bip U c} := by
  rw [parts_eq_image, Finset.filter_image]
  have hinj : Set.InjOn (componentSet U)
      ((Finset.univ.filter (fun c : Component U => bipPart U (componentSet U c))) :
        Finset (Component U)) := (componentSet_injective U).injOn
  rw [Finset.card_image_of_injOn hinj]
  have hset : (Finset.univ.filter (fun c : Component U => bipPart U (componentSet U c))) =
      Finset.univ.filter (bip U) := by
    ext c
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and]
      using (bip_iff_bipPart U c).symm
  rw [hset]
  exact (Fintype.card_subtype (bip U)).symm

def edgeVec (e : Finset α) (i : α) : ℚ := if i ∈ e then 1 else 0

theorem edgeVec_range (U : Finset (Finset α)) :
    Set.range (incidenceMatrix U).row = edgeVec '' (U : Set (Finset α)) := by
  ext z
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨e.val,e.property,rfl⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨⟨e,he⟩,rfl⟩

theorem unsigned_rank_formula (U : Finset (Finset α))
    (hU : ∀ e ∈ U, e.card = 2) :
    Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (U : Set (Finset α)))) =
      Fintype.card α - ((parts U).filter (bipPart U)).card := by
  rw [← edgeVec_range, incidence_row_rank U hU, bip_parts_card U]

theorem bip_parts_card_le (U : Finset (Finset α)) :
    ((parts U).filter (bipPart U)).card ≤ Fintype.card α := by
  calc
    ((parts U).filter (bipPart U)).card ≤ (parts U).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset α).card := Finset.card_image_le
    _ = Fintype.card α := Finset.card_univ

end
end PEqualNP.Outside.L_meta_60459_aux.Rank

namespace PEqualNP.Outside.L_meta_60459_aux

noncomputable section
open Classical

abbrev postedDiff {α : Type} (E Q : Finset α) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  E \ Q
abbrev postedUnion {α : Type} (Q X : Finset α) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Q ∪ X

lemma postedDiff_eq {α : Type} [DecidableEq α] (E Q : Finset α) : postedDiff E Q = E \ Q := by
  ext x
  simp only [Finset.mem_sdiff]

lemma postedUnion_eq {α : Type} [DecidableEq α] (Q X : Finset α) : postedUnion Q X = Q ∪ X := by
  ext x
  simp only [Finset.mem_union]

abbrev postedBipCount {K : Nat} (U : Finset (Finset (Fin K))) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let A := Finset.univ.image (fun i : Fin K =>
    Finset.univ.filter (fun j : Fin K => Relation.EqvGen (fun u v : Fin K => {u,v} ∈ U) i j))
  (A.filter (fun V => ∃ S : Finset (Fin K), ∀ i ∈ V, ∀ j ∈ V, {i,j} ∈ U → (i ∈ S ↔ j ∉ S))).card

lemma postedBipCount_eq {K : Nat} (U : Finset (Finset (Fin K))) :
    postedBipCount U = ((Rank.parts U).filter (Rank.bipPart U)).card := by
  unfold postedBipCount Rank.parts Rank.bipPart Rank.edgeRel
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  have pair_eq (i j : Fin K) :
      @insert (Fin K) (Finset (Fin K)) (@Finset.instInsert _ (fun a b => Classical.propDecidable (a=b))) i {j} = {i,j} := by
    ext a
    simp only [Finset.mem_insert]
  simp only [pair_eq]

lemma col_eq_edgeVec {K : Nat} : @col (Fin K) _ = @Rank.edgeVec (Fin K) _ := by
  ext e i
  unfold col Rank.edgeVec
  by_cases h : i ∈ e <;> simp [h]

end
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux

open Classical
noncomputable section

variable {n P k : Nat}

def scorePins (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (G : Fin P → Finset (Fin (2*k+1))) (Q : Finset (Finset (Fin (2*k+1)))) :=
  ∀ F : Fin P → Finset (Fin (2*k+1)), rowBank A F →
    (∀ H : Finset (Fin (2*k+1)), H.card < 2 → score b row F H = score b row G H) →
    (∀ H ∈ Q, score b row F H = score b row G H) →
    ∀ H ∈ allPairs, score b row F H = score b row G H

def hasCompanion (A : Finset (Fin P)) (G : Fin P → Finset (Fin (2*k+1))) (U : Finset (Finset (Fin (2*k+1)))) : Prop :=
  ∃ F : Fin P → Finset (Fin (2*k+1)), rowBank A F ∧
    (∀ i : Fin (2*k+1), (A.filter (fun j => i ∈ F j)).card = (A.filter (fun j => i ∈ G j)).card) ∧
    (∀ e ∈ allPairs \ U, occ A F e = occ A G e) ∧
    ∃ e ∈ U, occ A F e ≠ occ A G e

lemma degree_before (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (F G : Fin P → Finset (Fin (2*k+1)))
    (hF : rowBank A F) (hG : rowBank A G)
    (deg : ∀ i : Fin (2*k+1), (A.filter (fun j => i ∈ F j)).card = (A.filter (fun j => i ∈ G j)).card)
    (H : Finset (Fin (2*k+1))) (hh : H.card < 2) : score b row F H = score b row G H := by
  by_cases h0 : H.card = 0
  · obtain rfl := Finset.card_eq_zero.mp h0
    rw [score_empty_bank b row A F hF, score_empty_bank b row A G hG]
  · have h1 : H.card = 1 := by omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    have ff := score_single_bank b row A F hF i
    have gg := score_single_bank b row A G hG i
    have dd := deg i
    omega

lemma dependent_of_too_many {V : Type} [Fintype V] [DecidableEq V]
    (U U' : Finset (Finset V)) (sub : U' ⊆ U)
    (large : Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset V)))) < U'.card) :
    ¬ LinearIndepOn ℚ col (U' : Set (Finset V)) := by
  intro li
  have img : col '' (U' : Set (Finset V)) = Set.range (fun e : U' => col (e : Finset V)) := by
    ext; simp
  have eq : Module.finrank ℚ (Submodule.span ℚ (col '' (U' : Set (Finset V)))) = U'.card := by
    rw [img]
    simpa using finrank_span_eq_card li
  have h : Submodule.span ℚ (col '' (U' : Set (Finset V))) ≤ Submodule.span ℚ (col '' (U : Set (Finset V))) :=
    Submodule.span_mono (Set.image_mono sub)
  exact (not_le_of_gt large) (eq ▸ Submodule.finrank_mono h)

lemma pins_iff_budget (hk : 2 ≤ k) (b : Fin n) (row : Fin P ≃ {x : Word n // b ∉ x})
    (A : Finset (Fin P)) (G : Fin P → Finset (Fin (2*k+1))) (hG : rowBank A G)
    (companion : ∀ U : Finset (Finset (Fin (2*k+1))), U ⊆ allPairs →
        ¬ LinearIndepOn ℚ col (U : Set (Finset (Fin (2*k+1)))) → hasCompanion A G U)
    (Q : Finset (Finset (Fin (2*k+1)))) (hq : Q ⊆ allPairs) (t : Nat) :
    let U := allPairs \ Q
    (∃ X ⊆ U, X.card ≤ t ∧ scorePins b row A G (Q ∪ X)) ↔
    U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin (2*k+1)))))) ≤ t := by
  classical
  let U : Finset (Finset (Fin (2*k+1))) := allPairs \ Q
  constructor
  · rintro ⟨X,hX,hXt,pin⟩
    change X ⊆ U at hX
    change U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin (2*k+1)))))) ≤ t
    by_contra! ht
    let U' := U \ X
    have us : U' ⊆ U := Finset.sdiff_subset
    have c : U'.card = U.card - X.card := Finset.card_sdiff_of_subset hX
    have lt : Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin (2*k+1)))))) < U'.card := by omega
    obtain ⟨F,hF,deg,out,e,he,hne⟩ := companion U' (us.trans Finset.sdiff_subset) (dependent_of_too_many U U' us lt)
    have test : ∀ H ∈ Q ∪ X, score b row F H = score b row G H := by
      intro H hh
      have hQX := Finset.mem_union.mp hh
      have hAll : H ∈ allPairs := hQX.elim (fun h => hq h) (fun h => Finset.mem_sdiff.mp (hX h) |>.1)
      have hm : H ∈ allPairs \ U' := by
        refine Finset.mem_sdiff.mpr ⟨hAll,?_⟩
        intro Hmem
        obtain ⟨u,x⟩ := Finset.mem_sdiff.mp Hmem
        exact hQX.elim (Finset.mem_sdiff.mp u).2 x
      exact (score_iff_occ hk b row A F G hF hG H hAll).mpr (out H hm)
    have hE : e ∈ allPairs := (us.trans Finset.sdiff_subset) he
    exact hne ((score_iff_occ hk b row A F G hF hG e hE).mp
      (pin F hF (degree_before b row A F G hF hG deg) test e hE))
  · intro h
    obtain ⟨X,hX,hcard,pin⟩ := count_rank_upper hk b row A G hG Q hq
    exact ⟨X,hX,hcard.trans_le h,pin⟩

end
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux

theorem switch_singleton (r a b c d : ℤ) :
    (r+a+b) + (r+c+d) - (r+a+c) - (r+b+d) = 0 := by ring

theorem switch_pair (r₁ r₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤ) :
    (r₁+a₁+b₁)*(r₂+a₂+b₂) + (r₁+c₁+d₁)*(r₂+c₂+d₂) -
      (r₁+a₁+c₁)*(r₂+a₂+c₂) - (r₁+b₁+d₁)*(r₂+b₂+d₂) =
    a₁*b₂+b₁*a₂+c₁*d₂+d₁*c₂-a₁*c₂-c₁*a₂-b₁*d₂-d₁*b₂ := by ring

theorem pair_min_triangle (T a a' : ℕ) (ha : a ≤ T) (ha' : a' ≤ T) :
    min a a' + min (T-a) (T-a') ≥ min a (T-a) + min a' (T-a') := by
  rcases le_total a a' with h | h <;>
  rcases le_total (T-a) (T-a') with j | j <;>
  rcases le_total a (T-a) with q | q <;>
  rcases le_total a' (T-a') with s | s <;>
  simp only [min_eq_left, min_eq_right, *] <;> omega

theorem pair_min_quadrangle (a b c d : ℕ) (sum : a+b=c+d) :
    min a c + min b d ≥ min a b + min c d := by
  rcases le_total a c with h | h <;>
  rcases le_total b d with j | j <;>
  rcases le_total a b with q | q <;>
  rcases le_total c d with s | s <;>
  simp only [min_eq_left, min_eq_right, *] <;> omega

theorem exists_filler (k : ℕ) (hk : 2 ≤ k)
    (a b c d : Fin (2*k+1)) :
    ∃ R : Finset (Fin (2*k+1)), R.card = k-2 ∧ Disjoint R ({a,b,c,d} : Finset _) := by
  classical
  let V : Finset (Fin (2*k+1)) := {a,b,c,d}
  have hV : V.card ≤ 4 := by
    dsimp [V]
    exact Finset.card_le_four
  have hc : k-2 ≤ (Finset.univ \ V).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ V)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨R,hsub,hcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨R,hcard,?_⟩
  exact Finset.disjoint_left.mpr (fun x hx hVx =>
    (Finset.mem_sdiff.mp (hsub hx)).2 hVx)

theorem filler_pair_card {α : Type*} [DecidableEq α]
    (R : Finset α) (a b : α) (k : ℕ)
    (hR : R.card = k-2) (hk : 2 ≤ k)
    (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) :
    (insert a (insert b R)).card = k := by
  have habR : a ∉ insert b R := by simpa [hab] using ha
  rw [Finset.card_insert_of_notMem habR, Finset.card_insert_of_notMem hb, hR]
  omega

def pointOcc {α : Type*} [DecidableEq α] (R : Finset α) (x : α) : ℤ :=
  if x ∈ R then 1 else 0

theorem occ_insert {α : Type*} [DecidableEq α] (R : Finset α) (a x : α)
    (ha : a ∉ R) : pointOcc (insert a R) x = pointOcc R x + pointOcc ({a} : Finset α) x := by
  by_cases hax : x = a
  · subst x
    simp [pointOcc,ha]
  · by_cases hrx : x ∈ R <;> simp [pointOcc,hrx,hax]

theorem occ_insert_pair {α : Type*} [DecidableEq α] (R : Finset α) (a b x : α)
    (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) :
    pointOcc (insert a (insert b R)) x = pointOcc R x + pointOcc ({a} : Finset α) x +
      pointOcc ({b} : Finset α) x := by
  have habR : a ∉ insert b R := by simpa [hab] using ha
  rw [occ_insert (insert b R) a x habR, occ_insert R b x hb]
  ring

theorem switch_occ_singleton {α : Type*} [DecidableEq α] (R : Finset α)
    (a b c d x : α)
    (ha : a ∉ R) (hb : b ∉ R) (hc : c ∉ R) (hd : d ∉ R)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d) :
    pointOcc (insert a (insert b R)) x + pointOcc (insert c (insert d R)) x =
      pointOcc (insert a (insert c R)) x + pointOcc (insert b (insert d R)) x := by
  rw [occ_insert_pair R a b x ha hb hab,
      occ_insert_pair R c d x hc hd hcd,
      occ_insert_pair R a c x ha hc hac,
      occ_insert_pair R b d x hb hd hbd]
  omega

theorem switch_occ_pair {α : Type*} [DecidableEq α] (R : Finset α)
    (a b c d x y : α)
    (ha : a ∉ R) (hb : b ∉ R) (hc : c ∉ R) (hd : d ∉ R)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d) :
    pointOcc (insert a (insert b R)) x * pointOcc (insert a (insert b R)) y +
      pointOcc (insert c (insert d R)) x * pointOcc (insert c (insert d R)) y -
      pointOcc (insert a (insert c R)) x * pointOcc (insert a (insert c R)) y -
      pointOcc (insert b (insert d R)) x * pointOcc (insert b (insert d R)) y =
    pointOcc ({a} : Finset α) x * pointOcc ({b} : Finset α) y +
      pointOcc ({b} : Finset α) x * pointOcc ({a} : Finset α) y +
      pointOcc ({c} : Finset α) x * pointOcc ({d} : Finset α) y +
      pointOcc ({d} : Finset α) x * pointOcc ({c} : Finset α) y -
      pointOcc ({a} : Finset α) x * pointOcc ({c} : Finset α) y -
      pointOcc ({c} : Finset α) x * pointOcc ({a} : Finset α) y -
      pointOcc ({b} : Finset α) x * pointOcc ({d} : Finset α) y -
      pointOcc ({d} : Finset α) x * pointOcc ({b} : Finset α) y := by
  rw [occ_insert_pair R a b x ha hb hab, occ_insert_pair R a b y ha hb hab,
      occ_insert_pair R c d x hc hd hcd, occ_insert_pair R c d y hc hd hcd,
      occ_insert_pair R a c x ha hc hac, occ_insert_pair R a c y ha hc hac,
      occ_insert_pair R b d x hb hd hbd, occ_insert_pair R b d y hb hd hbd]
  exact switch_pair _ _ _ _ _ _ _ _ _ _

theorem partial_sum_bound {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℤ)
    (ht : t ⊆ s) (hz : ∑ x ∈ s, f x = 0)
    (hp : (∑ x ∈ s, max (f x) 0) ≤ 2) :
    -2 ≤ ∑ x ∈ t, f x ∧ (∑ x ∈ t, f x) ≤ 2 := by
  have upper (v : Finset α) (hv : v ⊆ s) : (∑ x ∈ v, f x) ≤ 2 := by
    calc
      (∑ x ∈ v, f x) ≤ ∑ x ∈ v, max (f x) 0 := by
        apply Finset.sum_le_sum
        intro x hx
        exact le_max_left _ _
      _ ≤ ∑ x ∈ s, max (f x) 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hv
        intro x hx hn
        exact le_max_right _ _
      _ ≤ 2 := hp
  have sum_parts : (∑ x ∈ t, f x) + (∑ x ∈ s \ t, f x) = 0 := by
    rw [← Finset.sum_union (disjoint_sdiff_self_left.symm)]
    simpa [Finset.union_sdiff_of_subset ht] using hz
  refine ⟨?_,upper t ht⟩
  have hu := upper (s \ t) Finset.sdiff_subset
  omega

open scoped BigOperators

def switchBit (z : ℤ) (j : Fin 4) : Bool :=
  match j.val with
  | 0 => decide (0 ≤ z)
  | 1 => decide (-1 ≤ z)
  | 2 => decide (1 ≤ z)
  | _ => decide (2 ≤ z)

def twoRows {X : Type} (a b : X) (j : Fin 2) : X := if j.val=0 then a else b

def stockRows {X : Type} (plusA plusB minusA minusB : X) (z : ℤ) (j : Fin 4 × Fin 2) : X :=
  if switchBit z j.1 then twoRows plusA plusB j.2 else twoRows minusA minusB j.2

lemma stock_total {X : Type} (a b c d : X) (φ : X → ℤ) (z : ℤ)
    (lo : -2 ≤ z) (hi : z ≤ 2) :
    (∑ j : Fin 4 × Fin 2, φ (stockRows a b c d z j)) -
    (∑ j : Fin 4 × Fin 2, φ (stockRows a b c d 0 j)) =
    z * ((φ a + φ b) - (φ c + φ d)) := by
  have hz : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ, stockRows, switchBit, twoRows] <;> omega

lemma stock_product {X I : Type} [Fintype I] (a b c d : I → X) (φ : X → ℤ) (z : I → ℤ)
    (bound : ∀ i, -2 ≤ z i ∧ z i ≤ 2) :
    (∑ j : I × (Fin 4 × Fin 2), φ (stockRows (a j.1) (b j.1) (c j.1) (d j.1) (z j.1) j.2)) -
    (∑ j : I × (Fin 4 × Fin 2), φ (stockRows (a j.1) (b j.1) (c j.1) (d j.1) 0 j.2)) =
    ∑ i : I, z i * ((φ (a i) + φ (b i)) - (φ (c i) + φ (d i))) := by
  simp only [Fintype.sum_prod_type, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [Fintype.sum_prod_type, ←Finset.sum_sub_distrib] using
    (stock_total (a i) (b i) (c i) (d i) φ (z i) (bound i).1 (bound i).2)

noncomputable def installedRows {X I J : Type} [Fintype I] [DecidableEq J]
    (enc : I ↪ J) (empty : X) (f : I → X) : J → X := fun j =>
  if hj : ∃ i, enc i = j then f (Classical.choose hj) else empty

lemma installed_apply {X I J : Type} [Fintype I] [DecidableEq J]
    (enc : I ↪ J) (empty : X) (f : I → X) (i : I) :
    installedRows enc empty f (enc i) = f i := by
  classical
  unfold installedRows
  have hi : ∃ l, enc l = enc i := ⟨i,rfl⟩
  rw [dif_pos hi]
  congr 1
  exact enc.injective (Classical.choose_spec hi)

lemma installed_off {X I J : Type} [Fintype I] [DecidableEq J]
    (enc : I ↪ J) (empty : X) (f : I → X) (j : J)
    (hj : j ∉ Finset.univ.map enc) : installedRows enc empty f j = empty := by
  classical
  unfold installedRows
  apply dif_neg
  rintro ⟨i,rfl⟩
  exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ _))

lemma installed_sum {X I J : Type} [Fintype I] [DecidableEq J] {R : Type} [AddCommMonoid R]
    (enc : I ↪ J) (empty : X) (f : I → X) (φ : X → R) :
    (∑ j ∈ Finset.univ.map enc, φ (installedRows enc empty f j)) = ∑ i : I, φ (f i) := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [installed_apply]

end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux

open scoped BigOperators
open Classical
noncomputable section

variable {I : Type} [Fintype I] {P k : ℕ}

def signedSwitch {V : Type} [DecidableEq V] (a b c d : V) (e : Finset V) : ℤ :=
  (if e={a,b} then 1 else 0) + (if e={c,d} then 1 else 0) -
    (if e={a,c} then 1 else 0) - (if e={b,d} then 1 else 0)

def profile {V : Type} [DecidableEq V] (e R : Finset V) : ℤ := if e ⊆ R then 1 else 0

lemma pair_profile {V : Type} [DecidableEq V] (x y : V) (R : Finset V) :
    profile {x,y} R = pointOcc R x * pointOcc R y := by
  have incl : ({x,y} : Finset V) ⊆ R ↔ x ∈ R ∧ y ∈ R := by
    constructor
    · intro h; exact ⟨h (by simp),h (by simp)⟩
    · rintro ⟨hx,hy⟩ z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hx
      · exact hy
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [profile,pointOcc,incl,hx,hy]

lemma switch_pair_profile {V : Type} [DecidableEq V] (R : Finset V) (a b c d : V)
    (ha : a ∉ R) (hb : b ∉ R) (hc : c ∉ R) (hd : d ∉ R)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (e : Finset V) (he : e.card = 2) :
    profile e (insert a (insert b R)) + profile e (insert c (insert d R)) -
    (profile e (insert a (insert c R)) + profile e (insert b (insert d R))) = signedSwitch a b c d e := by
  classical
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp he
  have expand (u v : V) (huv : u ≠ v) :
      pointOcc ({u} : Finset V) x * pointOcc ({v} : Finset V) y +
      pointOcc ({v} : Finset V) x * pointOcc ({u} : Finset V) y =
      if ({x,y} : Finset V)={u,v} then 1 else 0 := by
    have pair_eq : ({x,y} : Finset V)={u,v} ↔ (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
      constructor
      · intro h
        have hx : x ∈ ({u,v} : Finset V) := h ▸ (by simp : x ∈ ({x,y} : Finset V))
        have hy : y ∈ ({u,v} : Finset V) := h ▸ (by simp : y ∈ ({x,y} : Finset V))
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> tauto
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · rfl
        · exact Finset.pair_comm _ _
    by_cases xU : x = u <;> by_cases yU : y = u <;>
      by_cases xV : x = v <;> by_cases yV : y = v <;>
      simp [pointOcc,pair_eq,xU,yU,xV,yV] <;> grind
  have q := switch_occ_pair R a b c d x y ha hb hc hd hab hcd hac hbd
  simp only [pair_profile]
  rw [signedSwitch, ←expand a b hab, ←expand c d hcd, ←expand a c hac, ←expand b d hbd]
  linarith

lemma sum_profile (A : Finset (Fin P)) {V : Type} [DecidableEq V] (F : Fin P → Finset V) (e : Finset V) :
    (∑ j ∈ A, profile e (F j)) = (occ A F e : ℤ) := by
  unfold profile occ
  rw [←Finset.sum_filter]
  simp

lemma sum_pointOcc (A : Finset (Fin P)) {V : Type} [DecidableEq V] (F : Fin P → Finset V) (x : V) :
    (∑ j ∈ A, pointOcc (F j) x) = ((A.filter (fun j => x ∈ F j)).card : ℤ) := by
  unfold pointOcc
  rw [←Finset.sum_filter]
  simp

lemma exists_stock (hk : 2 ≤ k) (width : 8 * Fintype.card I ≤ P)
    (a b c d : I → Fin (2*k+1))
    (distinct : ∀ i, a i ≠ b i ∧ c i ≠ d i ∧ a i ≠ c i ∧ b i ≠ d i) :
    ∃ A : Finset (Fin P), A.card = 8*Fintype.card I ∧
      ∃ G : Fin P → Finset (Fin (2*k+1)), rowBank A G ∧
      ∀ z : I → ℤ, (∀ i, -2 ≤ z i ∧ z i ≤ 2) →
        ∃ F : Fin P → Finset (Fin (2*k+1)), rowBank A F ∧
          (∀ i : Fin (2*k+1), (A.filter (fun j => i ∈ F j)).card = (A.filter (fun j => i ∈ G j)).card) ∧
          ∀ e ∈ allPairs, (occ A F e : ℤ) - (occ A G e : ℤ) = ∑ i : I, z i * signedSwitch (a i) (b i) (c i) (d i) e := by
  classical
  let J := I × (Fin 4 × Fin 2)
  have pj : Fintype.card J ≤ P := by simpa [J, Nat.mul_comm] using width
  let enc : J ↪ Fin P := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb pj)
  let A := (Finset.univ : Finset J).map enc
  have sz : A.card = 8 * Fintype.card I := by simp [A,J,Nat.mul_comm]
  have ex (i : I) : ∃ R : Finset (Fin (2*k+1)), R.card = k-2 ∧ Disjoint R {a i,b i,c i,d i} :=
    exists_filler k hk (a i) (b i) (c i) (d i)
  let R (i : I) := (ex i).choose
  have sizeR (i : I) : (R i).card = k-2 := (ex i).choose_spec.1
  have absent (i : I) {v} (hv : v ∈ ({a i,b i,c i,d i} : Finset (Fin (2*k+1)))) : v ∉ R i :=
    fun hr => Finset.disjoint_left.mp (ex i).choose_spec.2 hr hv
  let p (i : I) := insert (a i) (insert (b i) (R i))
  let q (i : I) := insert (c i) (insert (d i) (R i))
  let r (i : I) := insert (a i) (insert (c i) (R i))
  let s (i : I) := insert (b i) (insert (d i) (R i))
  have absA (i : I) : a i ∉ R i := absent i (by simp)
  have absB (i : I) : b i ∉ R i := absent i (by simp)
  have absC (i : I) : c i ∉ R i := absent i (by simp)
  have absD (i : I) : d i ∉ R i := absent i (by simp)
  have vp (i : I) : (p i).card = k := filler_pair_card _ _ _ _ (sizeR i) hk (absA i) (absB i) (distinct i).1
  have vq (i : I) : (q i).card = k := filler_pair_card _ _ _ _ (sizeR i) hk (absC i) (absD i) (distinct i).2.1
  have vr (i : I) : (r i).card = k := filler_pair_card _ _ _ _ (sizeR i) hk (absA i) (absC i) (distinct i).2.2.1
  have vs (i : I) : (s i).card = k := filler_pair_card _ _ _ _ (sizeR i) hk (absB i) (absD i) (distinct i).2.2.2
  let rows (z : I → ℤ) (j : J) := stockRows (p j.1) (q j.1) (r j.1) (s j.1) (z j.1) j.2
  let F (z : I → ℤ) := installedRows enc (∅ : Finset (Fin (2*k+1))) (rows z)
  have bank (z : I → ℤ) : rowBank A (F z) := by
    constructor
    · intro j hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
      unfold F
      rw [installed_apply]
      simp only [rows,stockRows,twoRows]
      split <;> split <;> simp [vp,vq,vr,vs]
    · intro j hj
      exact installed_off enc ∅ (rows z) j hj
  refine ⟨A,sz,F 0,bank 0,?_⟩
  intro z hz
  refine ⟨F z,bank z,?_,?_⟩
  · intro i
    have sum := stock_product p q r s (fun S => pointOcc S i) z hz
    change (∑ j : J, pointOcc (rows z j) i) - (∑ j : J, pointOcc (rows 0 j) i) = _ at sum
    have rsum : (∑ a' : I, z a' * ((pointOcc (p a') i + pointOcc (q a') i) -
        (pointOcc (r a') i + pointOcc (s a') i))) = 0 := by
      apply Finset.sum_eq_zero
      intro a' _
      have law := switch_occ_singleton (R a') (a a') (b a') (c a') (d a') i
        (absA a') (absB a') (absC a') (absD a') (distinct a').1 (distinct a').2.1 (distinct a').2.2.1 (distinct a').2.2.2
      exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr law))
    rw [rsum, ←installed_sum enc ∅ (rows z) (fun S => pointOcc S i),
      ←installed_sum enc ∅ (rows 0) (fun S => pointOcc S i)] at sum
    exact_mod_cast (sub_eq_zero.mp ((sum_pointOcc A (F z) i).symm ▸
      (sum_pointOcc A (F 0) i).symm ▸ sum) :
      ((A.filter (fun j => i ∈ F z j)).card : ℤ) = ((A.filter (fun j => i ∈ F 0 j)).card : ℤ))
  · intro e he
    have sum := stock_product p q r s (profile e) z hz
    change (∑ j : J, profile e (rows z j)) - (∑ j : J, profile e (rows 0 j)) = _ at sum
    rw [←installed_sum enc ∅ (rows z) (profile e), ←installed_sum enc ∅ (rows 0) (profile e)] at sum
    change (∑ j ∈ A, profile e (F z j)) - (∑ j ∈ A, profile e (F 0 j)) = _ at sum
    rw [sum_profile,sum_profile] at sum
    rw [sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact switch_pair_profile (R i) (a i) (b i) (c i) (d i)
      (absA i) (absB i) (absC i) (absD i) (distinct i).1 (distinct i).2.1 (distinct i).2.2.1 (distinct i).2.2.2
      e (Finset.mem_powersetCard.mp he).2

end
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux.SwitchIndex

variable {α : Type*} [Fintype α] [DecidableEq α]

def edges : Finset (Finset α) := Finset.univ.powersetCard 2

def star (a : α) : Finset (Finset α) :=
  (edges : Finset (Finset α)).filter (fun e => a ∈ e)

def switches (a b c : α) : Finset (Finset α) :=
  edges \ (star a ∪ {{b,c}})

private theorem star_eq_image (a : α) :
    star a = (Finset.univ.erase a).image (fun v : α => ({a,v} : Finset α)) := by
  ext e
  constructor
  · intro he
    have h2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h2
    have ha : a = u ∨ a = v := by simpa using (Finset.mem_filter.mp he).2
    rcases ha with rfl | rfl
    · exact Finset.mem_image.mpr ⟨v,by simp [huv, Ne.symm huv],rfl⟩
    · refine Finset.mem_image.mpr ⟨u,by simp [huv,Ne.symm huv],?_⟩
      simp [Finset.pair_comm]
  · intro he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    have hne : v ≠ a := (Finset.mem_erase.mp hv).1
    simp [star, edges, hne, Ne.symm hne]

private theorem star_card (a : α) : (star a).card = Fintype.card α - 1 := by
  rw [star_eq_image]
  have inj : Set.InjOn (fun v : α => ({a,v} : Finset α)) (Finset.univ.erase a) := by
    intro v hv w hw h
    have hne_v : v ≠ a := (Finset.mem_erase.mp hv).1
    have hne_w : w ≠ a := (Finset.mem_erase.mp hw).1
    have h' := congrArg (fun s : Finset α => s.erase a) h
    simpa [hne_v, hne_w, Ne.symm hne_v, Ne.symm hne_w] using h'
  rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

theorem switches_card (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (switches a b c).card = (edges : Finset (Finset α)).card - Fintype.card α := by
  have hbcE : ({b,c} : Finset α) ∈ (edges : Finset (Finset α)) := by
    simp [edges, hbc]
  have hbcStar : ({b,c} : Finset α) ∉ star a := by
    simp [star, hab, hac, Ne.symm hab, Ne.symm hac]
  have hsub : star a ∪ ({{b,c}} : Finset (Finset α)) ⊆ edges := by
    intro e he
    rcases Finset.mem_union.mp he with hs | hp
    · exact (Finset.mem_filter.mp hs).1
    · exact (Finset.mem_singleton.mp hp) ▸ hbcE
  have hdis : Disjoint (star a) ({{b,c}} : Finset (Finset α)) :=
    Finset.disjoint_singleton_right.mpr hbcStar
  have hcard : (star a ∪ ({{b,c}} : Finset (Finset α))).card = Fintype.card α := by
    rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton, star_card]
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  rw [switches, Finset.card_sdiff_of_subset hsub, hcard]

def free (a b c : α) : Finset α := Finset.univ \ {a,b,c}

theorem mem_switches_iff (a b c : α) (e : Finset α) :
    e ∈ switches a b c ↔ e.card = 2 ∧ a ∉ e ∧ e ≠ {b,c} := by
  by_cases h2 : e.card = 2 <;> simp [switches, star, edges, h2, and_comm]

private theorem pair_with (d : α) (e : Finset α) (h2 : e.card = 2) (hd : d ∈ e) :
    ∃ u : α, u ≠ d ∧ e = {d,u} := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
  have h : d = x ∨ d = y := by simpa using hd
  rcases h with rfl | rfl
  · exact ⟨y, Ne.symm hxy, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm x d⟩

theorem switches_eq_decomp (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    switches a b c =
      (free a b c).powersetCard 2 ∪
        ((free a b c).image (fun u => ({b,u} : Finset α)) ∪
          (free a b c).image (fun u => ({c,u} : Finset α))) := by
  classical
  ext e
  rw [mem_switches_iff]
  simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨h2,ha,hn⟩
    by_cases hb : b ∈ e
    · obtain ⟨u,hu,heq⟩ := pair_with b e h2 hb
      have ua : u ≠ a := by
        intro h
        apply ha
        rw [heq,h]
        simp
      have uc : u ≠ c := by
        intro h
        apply hn
        rw [heq,h]
      exact Or.inr (Or.inl ⟨u,by simp [free,ua,hu,uc],heq.symm⟩)
    · by_cases hc : c ∈ e
      · obtain ⟨u,hu,heq⟩ := pair_with c e h2 hc
        have ua : u ≠ a := by
          intro h
          apply ha
          rw [heq,h]
          simp
        have ub : u ≠ b := by
          intro h
          apply hb
          rw [heq,h]
          simp
        exact Or.inr (Or.inr ⟨u,by simp [free,ua,ub,hu],heq.symm⟩)
      · refine Or.inl ⟨?_,h2⟩
        intro u hu
        have ua : u ≠ a := fun h => ha (h ▸ hu)
        have ub : u ≠ b := fun h => hb (h ▸ hu)
        have uc : u ≠ c := fun h => hc (h ▸ hu)
        simp [free,ua,ub,uc]
  · rintro (⟨hsub,h2⟩ | (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩))
    · have noA : a ∉ e := by
        intro h
        have := hsub h
        simp [free] at this
      have noB : b ∉ e := by
        intro h
        have := hsub h
        simp [free] at this
      refine ⟨h2,noA,?_⟩
      intro h
      exact noB (h ▸ (by simp : b ∈ ({b,c} : Finset α)))
    · have ua : u ≠ a := by simp [free] at hu; exact hu.1
      have ub : u ≠ b := by simp [free] at hu; exact hu.2.1
      have uc : u ≠ c := by simp [free] at hu; exact hu.2.2
      refine ⟨by simp [ub,Ne.symm ub],by simp [hab,ua,Ne.symm hab,Ne.symm ua],?_⟩
      intro h
      have hc : c ∈ ({b,u} : Finset α) := h ▸ (by simp : c ∈ ({b,c} : Finset α))
      simp [Ne.symm hbc,Ne.symm uc] at hc
    · have ua : u ≠ a := by simp [free] at hu; exact hu.1
      have ub : u ≠ b := by simp [free] at hu; exact hu.2.1
      have uc : u ≠ c := by simp [free] at hu; exact hu.2.2
      refine ⟨by simp [uc,Ne.symm uc],by simp [hac,ua,Ne.symm hac,Ne.symm ua],?_⟩
      intro h
      have hb : b ∈ ({c,u} : Finset α) := h ▸ (by simp : b ∈ ({b,c} : Finset α))
      simp [hbc,Ne.symm ub] at hb

theorem fin_switches_card (K : Nat) (a b c : Fin K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (switches a b c).card =
      ((Finset.univ : Finset (Fin K)).powersetCard 2).card - K := by
  simpa [edges] using switches_card a b c hab hac hbc

noncomputable def switchEnum (K : Nat) (a b c : Fin K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin (((Finset.univ : Finset (Fin K)).powersetCard 2).card - K) ≃
      {e : Finset (Fin K) // e ∈ switches a b c} :=
  (Fintype.equivFinOfCardEq (by simpa using fin_switches_card K a b c hab hac hbc)).symm

noncomputable def freeEnds (K : Nat) (a b c : Fin K)
    (e : Finset (Fin K)) (he : e ∈ (free a b c).powersetCard 2) :
    {p : Fin K × Fin K //
      p.1 < p.2 ∧ p.1 ∈ free a b c ∧ p.2 ∈ free a b c ∧ e = {p.1,p.2}} := by
  classical
  obtain ⟨hsub,h2⟩ := Finset.mem_powersetCard.mp he
  let pick := Finset.card_eq_two.mp h2
  let u := pick.choose
  let v := pick.choose_spec.choose
  have huv : u ≠ v := pick.choose_spec.choose_spec.1
  have heq : e = {u,v} := pick.choose_spec.choose_spec.2
  have hu : u ∈ free a b c := hsub (heq.symm ▸ (by simp : u ∈ ({u,v} : Finset (Fin K))))
  have hv : v ∈ free a b c := hsub (heq.symm ▸ (by simp : v ∈ ({u,v} : Finset (Fin K))))
  by_cases hlt : u < v
  · exact ⟨(u,v), hlt, hu, hv, heq⟩
  · have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
    exact ⟨(v,u), hgt, hv, hu, by simpa [Finset.pair_comm] using heq⟩

private theorem card_image_pair_of_not_mem (T : Finset α) (d : α) (hd : d ∉ T) :
    (T.image (fun u => ({d,u} : Finset α))).card = T.card := by
  apply Finset.card_image_of_injOn
  intro u hu v hv heq
  have hnu : u ≠ d := fun h => hd (h ▸ hu)
  have hnv : v ≠ d := fun h => hd (h ▸ hv)
  have h' := congrArg (fun e : Finset α => e.erase d) heq
  simpa [hnu, hnv, Ne.symm hnu, Ne.symm hnv] using h'

private theorem freePair_disjoint_pair (T : Finset α) (d : α) (hd : d ∉ T) :
    Disjoint (T.powersetCard 2) (T.image (fun u => ({d,u} : Finset α))) := by
  apply Finset.disjoint_left.mpr
  intro e he hp
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  exact hd ((Finset.mem_powersetCard.mp he).1 (by simp))

private theorem pair_images_disjoint (T : Finset α) (d g : α)
    (hdg : d ≠ g) (hd : d ∉ T) :
    Disjoint (T.image (fun u => ({d,u} : Finset α)))
      (T.image (fun u => ({g,u} : Finset α))) := by
  apply Finset.disjoint_left.mpr
  intro e he hp
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hp
  have hm : d ∈ ({g,v} : Finset α) := heq.symm ▸ (by simp : d ∈ ({d,u} : Finset α))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact hdg h
  · exact hd (h ▸ hv)

theorem switchType_card (K : Nat) (a b c : Fin K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((free a b c).powersetCard 2).card +
      ((free a b c).card + (free a b c).card) =
      ((Finset.univ : Finset (Fin K)).powersetCard 2).card - K := by
  let T := free a b c
  let A := T.powersetCard 2
  let B := T.image (fun u => ({b,u} : Finset (Fin K)))
  let C := T.image (fun u => ({c,u} : Finset (Fin K)))
  have hb : b ∉ T := by simp [T,free]
  have hc : c ∉ T := by simp [T,free]
  have hAB : Disjoint A B := freePair_disjoint_pair T b hb
  have hAC : Disjoint A C := freePair_disjoint_pair T c hc
  have hBC : Disjoint B C := pair_images_disjoint T b c hbc hb
  have hABC : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro e hA hBC'
    rcases Finset.mem_union.mp hBC' with hB | hC
    · exact (Finset.disjoint_left.mp hAB) hA hB
    · exact (Finset.disjoint_left.mp hAC) hA hC
  have hcard : (switches a b c).card = A.card + (T.card + T.card) := by
    rw [switches_eq_decomp a b c hab hac hbc]
    change (A ∪ (B ∪ C)).card = A.card + (T.card + T.card)
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hBC,
      card_image_pair_of_not_mem T b hb, card_image_pair_of_not_mem T c hc]
  exact hcard.symm.trans (fin_switches_card K a b c hab hac hbc)

end PEqualNP.Outside.L_meta_60459_aux.SwitchIndex

namespace PEqualNP.Outside.L_meta_60459_aux

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def edgesOf (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard 2

lemma pair_mem_edges (x y : V) (hne : x ≠ y) : ({x,y} : Finset V) ∈ edgesOf V := by
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_eq_two.mpr ⟨x,y,hne,rfl⟩⟩

lemma eq_edge_has_pair (e : Finset V) (he : e ∈ edgesOf V) (a x : V)
    (ha : a ∈ e) (hx : x ∈ e) (nax : a ≠ x) : e = {a,x} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hx
  · exact ((Finset.mem_powersetCard.mp he).2).le.trans (by simpa [nax])

lemma anchor_residual_zero (a b c : V) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c)
    (δ : Finset V → ℤ)
    (balance : ∀ i : V, (∑ e ∈ (edgesOf V).filter (fun e => i ∈ e), δ e) = 0)
    (zero_free : ∀ e ∈ edgesOf V, a ∉ e → e ≠ {b,c} → δ e = 0) :
    ∀ e ∈ edgesOf V, δ e = 0 := by
  classical
  let E := edgesOf V
  let ab : Finset V := {a,b}
  let ac : Finset V := {a,c}
  let bc : Finset V := {b,c}
  have hab : ab ∈ E := pair_mem_edges a b nab
  have hac : ac ∈ E := pair_mem_edges a c nac
  have hbc : bc ∈ E := pair_mem_edges b c nbc
  have incident_sparse (i : V) (ni : i ≠ a) (nib : i ≠ b) (nic : i ≠ c) : δ {a,i} = 0 := by
    have sel : ({a,i} : Finset V) ∈ E.filter (fun e => i ∈ e) :=
      Finset.mem_filter.mpr ⟨pair_mem_edges a i ni.symm,by simp⟩
    have s := balance i
    rw [Finset.sum_eq_single_of_mem {a,i} sel] at s
    · exact s
    · intro e he hn
      obtain ⟨eE,ie⟩ := Finset.mem_filter.mp he
      apply zero_free e eE
      · intro ae
        exact hn (eq_edge_has_pair e eE a i ae ie ni.symm)
      · intro heq
        rw [heq] at ie
        simpa [nib,nic] using ie
  have star_sparse (i : V) (ni : i ≠ a) (pair : Finset V) (inPair : i ∈ bc)
      (p0 : pair = {a,i}) : δ pair + δ bc = 0 := by
    have s := balance i
    have neq : pair ≠ bc := by
      intro e
      have seen : a ∈ pair := by simp [p0]
      rw [e] at seen
      simpa [bc,nab,nac] using seen
    have pE : pair ∈ E := p0 ▸ pair_mem_edges a i ni.symm
    have H : ({pair,bc} : Finset (Finset V)) ⊆ E.filter (fun e => i ∈ e) := by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨pE,by simp [p0]⟩
      · exact Finset.mem_filter.mpr ⟨hbc,inPair⟩
    have sumeq : (∑ e ∈ ({pair,bc} : Finset (Finset V)), δ e) =
        ∑ e ∈ E.filter (fun e => i ∈ e), δ e := by
      apply Finset.sum_subset H
      intro e ee ez
      obtain ⟨eE,hi⟩ := Finset.mem_filter.mp ee
      have aboth : e ≠ pair ∧ e ≠ bc := by simpa using ez
      apply zero_free e eE
      · intro ha
        exact aboth.1 ((eq_edge_has_pair e eE a i ha hi ni.symm).trans p0.symm)
      · exact aboth.2
    change (∑ e ∈ E.filter (fun e => i ∈ e), δ e) = 0 at s
    rw [←sumeq,Finset.sum_pair neq] at s
    exact s
  have hb := star_sparse b nab.symm ab (by simp [bc]) rfl
  have hc := star_sparse c nac.symm ac (by simp [bc]) rfl
  have hpair : ab ≠ ac := by
    intro h
    have m : b ∈ ac := h ▸ (show b ∈ ab by simp [ab])
    simpa [ac,nab.symm,nbc] using m
  have led : ({ab,ac} : Finset (Finset V)) ⊆ E.filter (fun e => a ∈ e) := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hab,by simp [ab]⟩
    · exact Finset.mem_filter.mpr ⟨hac,by simp [ac]⟩
  have sumstar : (∑ e ∈ ({ab,ac} : Finset (Finset V)), δ e) =
      ∑ e ∈ E.filter (fun e => a ∈ e), δ e := by
    apply Finset.sum_subset led
    intro e he hn
    obtain ⟨ee,ae⟩ := Finset.mem_filter.mp he
    obtain ⟨x,y,hxy,rx⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ee).2
    have nex : ∃ i, i ≠ a ∧ e = {a,i} := by
      rw [rx] at ae
      simp only [Finset.mem_insert,Finset.mem_singleton] at ae
      rcases ae with rfl | rfl
      · exact ⟨y,hxy.symm,rx⟩
      · exact ⟨x,hxy,rx.trans (Finset.pair_comm _ _)⟩
    obtain ⟨i,hia,heq⟩ := nex
    have hh : e ≠ ab ∧ e ≠ ac := by simpa using hn
    have hbi : i ≠ b := by rintro rfl; exact hh.1 heq
    have hci : i ≠ c := by rintro rfl; exact hh.2 heq
    rw [heq]
    exact incident_sparse i hia hbi hci
  have ha := balance a
  change (∑ e ∈ E.filter (fun e => a ∈ e), δ e) = 0 at ha
  rw [←sumstar,Finset.sum_pair hpair] at ha
  have zbc : δ bc = 0 := by omega
  have zab : δ ab = 0 := by omega
  have zac : δ ac = 0 := by omega
  intro e he
  by_cases hb0 : e = bc
  · simpa [hb0] using zbc
  by_cases a0 : a ∈ e
  · obtain ⟨x,y,hxy,rx⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    have nex : ∃ i, i ≠ a ∧ e = {a,i} := by
      rw [rx] at a0
      simp only [Finset.mem_insert,Finset.mem_singleton] at a0
      rcases a0 with rfl | rfl
      · exact ⟨y,hxy.symm,rx⟩
      · exact ⟨x,hxy,rx.trans (Finset.pair_comm _ _)⟩
    obtain ⟨i,nia,eq⟩ := nex
    rw [eq]
    by_cases hbi : i = b
    · simpa [hbi,ab] using zab
    by_cases hci : i = c
    · simpa [hci,ac] using zac
    exact incident_sparse i nia hbi hci
  · exact zero_free e he a0 hb0

end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux

open scoped BigOperators
open Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def edgeInd (e : Finset V) (a b : V) : ℤ := if e = {a,b} then 1 else 0

lemma pair_eq_cases (u v x y : V) (hu : u ≠ v) (hx : x ≠ y) :
    ({u,v} : Finset V) = {x,y} ↔ (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  constructor
  · intro h
    have a : u ∈ ({x,y} : Finset V) := h ▸ (by simp : u ∈ ({u,v} : Finset V))
    have b : v ∈ ({x,y} : Finset V) := h ▸ (by simp : v ∈ ({u,v} : Finset V))
    simp only [Finset.mem_insert,Finset.mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

variable {K : Nat} (a b c : Fin K)

abbrev Fv := SwitchIndex.free a b c
abbrev Fe := (Fv a b c).powersetCard 2

abbrev u (e : Fe a b c) : Fin K := (SwitchIndex.freeEnds K a b c e.val e.property).val.1
abbrev v (e : Fe a b c) : Fin K := (SwitchIndex.freeEnds K a b c e.val e.property).val.2
lemma u_mem (e : Fe a b c) : u a b c e ∈ Fv a b c := (SwitchIndex.freeEnds K a b c e.val e.property).property.2.1
lemma v_mem (e : Fe a b c) : v a b c e ∈ Fv a b c := (SwitchIndex.freeEnds K a b c e.val e.property).property.2.2.1
lemma ends_lt (e : Fe a b c) : u a b c e < v a b c e := (SwitchIndex.freeEnds K a b c e.val e.property).property.1
lemma ends_eq (e : Fe a b c) : e.val = {u a b c e, v a b c e} := (SwitchIndex.freeEnds K a b c e.val e.property).property.2.2.2
lemma fv_ne (x : Fin K) (hx : x ∈ Fv a b c) : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [Fv,SwitchIndex.free] using hx

lemma switch_free_coords (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e f : Fe a b c) :
    signedSwitch (u a b c f) (v a b c f) b c e.val = if e = f then 1 else 0 := by
  have ⟨eua,eub,euc⟩ := fv_ne a b c _ (u_mem a b c e)
  have ⟨eva,evb,evc⟩ := fv_ne a b c _ (v_mem a b c e)
  have ⟨fua,fub,fuc⟩ := fv_ne a b c _ (u_mem a b c f)
  have ⟨fva,fvb,fvc⟩ := fv_ne a b c _ (v_mem a b c f)
  have en := (ends_lt a b c e).ne
  have fn := (ends_lt a b c f).ne
  have hf : (e : Finset (Fin K)) = {u a b c f,v a b c f} ↔ e=f := by
    rw [←ends_eq a b c f]
    exact Subtype.val_injective.eq_iff
  unfold signedSwitch
  simp only [hf]
  conv => lhs; congr <;> try rfl
  simp [ends_eq a b c e, pair_eq_cases, en, fn, hbc,eub,euc,evb,evc,fub,fvc]

lemma switch_free_attachB (hbc : b ≠ c) (e : Fe a b c) (x : Fv a b c) :
    signedSwitch (u a b c e) (v a b c e) b c {b,x.val} = -(if x.val = u a b c e then 1 else 0) := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨eua,eub,euc⟩ := fv_ne a b c _ (u_mem a b c e)
  have ⟨eva,evb,evc⟩ := fv_ne a b c _ (v_mem a b c e)
  have en := (ends_lt a b c e).ne
  simp [signedSwitch,edgeInd,pair_eq_cases, Ne.symm xb, Ne.symm eub, Ne.symm evb, en, hbc, Ne.symm hbc, xc,eub,evc]

lemma switch_free_attachC (hbc : b ≠ c) (e : Fe a b c) (x : Fv a b c) :
    signedSwitch (u a b c e) (v a b c e) b c {c,x.val} = -(if x.val = v a b c e then 1 else 0) := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨eua,eub,euc⟩ := fv_ne a b c _ (u_mem a b c e)
  have ⟨eva,evb,evc⟩ := fv_ne a b c _ (v_mem a b c e)
  have en := (ends_lt a b c e).ne
  simp [signedSwitch,edgeInd,pair_eq_cases, Ne.symm xc, Ne.symm euc, Ne.symm evc, en, hbc, Ne.symm hbc, xb,eub,evc]

lemma switch_attachB_B (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Fv a b c) :
    signedSwitch y.val b a c {b,x.val} = if x=y then 1 else 0 := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨ya,yb,yc⟩ := fv_ne a b c y.val y.property
  simp [signedSwitch,edgeInd,pair_eq_cases,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,
    Ne.symm xb,xa,xc,ya,yb,yc, Ne.symm yb]

lemma switch_attachC_C (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Fv a b c) :
    signedSwitch y.val c a b {c,x.val} = if x=y then 1 else 0 := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨ya,yb,yc⟩ := fv_ne a b c y.val y.property
  simp [signedSwitch,edgeInd,pair_eq_cases,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,
    Ne.symm xc,xa,xb,ya,yb,yc, Ne.symm yc]

lemma switch_attachB_C (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Fv a b c) :
    signedSwitch y.val b a c {c,x.val} = 0 := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨ya,yb,yc⟩ := fv_ne a b c y.val y.property
  simp [signedSwitch,edgeInd,pair_eq_cases,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,
    Ne.symm xc,Ne.symm yc,xa,xb,ya,yb]

lemma switch_attachC_B (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Fv a b c) :
    signedSwitch y.val c a b {b,x.val} = 0 := switch_attachB_C a c b hac hab hbc.symm
      ⟨x.val,by simpa [Fv,SwitchIndex.free, and_left_comm, and_assoc, and_comm] using x.property⟩
      ⟨y.val,by simpa [Fv,SwitchIndex.free, and_left_comm, and_assoc, and_comm] using y.property⟩

lemma switch_attachB_free (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e : Fe a b c) (x : Fv a b c) :
    signedSwitch x.val b a c e.val = 0 := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨eua,eub,euc⟩ := fv_ne a b c _ (u_mem a b c e)
  have ⟨eva,evb,evc⟩ := fv_ne a b c _ (v_mem a b c e)
  have en := (ends_lt a b c e).ne
  simp [signedSwitch,edgeInd,ends_eq a b c e,pair_eq_cases, en, xa,xb,xc,hab,hac,hbc,
    eua,eub,euc,eva,evb,evc]

lemma switch_attachC_free (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e : Fe a b c) (x : Fv a b c) :
    signedSwitch x.val c a b e.val = 0 := by
  have ⟨xa,xb,xc⟩ := fv_ne a b c x.val x.property
  have ⟨eua,eub,euc⟩ := fv_ne a b c _ (u_mem a b c e)
  have ⟨eva,evb,evc⟩ := fv_ne a b c _ (v_mem a b c e)
  have en := (ends_lt a b c e).ne
  simp [signedSwitch,edgeInd,ends_eq a b c e,pair_eq_cases, en, xa,xb,xc,hab,hac,hbc,Ne.symm hbc,
    eua,eub,euc,eva,evb,evc]

private lemma sum_one_at {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (e₀ : Finset V) (he₀ : e₀ ∈ E) (v : V) :
    (∑ e ∈ E.filter (fun e => v ∈ e), if e=e₀ then (1 : ℤ) else 0) =
      if v ∈ e₀ then 1 else 0 := by
  classical
  by_cases hv : v ∈ e₀
  · simp [hv,he₀]
  · simp [hv]

private lemma pair_indicator {V : Type} [DecidableEq V] (v a b : V)
    (hab : a ≠ b) :
    (if v ∈ ({a,b} : Finset V) then (1 : ℤ) else 0) =
    (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases ha : v=a <;> by_cases hb : v=b <;>
    simp_all [Finset.mem_insert, Finset.mem_singleton]

theorem signedSwitch_incidence_zero {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (a b c d v : V)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (h₁ : ({a,b} : Finset V) ∈ E) (h₂ : ({c,d} : Finset V) ∈ E)
    (h₃ : ({a,c} : Finset V) ∈ E) (h₄ : ({b,d} : Finset V) ∈ E) :
    (∑ e ∈ E.filter (fun e => v ∈ e), signedSwitch a b c d e) = 0 := by
  classical
  simp only [signedSwitch, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_one_at E _ h₁ v, sum_one_at E _ h₂ v,
      sum_one_at E _ h₃ v, sum_one_at E _ h₄ v]
  rw [pair_indicator v a b hab, pair_indicator v c d hcd,
    pair_indicator v a c hac, pair_indicator v b d hbd]
  omega

theorem signedSwitch_incidence_zero_allPairs {V : Type} [Fintype V] [DecidableEq V]
    (a b c d v : V)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d) :
    (∑ e ∈ (edgesOf V).filter (fun e => v ∈ e),
      signedSwitch a b c d e) = 0 := by
  classical
  have present (u w : V) (h : u ≠ w) : ({u,w} : Finset V) ∈ edgesOf V := by
    simp [edgesOf, Finset.mem_powersetCard, Finset.card_pair h]
  exact signedSwitch_incidence_zero (edgesOf V) a b c d v hab hcd hac hbd
    (present a b hab) (present c d hcd) (present a c hac) (present b d hbd)

abbrev switchType := Fe a b c ⊕ (Fv a b c ⊕ Fv a b c)

def ends (i : switchType a b c) : Fin K × Fin K × Fin K × Fin K :=
  match i with
  | .inl e => (u a b c e,v a b c e,b,c)
  | .inr (.inl x) => (x.val,b,a,c)
  | .inr (.inr x) => (x.val,c,a,b)

lemma ends_distinct (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i : switchType a b c) :
    (ends a b c i).1 ≠ (ends a b c i).2.1 ∧
      (ends a b c i).2.2.1 ≠ (ends a b c i).2.2.2 ∧
      (ends a b c i).1 ≠ (ends a b c i).2.2.1 ∧
      (ends a b c i).2.1 ≠ (ends a b c i).2.2.2 := by
  rcases i with e | x | x
  · exact ⟨(ends_lt a b c e).ne,hbc,(fv_ne a b c _ (u_mem a b c e)).2.1,(fv_ne a b c _ (v_mem a b c e)).2.2⟩
  · exact ⟨(fv_ne a b c _ x.property).2.1,hac,(fv_ne a b c _ x.property).1,hbc⟩
  · exact ⟨(fv_ne a b c _ x.property).2.2,hab,(fv_ne a b c _ x.property).1,hbc.symm⟩

def attCoeff (δ : Finset (Fin K) → ℤ) (h : Fin K) (f : Fe a b c → Fin K) (x : Fv a b c) :=
  δ {h,x.val} + ∑ e : Fe a b c, if x.val = f e then δ e.val else 0

def coefficients (δ : Finset (Fin K) → ℤ) (i : switchType a b c) : ℤ :=
  match i with
  | .inl e => δ e.val
  | .inr (.inl x) => attCoeff a b c δ b (u a b c) x
  | .inr (.inr x) => attCoeff a b c δ c (v a b c) x

def reconstructed (δ : Finset (Fin K) → ℤ) (e : Finset (Fin K)) : ℤ :=
  ∑ i : switchType a b c, (coefficients a b c δ i) *
    signedSwitch (ends a b c i).1 (ends a b c i).2.1 (ends a b c i).2.2.1 (ends a b c i).2.2.2 e

lemma agree_free (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (δ : Finset (Fin K) → ℤ) (e : Fe a b c) :
    reconstructed a b c δ e.val = δ e.val := by
  simp [reconstructed, Fintype.sum_sum_type, coefficients, ends, switch_free_coords a b c hab hac hbc,
    switch_attachB_free a b c hab hac hbc, switch_attachC_free a b c hab hac hbc, mul_ite]

lemma agree_B (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (δ : Finset (Fin K) → ℤ) (x : Fv a b c) :
    reconstructed a b c δ {b,x.val} = δ {b,x.val} := by
  simp [reconstructed, Fintype.sum_sum_type, coefficients, ends, switch_free_attachB a b c hbc,
    switch_attachB_B a b c hab hac hbc, switch_attachC_B a b c hab hac hbc, mul_neg, mul_ite,
    Finset.sum_neg_distrib, attCoeff]

lemma agree_C (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (δ : Finset (Fin K) → ℤ) (x : Fv a b c) :
    reconstructed a b c δ {c,x.val} = δ {c,x.val} := by
  simp [reconstructed, Fintype.sum_sum_type, coefficients, ends, switch_free_attachC a b c hbc,
    switch_attachC_C a b c hab hac hbc, switch_attachB_C a b c hab hac hbc, mul_neg, mul_ite,
    Finset.sum_neg_distrib, attCoeff]

lemma reconstructed_balance (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (δ : Finset (Fin K) → ℤ) (x : Fin K) :
    (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), reconstructed a b c δ e) = 0 := by
  unfold reconstructed
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [←Finset.mul_sum]
  have hd := ends_distinct a b c hab hac hbc i
  have hh := signedSwitch_incidence_zero_allPairs (ends a b c i).1 (ends a b c i).2.1
      (ends a b c i).2.2.1 (ends a b c i).2.2.2 x
  exact mul_eq_zero.mpr (Or.inr (hh hd.1 hd.2.1 hd.2.2.1 hd.2.2.2))

lemma reconstruct_eq (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (δ : Finset (Fin K) → ℤ)
    (balance : ∀ x, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), δ e) = 0)
    (e : Finset (Fin K)) (he : e ∈ edgesOf (Fin K)) : reconstructed a b c δ e = δ e := by
  let r (e : Finset (Fin K)) := reconstructed a b c δ e - δ e
  have rb (x : Fin K) : (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), r e) = 0 := by
    simp only [r,Finset.sum_sub_distrib,reconstructed_balance a b c hab hac hbc δ x,balance x,sub_self]
  have free0 (i) (hi : i ∈ edgesOf (Fin K)) (ha : a ∉ i) (hn : i ≠ {b,c}) : r i = 0 := by
    apply sub_eq_zero.mpr
    have s : i ∈ SwitchIndex.switches a b c := (SwitchIndex.mem_switches_iff a b c i).mpr
      ⟨(Finset.mem_powersetCard.mp hi).2,ha,hn⟩
    rw [SwitchIndex.switches_eq_decomp a b c hab hac hbc] at s
    rcases Finset.mem_union.mp s with l | h
    · exact agree_free a b c hab hac hbc δ ⟨i,l⟩
    rcases Finset.mem_union.mp h with s | s
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp s
      exact agree_B a b c hab hac hbc δ ⟨x,hx⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp s
      exact agree_C a b c hab hac hbc δ ⟨x,hx⟩
  exact sub_eq_zero.mp (anchor_residual_zero a b c hab hac hbc r rb free0 e he)

lemma attCoeff_bound (δ : Finset (Fin K) → ℤ) (h : Fin K) (h_not_free : h ∉ Fv a b c)
    (f : Fe a b c → Fin K) (fm : ∀ e, f e ∈ e.val) (x : Fv a b c)
    (balance : ∀ x, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), δ e) = 0)
    (mass : ∀ x, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), max (δ e) 0) ≤ 2) :
    -2 ≤ attCoeff a b c δ h f x ∧ attCoeff a b c δ h f x ≤ 2 := by
  classical
  let D : Finset (Fe a b c) := Finset.univ.filter (fun e => x.val = f e)
  let T : Finset (Finset (Fin K)) := D.image Subtype.val
  have heq : (∑ e ∈ T, δ e) = ∑ e : Fe a b c, if x.val = f e then δ e.val else 0 := by
    unfold T D
    rw [Finset.sum_image Subtype.val_injective.injOn, Finset.sum_filter]
  have eh : h ≠ x.val := fun h0 => h_not_free (h0.symm ▸ x.property)
  have bd : ({h,x.val} : Finset (Fin K)) ∉ T := by
    intro hT
    obtain ⟨e,_,eq⟩ := Finset.mem_image.mp hT
    have he := (Finset.mem_powersetCard.mp e.property).1
    exact h_not_free (he (eq.symm ▸ (by simp : h ∈ ({h,x.val} : Finset (Fin K)))))
  have incl : insert {h,x.val} T ⊆ (edgesOf (Fin K)).filter (fun e => x.val ∈ e) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact Finset.mem_filter.mpr ⟨pair_mem_edges h x.val eh,by simp⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      have eq := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp q.property).2⟩,
        eq.symm ▸ fm q⟩
  have ans := partial_sum_bound _ _ δ incl (balance x.val) (mass x.val)
  rw [Finset.sum_insert bd, heq] at ans
  exact ans

lemma coefficients_bounded (δ : Finset (Fin K) → ℤ)
    (balance : ∀ x, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), δ e) = 0)
    (mass : ∀ x, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), max (δ e) 0) ≤ 2)
    (i : switchType a b c) : -2 ≤ coefficients a b c δ i ∧ coefficients a b c δ i ≤ 2 := by
  classical
  rcases i with e|x|x
  · have eq := ends_eq a b c e
    have e_in : e.val ∈ edgesOf (Fin K) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp e.property).2⟩
    have at_u : u a b c e ∈ e.val := by rw [eq]; simp
    have hs : ({e.val} : Finset (Finset (Fin K))) ⊆
          (edgesOf (Fin K)).filter (fun z => u a b c e ∈ z) := by simpa using ⟨e_in,at_u⟩
    have h := partial_sum_bound _ _ δ hs (balance (u a b c e)) (mass (u a b c e))
    simpa [coefficients] using h
  · apply attCoeff_bound a b c δ b (by simp [Fv,SwitchIndex.free]) (u a b c) _ x balance mass
    intro e
    rw [ends_eq a b c e]
    simp
  · apply attCoeff_bound a b c δ c (by simp [Fv,SwitchIndex.free]) (v a b c) _ x balance mass
    intro e
    rw [ends_eq a b c e]
    simp

end
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux.FiniteCycle

theorem exists_periodic_state (S : Type*) [Fintype S] [Nonempty S] (next : S → S) :
    ∃ state : S, 0 < Function.minimalPeriod next state := by
  classical
  let start : S := Classical.choice inferInstance
  let orbit : Fin (Fintype.card S + 1) → S := fun i => next^[i.val] start
  have hnot : ¬Function.Injective orbit := by
    intro hinj
    have bound := Fintype.card_le_of_injective orbit hinj
    simp only [Fintype.card_fin] at bound
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i,j,heq,hne⟩ := hnot
  have go (i j : Fin (Fintype.card S + 1)) (hlt : i.val < j.val)
      (heq : orbit i = orbit j) : ∃ state : S, 0 < Function.minimalPeriod next state := by
    let state := next^[i.val] start
    have hperiod : Function.IsPeriodicPt next (j.val - i.val) state := by
      change next^[j.val-i.val] (next^[i.val] start) = next^[i.val] start
      rw [← Function.iterate_add_apply]
      have hsum : j.val - i.val + i.val = j.val := by omega
      simpa only [hsum] using heq.symm
    exact ⟨state, hperiod.minimalPeriod_pos (by omega)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact go i j hlt heq
  · exact go j i hgt heq.symm

theorem exists_simple_directed_cycle (S : Type*) [Fintype S] [Nonempty S]
    (R : S → S → Prop) (out : ∀ s, ∃ t, R s t) :
    ∃ n : ℕ, 0 < n ∧ ∃ states : Fin n → S,
      Function.Injective states ∧
      ∀ i : Fin n, R (states i) (states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩) := by
  classical
  let next : S → S := fun s => (out s).choose
  have hnext (s : S) : R s (next s) := (out s).choose_spec
  obtain ⟨x, hx⟩ := exists_periodic_state S next
  let n := Function.minimalPeriod next x
  let states : Fin n → S := fun i => next^[i.val] x
  refine ⟨n, hx, states, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij
  · intro i
    have heq : states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩ = next (states i) := by
      change next^[((i.val+1)%n)] x = next (next^[i.val] x)
      rw [Function.iterate_mod_minimalPeriod_eq]
      simp only [Function.iterate_succ_apply']
    rw [heq]
    exact hnext (states i)

theorem exists_simple_directed_cycle_on {S : Type*} [Fintype S]
    (A : Finset S) (hA : A.Nonempty)
    (R : S → S → Prop)
    (out : ∀ s ∈ A, ∃ t ∈ A, R s t) :
    ∃ n : ℕ, 0 < n ∧ ∃ states : Fin n → S,
      Function.Injective states ∧ (∀ i, states i ∈ A) ∧
      ∀ i : Fin n, R (states i)
        (states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩) := by
  classical
  have : Nonempty A := by
    obtain ⟨s, hs⟩ := hA
    exact ⟨⟨s, hs⟩⟩
  have hout (s : A) : ∃ t : A, R s.val t.val := by
    obtain ⟨t, ht, hst⟩ := out s.val s.property
    exact ⟨⟨t,ht⟩,hst⟩
  obtain ⟨n, hn, states, hinj, hedges⟩ :=
    exists_simple_directed_cycle A (fun s t => R s.val t.val) hout
  refine ⟨n, hn, (fun i => (states i).val), ?_, (fun i => (states i).property), ?_⟩
  · intro i j eq
    exact hinj (Subtype.ext eq)
  · exact hedges

theorem card_states_at_vertex_le_two {V : Type*} [DecidableEq V]
    {n : ℕ} (states : Fin n → V × Bool) (hinj : Function.Injective states) (v : V) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => (states i).1 = v)).card ≤ 2 := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i => (states i).1 = v)
  have hinj_sign : Function.Injective (fun i : T => (states i.val).2) := by
    intro i j heq
    apply Subtype.ext
    apply hinj
    apply Prod.ext
    · exact (Finset.mem_filter.mp i.property).2.trans
        (Finset.mem_filter.mp j.property).2.symm
    · exact heq
  have hc := Fintype.card_le_of_injective _ hinj_sign
  simpa only [Fintype.card_coe, Fintype.card_bool] using hc

theorem sum_succ_mod {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) :
    (∑ i : Fin n, f ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩) = ∑ i, f i := by
  have rot (i : Fin n) :
      (⟨(i.val+1)%n, Nat.mod_lt _ hn⟩ : Fin n) = finRotate n i := by
    rw [finRotate_apply]
    apply Fin.ext
    simp [Fin.add_def]
  simp_rw [rot]
  exact Fintype.sum_equiv (finRotate n) (fun i => f (finRotate n i)) f (fun i => rfl)

theorem closed_alternating_balance {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 0 < n) (tail : Fin n → V) (sign : Fin n → ℤ)
    (hsign : ∀ i : Fin n,
      sign ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩ = -sign i)
    (v : V) :
    (∑ i : Fin n, if tail i = v then sign i else 0) +
      (∑ i : Fin n, if tail ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩ = v
        then sign i else 0) = 0 := by
  let shift (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩
  let f (i : Fin n) : ℤ := if tail i = v then sign i else 0
  have negated (i : Fin n) :
      (if tail (shift i) = v then sign i else 0) = -f (shift i) := by
    by_cases hv : tail (shift i) = v <;> simp [f, hv, hsign i, shift]
  have hsum :
      (∑ i : Fin n, if tail (shift i) = v then sign i else 0) =
        -(∑ i : Fin n, f i) := by
    calc
      _ = ∑ i : Fin n, -f (shift i) := Finset.sum_congr rfl
        (fun i _ => negated i)
      _ = -(∑ i : Fin n, f (shift i)) := by rw [Finset.sum_neg_distrib]
      _ = -(∑ i : Fin n, f i) := congrArg Neg.neg (sum_succ_mod hn f)
  change (∑ i, f i) + (∑ i, if tail (shift i) = v then sign i else 0) = 0
  rw [hsum]
  omega

theorem coherent_edge_count_nonzero {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 0 < n) (edge : Fin n → α) (sign : Fin n → Bool)
    (coherent : ∀ i j : Fin n, edge i = edge j → sign i = sign j) :
    (∑ i : Fin n, if edge i = edge ⟨0,hn⟩
      then (if sign i then (1 : ℤ) else -1) else 0) ≠ 0 := by
  classical
  let e := edge ⟨0,hn⟩
  let T := (Finset.univ : Finset (Fin n)).filter (fun i => edge i=e)
  have ht : 0 < T.card := by
    apply Finset.card_pos.mpr
    exact ⟨⟨0,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hsign : ∀ i ∈ T, sign i = sign ⟨0,hn⟩ := by
    intro i hi
    exact coherent i ⟨0,hn⟩ (Finset.mem_filter.mp hi).2
  have hsum :
      (∑ i : Fin n, if edge i = e then (if sign i then (1 : ℤ) else -1) else 0) =
        ∑ i ∈ T, (if sign ⟨0,hn⟩ then (1 : ℤ) else -1) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsign i hi]
  rw [hsum]
  have hne : T ≠ ∅ := by intro h; simp [h] at ht
  by_cases hp : sign ⟨0,hn⟩ = true <;> simpa [hp] using hne

theorem balanced_has_both_signs {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ)
    (hz : ∑ x ∈ s, f x = 0)
    (hx : ∃ x ∈ s, f x ≠ 0) :
    (∃ x ∈ s, 0 < f x) ∧ (∃ x ∈ s, f x < 0) := by
  constructor
  · by_contra! h
    have nonpos : ∀ x ∈ s, f x ≤ 0 := h
    obtain ⟨x, hxs, hfx⟩ := hx
    exact hfx ((Finset.sum_eq_zero_iff_of_nonpos nonpos).mp hz x hxs)
  · by_contra! h
    have nonneg : ∀ x ∈ s, 0 ≤ f x := h
    obtain ⟨x, hxs, hfx⟩ := hx
    exact hfx ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hz x hxs)

theorem pair_partner {V : Type*} [DecidableEq V] (e : Finset V) (v : V)
    (hcard : e.card = 2) (hv : v ∈ e) :
    ∃ w : V, w ≠ v ∧ e = {v,w} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b,hab.symm,rfl⟩
  · exact ⟨a,hab,by simp [Finset.pair_comm]⟩

theorem kernel_outgoing {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (f : Finset V → ℚ)
    (balanced : ∀ v : V, (∑ e ∈ E.filter (fun e => v ∈ e), f e) = 0)
    (v : V) (active : ∃ e ∈ E, v ∈ e ∧ f e ≠ 0) (sign : Bool) :
    ∃ e ∈ E, v ∈ e ∧ (if sign then 0 < f e else f e < 0) := by
  let T := E.filter (fun e => v ∈ e)
  have hz : ∑ e ∈ T, f e = 0 := balanced v
  obtain ⟨e,he,hve,hfe⟩ := active
  have hx : ∃ e ∈ T, f e ≠ 0 := ⟨e, Finset.mem_filter.mpr ⟨he,hve⟩,hfe⟩
  obtain ⟨pos,neg⟩ := balanced_has_both_signs T f hz hx
  cases sign
  · obtain ⟨e,he,hneg⟩ := neg
    exact ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,hneg⟩
  · obtain ⟨e,he,hpos⟩ := pos
    exact ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,hpos⟩

theorem kernel_has_alternating_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hcard : ∀ e ∈ E, e.card = 2)
    (f : Finset V → ℚ)
    (balanced : ∀ v : V, (∑ e ∈ E.filter (fun e => v ∈ e), f e) = 0)
    (nonzero : ∃ e ∈ E, f e ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ states : Fin n → V × Bool,
      Function.Injective states ∧ ∃ edges : Fin n → Finset V,
      ∀ i : Fin n,
        edges i ∈ E ∧
        edges i = {(states i).1,
          (states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩).1} ∧
        (if (states i).2 then 0 < f (edges i) else f (edges i) < 0) ∧
        (states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩).2 = !(states i).2 := by
  classical
  let A : Finset (V × Bool) := Finset.univ.filter
    (fun s => ∃ e ∈ E, s.1 ∈ e ∧ f e ≠ 0)
  obtain ⟨e₀, he₀, hf₀⟩ := nonzero
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e₀.card by rw [hcard e₀ he₀]; omega)
  have hA : A.Nonempty := by
    exact ⟨(v,true),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨e₀,he₀,hv,hf₀⟩⟩⟩
  let R (s t : V × Bool) : Prop :=
    ∃ e ∈ E, e = {s.1,t.1} ∧
      (if s.2 then 0 < f e else f e < 0) ∧ t.2 = !s.2
  have hout : ∀ s ∈ A, ∃ t ∈ A, R s t := by
    intro s hs
    obtain ⟨e, he, hve, hsign⟩ :=
      kernel_outgoing E f balanced s.1 (Finset.mem_filter.mp hs).2 s.2
    obtain ⟨w, hne, hpair⟩ := pair_partner e s.1 (hcard e he) hve
    have hw : w ∈ e := by rw [hpair]; simp
    have hfe : f e ≠ 0 := by
      cases h : s.2 <;> simp only [h, ite_true] at hsign
      · exact ne_of_lt hsign
      · exact ne_of_gt hsign
    let t : V × Bool := (w, !s.2)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e,he,hw,hfe⟩⟩,
      ⟨e,he,hpair,hsign,rfl⟩⟩
  obtain ⟨n,hn,states,hinj,_,hsteps⟩ := exists_simple_directed_cycle_on A hA R hout
  let edges (i : Fin n) : Finset V := (hsteps i).choose
  have hedge (i : Fin n) :
      edges i ∈ E ∧ edges i = {(states i).1,
        (states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩).1} ∧
        (if (states i).2 then 0 < f (edges i) else f (edges i) < 0) ∧
        (states ⟨(i.val+1)%n, Nat.mod_lt _ (by have := i.isLt; omega)⟩).2 =
          !(states i).2 := (hsteps i).choose_spec
  exact ⟨n,hn,states,hinj,edges,hedge⟩

theorem grouped_incidence {V : Type*} [DecidableEq V] {n : ℕ}
    (E : Finset (Finset V)) (edges : Fin n → Finset V) (w : Fin n → ℤ)
    (hedges : ∀ i, edges i ∈ E) (v : V) :
    (∑ e ∈ E.filter (fun e => v ∈ e),
      ∑ i : Fin n, if edges i = e then w i else 0) =
        ∑ i : Fin n, if v ∈ edges i then w i else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hv : v ∈ edges i
  · simp [hv,hedges i]
  · simp [hv]

theorem alternating_cycle_balanced {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 0 < n) (E : Finset (Finset V))
    (hcard : ∀ e ∈ E, e.card = 2)
    (states : Fin n → V × Bool) (edges : Fin n → Finset V)
    (he : ∀ i, edges i ∈ E)
    (hpair : ∀ i, edges i = {(states i).1,
      (states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩).1})
    (hflip : ∀ i,
      (states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩).2 = !(states i).2)
    (v : V) :
    (∑ e ∈ E.filter (fun e => v ∈ e),
      ∑ i : Fin n, if edges i = e then (if (states i).2 then (1 : ℤ) else -1) else 0) = 0 := by
  let tail (i : Fin n) : V := (states i).1
  let sign (i : Fin n) : ℤ := if (states i).2 then 1 else -1
  let shift (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩
  have hsign : ∀ i : Fin n, sign (shift i) = -sign i := by
    intro i
    simp only [sign,shift,hflip i]
    cases (states i).2 <;> rfl
  rw [grouped_incidence E edges sign he v]
  have hd (i : Fin n) : tail i ≠ tail (shift i) := by
    have hc := hcard (edges i) (he i)
    rw [hpair i] at hc
    exact Finset.card_pair_eq_two_iff.mp hc
  have hm (i : Fin n) :
      (if v ∈ edges i then sign i else 0) =
      (if tail i = v then sign i else 0) +
        (if tail (shift i) = v then sign i else 0) := by
    rw [hpair i]
    by_cases h₁ : tail i = v <;> by_cases h₂ : tail (shift i) = v
    · exact (hd i (h₁.trans h₂.symm)).elim
    · simp [Finset.mem_insert,Finset.mem_singleton,tail,shift,h₁,h₂]
    · simp [Finset.mem_insert,Finset.mem_singleton,tail,shift,h₁,h₂]
    · have hnot₁ : v ≠ (states i).1 := Ne.symm h₁
      have hnot₂ : v ≠ (states (shift i)).1 := Ne.symm h₂
      simp [Finset.mem_insert, Finset.mem_singleton, tail, shift,
        h₁, h₂, hnot₁, hnot₂]
  calc
    (∑ i : Fin n, if v ∈ edges i then sign i else 0)
      = ∑ i : Fin n, ((if tail i = v then sign i else 0) +
          (if tail (shift i) = v then sign i else 0)) := Finset.sum_congr rfl
        (fun i _ => hm i)
    _ = (∑ i : Fin n, if tail i = v then sign i else 0) +
        (∑ i : Fin n, if tail (shift i) = v then sign i else 0) := by
        rw [Finset.sum_add_distrib]
    _ = 0 := closed_alternating_balance hn tail sign hsign v

theorem positive_steps_le_two {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 0 < n) (states : Fin n → V × Bool) (hinj : Function.Injective states)
    (T : Finset (Fin n)) (v : V)
    (hT : ∀ i ∈ T, states i = (v,true) ∨
      states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩ = (v,false)) :
    T.card ≤ 2 := by
  classical
  let shift (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩
  have hshift : Function.Injective shift := by
    intro i j hij
    apply (finRotate n).injective
    have rot (i : Fin n) : shift i = finRotate n i := by
      rw [finRotate_apply]
      apply Fin.ext
      simp [shift, Fin.add_def]
    simpa only [← rot] using hij
  let P : Finset (Fin n) := Finset.univ.filter (fun i => states i = (v,true))
  let N : Finset (Fin n) := Finset.univ.filter (fun i => states (shift i) = (v,false))
  have hp : P.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    exact hinj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have hn' : N.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    exact hshift (hinj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)))
  have ht : T ⊆ P ∪ N := by
    intro i hi
    rcases hT i hi with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  calc
    T.card ≤ (P ∪ N).card := Finset.card_le_card ht
    _ ≤ P.card+N.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

theorem coherent_signed_max {α : Type*} [DecidableEq α] {n : ℕ}
    (edges : Fin n → α) (sign : Fin n → Bool)
    (coherent : ∀ i j : Fin n, edges i = edges j → sign i = sign j)
    (e : α) :
    max (∑ i : Fin n, if edges i = e then (if sign i then (1 : ℤ) else -1) else 0) 0 =
      ∑ i : Fin n, if edges i = e ∧ sign i then (1 : ℤ) else 0 := by
  classical
  let T := (Finset.univ : Finset (Fin n)).filter (fun i => edges i=e)
  by_cases hT : T.Nonempty
  · obtain ⟨j,hj⟩ := hT
    have hsign (i : Fin n) (hi : i ∈ T) : sign i = sign j :=
      coherent i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have lhs :
        (∑ i : Fin n, if edges i = e then (if sign i then (1 : ℤ) else -1) else 0) =
          ∑ i ∈ T, (if sign j then (1 : ℤ) else -1) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsign i hi]
    have rhs :
        (∑ i : Fin n, if edges i = e ∧ sign i then (1 : ℤ) else 0) =
          ∑ i ∈ T, (if sign j then (1 : ℤ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : edges i = e
      · simp [h, hsign i (Finset.mem_filter.mpr ⟨hi,h⟩)]
      · simp [h]
    rw [lhs,rhs]
    cases sign j <;> simp
  · have he : ∀ i : Fin n, edges i ≠ e := by
      intro i hi
      exact hT ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    simp [he]

theorem signs_coherent {α : Type*} {n : ℕ}
    (f : α → ℚ) (edges : Fin n → α) (sign : Fin n → Bool)
    (hsign : ∀ i, if sign i then 0 < f (edges i) else f (edges i) < 0) :
    ∀ i j : Fin n, edges i = edges j → sign i = sign j := by
  intro i j hij
  cases si : sign i <;> cases sj : sign j <;> try rfl
  all_goals
    have hi := hsign i
    have hj := hsign j
    simp [si] at hi
    simp [sj] at hj
    rw [hij] at hi
    exact (lt_asymm hi hj).elim

theorem alternating_cycle_positive_bound {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 0 < n) (E : Finset (Finset V))
    (states : Fin n → V × Bool) (hinj : Function.Injective states)
    (edges : Fin n → Finset V) (he : ∀ i, edges i ∈ E)
    (hpair : ∀ i, edges i = {(states i).1,
      (states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩).1})
    (hflip : ∀ i,
      (states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩).2 = !(states i).2)
    (hcoh : ∀ i j : Fin n, edges i = edges j → (states i).2 = (states j).2)
    (v : V) :
    (∑ e ∈ E.filter (fun e => v ∈ e),
      max (∑ i : Fin n,
        if edges i = e then (if (states i).2 then (1 : ℤ) else -1) else 0) 0) ≤ 2 := by
  classical
  let T := (Finset.univ : Finset (Fin n)).filter
    (fun i => v ∈ edges i ∧ (states i).2 = true)
  have ht : T.card ≤ 2 := by
    apply positive_steps_le_two hn states hinj T v
    intro i hi
    obtain ⟨hvi,hsi⟩ := (Finset.mem_filter.mp hi).2
    rw [hpair i] at hvi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvi
    rcases hvi with h | h
    · exact Or.inl (Prod.ext h.symm hsi)
    · apply Or.inr
      apply Prod.ext h.symm
      rw [hflip i,hsi]
      rfl
  have hvsum :
      (∑ i : Fin n, if v ∈ edges i then
        (if (states i).2 then (1 : ℤ) else 0) else 0) = T.card := by
    calc
      _ = ∑ i : Fin n, if v ∈ edges i ∧ (states i).2 = true then
          (1 : ℤ) else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hv : v ∈ edges i <;> cases (states i).2 <;> simp [hv]
      _ = ∑ i ∈ T, (1 : ℤ) := by rw [Finset.sum_filter]
      _ = T.card := by simp
  calc
    (∑ e ∈ E.filter (fun e => v ∈ e),
      max (∑ i : Fin n,
        if edges i = e then (if (states i).2 then (1 : ℤ) else -1) else 0) 0)
      = ∑ e ∈ E.filter (fun e => v ∈ e),
          ∑ i : Fin n, if edges i = e then
            (if (states i).2 then (1 : ℤ) else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro e he
            rw [coherent_signed_max edges (fun i => (states i).2) hcoh e]
            apply Finset.sum_congr rfl
            intro i hi
            cases (states i).2 <;> simp
    _ = ∑ i : Fin n, if v ∈ edges i then
          (if (states i).2 then (1 : ℤ) else 0) else 0 :=
        grouped_incidence E edges (fun i => if (states i).2 then 1 else 0) he v
    _ = T.card := hvsum
    _ ≤ 2 := by exact_mod_cast ht

theorem bounded_kernel_from_rational {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hcard : ∀ e ∈ E, e.card = 2)
    (f : Finset V → ℚ)
    (balanced : ∀ v : V, (∑ e ∈ E.filter (fun e => v ∈ e), f e) = 0)
    (nonzero : ∃ e ∈ E, f e ≠ 0) :
    ∃ d : Finset V → ℤ,
      (∃ e ∈ E, d e ≠ 0) ∧
      (∀ e ∉ E, d e = 0) ∧
      (∀ v : V, (∑ e ∈ E.filter (fun e => v ∈ e), d e) = 0) ∧
      ∀ v : V, (∑ e ∈ E.filter (fun e => v ∈ e), max (d e) 0) ≤ 2 := by
  classical
  obtain ⟨n,hn,states,hinj,edges,hs⟩ :=
    kernel_has_alternating_cycle E hcard f balanced nonzero
  let d (e : Finset V) : ℤ :=
    ∑ i : Fin n, if edges i = e then (if (states i).2 then 1 else -1) else 0
  have he (i : Fin n) : edges i ∈ E := (hs i).1
  have hpair (i : Fin n) : edges i = {(states i).1,
      (states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩).1} := (hs i).2.1
  have hsign (i : Fin n) :
      if (states i).2 then 0 < f (edges i) else f (edges i) < 0 := (hs i).2.2.1
  have hflip (i : Fin n) :
      (states ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩).2 = !(states i).2 := (hs i).2.2.2
  have hcoh := signs_coherent f edges (fun i => (states i).2) hsign
  refine ⟨d, ⟨edges ⟨0,hn⟩, he _, ?_⟩, ?_, ?_, ?_⟩
  · exact coherent_edge_count_nonzero hn edges (fun i => (states i).2) hcoh
  · intro e hnot
    simp only [d]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : edges i ≠ e := fun h => hnot (h ▸ he i)
    simp [hne]
  · intro v
    exact alternating_cycle_balanced hn E hcard states edges he hpair hflip v
  · intro v
    exact alternating_cycle_positive_bound hn E states hinj edges he hpair hflip hcoh v

end PEqualNP.Outside.L_meta_60459_aux.FiniteCycle

namespace PEqualNP.Outside.L_meta_60459_aux

open Classical
open scoped BigOperators
noncomputable section

lemma extend_kernel {K : Nat} (U : Finset (Finset (Fin K))) (hU : U ⊆ allPairs)
    (dep : ¬ LinearIndepOn ℚ col (U : Set (Finset (Fin K)))) :
    ∃ δ : Finset (Fin K) → ℤ, (∃ e ∈ U, δ e ≠ 0) ∧ (∀ e ∉ U, δ e = 0) ∧
      (∀ x : Fin K, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), δ e) = 0) ∧
      (∀ x : Fin K, (∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), max (δ e) 0) ≤ 2) := by
  classical
  rw [linearIndepOn_finset_iff] at dep
  push Not at dep
  obtain ⟨f,fb,fn⟩ := dep
  have rat (x : Fin K) : (∑ e ∈ U.filter (fun e => x ∈ e), f e) = 0 := by
    have eq := congrFun fb x
    simpa [col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,Finset.sum_filter] using eq
  obtain ⟨δ,nz,off,bal,mass⟩ := FiniteCycle.bounded_kernel_from_rational U
    (fun e he => (Finset.mem_powersetCard.mp (hU he)).2) f rat fn
  refine ⟨δ,nz,off,?_,?_⟩
  · intro x
    rw [←bal x]
    symm
    apply Finset.sum_subset (Finset.filter_subset_filter _ hU)
    intro e em hnot
    exact off e (fun he => hnot (Finset.mem_filter.mpr ⟨he,(Finset.mem_filter.mp em).2⟩))
  · intro x
    have eq : (∑ e ∈ U.filter (fun e => x ∈ e), max (δ e) 0) =
        ∑ e ∈ (edgesOf (Fin K)).filter (fun e => x ∈ e), max (δ e) 0 := by
      apply Finset.sum_subset (Finset.filter_subset_filter _ hU)
      intro e em hnot
      rw [off e (fun he => hnot (Finset.mem_filter.mpr ⟨he,(Finset.mem_filter.mp em).2⟩)), max_self]
    rw [←eq]
    exact mass x

lemma universal_companions {k P : Nat} (hk : 2 ≤ k)
    (width : 8*((allPairs : Finset (Finset (Fin (2*k+1)))).card-(2*k+1)) ≤ P) :
    ∃ A : Finset (Fin P), A.card = 8*((allPairs : Finset (Finset (Fin (2*k+1)))).card-(2*k+1)) ∧
      ∃ G : Fin P → Finset (Fin (2*k+1)), rowBank A G ∧
        ∀ U : Finset (Finset (Fin (2*k+1))), U ⊆ allPairs →
          ¬ LinearIndepOn ℚ col (U : Set (Finset (Fin (2*k+1)))) → hasCompanion A G U := by
  classical
  let K := 2*k+1
  let a : Fin K := ⟨0,by dsimp [K]; omega⟩
  let b : Fin K := ⟨1,by dsimp [K]; omega⟩
  let c : Fin K := ⟨2,by dsimp [K]; omega⟩
  have hab : a ≠ b := by intro e; cases congrArg Fin.val e
  have hac : a ≠ c := by intro e; cases congrArg Fin.val e
  have hbc : b ≠ c := by intro e; cases congrArg Fin.val e
  have sz : Fintype.card (switchType a b c) = (allPairs : Finset (Finset (Fin K))).card-K := by
    simpa only [switchType,Fintype.card_sum,Fintype.card_coe,Fv,Fe,allPairs] using
      SwitchIndex.switchType_card K a b c hab hac hbc
  have room : 8*Fintype.card (switchType a b c) ≤ P := by rw [sz]; exact width
  let ep := ends a b c
  obtain ⟨A,hA,G,hG,stock⟩ := exists_stock hk room
    (fun i => (ep i).1) (fun i => (ep i).2.1) (fun i => (ep i).2.2.1) (fun i => (ep i).2.2.2)
    (ends_distinct a b c hab hac hbc)
  refine ⟨A,hA.trans (congrArg (fun x => 8*x) sz),G,hG,?_⟩
  intro U hU dep
  obtain ⟨δ,nz,off,bal,mass⟩ := extend_kernel U hU dep
  obtain ⟨F,hF,deg,edges⟩ := stock (coefficients a b c δ)
    (coefficients_bounded a b c δ bal mass)
  have law (e : Finset (Fin K)) (he : e ∈ allPairs) :
      (occ A F e : ℤ) - (occ A G e : ℤ) = δ e :=
    (edges e he).trans (reconstruct_eq a b c hab hac hbc δ bal e he)
  refine ⟨F,hF,deg,?_,?_⟩
  · intro e he
    obtain ⟨hE,hN⟩ := Finset.mem_sdiff.mp he
    exact_mod_cast (sub_eq_zero.mp ((law e hE).trans (off e hN)))
  · obtain ⟨e,he,hne⟩ := nz
    refine ⟨e,he,?_⟩
    intro eq
    apply hne
    exact (law e (hU he)).symm.trans (by simp [eq])

end
end PEqualNP.Outside.L_meta_60459_aux

namespace PEqualNP.Outside.L_meta_60459_aux

open Classical
noncomputable section

lemma rank_price {K : Nat} (Q : Finset (Finset (Fin K))) :
    let U : Finset (Finset (Fin K)) := allPairs \ Q
    U.card + postedBipCount U - K = U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin K))))) := by
  classical
  let U : Finset (Finset (Fin K)) := allPairs \ Q
  change U.card + postedBipCount U - K = U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin K)))))
  have hU (e) (he : e ∈ U) : (e : Finset (Fin K)).card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  rw [col_eq_edgeVec,postedBipCount_eq,Rank.unsigned_rank_formula U hU,Fintype.card_fin]
  have h := Rank.bip_parts_card_le U
  rw [Fintype.card_fin] at h
  omega

end
end PEqualNP.Outside.L_meta_60459_aux

open PEqualNP.Outside.L_meta_60459_aux in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_60459 : ∀ n : Nat,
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
      ∀ k : Nat, 2 ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard 2
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < 2 → score F H = score G H
        let m := E.card-K
        let agrees := fun (F G : Fin P → Finset (Fin K)) (Q : Finset (Finset (Fin K))) =>
          ∀ H ∈ Q, score F H = score G H
        let parts := fun U : Finset (Finset (Fin K)) => Finset.univ.image (fun i : Fin K =>
          Finset.univ.filter (fun j : Fin K => Relation.EqvGen (fun u v : Fin K => {u,v} ∈ U) i j))
        let bip := fun (U : Finset (Finset (Fin K))) (V : Finset (Fin K)) =>
          ∃ S : Finset (Fin K), ∀ i ∈ V, ∀ j ∈ V, {i,j} ∈ U → (i ∈ S ↔ j ∉ S)
        let price := fun Q : Finset (Finset (Fin K)) =>
          let U := E \ Q
          U.card+((parts U).filter (bip U)).card-K
        let pins := fun A (G : Fin P → Finset (Fin K)) Q =>
          ∀ F, bank A F → before F G → agrees F G Q → agrees F G E
        (∀ A G, bank A G → ∀ Q ⊆ E,
          ∃ X ⊆ E \ Q, X.card = price Q ∧ pins A G (Q ∪ X)) ∧
        (8*m ≤ P → ∃ A G, A.card = 8*m ∧ bank A G ∧ ∀ Q ⊆ E, ∀ t : Nat,
          ((∃ X ⊆ E \ Q, X.card ≤ t ∧ pins A G (Q ∪ X)) ↔ price Q ≤ t)) := by
  classical
  intro n
  dsimp only
  intro b row k hk
  constructor
  · intro A G hg Q hQ
    obtain ⟨X,hX,hc,pin⟩ := count_rank_upper hk b row A G hg Q hQ
    have ud : postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q = allPairs \ Q := postedDiff_eq _ _
    have hz : postedUnion Q X = Q ∪ X := postedUnion_eq _ _
    refine ⟨X,?_,?_,?_⟩
    · change X ⊆ postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q
      rwa [ud]
    · change X.card = (postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q).card +
        postedBipCount (postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q) - (2*k+1)
      rw [ud,postedBipCount_eq]
      let U : Finset (Finset (Fin (2*k+1))) := allPairs \ Q
      let B := ((Rank.parts U).filter (Rank.bipPart U)).card
      have hb : B ≤ 2*k+1 := by simpa [B] using (Rank.bip_parts_card_le U)
      have edge2 (e) (he : e ∈ U) : (e : Finset (Fin (2*k+1))).card = 2 :=
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
      have rank : Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin (2*k+1)))))) = 2*k+1-B := by
        rw [col_eq_edgeVec]
        simpa only [Fintype.card_fin] using (Rank.unsigned_rank_formula U edge2)
      change X.card = U.card+B-(2*k+1)
      change X.card = U.card - Module.finrank ℚ (Submodule.span ℚ (col '' (U : Set (Finset (Fin (2*k+1)))))) at hc
      rw [rank] at hc
      omega
    · intro F hF before agrees H hH
      change postedScore b row F H = postedScore b row G H
      simpa only [postedScore_eq] using pin F hF
        (fun W hW => by
          have hs : postedScore b row F W = postedScore b row G W := before W hW
          simpa only [postedScore_eq] using hs)
        (fun W hW => by
          have hw : W ∈ postedUnion Q X := hz.symm ▸ hW
          have hs : postedScore b row F W = postedScore b row G W := agrees W hw
          simpa only [postedScore_eq] using hs) H hH
  · intro width
    obtain ⟨A,hA,G,hG,comp⟩ := universal_companions hk width
    refine ⟨A,G,hA,hG,?_⟩
    intro Q hQ t
    let U : Finset (Finset (Fin (2*k+1))) := allPairs \ Q
    have Uc : postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q = U := postedDiff_eq _ _
    have law := pins_iff_budget hk b row A G hG comp Q hQ t
    change (_ ↔ (postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q).card +
      postedBipCount (postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q) - (2*k+1) ≤ t)
    rw [Uc,rank_price Q]
    refine Iff.trans ?_ law
    apply exists_congr
    intro X
    have uc : postedUnion Q X = Q ∪ X := postedUnion_eq _ _
    change (_ ∧ _ ∧ _) ↔ (X ⊆ U ∧ X.card ≤ t ∧ scorePins b row A G (Q ∪ X))
    refine and_congr ?_ (and_congr_right fun _ => ?_)
    · change X ⊆ postedDiff (allPairs : Finset (Finset (Fin (2*k+1)))) Q ↔ X ⊆ U
      rw [Uc]
    · unfold scorePins
      apply forall_congr'
      intro F
      change (rowBank A F → _ → _ → _) ↔ (rowBank A F → _ → _ → _)
      refine imp_congr_right fun _ => ?_
      change ((∀ H, H.card < 2 → postedScore b row F H = postedScore b row G H) →
        (∀ H ∈ postedUnion Q X, postedScore b row F H = postedScore b row G H) →
        ∀ H ∈ allPairs, postedScore b row F H = postedScore b row G H) ↔ _
      simp only [postedScore_eq,uc]
