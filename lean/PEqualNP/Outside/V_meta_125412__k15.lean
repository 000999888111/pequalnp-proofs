import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125412__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (az : α)
def QbI : ℕ → Finset α → Prop
 | 0, av => az ∈ av
 | k + 1, av => QbI k av ∨
   (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, QbI k (insert z av)) ∨
   (∃ a ∈ av, ∃ z ∈ uop a, QbI k (insert z av))
def QaW : ℕ → Finset α → Finset α → Prop
 | 0, av0, av => av ⊆ av0
 | u + 1, av0, av => QaW u av0 av ∨
   (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, QaW u (insert z av0) av) ∨
   (∃ a ∈ av0, ∃ z ∈ uop a, QaW u (insert z av0) av)
def QiS (A : Finset α) (z : α) : Prop :=
 (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def Qbm (s : Finset α) (z : α) (s' : Finset α) : Prop :=
 ∃ A ag : Finset α, QiS bop uop A z ∧ z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def Qao : List α → Finset α → Prop
 | [], s => s = {az}
 | z :: zs, s => ∃ s', Qbm bop uop s z s' ∧ Qao zs s'
variable {bop uop az}
theorem Qde {k n : ℕ} {av : Finset α} (h : QbI bop uop az k av) (bv : k ≤ n) :
  QbI bop uop az n av := by
 induction bv with
 | refl => exact h
 | step _ ih => exact Or.inl ih
theorem Qbp {k : ℕ} {av1 av2 : Finset α} (h : QbI bop uop az k av1) (a7 : av1 ⊆ av2) :
  QbI bop uop az k av2 := by
 induction k generalizing av1 av2 with
 | zero => exact a7 h
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip a7)
  ·exact Or.inr (Or.inl ⟨a, a7 ha, b, a7 hb, aT, z, hz, ih tail (Finset.insert_subset_insert z a7)⟩)
  ·exact Or.inr (Or.inr ⟨a, a7 ha, z, hz, ih tail (Finset.insert_subset_insert z a7)⟩)
theorem Qbi {u : ℕ} {av0 av1 av2 : Finset α}
  (h : QaW bop uop u av0 av1) (a7 : av2 ⊆ av1) : QaW bop uop u av0 av2 := by
 induction u generalizing av0 with
 | zero => exact a7.trans h
 | succ u ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem QcQ {u m : ℕ} {av0 av : Finset α}
  (hr : QaW bop uop u av0 av) (hb : QbI bop uop az m av) :
  QbI bop uop az (u + m) av0 := by
 induction u generalizing av0 with
 | zero => simpa using Qbp hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a, ha, b, hb', aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb', aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem Qb3 {u : ℕ} {av0 av : Finset α} (h : QaW bop uop u av0 av) :
  QaW bop uop (u + 1) av0 av := Or.inl h
theorem Qcf {u : ℕ} {av0 av : Finset α} (h : QaW bop uop u av0 av)
  {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (aT : a ≠ b) (hz : z ∈ bop a b) :
  QaW bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a, h ha, b, h hb, aT, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qce {u : ℕ} {av0 av : Finset α} (h : QaW bop uop u av0 av)
  {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
  QaW bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qdp {u : ℕ} {av0 s s' : Finset α} {z : α}
  (hr : QaW bop uop u av0 s) (hs : Qbm bop uop s z s') :
  QaW bop uop (u + 1) av0 s' := by
 rcases hs with ⟨A, ag, bA, _, cx, rfl⟩
 have a7 : ag ⊆ s := cx ▸ Finset.subset_union_right
 rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbi (Qcf hr ha hb aT hz) (Finset.insert_subset_insert z a7)
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbi (Qce hr ha hz) (Finset.insert_subset_insert z a7)
theorem QcB {k : ℕ} {av : Finset α} (h : QbI bop uop az k av) :
  ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, Qao bop uop az zs s := by
 induction k generalizing av with
 | zero => exact ⟨[], Nat.le_refl 0, {az}, Finset.singleton_subset_iff.mpr h, rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·obtain ⟨zs, aI, s, hs, bB⟩ := ih skip
   exact ⟨zs, Nat.le_succ_of_le aI, s, hs, bB⟩
  ·obtain ⟨zs, aI, t, ht, bB⟩ := ih tail
   by_cases sub : t ⊆ av
   ·exact ⟨zs, Nat.le_succ_of_le aI, t, sub, bB⟩
   ·have d4 : z ∈ t := by
     by_contra hn; apply sub; intro u hu
     rcases Finset.mem_insert.mp (ht hu) with rfl | ok
     ·exact False.elim (hn hu)
     ·exact ok
    have d5 : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
    let ag := t.erase z
    have d6 : ag ⊆ av := by
     intro u hu; have et := Finset.mem_erase.mp hu
     exact (Finset.mem_insert.mp (ht et.2)).resolve_left et.1
    let s : Finset α := ({a, b} : Finset α) ∪ ag
    have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) d6
    refine ⟨z :: zs, Nat.succ_le_succ aI, s, hs, insert z ag,
     ⟨{a, b}, ag, Or.inl ⟨a, b, aT, rfl, hz⟩, fun hm => d5 (hs hm), rfl, rfl⟩, ?_⟩
    simpa [ag, Finset.insert_erase d4] using bB
  ·obtain ⟨zs, aI, t, ht, bB⟩ := ih tail
   by_cases sub : t ⊆ av
   ·exact ⟨zs, Nat.le_succ_of_le aI, t, sub, bB⟩
   ·have d4 : z ∈ t := by
     by_contra hn; apply sub; intro u hu
     rcases Finset.mem_insert.mp (ht hu) with rfl | ok
     ·exact False.elim (hn hu)
     ·exact ok
    have d5 : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
    let ag := t.erase z
    have d6 : ag ⊆ av := by
     intro u hu; have et := Finset.mem_erase.mp hu
     exact (Finset.mem_insert.mp (ht et.2)).resolve_left et.1
    let s : Finset α := {a} ∪ ag
    have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) d6
    refine ⟨z :: zs, Nat.succ_le_succ aI, s, hs, insert z ag,
     ⟨{a}, ag, Or.inr ⟨a, rfl, hz⟩, fun hm => d5 (hs hm), rfl, rfl⟩, ?_⟩
    simpa [ag, Finset.insert_erase d4] using bB
theorem QbS {zs : List α} {s : Finset α} (h : Qao bop uop az zs s) :
  QbI bop uop az zs.length s := by
 induction zs generalizing s with
 | nil => change s = {az} at h; rw [h]; exact Finset.mem_singleton_self az
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, cx, rfl⟩, bC⟩
  have hb := ih bC
  have a7 : insert z ag ⊆ insert z s := Finset.insert_subset_insert z (cx ▸ Finset.subset_union_right)
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·exact Or.inr (Or.inl ⟨a, cx ▸ Finset.mem_union_left _ (by simp),
    b, cx ▸ Finset.mem_union_left _ (by simp), aT, z, hz, Qbp hb a7⟩)
  ·exact Or.inr (Or.inr ⟨a, cx ▸ Finset.mem_union_left _ (by simp), z, hz, Qbp hb a7⟩)
theorem QaA {zs : List α} {s : Finset α} (h : Qao bop uop az zs s) :
  s.card ≤ zs.length + 1 := by
 induction zs generalizing s with
 | nil => change s = {az} at h; simp [h]
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, aU, rfl, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (Finset.mem_union_right _ hm)
  have ht := ih bC; rw [Finset.card_insert_of_notMem bN] at ht
  have hu := Finset.card_union_le A ag
  rcases bA with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
  ·have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
   simp only [List.length_cons]; omega
  ·simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem QcG (D : α → Prop) (hd : D az)
  (fl : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  (i2 : ∀ a, ∀ z ∈ uop a, D z → D a)
  {zs : List α} {s : Finset α} (h : Qao bop uop az zs s) : ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {az} at h; exact ⟨az, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, rfl, rfl⟩, bC⟩
  obtain ⟨w, hw, hD⟩ := ih bC
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases bA with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
   ·rcases fl a b w hz hD with ha | hb
    ·exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
    ·exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
   ·exact ⟨a, Finset.mem_union_left _ (by simp), i2 a w hz hD⟩
  ·exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem Qbr (D : α → Prop) (hd : D az)
  (fl : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  {zs : List α} {s : Finset α} (h : Qao bop uop az zs s) (hc : s.card = zs.length + 1) :
  ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {az} at h; exact ⟨az, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, aU, rfl, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (Finset.mem_union_right _ hm)
  have ht := QaA bC; rw [Finset.card_insert_of_notMem bN] at ht
  have hu := Finset.card_union_le A ag
  rcases bA with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
  ·have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
   have fm : (insert z ag).card = zs.length + 1 := by
    rw [Finset.card_insert_of_notMem bN]; simp only [List.length_cons] at hc; omega
   obtain ⟨w, hw, hD⟩ := ih bC fm
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·rcases fl a b w hz hD with ha | hb
    ·exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
    ·exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
   ·exact ⟨w, Finset.mem_union_right _ hw, hD⟩
  ·simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (az : ℕ)
def QcH (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
 ∃ A ag : Finset ℕ, QiS bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
  z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def QbX : ℕ → List ℕ → Finset ℕ → Prop
 | _, [], s => s = {az}
 | ls, z :: zs, s => ∃ s', QcH bop uop ls s z s' ∧ QbX z zs s'
variable {bop uop az}
theorem QaG {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : QbX bop uop az ls zs s) :
  Qao bop uop az zs s := by
 induction zs generalizing ls s with
 | nil => exact h
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, hz, hs, bP⟩, bC⟩
  exact ⟨s', ⟨A, ag, bA, hz, hs, bP⟩, ih bC⟩
lemma Qdy {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
  (h1 : Qbm bop uop s0 z1 s1) (h2 : Qbm bop uop s1 z2 s2)
  (fo : ¬ QcH bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0, Qbm bop uop s' z1 s2) ∨
  (z2 < z1 ∧ ∃ sm, Qbm bop uop s0 z2 sm ∧ Qbm bop uop sm z1 s2) := by
 rcases h1 with ⟨A1, r1, cI, d7, hs0, hs1⟩
 rcases h2 with ⟨A2, r2, c7, d8, bd, i3⟩
 have bD : z1 ≠ z2 := fun he => d8 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have eW : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
  fo ⟨A2, r2, c7, hc, d8, bd, i3⟩
 have df : z1 ∉ A2 := fun hm => eW (Or.inr (Or.inl hm))
 have hlt : z2 < z1 := by
  have bv : z2 ≤ z1 := Nat.le_of_not_lt (fun h => eW (Or.inr (Or.inr h)))
  omega
 have fq : z1 ∈ r2 := by
  have hm : z1 ∈ A2 ∪ r2 := bd ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left df
 let Q := r2.erase z1
 have fr : z1 ∉ Q := Finset.notMem_erase z1 r2
 have cJ : r2 = insert z1 Q := (Finset.insert_erase fq).symm
 have e4 : z1 ∉ r1 := fun hm => d7 (hs0 ▸ Finset.mem_union_right _ hm)
 have cy : r1 = A2 ∪ Q := by
  ext x
  have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
   have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, bd, ← cJ]
   rw [this, Finset.union_insert]
  by_cases hx : x = z1
  ·subst hx; simp [e4, df, fr]
  ·simpa [Finset.mem_insert, hx] using hmem
 by_cases hz2_0 : z2 ∈ s0
 ·left
  have e5 : z2 ∉ r1 := fun hm => d8 (hs1 ▸ Finset.mem_insert_of_mem hm)
  have fs : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right e5
  refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, cI, ?_, ?_, ?_⟩
  ·rw [hs0, cy]; exact Finset.union_subset_union_right Finset.subset_union_right
  ·intro hm; exact d7 (hs0 ▸ (Finset.union_subset_union_right (cy ▸ Finset.subset_union_right)) hm)
  ·ext x; simp only [Finset.mem_union, Finset.mem_insert]
   constructor
   ·rintro (h | h)
    ·exact Or.inl h
    ·exact Or.inr (Or.inr h)
   ·rintro (h | rfl | h)
    ·exact Or.inl h
    ·exact Or.inl fs
    ·exact Or.inr h
  ·rw [i3, cJ, Finset.insert_comm]
 ·right
  refine ⟨hlt, insert z2 (A1 ∪ Q),
   ⟨A2, A1 ∪ Q, c7, hz2_0, ?_, rfl⟩,
   ⟨A1, insert z2 Q, cI, ?_, ?_, ?_⟩⟩
  ·rw [hs0, cy]; ext x; simp only [Finset.mem_union]; tauto
  ·intro hm; rcases Finset.mem_insert.mp hm with he | hm'
   ·exact bD he
   ·exact d7 (hs0 ▸ (Finset.union_subset_union_right (cy ▸ Finset.subset_union_right)) hm')
  ·rw [Finset.union_insert]
  ·rw [i3, cJ, Finset.insert_comm]
def Qda : List ℕ → List ℕ → Prop
 | [], [] => False
 | a :: xs, b :: ys => a < b ∨ (a = b ∧ Qda xs ys)
 | _, _ => False
lemma QcI (pfx : List ℕ) {xs ys : List ℕ} (h : Qda xs ys) :
  Qda (pfx ++ xs) (pfx ++ ys) := by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma Qd7 : ∀ (t : ℕ) (P : List ℕ → Prop),
  (∃ xs, xs.length = t ∧ P xs) →
  ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ Qda ys xs := by
 intro t; induction t with
 | zero =>
  intro P ⟨xs, aI, hP⟩
  have hx : xs = [] := List.eq_nil_of_length_eq_zero aI
  subst hx
  exact ⟨[], rfl, hP, fun ys gz _ => by rw [List.eq_nil_of_length_eq_zero gz]; exact id⟩
 | succ t ih =>
  intro P gw
  classical
  have cK : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
   rcases gw with ⟨xs, aI, hP⟩
   cases xs with
   | nil => simp at aI
   | cons a tl => exact ⟨a, tl, Nat.succ.inj aI, hP⟩
  let a0 := Nat.find cK
  have fu : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec cK
  obtain ⟨tl0, e6, g0, e7⟩ := ih (fun tl => P (a0 :: tl)) fu
  refine ⟨a0 :: tl0, by simp [e6], g0, fun ys gz js fv => ?_⟩
  cases ys with
  | nil => simp at gz
  | cons b yt =>
   rcases fv with hlt | ⟨rfl, g6⟩
   ·exact Nat.find_min cK hlt ⟨yt, Nat.succ.inj gz, js⟩
   ·exact e7 yt (Nat.succ.inj gz) js g6
def QaD (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
 | [], s0, s => s = s0
 | z :: zs, s0, s => ∃ sm, Qbm bop uop s0 z sm ∧ QaD bop uop zs sm s
lemma Qc1 {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : QaD bop uop q s1 s2) :
  QaD bop uop (p ++ q) s0 s2 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bB⟩
  exact ⟨sm, hs, ih bB⟩
lemma Qdx {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : Qbm bop uop s1 z s2) :
  QaD bop uop (p ++ [z]) s0 s2 :=
 Qc1 h1 ⟨s2, h2, rfl⟩
lemma Qb7 {p q : List ℕ} {s0 s1 : Finset ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : Qao bop uop az q s1) :
  Qao bop uop az (p ++ q) s0 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bB⟩
  exact ⟨sm, hs, ih bB⟩
lemma QcN {p : List ℕ} {av0 s0 s : Finset ℕ}
  (a7 : s0 ⊆ av0) (h : QaD bop uop p s0 s) :
  QaW bop uop p.length av0 s := by
 have h0 : QaW bop uop 0 av0 s0 := a7
 have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
   QaW bop uop u av0 s1 → QaD bop uop p s1 s2 → QaW bop uop (u + p.length) av0 s2 := by
  intro p; induction p with
  | nil => intro u s1 s2 hr aZ; subst aZ; simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm, i4, bB⟩
   have hr' := Qdp hr i4
   have res := ih (u + 1) sm s2 hr' bB
   simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Qc2 {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
  (bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qao bop uop az zs s)
  (d9 : ∀ ys, ys.length = t → (∃ s' ⊆ av0, Qao bop uop az ys s') → ¬ Qda ys full_zs) :
  ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
   pfx ++ sfx = full_zs →
   full_zs.length = t →
   QaD bop uop pfx s0 s →
   Qao bop uop az sfx s →
   QbX bop uop az (pfx.getLastD 0) sfx s := by
 intro sfx; induction sfx with
 | nil => intro pfx s _ _ _ bB; exact bB
 | cons z2 sfx ih =>
  intro pfx s bI aI cL bB
  rcases bB with ⟨s_next, fw, cM⟩
  have g7 : QcH bop uop (pfx.getLastD 0) s z2 s_next := by
   cases hpeq : pfx.reverse with
   | nil =>
    have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
    subst hp
    rcases fw with ⟨A, ag, bA, hz, hs, bP⟩
    exact ⟨A, ag, bA, Or.inl rfl, hz, hs, bP⟩
   | cons z1 prev_rev =>
    have hp : pfx = prev_rev.reverse ++ [z1] := by
     have := congrArg List.reverse hpeq; simpa using this
    have g8 : pfx.getLastD 0 = z1 := by rw [hp]; simp
    rw [g8]
    by_contra fo
    have cN : ∃ s_prev, QaD bop uop prev_rev.reverse s0 s_prev ∧ Qbm bop uop s_prev z1 s := by
     rw [hp] at cL
     have go : ∀ L s_cur, QaD bop uop (L ++ [z1]) s_cur s →
       ∃ s_prev, QaD bop uop L s_cur s_prev ∧ Qbm bop uop s_prev z1 s := by
      intro L; induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold QaD at hr
       rcases hr with ⟨sm, hs1, eX⟩
       unfold QaD at eX; subst eX
       exact ⟨s_cur, rfl, hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm, Qbm bop uop s_cur u sm ∧ QaD bop uop (us ++ [z1]) sm s at hr
       rcases hr with ⟨sm, hsu, g9⟩
       obtain ⟨s_prev, gA, fx⟩ := ihp sm g9
       exact ⟨s_prev, ⟨sm, hsu, gA⟩, fx⟩
     exact go prev_rev.reverse s0 cL
    obtain ⟨s_prev, dg, fx⟩ := cN
    rcases Qdy fx fw fo with ⟨s', fy, dr⟩ | ⟨hlt, sm, gB, gC⟩
    ·have bw : QaW bop uop prev_rev.reverse.length av0 s' :=
      Qbi (QcN hs0 dg) fy
     have ds : Qao bop uop az (z1 :: sfx) s' := ⟨s_next, dr, cM⟩
     have gD : QbI bop uop az (1 + sfx.length) s' := by
      simpa [Nat.add_comm] using QbS ds
     have cO : QbI bop uop az (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
      QcQ bw gD
     obtain ⟨zs', ij, s_w, i5, gE⟩ := QcB cO
     have gF : zs'.length < t := by
      rw [← bI, hp] at aI; simp only [List.length_append, List.length_cons, List.length_nil] at aI; omega
     exact bZ zs' gF s_w i5 gE
    ·let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
     have fz : Qao bop uop az ys s0 :=
      Qb7 dg ⟨sm, gB, ⟨s_next, gC, cM⟩⟩
     have e8 : ys.length = t := by
      rw [← bI, hp] at aI; simp only [ys, List.length_append, List.length_cons, List.length_nil] at aI ⊢; omega
     have fv : Qda ys full_zs := by
      have aZ : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← bI, hp]; simp
      rw [aZ]; exact QcI prev_rev.reverse (Or.inl hlt)
     exact d9 ys e8 ⟨s0, hs0, fz⟩ fv
  have e9 : QaD bop uop (pfx ++ [z2]) s0 s_next := Qdx cL fw
  have bQ : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using bI
  have fA : (pfx ++ [z2]).getLastD 0 = z2 := by simp
  have b7 := ih (pfx ++ [z2]) s_next bQ aI e9 cM
  rw [fA] at b7
  exact ⟨s_next, g7, b7⟩
theorem Qd6 {k : ℕ} {av0 : Finset ℕ} (h : QbI bop uop az k av0) :
  ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, QbX bop uop az 0 zs s := by
 classical
 obtain ⟨zs0, i6, s0, hs0, gG⟩ := QcB h
 have gw : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qao bop uop az zs s :=
  ⟨zs0.length, zs0, rfl, s0, hs0, gG⟩
 let t := Nat.find gw
 have gH : t ≤ k := le_trans (Nat.find_min' gw ⟨zs0, rfl, s0, hs0, gG⟩) i6
 have eA : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qao bop uop az zs s := Nat.find_spec gw
 have bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qao bop uop az zs s := by
  intro zs hlt s hs bB
  exact Nat.find_min gw hlt ⟨zs, rfl, s, hs, bB⟩
 obtain ⟨zs, dh, ⟨s, hs, bB⟩, dA⟩ :=
  Qd7 t (fun xs => ∃ s ⊆ av0, Qao bop uop az xs s) eA
 refine ⟨zs, dh ▸ gH, s, hs, ?_⟩
 have aO := Qc2 hs bZ dA zs [] s rfl dh rfl bB
 simpa using aO
end Por
section Lists
theorem Qam {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
  (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
 rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem Qaa {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
  (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
  (L.drop s).all f = true := by
 have ik : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s), List.all_append, h1, ik]; rfl
theorem QiR {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem QfX {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem Qbc {α : Type} {f : α → ℕ} {az : ℕ} {ws : List α}
  (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {az}) :
  ∃ a, ws = [a] ∧ f a = az := by
 have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
  cases ws with
  | nil => exact ⟨w, rfl, by simpa using hs⟩
  | cons => simp at hc
lemma QeA {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (aT : a ≠ b) :
  ∃ l0 l1 ah, ws = l0 ++ (a :: (l1 ++ (b :: ah))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: ah))) := by
 induction ws with
 | nil => simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  ·rcases hb with rfl | hb'
   ·exact absurd rfl aT
   ·obtain ⟨l1, ah, rfl⟩ := List.append_of_mem hb'
    exact ⟨[], l1, ah, Or.inl rfl⟩
  ·rcases hb with rfl | hb'
   ·obtain ⟨l1, ah, rfl⟩ := List.append_of_mem ha'
    exact ⟨[], l1, ah, Or.inr rfl⟩
   ·obtain ⟨l0, l1, ah, h | h⟩ := ih ha' hb'
    ·exact ⟨x :: l0, l1, ah, Or.inl (by simp [h])⟩
    ·exact ⟨x :: l0, l1, ah, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma Qa8 (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma QaP (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma Qea (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
  (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
 cases c <;> rfl
def Qad (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma Qct (x l : ℕ) : Qad x l = (x / 64 ^ l) % 64 := by
 unfold Qad
 have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
 have dB : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, dB]
lemma Qay (x : ℕ) : Qad x 0 = x % 64 := by rw [Qct]; simp
lemma Qaz (x l : ℕ) : Qad x (l + 1) = Qad (x / 64) l := by
 rw [Qct, Qct, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma Qa6 (x y l : ℕ) : Qad (x &&& y) l = Qad x l &&& Qad y l := by
 unfold Qad
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbO (x y l : ℕ) : Qad (x ||| y) l = Qad x l ||| Qad y l := by
 unfold Qad
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbT : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qad x l + Qad y l < 64) →
  x + y < 64 ^ L ∧ ∀ l < L, Qad (x + y) l = Qad x l + Qad y l := by
 intro L; induction L with
 | zero =>
  intro x y hx hy _
  have ev : x = 0 := by simp at hx; omega
  have i7 : y = 0 := by simp at hy; omega
  subst ev i7; exact ⟨by decide, fun l hl => by omega⟩
 | succ L ih =>
  intro x y hx hy gI
  have gx : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have il : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
  have h0 : x % 64 + y % 64 < 64 := by simpa [Qay] using gI 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qad (x / 64) l + Qad (y / 64) l < 64 := fun l hl => by
   simpa [Qaz] using gI (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gx il di
  have dC : (x + y) / 64 = x / 64 + y / 64 := by omega
  have fB : (x + y) % 64 = x % 64 + y % 64 := by omega
  refine ⟨?_, fun l hl => ?_⟩
  ·have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
   omega
  ·cases l with
   | zero => rw [Qay, Qay, Qay, fB]
   | succ l => rw [Qaz, Qaz, Qaz, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
lemma Qak : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qad y l ≤ Qad x l) →
  x - y < 64 ^ L ∧ ∀ l < L, Qad (x - y) l = Qad x l - Qad y l := by
 intro L; induction L with
 | zero =>
  intro x y hx hy _
  have ev : x = 0 := by simp at hx; omega
  have i7 : y = 0 := by simp at hy; omega
  subst ev i7; exact ⟨by decide, fun l hl => by omega⟩
 | succ L ih =>
  intro x y hx hy bv
  have gx : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have il : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
  have h0 : y % 64 ≤ x % 64 := by simpa [Qay] using bv 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qad (y / 64) l ≤ Qad (x / 64) l := fun l hl => by
   simpa [Qaz] using bv (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gx il di
  have im : y / 64 ≤ x / 64 := by
   by_contra hlt
   have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
   have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, Qad b l ≤ Qad a l) → b ≤ a := by
    intro k; induction k with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ k ihk =>
     intro a b ha hb h
     have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
     have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
     have hhd : b % 64 ≤ a % 64 := by simpa [Qay] using h 0 (Nat.zero_lt_succ k)
     have bC := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [Qaz] using h (l + 1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x / 64) (y / 64) gx il di) (Nat.not_le_of_gt hgt)
  have dC : (x - y) / 64 = x / 64 - y / 64 := by omega
  have fB : (x - y) % 64 = x % 64 - y % 64 := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
  cases l with
  | zero => rw [Qay, Qay, Qay, fB]
  | succ l => rw [Qaz, Qaz, Qaz, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
def Qaq : ℕ → ℕ
 | 0 => 0
 | L + 1 => 32 + 64 * Qaq L
def QaN (K : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (_, lb) :: ag => (32 + K - lb) + 64 * QaN K ag
lemma QaR : ∀ (L x : ℕ), x < 64 ^ L →
  (x &&& Qaq L = Qaq L ↔ ∀ l < L, 32 ≤ Qad x l) := by
 intro L; induction L with
 | zero =>
  intro x hx
  have ev : x = 0 := by simp at hx; omega
  subst ev; simp [Qaq]
 | succ L ih =>
  intro x hx
  have gx : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have cN : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
   intro a b
   constructor
   ·intro h; constructor
    ·apply Nat.eq_of_testBit_eq; intro r
     have dB : (64 : ℕ) = 2 ^ 6 := by decide
     rw [Nat.testBit_land, dB, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
     by_cases hr : r < 6
     ·simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
     ·simp [hr]
    ·apply Nat.eq_of_testBit_eq; intro r
     have dB : (64 : ℕ) = 2 ^ 6 := by decide
     rw [Nat.testBit_land, dB, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
   ·rintro ⟨hlo, hhi⟩
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 6
    ·have dB : (64 : ℕ) = 2 ^ 6 := by decide
     have h1 := congrArg (fun n => n.testBit r) hlo
     rw [Nat.testBit_land, dB, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
     simp only [hr, decide_true, Bool.true_and] at h1
     rw [Nat.testBit_land]; exact h1
    ·have dB : (64 : ℕ) = 2 ^ 6 := by decide
     have hr' : r = (r - 6) + 6 := by omega
     have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
     rw [Nat.testBit_land, dB, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
     rw [hr', Nat.testBit_land]; exact h1
  rw [cN]
  unfold Qaq
  have hm : (32 + 64 * Qaq L) % 64 = 32 := by omega
  have hd : (32 + 64 * Qaq L) / 64 = Qaq L := by omega
  rw [hm, hd, ih (x / 64) gx]
  have fC : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
  rw [fC (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  ·rintro ⟨h0, bC⟩ l hl
   cases l with
   | zero => rw [Qay]; exact h0
   | succ l => rw [Qaz]; exact bC l (Nat.lt_of_succ_lt_succ hl)
  ·intro h; exact ⟨by simpa [Qay] using h 0 (Nat.zero_lt_succ L),
    fun l hl => by simpa [Qaz] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma Qc7 (K : ℕ) (lanes : List (ℕ × ℕ))
  (hK : K ≤ 30) (jt : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
  QaN K lanes < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qad (QaN K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
 induction lanes with
 | nil => exact ⟨by simp [QaN], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  have hp := jt p (by simp)
  obtain ⟨hlt, c8⟩ := ih (fun q hq => jt q (List.mem_cons_of_mem _ hq))
  have hval : 32 + K - p.2 < 64 := by omega
  unfold QaN
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
  ·cases l with
   | zero => rw [Qay]; simp only [List.getD_cons_zero]; omega
   | succ l =>
    rw [Qaz]
    have dC : ((32 + K - p.2) + 64 * QaN K ag) / 64 = QaN K ag := by omega
    rw [dC]; simpa [List.getD_cons_succ] using c8 l (Nat.lt_of_succ_lt_succ hl)
lemma QaU {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Qew {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma QdT {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma Qey {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
  (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
  (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qdq {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma QdS {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma Qex {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u ||| x) ||| (v &&& y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma QeQ {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u &&& x) ||| (v ||| y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qa7 {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
 have dB : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [dB] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def Qaw (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma QeO (M a b : ℕ) : bopM M a b = bopM M b a := by
 simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma Qax (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QaI (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QbA {M M' : ℕ} (a7 : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) a7
 simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma Qa5 {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) h
 simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma Qb2 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
  (ha : Qaw M' av (a &&& M')) (hb : Qaw M' av (b &&& M'))
  (hz : z ∈ bopM M a b) :
  Qaw M' av (z &&& M') ∨
  (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 by_cases h0 : z &&& M' = 0
 ·exact Or.inl (Or.inl h0)
 ·by_cases h1 : z &&& M' = M'
  ·exact Or.inl (Or.inr (Or.inl h1))
  ·rcases hz.1 with rfl | rfl
   ·rw [Qax] at h0 h1 ⊢
    rcases ha with fu | ha1 | ham
    ·simp [fu] at h0
    ·left; rw [ha1, Nat.and_comm, Qax]; simpa [Nat.and_self] using hb
    ·rcases hb with i9 | hb1 | hbm
     ·simp [i9] at h0
     ·left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
   ·rw [QaI] at h0 h1 ⊢
    rcases ha with fu | ha1 | ham
    ·left; rw [fu, Nat.zero_or]; exact hb
    ·rw [ha1, Nat.or_comm, Qa5 (by rw [Nat.and_assoc, Nat.and_self])] at h1
     exact absurd rfl h1
    ·rcases hb with i9 | hb1 | hbm
     ·left; rw [i9, Nat.or_zero]; exact Or.inr (Or.inr ham)
     ·rw [hb1, Qa5 (by rw [Nat.and_assoc, Nat.and_self])] at h1
      exact absurd rfl h1
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma Qb1 {M M' : ℕ} (a7 : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
  (ha : Qaw M' av (a &&& M')) (hz : z ∈ uopM M a) :
  Qaw M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 rw [QbA a7]
 rcases ha with fu | ha1 | ham
 ·left; right; left; simp [fu]
 ·left; left; simp [ha1]
 ·by_cases h0 : M' ^^^ (a &&& M') = 0
  ·exact Or.inl (Or.inl h0)
  ·by_cases h1 : M' ^^^ (a &&& M') = M'
   ·exact Or.inl (Or.inr (Or.inl h1))
   ·exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def Qai (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma QaH (M' w : ℕ) : Qai M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
 unfold Qai; simp
theorem Qcn {M M' ac : ℕ} (a7 : M' &&& M = M')
  (dj : ac &&& M' ≠ 0) (dk : ac &&& M' ≠ M') :
  ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
   Qao (bopM M) (uopM M) ac zs s →
   (∀ w ∈ s, Qaw M' av (w &&& M')) →
   ∃ m, m + (s.filter (fun w => Qai M' w = true)).card ≤ zs.length ∧
    QbI (bopM M') (uopM M') (ac &&& M') m av := by
 intro zs; induction zs with
 | nil =>
  intro s av bB ax
  change s = {ac} at bB; subst bB
  have hnf : Qai M' ac = false := by
   cases h : Qai M' ac
   ·rfl
   ·rcases (QaH M' ac).mp h with h0 | h1
    ·exact absurd h0 dj
    ·exact absurd h1 dk
  have bO : ({ac} : Finset ℕ).filter (fun w => Qai M' w = true) = ∅ := by
   ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
   rintro rfl; simp [hnf]
  refine ⟨0, by simp [bO], ?_⟩
  rcases ax ac (Finset.mem_singleton_self _) with h0 | h1 | hm
  ·exact absurd h0 dj
  ·exact absurd h1 dk
  ·exact hm
 | cons z zs ih =>
  intro s av bB ax
  rcases bB with ⟨s', ⟨A, ag, bA, aU, hs, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have aQ : ∀ w ∈ ag, Qaw M' av (w &&& M') := fun w hw =>
   ax w (hs ▸ Finset.mem_union_right _ hw)
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have bF : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have cP : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ca := ax a bF
   have cQ := ax b cP
   have b8 : (s.filter (fun w => Qai M' w = true)).card ≤
     (ag.filter (fun w => Qai M' w = true)).card +
     (if Qai M' a = true then 1 else 0) + (if Qai M' b = true then 1 else 0) := by
    rw [hs, Finset.filter_union]
    have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => Qai M' w = true))
     (ag.filter (fun w => Qai M' w = true))
    have aV : (({a, b} : Finset ℕ).filter (fun w => Qai M' w = true)).card ≤
      (if Qai M' a = true then 1 else 0) + (if Qai M' b = true then 1 else 0) := by
     rw [Finset.filter_insert, Finset.filter_singleton]
     split_ifs
     ·exact le_trans (Finset.card_insert_le _ _) (by simp)
     ·simp
     ·simp
     ·simp
    omega
   have be : ((insert z ag).filter (fun w => Qai M' w = true)).card =
     (ag.filter (fun w => Qai M' w = true)).card + (if Qai M' z = true then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => bN (Finset.mem_filter.mp hm).1)]
    ·simp
   have cR : Qai M' a = true → Qai M' b = true → Qai M' z = true := by
    intro cS hfb
    rw [QaH] at cS hfb ⊢
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    ·rw [Qax]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
    ·rw [QaI]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
   by_cases dD : Qai M' a = true ∨ Qai M' b = true ∨ Qai M' z = true
   ·have aS : Qaw M' av (z &&& M') := by
     rcases dD with cS | hfb | hfz
     ·rcases (QaH M' a).mp cS with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaI, h0, Nat.zero_or]; exact cQ
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact cQ
       ·rw [QaI, h1, Nat.or_comm, Qa5 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaH M' b).mp hfb with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaI, h0, Nat.or_zero]; exact ca
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ca
       ·rw [QaI, h1, Qa5 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaH M' z).mp hfz with h0 | h1
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    refine ⟨m', ?_, hb'⟩
    simp only [List.length_cons]
    cases cS : Qai M' a <;> cases hfb : Qai M' b
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b8 be; omega
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b8 be; omega
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b8 be; omega
    ·have hfz := cR cS hfb
     simp only [cS, hfb, hfz, ↓reduceIte] at b8 be; omega
   ·push Not at dD
    obtain ⟨cS, hfb, hfz⟩ := dD
    have iA : Qai M' a = false := Bool.eq_false_iff.mpr cS
    have iB : Qai M' b = false := Bool.eq_false_iff.mpr hfb
    have iC : Qai M' z = false := Bool.eq_false_iff.mpr hfz
    simp only [iA, iB, iC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at b8 be
    rcases Qb2 av ca cQ hz with aS | ⟨a', ha', b', hb', dE, cH⟩
    ·have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
     obtain ⟨m', hm', fD⟩ := ih (insert z ag) av bC aL
     exact ⟨m', by simp only [List.length_cons]; omega, fD⟩
    ·have aL : ∀ w ∈ insert z ag, Qaw M' (insert (z &&& M') av) (w &&& M') := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      ·rcases aQ w hw' with h0 | h1 | hm
       ·exact Or.inl h0
       ·exact Or.inr (Or.inl h1)
       ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     obtain ⟨m', hm', fD⟩ := ih (insert z ag) (insert (z &&& M') av) bC aL
     exact ⟨m' + 1, by simp only [List.length_cons]; omega,
      Or.inr (Or.inl ⟨a', ha', b', hb', dE, z &&& M', cH, fD⟩)⟩
  ·have bF : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ca := ax a bF
   have bJ : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
   have c9 : Qai M' z = Qai M' a := by
    rw [bJ, Bool.eq_iff_iff, QaH, QaH, QbA a7]
    constructor
    ·rintro (h0 | h1)
     ·right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
     ·left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
    ·rintro (h0 | h1)
     ·right; simp [h0]
     ·left; simp [h1]
   have b8 : (s.filter (fun w => Qai M' w = true)).card ≤
     (ag.filter (fun w => Qai M' w = true)).card + (if Qai M' a = true then 1 else 0) := by
    rw [hs, Finset.filter_union, Finset.filter_singleton]
    have hu := Finset.card_union_le (if Qai M' a = true then {a} else ∅)
     (ag.filter (fun w => Qai M' w = true))
    split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
   have be : ((insert z ag).filter (fun w => Qai M' w = true)).card =
     (ag.filter (fun w => Qai M' w = true)).card + (if Qai M' a = true then 1 else 0) := by
    rw [Finset.filter_insert, c9]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => bN (Finset.mem_filter.mp hm).1)]
    ·simp
   by_cases cS : Qai M' a = true
   ·have aS : Qaw M' av (z &&& M') := by
     rcases (QaH M' z).mp (c9 ▸ cS) with h0 | h1
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
   ·rcases Qb1 a7 av ca hz with aS | ⟨a', ha', cH⟩
    ·have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
     obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
     exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
    ·have aL : ∀ w ∈ insert z ag, Qaw M' (insert (z &&& M') av) (w &&& M') := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      ·rcases aQ w hw' with h0 | h1 | hm
       ·exact Or.inl h0
       ·exact Or.inr (Or.inl h1)
       ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     obtain ⟨m', hm', hb'⟩ := ih (insert z ag) (insert (z &&& M') av) bC aL
     exact ⟨m' + 1, by simp only [List.length_cons]; omega,
      Or.inr (Or.inr ⟨a', ha', z &&& M', cH, hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
 | [] => 0
 | b :: l => b.toNat + 2 * enc l
theorem QcC (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
 induction l generalizing i with
 | nil => simp [enc]
 | cons b l ih =>
  cases i with
  | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
   congr 1; simp only [enc]; cases b
   ·simp
   ·simp; omega
def loOf (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (ad.map fun pq => w.testBit pq.1)
def hiOf (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (ad.map fun pq => w.testBit pq.2)
lemma QcY {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
  (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < l.length
 ·simp [h]
 ·simp [h]
lemma Qas (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (loOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].1 else false := by
 rw [loOf, QcC, QcY]
lemma Qat (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (hiOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].2 else false := by
 rw [hiOf, QcC, QcY]
lemma QiF (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a &&& b) = loOf ad a &&& loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qas, Qas, Qas]
 split_ifs <;> simp
lemma Qj0 (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a ||| b) = loOf ad a ||| loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qas, Qas, Qas]
 split_ifs <;> simp
lemma QiJ (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a &&& b) = hiOf ad a &&& hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qat, Qat, Qat]
 split_ifs <;> simp
lemma Qj1 (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a ||| b) = hiOf ad a ||| hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qat, Qat, Qat]
 split_ifs <;> simp
lemma QiE {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.1 = true) (a : ℕ) :
  loOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ loOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qas, Qas]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
lemma QiI {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.2 = true) (a : ℕ) :
  hiOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ hiOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qat, Qat]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
def QaF (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 (ak.filter fun b => M.testBit b && ac.testBit b).flatMap fun p =>
  (ak.filter fun b => M.testBit b && !ac.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
 | [], _ => []
 | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def ixm (n : ℕ) : ℕ := bif Nat.beq (n % 37) 0 then 41 else 37
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * ixm h.length) % h.length) 0
def QbW (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def QaO (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 QbW (QaF M ac ak) ++ QaF M ac ak
lemma QfQ (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
 | [], s, h => by simp [hdL] at h
 | x :: l, s, h => by
  simp only [hdL, List.length_cons] at h ⊢
  cases hx : hdP x
  ·rw [hx] at h; have := QfQ r l (s + 1) h; omega
  ·rw [hx] at h
   rcases List.mem_cons.mp h with rfl | h
   ·omega
   ·have := QfQ r l (s + 1) h; omega
lemma QfP {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
 unfold ixH at h
 split_ifs at h with hl
 ·simp at h
 ·obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  by_cases hb : t * ixm (hdL P 0).length % (hdL P 0).length < (hdL P 0).length
  ·rw [List.getD_eq_getElem _ _ hb]
   have := QfQ _ P 0 (List.getElem_mem hb); omega
  ·rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma QeH (P : List (ℕ × ℕ)) : (QbW P).length = if P.length ≤ 64 then 0 else 64 := by
 unfold QbW ixH; split_ifs <;> simp
lemma QfM {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ QbW P) : x ∈ P := by
 unfold QbW at h
 obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
 rw [List.getD_eq_getElem _ _ (QfP hr)]
 exact List.getElem_mem _
lemma QcA (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaF M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fE
 simp only [QaF, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at fE
 rcases fE with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
 exact ⟨hMp, htp, hMq, htq⟩
lemma Qeg (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaO M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fE
 rcases List.mem_append.mp fE with h | h
 ·exact QcA M ac ak pq (QfM h)
 ·exact QcA M ac ak pq h
end Encoding
structure W where
 tt : ℕ
 lo : ℕ
 hi : ℕ
 s0 : ℕ
 s1 : ℕ
 a : ℕ
 b : ℕ
 c : ℕ
 deriving DecidableEq
structure St where
 ls : ℕ
 pz : ℕ
 ws : List W
 deriving DecidableEq
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
 Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
 Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem Qcz (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem QaZ {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem QbF (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def Qc5 (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def QdK (ls a s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Qf8 (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : Qc5 ls a b s = true := by
 unfold Qc5; simp only [brec]
 rcases h with rfl | h | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·subst h; simp [Nat.beq_eq]
 ·have iD : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
theorem QfF (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : QdK ls a s = true := by
 unfold QdK; simp only [brec]
 rcases h with rfl | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·have iD : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def Qau (d : Bool) (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem Qb4 (d : Bool) : Qau d [] = 0 := rfl
theorem Qa2 (d : Bool) (w : W) (ws : List W) : Qau d (w :: ws) = (wsep d w) ||| Qau d ws := rfl
theorem Qdh (d : Bool) (l1 l2 : List W) : Qau d (l1 ++ l2) = Qau d l1 ||| Qau d l2 := by
 induction l1 with
 | nil => simp [Qb4]
 | cons x xs ih => simp [Qa2, ih, Nat.or_assoc]
theorem QbG (d : Bool) (ws : List W) (r : ℕ) :
  (Qau d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
 induction ws with
 | nil => simp [Qb4]
 | cons w ws ih => simp [Qa2, ih]
def QbL (aj : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) aj)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (Qau true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) aj))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) aj)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) aj))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) aj))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) aj))))
    ws
def Qcw (aj : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) (QbL aj ws 0 0) true (Nat.beq (Qau false ws) aj)
def memW (z : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
  ws
theorem QjZ (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
  change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
  rw [brec, ih, List.map_cons, List.contains_cons]
  have hq : Nat.beq z x.tt = (z == x.tt) := rfl
  rw [hq]; cases z == x.tt <;> simp
def Qbd (ai z : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
   false (Nat.beq z ai))
  false (Nat.beq z 0)
theorem QcX {ai z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ ai) (hm : z ∉ ws.map W.tt) :
  Qbd ai z ws = true := by
 unfold Qbd; simp only [brec, QjZ]
 have b0 : Nat.beq z 0 = false := by
  cases h : Nat.beq z 0
  ·rfl
  ·exact absurd (Nat.beq_eq.mp h) h0
 have b1 : Nat.beq z ai = false := by
  cases h : Nat.beq z ai
  ·rfl
  ·exact absurd (Nat.beq_eq.mp h) h1
 have bm : (ws.map W.tt).contains z = false := by
  cases h : (ws.map W.tt).contains z
  ·rfl
  ·exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
  (fun x _ ih acc => ih (x :: acc)) xs acc
theorem QeU (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def Qco (ac : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt ac) (fun _ _ _ => false) t) ws
theorem Qed (ac : ℕ) (ws : List W) : Qco ac ws = (ws.map W.tt == [ac]) := by
 cases ws with
 | nil => rfl
 | cons a t =>
  cases t with
  | nil => simp [Qco]; rfl
  | cons _ _ => simp [Qco]
def QbM (ac aw : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool)
   (orB (Nat.beq a.tt ac) (Nat.beq a.tt aw))
   (fun b t2 _ => List.rec (motive := fun _ => Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) ac) (Nat.beq (Nat.lor a.tt b.tt) ac))
    (fun _ _ _ => false) t2)
   t)
  ws
def QcF (ai ac aw : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt ac) (Nat.beq a.tt aw))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt ac)
           (orB (Nat.beq b.tt ac)
           (orB (Nat.beq ab ac)
           (orB (Nat.beq aob ac)
           (orB (Nat.beq ab aw)
           (orB (Nat.beq aob aw)
             (st (Nat.xor ai a.tt) fun na =>
              st (Nat.xor ai b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) ac)
                (orB (Nat.beq (Nat.lor na b.tt) ac)
                (orB (Nat.beq (Nat.land a.tt nb) ac)
                     (Nat.beq (Nat.lor a.tt nb) ac))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt ac)
             (orB (Nat.beq b.tt ac)
             (orB (Nat.beq c.tt ac)
             (orB (Nat.beq (Nat.land ab c.tt) ac)
             (orB (Nat.beq (Nat.lor aob c.tt) ac)
             (orB (Nat.beq (Nat.lor ab c.tt) ac)
             (orB (Nat.beq (Nat.land aob c.tt) ac)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) ac)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) ac)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) ac)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) ac)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem QdP (ws : List W) : lenW ws = ws.length := by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def Qcp (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Qcw aj c)) chkS)
  (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (Qau false c) aj))
  chkT
def Qf0 (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (a b : W) (sa sb : ℕ) (pre mid ah : List W) (tt pz0 : ℕ) (z : W) (aF : ℕ) : Bool :=
  revK mid ah fun m => revK pre m fun r =>
   orB
    (Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
      (Qcp aj false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) next tt pz0 (z :: r))
      (Nat.beq aF aj))
     (Nat.ble (Nat.sub sz 1) ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qcp aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pza (z :: a :: r))
        (Nat.beq (Nat.lor aF sa) aj))
       (Nat.beq (Nat.land pza af) af))
     (Nat.ble sz ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qcp aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pzb (z :: b :: r))
        (Nat.beq (Nat.lor aF sb) aj))
       (Nat.beq (Nat.land pzb af) af))
     (Nat.ble sz ae))
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive := fun _ => Bool) false
       (Qcp aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pzab (z :: a :: b :: r))
       (Nat.beq (Nat.land pzab af) af))
     (Nat.ble (Nat.succ sz) ae))))
def Qfx (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) ap) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) ap) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor ao (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun aF =>
    Qf0 aj af d ae sz next a b sa sb pre mid ah tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ aF)
def Qfw (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt : ℕ) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) ap) fun x =>
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) ap) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (Qfx aj af d ae sz next a b sa sb ao pre mid ah ap tt x y zc pz0)
    (Qbd ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def bOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) ap) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (Qfw ai aj af d ae sz pz next ws a b sa sb ao pre mid ah ap tt)
   (Qc5 ls a.tt b.tt tt)

def QdJ (ls a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) true
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) (Nat.beq ls 0) true (Nat.beq a ls)) true (Nat.beq b ls))
  (Nat.ble (Nat.lor a b) ls)

def Qfd (aj af ae sz : ℕ) (a b : W) (sa sb pz0 aF : ℕ) : Bool :=
 orB (Nat.beq (Nat.lor aF sa) aj) (orB (Nat.beq (Nat.lor aF sb) aj) (orB (Nat.beq aF aj)
  (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) af) af)
   (Nat.ble (Nat.succ sz) ae))))
theorem QdU {aj af : ℕ} {d : Bool} {ae sz : ℕ} {next : ℕ → ℕ → List W → Bool}
  {a b : W} {sa sb : ℕ} {pre mid ah : List W} {tt pz0 : ℕ} {z : W} {aF : ℕ}
  (h : Qfd aj af ae sz a b sa sb pz0 aF = false) :
  Qf0 aj af d ae sz next a b sa sb pre mid ah tt pz0 z aF = false := by
 unfold Qfd at h
 simp only [QbF, brec, Bool.or_eq_false_iff] at h
 obtain ⟨h1, h2, h3, h4⟩ := h
 unfold Qf0
 simp only [Qcz, brec, QeU, QbF, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_or]
 cases h5 : Nat.ble (Nat.succ sz) ae
 ·rfl
 ·rw [h5] at h4; simp only [↓reduceIte] at h4; rw [h4]; rfl

def preA (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfd aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b)))
    (Nat.lor (Nat.lor ao (Qau d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af))
  (Qc5 ls a.tt b.tt (Nat.land a.tt b.tt))

def preO (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfd aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b)))
    (Nat.lor (Nat.lor ao (Qau d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af))
  (Qc5 ls a.tt b.tt (Nat.lor a.tt b.tt))
theorem Qff {p g f k q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = false)
  (hk : q = false → k = false) :
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false k f) g) p) = false := by
 cases p
 ·rfl
 ·cases g
  ·rfl
  ·cases f
   ·rfl
   ·exact hk h

def bNew (ai aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (tt lo hi x y pz : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Qf0 aj af d ae sz next a b sa sb pre mid ah tt (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor x y))
   ⟨tt, lo, hi, Nat.land lo (Nat.xor lo hi), Nat.xor lo hi, x, y, Nat.lor x y⟩
   (Nat.lor (Nat.lor ao (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) (Nat.land lo (Nat.xor lo hi)) (Nat.xor lo hi) d)))
  (Qbd ai tt ws)
theorem QeE {p g x q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = true) :
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false x g) p) = x := by
 cases p
 ·exact Bool.noConfusion h
 ·cases g
  ·exact Bool.noConfusion h
  ·rfl
theorem Qi8 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah false := by
 cases h : preA aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preA at h
  unfold bOne Qfw Qfx
  simp only [Qcz]
  exact (Qff h fun hq => QdU hq).symm
 ·unfold preA at h
  unfold bOne Qfw Qfx bNew
  simp only [Qcz]
  exact (QeE h).symm
theorem Qi7 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
   (preO aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah true := by
 cases h : preO aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preO at h
  unfold bOne Qfw Qfx
  simp only [Qcz]
  exact (Qff h fun hq => QdU hq).symm
 ·unfold preO at h
  unfold bOne Qfw Qfx bNew
  simp only [Qcz]
  exact (QeE h).symm
def bIn2 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (b : W) (ah : List W) (ih : List W → ℕ → Bool) (mid : List W) (ao : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b))) true
   (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
    (preO aj af d ae sz ls pz a b sa (wsep d b) ao ah)))
  true
  (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa (wsep d b) ao ah))
def QdV (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (ao : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun b ah ih mid ao =>
   Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b)))
    (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah ih mid ao) (QdJ ls a.tt b.tt))
  rem mid ao
def Qfi (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ag ih pre al =>
   st (wsep d a) fun sa =>
    Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al sa)) true
     (QdV ai aj af d ae sz ls pz next ws a sa pre ag [] al))
  rem pre al
def Qj7 (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (al : ℕ) (pre ah : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor aj a.lo) fun zlo =>
   st (Nat.xor aj a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor al (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun aF =>
    revK pre ah fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Qcp aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq aF aj))
          (Nat.ble sz ae))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Qcp aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza af) af))
          (Nat.ble (Nat.succ sz) ae)))
def Qj6 (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) (tt : ℕ) : Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (Qj7 aj af d ae sz next a al pre ah tt pz0)
    (Qbd ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def uOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) : Bool :=
 st (Nat.xor ai a.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (Qj6 ai aj af d ae sz pz next ws a al pre ah tt)
   (QdK ls a.tt tt)
def uAux (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ah ih pre al =>
   Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al (wsep d a))) true
    (uOne ai aj af d ae sz ls pz next ws a al pre ah))
  rem pre al
def Qfz (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun ae =>
      orB (Qco ac ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (Qfi ai aj af true ae sz ls pz next ws ws [] 0)
               (uAux ai aj af true ae sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (Qfi ai aj af false ae sz ls pz next ws ws [] 0)
            (Nat.beq (Qau false ws) aj))
          (Nat.beq sz (Nat.succ ae)))
def Qbw (step source packed n : ℕ) : Prop :=
 ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def QbU (s x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => QbU s x n ||| (x >>> (n*s))
def Qcu (s x : ℕ) : ℕ → ℕ → ℕ
 | 0, n => QbU s x n
 | f+1, n =>
  if n ≤ 1 then QbU s x n else
  let h := n/2
  let a := Qcu s x f h
  let b := a ||| (a >>> (h*s))
  if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def QfN (step n x : ℕ) : ℕ := Qcu step x 5 n
def Qac (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => Qac d n ||| 2 ^ (n*d)
def QbD (rowStarts d x : ℕ) : ℕ := rowStarts &&& QfN 1 d x
def QbE (n d x : ℕ) : ℕ := (2^d-1) &&& QfN d n x
def Qav (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def Qbg (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && t.testBit b
def QaX (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && !t.testBit b
def Qap : List W → ℕ × ℕ
 | [] => (0,0)
 | w :: ag =>
  let c := Qap ag
  (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def Qbf (dup : ℕ) (w : W) : ℕ × ℕ :=
 let u := w.s1 ^^^ (w.s1 &&& dup)
 let p := u &&& w.s0
 (p,u ^^^ p)
def Qc4 (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def QeX (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def Qba (dup : ℕ) : List W → ℕ × ℕ
 | [] => (0,0)
 | w::ws =>
  let x := Qbf dup w
  let tail := Qba dup ws
  if x.1 == 0 || x.2 == 0 then tail else QeX x tail
def Qbv (ws : List W) := Qba (Qap ws).2 ws
def QbJ (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
 w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def Qdb (n d rowStarts : ℕ) (ws : List W) : Bool :=
 let a := Qbv ws
 (QbD rowStarts d a.1 &&& QbD rowStarts d a.2 == 0) &&
 (QbE n d a.1 &&& QbE n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem Qck {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def Qbb (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def Qbn (dup : ℕ) (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) ws

def fdN (a s : ℕ) : ℕ := Nat.lor a (Nat.shiftRight a s)

def rowT (L x : ℕ) : ℕ := Nat.lor (Nat.add (Nat.land x L) L) x

def colT (d x : ℕ) : ℕ :=
 fdN (fdN (fdN (fdN (fdN x (Nat.mul 16 d)) (Nat.mul 8 d)) (Nat.mul 4 d)) (Nat.mul 2 d)) (Nat.mul 1 d)
def Qdu (d L H cm a3 : ℕ) (ws : List W) : Bool :=
 stP (Qbb ws) fun _ dp => stT dp fun dup =>
  stP (Qbn dup ws) fun a1 a2 => stT (Nat.land a1 a3) fun x => stT (Nat.land a2 a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)
def QaE (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (Qac d n) (Nat.pow 2 d)) 1
def Qal (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
 List.rec (motive := fun _ => List W) []
  (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def Qbt (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
      (Nat.ble B p)) ws
def Qcv (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 stP (Qbb ws) fun _ dp => stT dp fun dup =>
  stP (Qbt (Nat.pow 2 D) dup ws) fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) a3) fun x => stT (Nat.land (Nat.shiftRight a2 D) a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)

structure V where
 p : ℕ
 m : ℕ
 c : ℕ

def ndf (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)
def vCol (p m U : ℕ) : ℕ :=
 Bool.rec (motive := fun _ => ℕ)
  (Bool.rec (motive := fun _ => ℕ) 0 p (Nat.beq (Nat.land m U) 0))
  (Bool.rec (motive := fun _ => ℕ) m (Nat.lor p m) (Nat.beq (Nat.land m U) 0))
  (Nat.beq (Nat.land p U) 0)
def vMk (U p m : ℕ) : V := ⟨p, m, vCol p m U⟩
def vOf (D U : ℕ) (w : W) : V := vMk U (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)
def vAll (D U : ℕ) (k : List V → Bool) (ws : List W) : List V → Bool :=
 List.rec (motive := fun _ => List V → Bool) k (fun w _ ih acc => ih (vOf D U w :: acc)) ws
def vAcc (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ℕ → ℕ → ℕ → ℕ → Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) k
  (fun v _ ih a b c e => ih (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))) vs
def vFix (v : V) (z : ℕ) : V :=
 Bool.rec (motive := fun _ => V)
  (Bool.rec (motive := fun _ => V) ⟨0, 0, 0⟩ ⟨0, 0, Nat.land v.c v.p⟩ (Nat.beq (Nat.land z v.m) 0))
  (Bool.rec (motive := fun _ => V) ⟨0, 0, Nat.land v.c v.m⟩ v (Nat.beq (Nat.land z v.m) 0))
  (Nat.beq (Nat.land z v.p) 0)
def vUp1 (on : ℕ) (v : V) : V :=
 Bool.rec (motive := fun _ => V) (vFix v (Nat.land v.c on)) v (Nat.beq (Nat.land v.c on) 0)
def vUpd (on : ℕ) (k : List V → Bool) (vs : List V) : List V → Bool :=
 List.rec (motive := fun _ => List V → Bool) k (fun v _ ih acc => ih (vUp1 on v :: acc)) vs
def rowS (d L H cm x : ℕ) : ℕ := Nat.mul (Nat.shiftRight (Nat.land H (rowT L x)) (Nat.pred d)) cm
def colS (d cm RS x : ℕ) : ℕ := Nat.mul (Nat.land cm (colT d x)) RS
def vR4 (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (on A B C E : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) (vUpd on (fun vs' => ih vs' A B C E) vs []) (ih vs A B C E) (Nat.beq on 0))
   (Nat.beq (Nat.land C E) 0))
  (Nat.beq (Nat.land A B) 0)
def vR3 (d L H cm RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b fp fn on : ℕ) : Bool :=
 vR4 ih vs on
  (Nat.lor A (rowS d L H cm (Nat.lor fp (ndf C b))))
  (Nat.lor B (rowS d L H cm (Nat.lor fn (ndf E a))))
  (Nat.lor C (colS d cm RS (Nat.lor fn (ndf A a))))
  (Nat.lor E (colS d cm RS (Nat.lor fp (ndf B b))))
def vR2 (d L H cm a3 RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m g : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (vR3 d L H cm RS ih vs A B C E a b (ndf a3 (Nat.lor m c1)) (ndf a3 (Nat.lor p c1)) (ndf a3 (Nat.lor g c2)))
  (Nat.beq (ndf a3 (Nat.lor g c1)) 0)
def vR1 (d L H cm a3 RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m : ℕ) : Bool :=
 vR2 d L H cm a3 RS ih vs A B C E a b c1 c2 p m (Nat.lor p m)
def vR0 (d L H cm a3 RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 : ℕ) : Bool :=
 vR1 d L H cm a3 RS ih vs A B C E a b c1 c2 (ndf a (Nat.lor B C)) (ndf b (Nat.lor A E))
def Qe7 (d L H cm a3 RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
 Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
  (fun _ ih vs A B C E => vAcc (vR0 d L H cm a3 RS ih vs A B C E) vs 0 0 0 0)
def QfC (fuel d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 stP (Qbb ws) fun u1 u2 =>
   vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => Qe7 d L H cm a3 RS fuel vs 0 0 0 0) ws []
def Qdt (ai ac k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (Qbg ai ac (List.range 36)).length fun n =>
     stT (QaX ai ac (List.range 36)).length fun d =>
     stT (QaE n d) fun H => stT (Qal n d) fun a3 =>
     stT (Nat.xor a3 H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (Qac d n) fun RS => QfC 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qcv d L H cm a3 D ws))
    (Nat.beq k (Nat.succ (lenW ws)))

def covK (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) (ws : List W) : List ℕ → ℕ → ℕ → Bool :=
 List.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool) k
  (fun w _ ih acc a b => stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' => stT (Nat.lor a x) fun a' => ih (x :: acc) a' b') ws

def hDis (d L H cm RS U : ℕ) (xs : List ℕ) : ℕ → Bool :=
 List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
  (fun x _ ih acc => stT (Nat.land x U) fun f =>
   Bool.rec (motive := fun _ => Bool)
    (stT (Nat.land (rowS d L H cm f) (colS d cm RS f)) fun h =>
     Bool.rec (motive := fun _ => Bool) false (stT (Nat.lor acc h) ih) (Nat.beq (Nat.land acc h) 0))
    (ih acc) (Nat.beq f 0)) xs
def rEnd (d L H cm a3 RS : ℕ) (xs : List ℕ) (a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false (stT (ndf a b) fun U => hDis d L H cm RS U xs 0) (Nat.beq a a3)
def gPos (D : ℕ) (w : W) : ℕ := Nat.shiftRight w.s0 D
def gAll (D : ℕ) (w : W) : ℕ := Nat.shiftRight w.s1 D
def gCol (D U : ℕ) (w : W) : ℕ := vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U
def Qfc (d L H cm a3 RS D : ℕ) (ws : List W) : Bool := covK (gPos D) (rEnd d L H cm a3 RS) ws [] 0 0

def gNx (D V : ℕ) (g : W → ℕ) (w : W) : ℕ :=
 stT (g w) fun x => vCol (Nat.land x (Nat.shiftRight w.s0 D)) (Nat.land x (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V
def Qfb (d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 covK (gAll D) (fun _ a b => stT (ndf a b) fun U =>
  Bool.rec (motive := fun _ => Bool) false
   (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd d L H cm a3 RS) ws [] 0 0) ws [] 0 0)
   (covK (gCol D U) (rEnd d L H cm a3 RS) ws [] 0 0)) ws [] 0 0
def rrG (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (ai ac : ℕ) (ws : List W) : Bool :=
 stT (Qbg ai ac (List.range 36)).length fun n =>
 stT (QaX ai ac (List.range 36)).length fun d =>
 stT (QaE n d) fun H => stT (Qal n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qac d n) fun RS =>
 Bool.rec (motive := fun _ => Bool) true (T d L H cm a3 RS D ws) (Nat.ble 1 d)

def Qds (aj ai ac k : ℕ) (ws : List W) : Bool :=
 stT (lenW ws) fun l =>
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (Qdt ai ac k ws)
   (Bool.rec (motive := fun _ => Bool) (rrG Qfb ai ac ws) true (Nat.beq (Qau false ws) aj))
   (Nat.beq k l))
  (rrG Qfc ai ac ws)
  (Nat.beq (Nat.succ k) l)

def covL (k : ℕ → ℕ → Bool) (ws : List W) : ℕ → ℕ → Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → Bool) k
  (fun w _ ih a b => ih (Nat.lor a w.s1) (Nat.lor b (Nat.land a w.s1))) ws
def frcL (B dup : ℕ) (k : ℕ → ℕ → Bool) (ws : List W) : ℕ → ℕ → Bool :=
 List.rec (motive := fun _ => ℕ → ℕ → Bool) k
  (fun w _ ih x y =>
   Bool.rec (motive := fun _ => Bool) (ih x y)
    (Bool.rec (motive := fun _ => Bool) (ih x y)
     (ih (Nat.lor x (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))
      (Nat.lor y (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
     (Nat.ble B (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
    (Nat.ble B (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))) ws
theorem QfW (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (a b : ℕ), covL k ws a b =
  k (Nat.lor a (Qbb ws).1) (Nat.lor b (Nat.lor (Qbb ws).2 (Nat.land a (Qbb ws).1)))
 | [], a, b => by
  show k a b = k (a ||| 0) (b ||| (0 ||| (a &&& 0)))
  simp
 | w :: ws, a, b => by
  have e : Qbb (w :: ws) = (Nat.lor w.s1 (Qbb ws).1, Nat.lor (Nat.land w.s1 (Qbb ws).1) (Qbb ws).2) := by
   have h : Qbb (w :: ws) = stP (Qbb ws) fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd) := rfl
   rw [h, Qck, QaZ, QaZ]
  show covL k ws (Nat.lor a w.s1) (Nat.lor b (Nat.land a w.s1)) = _
  rw [QfW k ws, e]
  congr 1 <;> apply Nat.eq_of_testBit_eq <;> intro i
  ·show ((a ||| w.s1) ||| (Qbb ws).1).testBit i = (a ||| (w.s1 ||| (Qbb ws).1)).testBit i
   rw [Nat.or_assoc]
  ·show ((b ||| (a &&& w.s1)) ||| ((Qbb ws).2 ||| ((a ||| w.s1) &&& (Qbb ws).1))).testBit i =
    (b ||| (((w.s1 &&& (Qbb ws).1) ||| (Qbb ws).2) ||| (a &&& (w.s1 ||| (Qbb ws).1)))).testBit i
   simp only [Nat.testBit_lor, Nat.testBit_land]
   cases a.testBit i <;> cases b.testBit i <;> cases w.s1.testBit i <;> cases (Qbb ws).1.testBit i <;>
    cases (Qbb ws).2.testBit i <;> rfl
theorem Qer (B dup : ℕ) (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (x y : ℕ), frcL B dup k ws x y =
  k (Nat.lor x (Qbt B dup ws).1) (Nat.lor y (Qbt B dup ws).2)
 | [], x, y => by
  show k x y = k (x ||| 0) (y ||| 0)
  simp
 | w :: ws, x, y => by
  have e : Qbt B dup (w :: ws) = Bool.rec (motive := fun _ => ℕ × ℕ) ((Qbt B dup ws).1, (Qbt B dup ws).2)
    (Bool.rec (motive := fun _ => ℕ × ℕ) ((Qbt B dup ws).1, (Qbt B dup ws).2)
     (Nat.lor (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0) (Qbt B dup ws).1,
      Nat.lor (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) (Qbt B dup ws).2)
     (Nat.ble B (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
    (Nat.ble B (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) := by
   have h : Qbt B dup (w :: ws) = stP (Qbt B dup ws) fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u => stT (Nat.land u w.s0) fun p => stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q)) (Nat.ble B p) := rfl
   rw [h, Qck]
   simp only [QaZ]
  have f : ∀ x y, frcL B dup k (w :: ws) x y = Bool.rec (motive := fun _ => Bool) (frcL B dup k ws x y)
    (Bool.rec (motive := fun _ => Bool) (frcL B dup k ws x y)
     (frcL B dup k ws (Nat.lor x (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))
      (Nat.lor y (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
     (Nat.ble B (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
    (Nat.ble B (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) := fun _ _ => rfl
  rw [f, e]
  generalize Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0 = p
  generalize Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) p = q
  cases Nat.ble B p
  ·exact Qer B dup k ws x y
  ·cases Nat.ble B q
   ·exact Qer B dup k ws x y
   ·show frcL B dup k ws (Nat.lor x p) (Nat.lor y q) = k (Nat.lor x (Nat.lor p (Qbt B dup ws).1)) (Nat.lor y (Nat.lor q (Qbt B dup ws).2))
    rw [Qer B dup k ws]
    have o : ∀ a b c : ℕ, Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc
    rw [o, o]
def Qep (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 covL (fun _ b => stT b fun dup => frcL (Nat.pow 2 D) dup (fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) a3) fun x => stT (Nat.land (Nat.shiftRight a2 D) a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)) ws 0 0) ws 0 0
theorem Qe4 (d L H cm a3 D : ℕ) (ws : List W) : Qep d L H cm a3 D ws = Qcv d L H cm a3 D ws := by
 have z : ∀ x : ℕ, Nat.lor 0 x = x := Nat.zero_or
 have z2 : ∀ x : ℕ, Nat.lor x 0 = x := Nat.or_zero
 have z3 : ∀ x : ℕ, Nat.land 0 x = 0 := Nat.zero_and
 unfold Qep Qcv
 rw [QfW, Qck]
 simp only [QaZ, Qck, Qer, z, z2, z3]

structure KC where
 d : ℕ
 L : ℕ
 H : ℕ
 cm : ℕ
 a3 : ℕ
 RS : ℕ
 D : ℕ
def QkE (ai ac : ℕ) : KC :=
 stT (Qbg ai ac (List.range 36)).length fun n =>
 stT (QaX ai ac (List.range 36)).length fun d =>
 stT (QaE n d) fun H => stT (Qal n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qac d n) fun RS => ⟨d, L, H, cm, a3, RS, D⟩
def Qem (aj ai ac k : ℕ) (ws : List W) : Bool :=
 match QkE ai ac with
 | ⟨d, L, H, cm, a3, RS, D⟩ =>
  stT (lenW ws) fun l =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (QfC 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qep d L H cm a3 D ws))
      (Nat.beq k (Nat.succ l)))
     (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true (Qfb d L H cm a3 RS D ws) (Nat.ble 1 d)) true (Nat.beq (Qau false ws) aj))
     (Nat.beq k l))
    (Bool.rec (motive := fun _ => Bool) true (Qfc d L H cm a3 RS D ws) (Nat.ble 1 d))
    (Nat.beq (Nat.succ k) l)
theorem Qe1 (aj ai ac k : ℕ) (ws : List W) : Qem aj ai ac k ws = Qds aj ai ac k ws := by
 unfold Qem QkE Qds Qdt rrG
 simp only [QaZ, Qe4]
def Qen (aj ai ac k : ℕ) (ws : List W) : Bool := Qem aj ai ac k ws
lemma QfO (c w : Bool) (h : !w = true) : !(c && w) = true := by
 cases c <;> simp_all
def Qb9 (ai ac aw aj af : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
  (fun _ _ ws => Qco ac ws)
  (fun k ih =>
   Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => QbM ac aw ws)
    (fun k1 _ =>
     Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
      (fun _ _ ws => QcF ai ac aw ws)
      (fun k2 _ ls pz ws => Qen aj ai ac (k2+3) ws && Qfz ai ac aj af (Nat.succ (Nat.succ k2)) ih ls pz ws)
      k1)
    k)
def rOfW (pre mid ah : List W) : List W := pre.reverse ++ (mid.reverse ++ ah)
def QbY (aj : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
 if chkT then (if Nat.beq (Qau false c) aj then [⟨ls, pz, c⟩] else [])
 else if chkS then (if Qcw aj c then [⟨ls, pz, c⟩] else [])
 else [⟨ls, pz, c⟩]
theorem Qef (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
  Qcp aj chkT chkS next ls pz c = (QbY aj chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
 unfold Qcp QbY; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (Qau false c) aj <;> cases Qcw aj c <;> simp
def Qa0 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb ao : ℕ) (r ah : List W) (ap : Bool) : List St :=
  let tt := if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !Qc5 ls a.tt b.tt tt then [] else
  let x := if ap then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if ap then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbd ai tt ws then [] else
  let zlo := if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let aF := Nat.lor (Nat.lor ao (Qau d ah)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) ae && Nat.beq aF aj then QbY aj false (d && Nat.beq sz ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz ae && Nat.beq (Nat.land pza af) af && Nat.beq (Nat.lor aF sa) aj
   then QbY aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz ae && Nat.beq (Nat.land pzb af) af && Nat.beq (Nat.lor aF sb) aj
   then QbY aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pzab af) af
   then QbY aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pzab (nw :: a :: b :: r) else [])
def Qbh (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  List W → List W → ℕ → List St
 | [], _, _ => []
 | b :: ah, mid, ao =>
  let sb := wsep d b
  let r := rOfW pre mid ah
  Qa0 ai aj af d ae sz ls pz ws a b sa sb ao r ah false ++
  Qa0 ai aj af d ae sz ls pz ws a b sa sb ao r ah true ++
  Qbh ai aj af d ae sz ls pz ws a sa pre ah (b :: mid) (Nat.lor ao sb)
def Qa3 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ag, pre, al =>
  let sa := wsep d a
  Qbh ai aj af d ae sz ls pz ws a sa pre ag [] al ++
  Qa3 ai aj af d ae sz ls pz ws ag (a :: pre) (Nat.lor al sa)
def Qcc (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (al : ℕ) (r ah : List W) : List St :=
  let tt := Nat.xor ai a.tt
  if !QdK ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbd ai tt ws then [] else
  let zlo := Nat.xor aj a.lo
  let zhi := Nat.xor aj a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let aF := Nat.lor (Nat.lor al (Qau d ah)) (if d then a.s1 else zs0)
  (if Nat.ble sz ae && Nat.beq aF aj
   then QbY aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pza af) af
   then QbY aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pza (nw :: a :: r) else [])
def Qeq (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ah, pre, al =>
  Qcc ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah ++
  Qeq ai aj af d ae sz ls pz ws ah (a :: pre) (Nat.lor al (wsep d a))
def Qdc (ai aj af : ℕ) (nk : ℕ) (st0 : St) : List St :=
 let sz := lenW st0.ws
 let ae := Nat.succ nk
 if Nat.beq sz (Nat.succ ae) then
  if Nat.beq (Qau false st0.ws) aj then Qa3 ai aj af false ae sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  Qa3 ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  Qeq ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma QcL {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
  (if c = true then l else []).any f = (c && l.any f) := by
 cases c <;> simp
theorem QfZ (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) :
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah ap =
   (Qa0 ai aj af d ae sz ls pz ws a b sa sb ao (rOfW pre mid ah) ah ap).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold bOne Qfw Qfx Qf0 Qa0 rOfW
 simp only [Qcz, brec, QeU, QbF, Qef]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·cases Qc5 ls a.tt b.tt (Nat.land a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbd ai (Nat.land a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcL, hd, Bool.and_assoc]
 ·cases Qc5 ls a.tt b.tt (Nat.lor a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbd ai (Nat.lor a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcL, hd, Bool.and_assoc]
theorem Qej {ls a b : ℕ} (h : QdJ ls a b = false) :
  Qc5 ls a b (Nat.land a b) = false ∧ Qc5 ls a b (Nat.lor a b) = false := by
 unfold QdJ at h
 simp only [brec] at h
 have bv : Nat.ble (Nat.lor a b) ls = true := by
  cases h0 : Nat.ble (Nat.lor a b) ls
  ·rw [h0] at h; exact Bool.noConfusion h
  ·rfl
 have iE : Nat.ble (Nat.land a b) ls = true :=
  Nat.ble_eq.mpr (le_trans (le_trans Nat.and_le_left Nat.left_le_or) (Nat.ble_eq.mp bv))
 rw [bv] at h
 cases h1 : Nat.beq b ls
 ·cases h2 : Nat.beq a ls
  ·rw [h1, h2] at h
   simp only [↓reduceIte, Bool.false_eq_true] at h
   unfold Qc5
   rw [bv, iE, h1, h2, h]
   exact ⟨rfl, rfl⟩
  ·rw [h1, h2] at h; exact absurd h (by simp)
 ·rw [h1] at h; exact absurd h (by simp)
theorem Qf1 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  ∀ rem mid ao,
   QdV ai aj af d ae sz ls pz next ws a sa pre rem mid ao =
    (Qbh ai aj af d ae sz ls pz ws a sa pre rem mid ao).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons b ah ih =>
  intro mid ao
  change Bool.rec (motive := fun _ => Bool)
   (QdV ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)))
   (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdV ai aj af d ae sz ls pz next ws a sa pre ah) mid ao)
   (QdJ ls a.tt b.tt) = _
  cases hp : QdJ ls a.tt b.tt
  ·show QdV ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)) = _
   rw [ih]
   obtain ⟨h1, h2⟩ := Qej hp
   have k1 : Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false = [] := by
    unfold Qa0; simp only [Bool.false_eq_true, ↓reduceIte, h1, Bool.not_false]
   have k2 : Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true = [] := by
    unfold Qa0; simp only [↓reduceIte, h2, Bool.not_false]
   simp only [Qbh, k1, k2, List.nil_append]
  show bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdV ai aj af d ae sz ls pz next ws a sa pre ah) mid ao = _
  unfold bIn2
  rw [Qi8, Qi7, brec, brec, ih, QfZ, QfZ]
  simp only [Qbh, List.any_append]
  cases (Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false).any (fun s => next s.ls s.pz s.ws) <;>
  cases (Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem QfY (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   Qfi ai aj af d ae sz ls pz next ws rem pre al =
    (Qa3 ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ag ih =>
  intro pre al
  change st (wsep d a) (fun sa =>
   Bool.rec (motive := fun _ => Bool)
    (Qfi ai aj af d ae sz ls pz next ws ag (a :: pre) (Nat.lor al sa)) true
    (QdV ai aj af d ae sz ls pz next ws a sa pre ag [] al)) = _
  rw [Qcz, brec, ih, Qf1]
  simp only [Qa3, List.any_append]
  cases (Qbh ai aj af d ae sz ls pz ws a (wsep d a) pre ag [] al).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qi4 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (al : ℕ) (pre ah : List W) :
  uOne ai aj af d ae sz ls pz next ws a al pre ah =
   (Qcc ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold uOne Qj6 Qj7 Qcc
 simp only [Qcz, brec, QeU, QbF, Qef]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases QdK ls a.tt (Nat.xor ai a.tt)
 ·simp
 ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  cases Nat.beq (Nat.land (Nat.sub pz a.c) af) af
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Qbd ai (Nat.xor ai a.tt) ws
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, QcL, hd, Bool.and_assoc]
theorem Qi5 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   uAux ai aj af d ae sz ls pz next ws rem pre al =
    (Qeq ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ah ih =>
  intro pre al
  change Bool.rec (motive := fun _ => Bool)
   (uAux ai aj af d ae sz ls pz next ws ah (a :: pre) (Nat.lor al (wsep d a))) true
   (uOne ai aj af d ae sz ls pz next ws a al pre ah) = _
  rw [brec, ih, Qi4]
  simp only [Qeq, List.any_append]
  cases (Qcc ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qfa (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
  Qfz ai ac aj af nk next st0.ls st0.pz st0.ws =
   (Qco ac st0.ws || (Qdc ai aj af nk st0).any (fun s => next s.ls s.pz s.ws)) := by
 unfold Qfz Qdc
 simp only [Qcz, QbF, brec, QfY, Qi5]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 ·simp [List.any_append]
 ·cases Nat.beq (Qau false st0.ws) aj <;> simp
theorem Qae (ai ac aw aj af k : ℕ) (L : List St)
  (h1 : L.all (fun s => !Qco ac s.ws) = true)
  (h2 : (L.flatMap (Qdc ai aj af (k + 2))).all
   (fun s => !Qb9 ai ac aw aj af (k + 2) s.ls s.pz s.ws) = true) :
  L.all (fun s => !Qb9 ai ac aw aj af (k + 3) s.ls s.pz s.ws) = true := by
 rw [List.all_eq_true]; intro s hs
 change !(Qen aj ai ac (k+3) s.ws && Qfz ai ac aj af (k + 2) (Qb9 ai ac aw aj af (k + 2)) s.ls s.pz s.ws) = true
 apply QfO
 rw [Qfa]
 have iF : Qco ac s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
 rw [iF, Bool.false_or, Bool.not_eq_true']
 cases h : (Qdc ai aj af (k + 2) s).any (fun c => Qb9 ai ac aw aj af (k + 2) c.ls c.pz c.ws)
 ·rfl
 ·exfalso
  obtain ⟨c, hc, cA⟩ := List.any_eq_true.mp h
  have hm : c ∈ L.flatMap (Qdc ai aj af (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
  have := List.all_eq_true.mp h2 c hm
  simp [cA] at this
def sumC (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def QbC (aj af aq k : ℕ) (l : List W) : Bool :=
 !l.isEmpty && Nat.ble l.length (k + 1) &&
 Nat.beq (Nat.land (Nat.sub aq (sumC l)) af) af &&
 Nat.beq (Qau (!Nat.beq l.length (k + 1)) l) aj &&
 (if Nat.beq l.length k then Qcw aj l else true)
end FastEval
section Soundness
def QdR (x L : ℕ) (P : ℕ → Prop) : Prop :=
 x < 64 ^ L ∧ ∀ l < L, Qad x l ≤ 1 ∧ (Qad x l = 1 → P l)
structure WWF (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
 sub : w.tt &&& M = w.tt
 hlo : w.lo = loOf ad w.tt
 hhi : w.hi = hiOf ad w.tt
 hs1 : w.s1 = w.lo ^^^ w.hi
 hs0 : w.s0 = w.lo &&& w.s1
 ha : QdR w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
 hb : QdR w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
 hc : w.c = w.a ||| w.b
lemma QaQ {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) :
  QdR w.c lanes.length (fun l => Qai (lanes.getD l (0, 0)).1 w.tt = true) := by
 refine ⟨hw.hc ▸ Qa7 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
 rw [hw.hc, QbO]
 have ⟨ha1, haP⟩ := hw.ha.2 l hl
 have ⟨hb1, hbP⟩ := hw.hb.2 l hl
 obtain ⟨h1, h2⟩ := Qew ha1 hb1
 refine ⟨h1, fun he => (QaH _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 ·exact Or.inl (haP ha)
 ·exact Or.inr (hbP hb)
lemma QaB {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s0.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 && !w.tt.testBit ad[r].2) else false := by
 rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qas, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma Qby {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  (w.hi &&& w.s1).testBit r = if h : r < ad.length then (!w.tt.testBit ad[r].1 && w.tt.testBit ad[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qas, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma QaK {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s1.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 != w.tt.testBit ad[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, Qas, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma Qj4 {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M ad lanes a) (hb : WWF M ad lanes b) :
  let tt := a.tt &&& b.tt
  let lo := a.lo &&& b.lo
  let hi := a.hi &&& b.hi
  let s1 := lo ^^^ hi
  let s0 := lo &&& s1
  let xa := a.a ||| b.a
  let xb := a.b &&& b.b
  WWF M ad lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
 refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
 ·rw [Qax, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, QiF]
 ·rw [ha.hhi, hb.hhi, QiJ]
 ·refine ⟨Qa7 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
  rw [QbO]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := Qew u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax]
  rcases h2 he with h | h
  ·rw [uP h, Nat.zero_and]
  ·rw [vP h, Nat.and_zero]
 ·refine ⟨QaU ha.hb.1, fun l hl => ?_⟩
  rw [Qa6]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := QdT u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma QkL {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M ad lanes a) (hb : WWF M ad lanes b) :
  let tt := a.tt ||| b.tt
  let lo := a.lo ||| b.lo
  let hi := a.hi ||| b.hi
  let s1 := lo ^^^ hi
  let s0 := lo &&& s1
  let xa := a.a &&& b.a
  let xb := a.b ||| b.b
  WWF M ad lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
 refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
 ·rw [QaI, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, Qj0]
 ·rw [ha.hhi, hb.hhi, Qj1]
 ·refine ⟨QaU ha.ha.1, fun l hl => ?_⟩
  rw [Qa6]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := QdT u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaI, uP (h2 he).1, vP (h2 he).2]; rfl
 ·refine ⟨Qa7 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
  rw [QbO]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := Qew u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaI]
  rcases h2 he with h | h
  ·rw [uP h, Nat.or_comm, Qa5 (by rw [Nat.and_assoc, Nat.and_self])]
  ·rw [vP h, Qa5 (by rw [Nat.and_assoc, Nat.and_self])]
lemma Qj3 {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
  (gJ : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
  (cb : ∀ p ∈ lanes, p.1 &&& M = p.1)
  (ha : WWF M ad lanes a) :
  let aj := 2 ^ ad.length - 1
  let lo := aj ^^^ a.lo
  let hi := aj ^^^ a.hi
  WWF M ad lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·apply Nat.eq_of_testBit_eq; intro r
  have a7 := congrArg (fun n => n.testBit r) ha.sub
  simp only [Nat.testBit_land, Nat.testBit_xor] at a7 ⊢
  revert a7; cases M.testBit r <;> cases a.tt.testBit r <;> simp
 ·rw [ha.hlo, QiE (fun pq h => (gJ pq h).1)]
 ·rw [ha.hhi, QiI (fun pq h => (gJ pq h).2)]
 ·rw [ha.hs1]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_xor]
  cases (2 ^ ad.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 ·rw [ha.hs1, ha.hlo, ha.hhi]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qas, Qat]
  by_cases hr : r < ad.length
  ·simp only [hr, ↓reduceDIte, decide_true]
   cases a.tt.testBit ad[r].1 <;> cases a.tt.testBit ad[r].2 <;> rfl
  ·simp [hr]
 ·refine ⟨ha.hb.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.hb.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [QbA (cb _ hmem), hP he, Nat.xor_self]
 ·refine ⟨ha.ha.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.ha.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [QbA (cb _ hmem), hP he, Nat.xor_zero]
 ·rw [ha.hc, Nat.or_comm]
lemma QcZ {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M ad lanes a) (hb : WWF M ad lanes b) (ap : Bool) :
  ∀ l < lanes.length,
   let za := if ap then a.a &&& b.a else a.a ||| b.a
   let zb := if ap then a.b ||| b.b else a.b &&& b.b
   let zc := za ||| zb
   Qad (a.c &&& b.c) l ≤ Qad zc l := by
 intro l hl
 have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
 have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
 rw [ha.hc, hb.hc]
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa6, QbO]
 ·exact Qdq h1 h2 h3 h4
 ·exact QdS h1 h2 h3 h4
lemma QiP (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qe8 (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
  (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 revert hd; simp only [Nat.testBit_xor, hp, hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma Qcy (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = true ∧ z.testBit q = false) :
  (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma QeP (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = false ∧ z.testBit q = true) :
  (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qbk {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {ws : List W} (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qao (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) :
  Qau true ws = 2 ^ ad.length - 1 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbG, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 ≠ ac.testBit ad[r].2 := by simp [cT.2.1, cT.2.2.2]
  obtain ⟨t, ht, hd⟩ := QcG (fun w => w.testBit ad[r].1 ≠ w.testBit ad[r].2)
   iG (QiP M ad[r].1 ad[r].2) (Qe8 M ad[r].1 ad[r].2 cT.1 cT.2.2.1) h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s1.testBit r = true
  rw [QaK (bu w hw)]; simp [hr, hd]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep true w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s1.testBit r = true at d0
   rw [QaK (bu w hw)] at d0; simp [hr] at d0
lemma Qbl {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qao (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bv : zs.length ≤ k) (hc : ws.length = k + 1) :
  Qau false ws = 2 ^ ad.length - 1 := by
 have cd := QaA h
 rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
 have bJ : zs.length = k := by omega
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbG, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 = true ∧ ac.testBit ad[r].2 = false := ⟨cT.2.1, cT.2.2.2⟩
  obtain ⟨t, ht, hd⟩ := Qbr (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
   iG (Qcy M ad[r].1 ad[r].2) h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s0.testBit r = true
  rw [QaB (bu w hw)]; simp [hr, hd.1, hd.2]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep false w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s0.testBit r = true at d0
   rw [QaB (bu w hw)] at d0; simp [hr] at d0
theorem Qbu {M ac : ℕ} {ad : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false) :
  ∀ (zs : List ℕ) (s : Finset ℕ), Qao (bopM M) (uopM M) ac zs s → s.card = zs.length →
  ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
   ∀ r (hr : r < ad.length),
    (∃ w ∈ R, w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false) ∨
    (∃ w ∈ S, w.testBit ad[r].1 = false ∧ w.testBit ad[r].2 = true) := by
 intro zs; induction zs with
 | nil => intro s h hc; change s = {ac} at h; simp [h] at hc
 | cons z zs ih =>
  intro s bB hc
  rcases bB with ⟨s', ⟨A, ag, bA, aU, hs, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have fF := QaA bC; rw [Finset.card_insert_of_notMem bN] at fF
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have bP : s = insert a (insert b ag) := by rw [hs]; ext x; simp
   by_cases cU : a ∈ ag ∨ b ∈ ag
   ·have hrc : ag.card ≥ zs.length := by
     rw [bP] at hc; simp only [List.length_cons] at hc
     rcases cU with ha' | hb'
     ·rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
      have := Finset.card_insert_le b ag; omega
     ·rw [Finset.insert_eq_of_mem hb'] at hc
      have := Finset.card_insert_le a ag; omega
    have bq : (insert z ag).card = zs.length + 1 := by
     rw [Finset.card_insert_of_notMem bN]; omega
    refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
    have cT := hp _ (List.getElem_mem hr)
    obtain ⟨w, hw, hd⟩ := Qbr (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
     ⟨cT.2.1, cT.2.2.2⟩ (Qcy M ad[r].1 ad[r].2) bC bq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    ·rcases Qcy M ad[r].1 ad[r].2 a b w hz hd with h1 | h2
     ·exact Or.inl ⟨a, bP ▸ by simp, h1⟩
     ·exact Or.inl ⟨b, bP ▸ by simp, h2⟩
    ·exact Or.inl ⟨w, bP ▸ by simp [hw'], hd⟩
   ·push Not at cU; obtain ⟨bf, ce⟩ := cU
    have dl : s.card = ag.card + 2 := by
     rw [bP, Finset.card_insert_of_notMem (by simp [aT, bf]), Finset.card_insert_of_notMem ce]
    have bq : (insert z ag).card = zs.length := by
     rw [Finset.card_insert_of_notMem bN]; simp only [List.length_cons] at hc; omega
    obtain ⟨R', S', iH, iI, br, bK⟩ := ih (insert z ag) bC bq
    have gK : R'.erase z ⊆ ag := fun u hu =>
     (Finset.mem_insert.mp (iH (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have gL : S'.erase z ⊆ ag := fun u hu =>
     (Finset.mem_insert.mp (iI (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    by_cases hzR : z ∈ R'
    ·have iJ : z ∉ S' := Finset.disjoint_left.mp br hzR
     have bz : S' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iI hu)).resolve_left (fun he => iJ (he ▸ hu))
     refine ⟨insert a (insert b (R'.erase z)), S',
      bP ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b gK),
      bz.trans (fun u hu => bP ▸ by simp [hu]), ?_, fun r hr => ?_⟩
     ·rw [Finset.disjoint_left]; intro u hu iK
      rcases Finset.mem_insert.mp hu with rfl | hu1
      ·exact bf (bz iK)
      ·rcases Finset.mem_insert.mp hu1 with rfl | hu2
       ·exact ce (bz iK)
       ·exact Finset.disjoint_left.mp br (Finset.mem_erase.mp hu2).2 iK
     ·rcases bK r hr with ⟨w, hw, dt⟩ | ⟨w, hw, io⟩
      ·by_cases hwz : w = z
       ·subst hwz
        rcases Qcy M ad[r].1 ad[r].2 a b w hz dt with h1 | h2
        ·exact Or.inl ⟨a, by simp, h1⟩
        ·exact Or.inl ⟨b, by simp, h2⟩
       ·exact Or.inl ⟨w, by simp [hwz, hw], dt⟩
      ·exact Or.inr ⟨w, hw, io⟩
    ·by_cases iJ : z ∈ S'
     ·have b3 : R' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iH hu)).resolve_left (fun he => hzR (he ▸ hu))
      refine ⟨R', insert a (insert b (S'.erase z)),
       b3.trans (fun u hu => bP ▸ by simp [hu]),
       bP ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b gL), ?_, fun r hr => ?_⟩
      ·rw [Finset.disjoint_right]; intro u hu iL
       rcases Finset.mem_insert.mp hu with rfl | hu1
       ·exact bf (b3 iL)
       ·rcases Finset.mem_insert.mp hu1 with rfl | hu2
        ·exact ce (b3 iL)
        ·exact Finset.disjoint_right.mp br (Finset.mem_erase.mp hu2).2 iL
      ·rcases bK r hr with ⟨w, hw, dt⟩ | ⟨w, hw, io⟩
       ·exact Or.inl ⟨w, hw, dt⟩
       ·by_cases hwz : w = z
        ·subst hwz
         rcases QeP M ad[r].1 ad[r].2 a b w hz io with h1 | h2
         ·exact Or.inr ⟨a, by simp, h1⟩
         ·exact Or.inr ⟨b, by simp, h2⟩
        ·exact Or.inr ⟨w, by simp [hwz, hw], io⟩
     ·have b3 : R' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iH hu)).resolve_left (fun he => hzR (he ▸ hu))
      have bz : S' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iI hu)).resolve_left (fun he => iJ (he ▸ hu))
      exact ⟨R', S', b3.trans (fun u hu => bP ▸ by simp [hu]), bz.trans (fun u hu => bP ▸ by simp [hu]), br, bK⟩
  ·have bP : s = insert a ag := by rw [hs]; ext x; simp
   have bf : a ∉ ag := by
    intro hm; rw [bP, Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
   have dl : s.card = ag.card + 1 := by rw [bP, Finset.card_insert_of_notMem bf]
   have bq : (insert z ag).card = zs.length + 1 := by
    rw [Finset.card_insert_of_notMem bN]; simp only [List.length_cons] at hc; omega
   have bJ : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
   refine ⟨ag, {a}, fun u hu => bP ▸ by simp [hu], Finset.singleton_subset_iff.mpr (bP ▸ by simp),
    Finset.disjoint_singleton_right.mpr bf, fun r hr => ?_⟩
   have cT := hp _ (List.getElem_mem hr)
   obtain ⟨w, hw, hd⟩ := Qbr (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
    ⟨cT.2.1, cT.2.2.2⟩ (Qcy M ad[r].1 ad[r].2) bC bq
   rcases Finset.mem_insert.mp hw with rfl | hw'
   ·right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
    rw [bJ, Nat.testBit_xor, Nat.testBit_xor, cT.1, cT.2.2.1] at hd
    cases ha1 : a.testBit ad[r].1 <;> cases ha2 : a.testBit ad[r].2 <;> simp_all
   ·exact Or.inl ⟨w, hw', hd⟩
lemma Qcs {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (ag : List W) (bu : ∀ w ∈ ag, WWF M ad lanes w)
  (R S : Finset ℕ) (r0 sA : ℕ)
  (hR : R ⊆ (ag.map W.tt).toFinset) (hS : S ⊆ (ag.map W.tt).toFinset)
  (bK : ∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
   (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
   (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true))
  (hhi : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (Qau true ag)) (2 ^ ad.length - 1) = true := by
 rw [Nat.beq_eq, QaP, QaP]
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Nat.testBit_lor, QbG, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, Bool.or_eq_true]
  rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
  ·exact Or.inl (Or.inl h1)
  ·exact Or.inl (Or.inr h2)
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaK (bu w hw)]; simp [hr, hu1, hu2]
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaK (bu w hw)]; simp [hr, hu1, hu2]
 ·simp only [hr, decide_false]
  have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
  have h3 : ag.any (fun w => (wsep true w).testBit r) = false := by
   cases hq : ag.any (fun w => (wsep true w).testBit r)
   ·rfl
   ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp hq
    change w.s1.testBit r = true at d0
    rw [QaK (bu w hw)] at d0; simp [hr] at d0
  simp [h1, h2, h3]
lemma QcM {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
  ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
  ∀ (R S : Finset ℕ) (r0 sA : ℕ),
   R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
   (∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
    (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
    (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true)) →
   (∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
   QbL (2 ^ ad.length - 1) ws r0 sA = true := by
 intro ws; induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ bK hhi
  have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
  have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1) = true
  rw [Nat.beq_eq, QaP]; apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < ad.length
  ·simp only [hr, decide_true, Bool.or_eq_true]
   rcases bK r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
   ·exact Or.inl h1
   ·exact Or.inr h2
   ·simp at hw
   ·simp at hw
  ·simp only [hr, decide_false]
   have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
 | cons w ag ih =>
  intro aR bu R S r0 sA hR hS br bK hhi
  have cV : w.tt ∉ ag.map W.tt ∧ (ag.map W.tt).Nodup := List.nodup_cons.mp aR
  have bs := bu w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bu x (List.mem_cons_of_mem _ hx)
  change (stT (Nat.land w.hi w.s1) (fun wA => stT (Qau true ag) (fun suf =>
   fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (orB
     (Bool.rec false (QbL (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Bool.rec false (QbL (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1))))
     (Bool.rec false (QbL (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (QbL (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1))))) r0 sA = true
  simp only [QaZ, Qcz, brec]
  by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1) = true
  ·simp only [hdone, ↓reduceIte]
  ·simp only [hdone, Bool.false_eq_true, ↓reduceIte]
   have aA : ∀ (A : Finset ℕ), A ⊆ ((w :: ag).map W.tt).toFinset → A.erase w.tt ⊆ (ag.map W.tt).toFinset := by
    intro A hA u hu
    have et := Finset.mem_erase.mp hu
    have hm := List.mem_toFinset.mp (hA et.2)
    exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left et.1)
   have cz : ∀ r, ad.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < ad.length := by omega
    rw [QaP, Nat.testBit_lor, QaB bs]; simp [h1, h2, hlt]
   have c0 : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < ad.length := by omega
    rw [QaP, Nat.testBit_lor, Qa8, Qby bs]; simp [h1, h2, hlt]
   have dF : w.tt ∉ S → ∀ r (hr : r < ad.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
     (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro fG r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; rw [QaP, Nat.testBit_lor, h1]; rfl
    ·right; left; exact h2
    ·by_cases huw : u = w.tt
     ·subst huw; left; rw [QaP, Nat.testBit_lor, QaB bs]; simp [hr, hu1, hu2]
     ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    ·right; right; right; exact ⟨u, hu, hu1, hu2⟩
   have dG : w.tt ∉ R → ∀ r (hr : r < ad.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
     (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro ip r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; exact h1
    ·right; left; rw [QaP, Nat.testBit_lor, h2]; rfl
    ·right; right; left; exact ⟨u, hu, hu1, hu2⟩
    ·by_cases huw : u = w.tt
     ·subst huw; right; left; rw [QaP, Nat.testBit_lor, Qa8, Qby bs]; simp [hr, hu1, hu2]
     ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
   by_cases eB : Nat.beq (Nat.lor r0 w.s0) r0 = true
   ·simp only [eB, ↓reduceIte]
    have gM : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp eB
    have cB : ∀ r (hr : r < ad.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
      (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
      (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
     intro r hr
     rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
     ·left; exact h1
     ·right; left; rw [QaP, Nat.testBit_lor, h2]; rfl
     ·by_cases huw : u = w.tt
      ·subst huw; left; rw [← gM, QaP, Nat.testBit_lor, QaB bs]; simp [hr, hu1, hu2]
      ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     ·by_cases huw : u = w.tt
      ·subst huw; right; left; rw [QaP, Nat.testBit_lor, Qa8, Qby bs]; simp [hr, hu1, hu2]
      ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    have cW := Qcs ag aG (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
     (aA R hR) (aA S hS) cB c0
    simp only [cW, ↓reduceIte]
    exact ih cV.2 aG (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
     (aA R hR) (aA S hS) (br.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) cB c0
   ·simp only [eB, Bool.false_eq_true, ↓reduceIte]
    by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
    ·simp only [hs1, ↓reduceIte]
     have gN : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
     have cB : ∀ r (hr : r < ad.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
       (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
       (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
      intro r hr
      rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
      ·left; rw [QaP, Nat.testBit_lor, h1]; rfl
      ·right; left; exact h2
      ·by_cases huw : u = w.tt
       ·subst huw; left; rw [QaP, Nat.testBit_lor, QaB bs]; simp [hr, hu1, hu2]
       ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      ·by_cases huw : u = w.tt
       ·subst huw; right; left; rw [← gN, QaP, Nat.testBit_lor, Qa8, Qby bs]; simp [hr, hu1, hu2]
       ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     have cW := Qcs ag aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) cB cz
     simp only [cW, ↓reduceIte]
     exact ih cV.2 aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) (br.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) cB cz
    ·simp only [hs1, Bool.false_eq_true, ↓reduceIte, QbF, Bool.or_eq_true]
     by_cases fG : w.tt ∈ S
     ·right
      have ip : w.tt ∉ R := Finset.disjoint_right.mp br fG
      have b3 : R ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => ip (he ▸ hu)))
      have cW := Qcs ag aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) b3 (aA S hS) (dG ip) c0
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       b3 (aA S hS) (br.mono_right (Finset.erase_subset _ _)) (dG ip) c0
     ·left
      have bz : S ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => fG (he ▸ hu)))
      have cW := Qcs ag aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA (aA R hR) bz (dF fG) cz
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA
       (aA R hR) bz (br.mono_left (Finset.erase_subset _ _)) (dF fG) cz
lemma Qcj {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qao (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bv : zs.length ≤ k) (hc : ws.length = k) :
  Qcw (2 ^ ad.length - 1) ws = true := by
 unfold Qcw; rw [brec]
 by_cases h0 : Nat.beq (Qau false ws) (2 ^ ad.length - 1) = true
 ·simp only [h0, ↓reduceIte]
 ·simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have cd := QaA h
  rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
  by_cases htight : zs.length + 1 = k
  ·exfalso
   have dH := Qbl hp aR bu h (Nat.le_refl _) (by omega)
   simp [dH] at h0
  ·have bJ : zs.length = k := by omega
   obtain ⟨R, S, hR, hS, br, bK⟩ :=
    Qbu hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
   exact QcM ws aR bu R S 0 0 hR hS br
    (fun r hr => Or.inr (Or.inr (bK r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma Qcg {M ac : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup)
  (h : Qao (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ 1) :
  QbM ac (M ^^^ ac) ws = true := by
 cases zs with
 | nil =>
  obtain ⟨a, rfl, ha⟩ := Qbc aR h
  simp [QbM, QbF, ha]
 | cons z zs =>
  have cC : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at bv; omega)
  subst cC
  rcases h with ⟨s', ⟨A, ag, bA, aU, hs, rfl⟩, bC⟩
  change insert z ag = {ac} at bC
  have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have ju : ag = ∅ := by
   have hc := congrArg Finset.card bC
   rw [Finset.card_insert_of_notMem bN, Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst ju
  have hzg : z = ac := Finset.singleton_injective (by simpa using bC)
  subst hzg
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have bP : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
   have aI : ws.length = 2 := by
    rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, bP, Finset.card_pair aT]
   match ws, aI, bP with
   | [x, y], _, bP =>
    have dI : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using bP
    have gy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
     have hx : x.tt ∈ ({a, b} : Finset ℕ) := dI ▸ by simp
     have hy : y.tt ∈ ({a, b} : Finset ℕ) := dI ▸ by simp
     simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
     have bD : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp aR).1
     rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
      first | exact absurd (h1.trans h2.symm) bD | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases gy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    ·rcases hz.1 with he | he <;> simp [QbM, QbF, h1, h2, ← he]
    ·rcases hz.1 with he | he
     ·simp only [QbM, QbF, Bool.or_eq_true, Nat.beq_eq, Qa8]; left; rw [h1, h2, Nat.and_comm, ← he]
     ·simp only [QbM, QbF, Bool.or_eq_true, Nat.beq_eq, QaP]; right; rw [h1, h2, Nat.or_comm, ← he]
  ·have bP : (ws.map W.tt).toFinset = {a} := by simpa using hs
   obtain ⟨x, rfl, hx⟩ := Qbc aR bP
   simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
   have hae : a = M ^^^ z := by
    have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
   simp [QbM, QbF, hx, hae]
lemma Qdl {M ac : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (a7 : ∀ w ∈ ws, w.tt &&& M = w.tt) (dj : ac ≠ 0) (dk : ac ≠ M)
    (h : Qao (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ 2) :
    QcF M ac (M ^^^ ac) ws = true := by
  have bj : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have eB := Qcg aR h h1
    cases ws with
    | nil => simp [QbM] at eB
    | cons a t =>
      cases t with
      | nil => simpa [QcF, QbM] using eB
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [QbM, QbF, Bool.or_eq_true, Nat.beq_eq] at eB
          simp only [QcF, Qcz, QbF, Bool.or_eq_true, Nat.beq_eq]
          rcases eB with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [QbM] at eB
  · have eY : zs.length = 2 := by omega
    have cD := QaA h
    rw [List.toFinset_card_of_nodup aR, List.length_map, eY] at cD
    match zs, eY with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, a6, cI, gO, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, c7, gP, hs1, rfl⟩, bC⟩⟩
      change insert z2 rest2 = {ac} at bC
      have iM : z2 ∉ rest2 := fun hm => gP (hs1 ▸ Finset.mem_union_right _ hm)
      have iN : rest2 = ∅ := by
        have hc := congrArg Finset.card bC
        rw [Finset.card_insert_of_notMem iM, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst iN
      have hz2g : z2 = ac := Finset.singleton_injective (by simpa using bC)
      subst z2
      have bd : insert z1 a6 = A2 := by simpa using hs1
      have eC : z1 ∉ a6 := fun hm => gO (hs0 ▸ Finset.mem_union_right _ hm)
      have fH : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases cI with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, cD, fH with
      | [x], _, _ =>
        have eD : ({x.tt} : Finset ℕ) = A1 ∪ a6 := by simpa using hs0
        rcases cI with ⟨a, b, aT, rfl, bR⟩ | ⟨a, rfl, bR⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact aT (ha.trans hb.symm)
        · have iO : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have aB : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp bR).1
          have eE : a6 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_right _ hu
            simpa [iO] using this
          rcases c7 with ⟨u, v, d3, rfl, ct⟩ | ⟨u, rfl, ct⟩
          · exfalso
            have eZ : ({u, v} : Finset ℕ) ⊆ {z1, a} := bd ▸ Finset.insert_subset_insert z1 eE
            have hu : u = z1 ∨ u = a := by simpa using eZ (by simp)
            have hv : v = z1 ∨ v = a := by simpa using eZ (by simp)
            have cf : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl d3 | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have ew := bj a (iO ▸ a7 x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ct
            rcases cf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ct.1 with h | h
              · exact dj (h.trans (aB ▸ ew.1))
              · exact dk (h.trans (aB ▸ ew.2))
            · rcases ct.1 with h | h
              · exact dj (h.trans (Nat.and_comm _ _ ▸ aB ▸ ew.1))
              · exact dk (h.trans (Nat.or_comm _ _ ▸ aB ▸ ew.2))
          · have cg : z1 = u := Finset.mem_singleton.mp (bd ▸ Finset.mem_insert_self z1 a6)
            have bS : ac = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp ct).1
              rwa [← cg] at this
            have hxt : x.tt = ac := by rw [bS, aB, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, iO]
            simp [QcF, QbF, hxt]
      | [x, y], _, _ =>
        have jv : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp aR).1
        have gQ : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ a6 := by simpa using hs0
        simp only [QcF, Qcz, QbF, Bool.or_eq_true, Nat.beq_eq, Qa8, QaP, Qea]
        have bk : ∀ u, u ∈ A1 ∪ a6 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← gQ] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases cI with ⟨a, b, aT, rfl, bR⟩ | ⟨a, rfl, bR⟩
        · have fI : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := bk a (Finset.mem_union_left _ (by simp))
            have hb := bk b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl aT | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have dJ : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at bR
            rcases fI with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact bR.1
            · rcases bR.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases c7 with ⟨u, v, d3, rfl, ct⟩ | ⟨u, rfl, ct⟩
          · have cX : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := bd ▸ Finset.mem_insert_self _ _
              simpa using this
            have cY : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases cX with rfl | rfl
              · have hv : v ∈ a6 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left d3.symm
                exact ⟨v, bk v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ a6 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left d3
                exact ⟨u, bk u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, aV⟩ := cY
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ct
            have fa : ac = z1 &&& w ∨ ac = z1 ||| w := by
              rcases aV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ct.1
              · rcases ct.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have aW : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases dJ with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases fa with h | h
            · right; right; left; rw [h, (aW x.tt y.tt).1]
            · left; rw [h, (aW x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (aW y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (aW y.tt x.tt).2.1]
            · left; rw [h, (aW x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (aW x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (aW y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (aW y.tt x.tt).2.2.2, Nat.or_comm]
          · have cg : z1 = u := Finset.mem_singleton.mp (bd ▸ Finset.mem_insert_self z1 a6)
            have bS : z1 = M ^^^ ac := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp ct).1
              rw [← cg] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases dJ with he | he
            · right; right; right; right; left; exact he.symm.trans bS
            · right; right; right; right; right; left; exact he.symm.trans bS
        · have fb : a = x.tt ∨ a = y.tt := bk a (Finset.mem_union_left _ (by simp))
          have aB : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp bR).1
          rcases c7 with ⟨u, v, d3, rfl, ct⟩ | ⟨u, rfl, ct⟩
          · have cX : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := bd ▸ Finset.mem_insert_self _ _
              simpa using this
            have cY : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases cX with rfl | rfl
              · have hv : v ∈ a6 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left d3.symm
                exact ⟨v, bk v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ a6 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left d3
                exact ⟨u, bk u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, aV⟩ := cY
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ct
            have fa : ac = z1 &&& w ∨ ac = z1 ||| w := by
              rcases aV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ct.1
              · rcases ct.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases fb with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have ew := bj x.tt (a7 x (by simp))
              rcases fa with h | h
              · exact dj (h.trans (aB ▸ ew.1))
              · exact dk (h.trans (aB ▸ ew.2))
            · rcases fa with h | h
              · right; right; right; right; right; right; left; exact (aB ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (aB ▸ h).symm
            · rcases fa with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (aB ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (aB ▸ h).symm
            · exfalso
              have ew := bj y.tt (a7 y (by simp))
              rcases fa with h | h
              · exact dj (h.trans (aB ▸ ew.1))
              · exact dk (h.trans (aB ▸ ew.2))
          · have cg : z1 = u := Finset.mem_singleton.mp (bd ▸ Finset.mem_insert_self z1 a6)
            have bS : ac = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp ct).1
              rwa [← cg] at h1
            have jw : a = ac := by rw [bS, aB, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases fb with rfl | rfl
            · left; exact jw
            · right; left; exact jw
      | [x, y, w], _, _ =>
        have fJ : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp aR
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have gR : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ a6 := by simpa using hs0
        have dK : (A1 ∪ a6).card = 3 := by
          rw [← gR, Finset.card_insert_of_notMem (by simp [fJ.1, fJ.2.1]),
              Finset.card_insert_of_notMem (by simp [fJ.2.2]), Finset.card_singleton]
        rcases cI with ⟨a, b, aT, rfl, bR⟩ | ⟨a, rfl, _⟩
        · rcases c7 with ⟨u, v, d3, rfl, ct⟩ | ⟨u, rfl, _⟩
          · have dL : a6.card = 1 := by
              have iP : (insert z1 a6).card = 2 := by rw [bd, Finset.card_pair d3]
              rw [Finset.card_insert_of_notMem eC] at iP; omega
            obtain ⟨c, gS⟩ := Finset.card_eq_one.mp dL
            subst gS
            have cf : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := bd ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := bd ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl d3 | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have fK : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [gR]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have gT : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at dK; have := Finset.card_insert_le a {b}; simp at this; omega
            have gU : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at dK; have := Finset.card_insert_le a {b}; simp at this; omega
            have fL : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := fK ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := fK ▸ by simp
              have fc : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := fK ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb fc
              rcases fc with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl aT
                | exact absurd rfl gT
                | exact absurd rfl gU
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at bR ct
            have fa : ac = z1 &&& c ∨ ac = z1 ||| c := by
              rcases cf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ct.1
              · rcases ct.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [QcF, Qcz, QbF, Bool.or_eq_true, Nat.beq_eq, Qa8, QaP]
            have iq : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases fL with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases bR.1 with rfl | rfl <;> rcases fa with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(iq x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(iq x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(iq x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(iq x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have ir : (insert z1 a6).card = 1 := by rw [bd, Finset.card_singleton]
            rw [Finset.card_insert_of_notMem eC] at ir
            have ju : a6.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) a6
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have dL : a6.card ≤ 1 := by
            rcases c7 with ⟨u, v, d3, rfl, _⟩ | ⟨u, rfl, _⟩
            · have iP : (insert z1 a6).card = 2 := by rw [bd, Finset.card_pair d3]
              rw [Finset.card_insert_of_notMem eC] at iP; omega
            · have ir : (insert z1 a6).card = 1 := by rw [bd, Finset.card_singleton]
              rw [Finset.card_insert_of_notMem eC] at ir; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) a6; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def Qan (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => Qad w.c l).sum
lemma QcP {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
  {l : ℕ} (hl : l < lanes.length) :
  Qan ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => Qai (lanes.getD l (0, 0)).1 t = true)).card := by
 induction ws with
 | nil => simp [Qan]
 | cons w ag ih =>
  have cV := List.nodup_cons.mp aR
  have bs := bu w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bu x (List.mem_cons_of_mem _ hx)
  have iht := ih cV.2 aG
  have ⟨ir, hcP⟩ := (QaQ bs).2 l hl
  simp only [Qan, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
  have hnm : w.tt ∉ (ag.map W.tt).toFinset.filter (fun t => Qai (lanes.getD l (0, 0)).1 t = true) :=
   fun hm => cV.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf : Qai (lanes.getD l (0, 0)).1 w.tt = true
  ·simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold Qan at iht; omega
  ·have hc0 : Qad w.c l = 0 := by
    by_contra bD; exact hf (hcP (by omega))
   simp only [hf, hc0, Nat.zero_add]; exact iht
def QbP (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
 pz < 64 ^ lanes.length ∧
 ∀ l < lanes.length,
  let M_l := (lanes.getD l (0, 0)).1
  let lb_l := (lanes.getD l (0, 0)).2
  Qad pz l ≤ 62 ∧
  ∃ u : ℕ, ∃ av : Finset ℕ,
   QaW (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
   (∀ w ∈ ws, Qaw M_l av (w.tt &&& M_l)) ∧
   Qad pz l + lb_l + Qan ws l = 32 + u + k
lemma QbH {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
  {k pz : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (ax : QbP avM_fn lanes k pz ws)
  (bB : Qao (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ k) :
  pz &&& Qaq lanes.length = Qaq lanes.length := by
 rw [QaR lanes.length pz ax.1]
 intro l hl
 have hmem : lanes.getD l (0, 0) ∈ lanes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
 obtain ⟨fM, gV, gW, hlb1, iQ⟩ := bL _ hmem
 obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
 have fN : ∀ t ∈ (ws.map W.tt).toFinset, Qaw (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
  intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact ay w hw
 obtain ⟨m, jx, iR⟩ := Qcn fM gV gW zs (ws.map W.tt).toFinset av bB fN
 have cO := QcQ bw iR
 have iS : (lanes.getD l (0, 0)).2 ≤ u + m := by
  by_contra hlt
  exact iQ (Qde cO (by omega))
 have bO := QcP aR bu hl
 omega
lemma QcV {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
      (c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qau d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah false ∨
       c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qau d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah true) →
      c ∈ Qbh ai aj af d ae sz ls pz ws a (wsep d a) pre (l1 ++ (b :: ah)) acc a5 := by
  intro l1; induction l1 with
  | nil =>
    intro acc a5 ah c hc
    simp only [List.nil_append, Qbh, List.mem_append, List.reverse_nil, Qb4, QaP, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc a5 ah c hc
    simp only [List.cons_append, Qbh, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
    simpa [List.reverse_cons, List.append_assoc, Qa2, QaP, Nat.or_assoc] using hc
lemma QcU {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (a5 : ℕ) (l1 ah : List W) (c : St),
      (c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah false ∨
       c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah true) →
      c ∈ Qa3 ai aj af d ae sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) acc a5 := by
  intro l0; induction l0 with
  | nil =>
    intro acc a5 l1 ah c hc
    simp only [List.nil_append, Qa3, List.mem_append, List.reverse_nil, Qb4, QaP, Nat.or_zero] at hc ⊢
    left; exact QcV l1 [] a5 ah c (by simpa using hc)
  | cons y ys ih =>
    intro acc a5 l1 ah c hc
    simp only [List.cons_append, Qa3, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) l1 ah c
    simpa [List.reverse_cons, List.append_assoc, Qa2, QaP, Nat.or_assoc] using hc
lemma Qek {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a : W} :
  ∀ (l0 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
   c ∈ Qcc ai aj af d ae sz ls pz ws a (Nat.lor a5 (Qau d l0)) ((l0.reverse ++ acc).reverse ++ ah) ah →
   c ∈ Qeq ai aj af d ae sz ls pz ws (l0 ++ (a :: ah)) acc a5 := by
 intro l0; induction l0 with
 | nil =>
  intro acc a5 ah c hc
  simp only [List.nil_append, Qeq, List.mem_append, List.reverse_nil, Qb4, QaP, Nat.or_zero] at hc ⊢
  left; exact hc
 | cons y ys ih =>
  intro acc a5 ah c hc
  simp only [List.cons_append, Qeq, List.mem_append]; right
  apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
  simpa [List.reverse_cons, List.append_assoc, Qa2, QaP, Nat.or_assoc] using hc
lemma QcO {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : Qan l1 l = Qan l2 l :=
 (hp.map _).sum_eq
lemma QcJ {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {k pz : ℕ} {ws r : List W} {a b nw : W} (ap : Bool)
  (a8 : WWF M ad lanes a) (bg : WWF M ad lanes b)
  (bT : nw.tt = if ap then a.tt ||| b.tt else a.tt &&& b.tt)
  (cE : nw.c = (if ap then a.a &&& b.a else a.a ||| b.a) ||| (if ap then a.b ||| b.b else a.b &&& b.b))
  (fO : nw.tt ∈ bopM M a.tt b.tt)
  (a9 : ws.Perm (a :: b :: r))
  (ax : QbP avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qad pz l)
  (a4 keepB : Bool) :
  let pz0 := (pz + (a.c &&& b.c)) - nw.c
  let pz' := match a4, keepB with
   | false, false => pz0
   | true, false => pz0 - a.c
   | false, true => pz0 - b.c
   | true, true => (pz0 - a.c) - b.c
  let cws := match a4, keepB with
   | false, false => nw :: r
   | true, false => nw :: a :: r
   | false, true => nw :: b :: r
   | true, true => nw :: a :: b :: r
  QbP avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qad pz0 l ≤ 62 ∧
   Qad pz0 l + Qad nw.c l = Qad pz l + Qad (a.c &&& b.c) l) := by
 have au := QaQ a8
 have aH := QaQ bg
 have eF : a.c &&& b.c < 64 ^ lanes.length := QaU au.1
 have fP : nw.c < 64 ^ lanes.length := by
  rw [cE]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
  ·exact Qa7 (Qa7 a8.ha.1 bg.ha.1) (QaU a8.hb.1)
  ·exact Qa7 (QaU a8.ha.1) (Qa7 a8.hb.1 bg.hb.1)
 have dm : ∀ l < lanes.length, Qad nw.c l ≤ 1 := by
  intro l hl; rw [cE]
  have h1 := (a8.ha.2 l hl).1; have h2 := (a8.hb.2 l hl).1
  have h3 := (bg.ha.2 l hl).1; have h4 := (bg.hb.2 l hl).1
  cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa6, QbO]
  ·exact Qex h1 h2 h3 h4
  ·exact QeQ h1 h2 h3 h4
 have dM : ∀ l < lanes.length, Qad (a.c &&& b.c) l ≤ 1 := by
  intro l hl; rw [Qa6]
  have h1 := (au.2 l hl).1; have h2 := (aH.2 l hl).1
  exact (QdT h1 h2).1
 have du := QbT lanes.length pz (a.c &&& b.c) ax.1 eF (fun l hl => by
  have := (ax.2 l hl).1; have := dM l hl; omega)
 have aM := Qak lanes.length (pz + (a.c &&& b.c)) nw.c du.1 fP (fun l hl => by
  rw [du.2 l hl]; have := bt l hl; have := dm l hl; omega)
 have hcl := QcZ a8 bg ap
 have ar : ∀ l < lanes.length, Qad ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
   31 ≤ Qad ((pz + (a.c &&& b.c)) - nw.c) l ∧
   Qad ((pz + (a.c &&& b.c)) - nw.c) l + Qad nw.c l = Qad pz l + Qad (a.c &&& b.c) l := by
  intro l hl
  rw [aM.2 l hl, du.2 l hl]
  have iu := (ax.2 l hl).1
  have jy := bt l hl
  have hcz := dm l hl
  have iT : Qad (a.c &&& b.c) l ≤ Qad nw.c l := by rw [cE]; exact hcl l hl
  omega
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaW (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: b :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qad ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + Qan (nw :: r) l = 32 + u' + k := by
  intro l hl
  obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have cu : b ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qan ws l = Qad a.c l + Qad b.c l + Qan r l := by
   rw [QcO a9 l]; simp only [Qan, List.map_cons, List.sum_cons]; omega
  have dN : Qan (nw :: r) l = Qad nw.c l + Qan r l := by
   simp only [Qan, List.map_cons, List.sum_cons]
  have ⟨_, _, eH⟩ := ar l hl
  have gX := (au.2 l hl).1; have iU := (aH.2 l hl).1
  by_cases hboth0 : Qad a.c l = 0 ∧ Qad b.c l = 0
  ·rcases Qb2 av (ay a aX) (ay b cu) fO with aS | ⟨a', ha', b', hb', dE, cH⟩
   ·refine ⟨u + 1, av, Qb3 bw, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact aS
     ·rw [hwa]; exact ay a aX
     ·rw [hwb]; exact ay b cu
     ·exact ay w (ch w hrw)
    ·have iV : Qad (a.c &&& b.c) l = 0 := by rw [Qa6, hboth0.1, hboth0.2]; rfl
     omega
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qcf bw ha' hb' dE cH, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     ·rw [hwa]; rcases ay a aX with h0 | h1 | hm
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
      ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     ·rw [hwb]; rcases ay b cu with h0 | h1 | hm
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
      ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     ·rcases ay w (ch w hrw) with h0 | h1 | hm
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
      ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    ·have iV : Qad (a.c &&& b.c) l = 0 := by rw [Qa6, hboth0.1, hboth0.2]; rfl
     omega
  ·have gY : Qad a.c l = 1 ∨ Qad b.c l = 1 := by omega
   have aS : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rcases gY with iv | hcb
    ·rcases (QaH _ _).mp ((au.2 l hl).2 iv) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaI, h0, Nat.zero_or]; exact ay b cu
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact ay b cu
      ·rw [QaI, h1, Nat.or_comm, Qa5 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
    ·rcases (QaH _ _).mp ((aH.2 l hl).2 hcb) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaI, h0, Nat.or_zero]; exact ay a aX
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ay a aX
      ·rw [QaI, h1, Qa5 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
   refine ⟨u, av, bw, ?_, ?_⟩
   ·intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hwb | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·rw [hwb]; exact ay b cu
    ·exact ay w (ch w hrw)
   ·have hrel := (Qey gX iU).2 gY
    rw [Qa6] at eH
    omega
 refine ⟨?_, aM.1, fun l hl => ⟨(ar l hl).1, (ar l hl).2.2⟩⟩
 cases a4 <;> cases keepB
 ·refine ⟨aM.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  exact ⟨(ar l hl).1, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), bQ⟩
 ·have jz := Qak lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c aM.1 aH.1
   (fun l hl => by have := (ar l hl).2.1; have := (aH.2 l hl).1; omega)
  refine ⟨jz.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fQ := (ar l hl).2.1; have hcb := (aH.2 l hl).1
  rw [jz.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have dl : Qan (nw :: b :: r) l = Qad b.c l + Qan (nw :: r) l := by
   simp only [Qan, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
 ·have cZ := Qak lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c aM.1 au.1
   (fun l hl => by have := (ar l hl).2.1; have := (au.2 l hl).1; omega)
  refine ⟨cZ.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fQ := (ar l hl).2.1; have iv := (au.2 l hl).1
  rw [cZ.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have dl : Qan (nw :: a :: r) l = Qad a.c l + Qan (nw :: r) l := by
   simp only [Qan, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
 ·have cZ := Qak lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c aM.1 au.1
   (fun l hl => by have := (ar l hl).2.1; have := (au.2 l hl).1; omega)
  have eI := Qak lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c cZ.1 aH.1
   (fun l hl => by rw [cZ.2 l hl]; have := (ar l hl).2.1; have := (au.2 l hl).1; have := (aH.2 l hl).1; omega)
  refine ⟨eI.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fQ := (ar l hl).2.1
  have iv := (au.2 l hl).1; have hcb := (aH.2 l hl).1
  rw [eI.2 l hl, cZ.2 l hl]
  refine ⟨by omega, u', av', hr', ci, ?_⟩
  have dl : Qan (nw :: a :: b :: r) l = Qad a.c l + Qad b.c l + Qan (nw :: r) l := by
   simp only [Qan, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
lemma QcW {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (cb : ∀ p ∈ lanes, p.1 &&& M = p.1)
  {k pz : ℕ} {ws r : List W} {a nw : W}
  (a8 : WWF M ad lanes a)
  (bT : nw.tt = M ^^^ a.tt) (cE : nw.c = a.c)
  (fR : nw.tt ∈ uopM M a.tt)
  (a9 : ws.Perm (a :: r))
  (ax : QbP avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qad pz l)
  (a4 : Bool) :
  let pz0 := pz - a.c
  let pz' := if a4 then pz0 - a.c else pz0
  let cws := if a4 then nw :: a :: r else nw :: r
  QbP avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qad pz0 l ≤ 62 ∧ Qad pz0 l = Qad pz l - Qad a.c l) := by
 have au := QaQ a8
 have aM := Qak lanes.length pz a.c ax.1 au.1 (fun l hl => by
  have := bt l hl; have := (au.2 l hl).1; omega)
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaW (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qad (pz - a.c) l + lb_l + Qan (nw :: r) l = 32 + u' + k := by
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qan ws l = Qad a.c l + Qan r l := by
   rw [QcO a9 l]; simp only [Qan, List.map_cons, List.sum_cons]
  have dN : Qan (nw :: r) l = Qad a.c l + Qan r l := by
   simp only [Qan, List.map_cons, List.sum_cons, cE]
  have gX := (au.2 l hl).1; have jy := bt l hl
  rw [aM.2 l hl]
  by_cases hca0 : Qad a.c l = 0
  ·rcases Qb1 (cb _ hmem) av (ay a aX) fR with aS | ⟨a', ha', cH⟩
   ·refine ⟨u + 1, av, Qb3 bw, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·exact ay w (ch w hrw)
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qce bw ha' cH, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [hwa]; rcases ay a aX with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    ·rcases ay w (ch w hrw) with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  ·have gZ : Qad a.c l = 1 := by omega
   have aS : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rw [bT, QbA (cb _ hmem)]
    rcases (QaH _ _).mp ((au.2 l hl).2 gZ) with h0 | h1
    ·right; left; rw [h0, Nat.xor_zero]
    ·left; rw [h1, Nat.xor_self]
   refine ⟨u, av, bw, ?_, by omega⟩
   intro w hw; simp only [List.mem_cons] at hw
   rcases hw with rfl | hwa | hrw
   ·exact aS
   ·rw [hwa]; exact ay a aX
   ·exact ay w (ch w hrw)
 refine ⟨?_, aM.1, fun l hl => ⟨by rw [aM.2 l hl]; have := (ax.2 l hl).1; omega, aM.2 l hl⟩⟩
 cases a4 <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·refine ⟨aM.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  exact ⟨by rw [aM.2 l hl]; have := (ax.2 l hl).1; omega, u', av', hr',
   fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), bQ⟩
 ·have cZ := Qak lanes.length (pz - a.c) a.c aM.1 au.1
   (fun l hl => by rw [aM.2 l hl]; have := bt l hl; have := (au.2 l hl).1; omega)
  refine ⟨cZ.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ax.2 l hl).1; have jy := bt l hl; have iv := (au.2 l hl).1
  rw [cZ.2 l hl, aM.2 l hl]
  refine ⟨by omega, u', av', hr', ci, ?_⟩
  have dl : Qan (nw :: a :: r) l = Qad a.c l + Qan (nw :: r) l := by
   simp only [Qan, List.map_cons, List.sum_cons]; omega
  rw [aM.2 l hl] at bQ
  omega
lemma Qfl {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
    (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
    (ax : QbP avM_fn lanes (k + 3) pz ws)
    (aO : QbX (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset)
    (bv : zs.length ≤ k + 3) (iF : ws.map W.tt ≠ [ac]) :
    ∃ c ∈ Qdc M (2 ^ ad.length - 1) (Qaq lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
        QbP avM_fn lanes (k + 2) c.pz c.ws ∧
        QbX (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
  have bB := QaG aO
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := Qbc aR aO
    exact absurd (by simp [hx]) iF
  | cons z zs' =>
    rcases aO with ⟨s', ⟨A, ag, bA, da, aU, hs, rfl⟩, b7⟩
    have bl := QaG b7
    have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
    have c4 : zs'.length ≤ k + 2 := by simp only [List.length_cons] at bv; omega
    have dO := QaA bl
    rw [Finset.card_insert_of_notMem bN] at dO
    have bt : ∀ l < lanes.length, 32 ≤ Qad pz l :=
      (QaR lanes.length pz ax.1).mp (QbH bL aR bu ax bB bv)
    let aj := 2 ^ ad.length - 1
    let gd := Qaq lanes.length
    have bh : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
        (cws.map W.tt).toFinset = insert z ag →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ QbY aj chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws cA aP bO hT hS
      unfold QbY; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := Qcj hp cA aP (bO ▸ bl) c4 (hS rfl)
          simp [hd, aj]
      · have h0 := Qbl hp cA aP (bO ▸ bl) c4 (hT rfl)
        simp [h0, aj]
    rcases bA with ⟨a_tt, b_tt, fS, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have bF : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have cP : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, dP, rfl⟩ := List.mem_map.mp bF
      obtain ⟨wb, dQ, rfl⟩ := List.mem_map.mp cP
      have h7 : wa ≠ wb := fun he => fS (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 ah : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: ah))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ ag →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
            (cws.map W.tt).toFinset = insert z ag → Qau d cws = aj) →
          ∃ c ∈ Qa3 M aj gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
              QbP avM_fn lanes (k + 2) c.pz c.ws ∧
              QbX (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 ah hws aD cH eJ fT
        let r := l0 ++ l1 ++ ah
        have a9 : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: ah)))).Perm (a :: (l0 ++ (l1 ++ (b :: ah)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: ah))).Perm (b :: (l0 ++ l1 ++ ah)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := ah))
          exact p1.trans (p2.cons a)
        have bX : ((a :: b :: r).map W.tt).Nodup := (a9.map W.tt).nodup_iff.mp aR
        have bf : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp bX).1 (List.mem_cons_of_mem _ hm)
        have ce : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp bX).2).1
        have cj : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp bX).2).2
        have dE : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp bX).1 (by simp [he])
        have fU : ws.length = r.length + 2 := by simpa using a9.length_eq
        have a8 : WWF M ad lanes a := bu a (a9.mem_iff.mpr (by simp))
        have bg : WWF M ad lanes b := bu b (a9.mem_iff.mpr (by simp))
        have aG : ∀ w ∈ r, WWF M ad lanes w := fun w hw => bu w (a9.mem_iff.mpr (by simp [hw]))
        have aN := Finset.mem_filter.mp cH
        have iW : Qbd M z ws = true :=
          QcX aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
        have fV : Qc5 ls a.tt b.tt z = true := Qf8 ls a.tt b.tt z eJ
        have h8 : ∃ ap : Bool, z = if ap then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at aN
          rcases aN.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨ap, bE⟩ := h8
        let zlo := if ap then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if ap then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if ap then a.a &&& b.a else a.a ||| b.a
        let zb := if ap then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have b4 : WWF M ad lanes nw := by
          cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst bE; exact Qj4 a8 bg
          · subst bE; exact QkL a8 bg
        have bM : ∀ v, v ∈ r.map W.tt ↔ v ∈ ag ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have dR : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(a9.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ ag := by
            rw [← dR, ← aD]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => bf (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => ce (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let a4 : Bool := decide (a.tt ∈ ag)
        let keepB : Bool := decide (b.tt ∈ ag)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have fW := QcJ (nw := nw) ap a8 bg bE rfl cH a9 ax bt a4 keepB
        have bi := fW.1
        have bn := fW.2.1
        have dv : ∃ cws cpz,
            cws = (match a4, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match a4, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M ad lanes w) ∧
            (cws.map W.tt).toFinset = insert z ag ∧ cws.length ≤ k + 3 := by
          have ck : z ∉ r.map W.tt := fun hm => bN (bM z |>.mp hm).1
          have dn : z ≠ a.tt := fun he => aU (aD ▸ by simp [he])
          have fd : z ≠ b.tt := fun he => aU (aD ▸ by simp [he])
          cases hka : a4 <;> cases hkb : keepB
          · have ha' : a.tt ∉ ag := by simpa [a4] using hka
            have hb' : b.tt ∉ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨ck, cj⟩
            have b5 : ((nw :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have aE : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b5, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b4; exact aG w hw, b5, aE⟩
          · have ha' : a.tt ∉ ag := by simpa [a4] using hka
            have hb' : b.tt ∈ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, fd, ck], List.nodup_cons.mpr ⟨ce, cj⟩⟩
            have b5 : ((nw :: b :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have aE : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b5, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b4; rcases List.mem_cons.mp hw with rfl | hw; exact bg; exact aG w hw, b5, aE⟩
          · have ha' : a.tt ∈ ag := by simpa [a4] using hka
            have hb' : b.tt ∉ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, dn, ck], List.nodup_cons.mpr ⟨bf, cj⟩⟩
            have b5 : ((nw :: a :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have aE : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b5, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b4; rcases List.mem_cons.mp hw with rfl | hw; exact a8; exact aG w hw, b5, aE⟩
          · have ha' : a.tt ∈ ag := by simpa [a4] using hka
            have hb' : b.tt ∈ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, dn, fd, ck], List.nodup_cons.mpr ⟨by simp [dE, bf], List.nodup_cons.mpr ⟨ce, cj⟩⟩⟩
            have b5 : ((nw :: a :: b :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have aE : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b5, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b4; rcases List.mem_cons.mp hw with rfl | hw; exact a8; rcases List.mem_cons.mp hw with rfl | hw; exact bg; exact aG w hw, b5, aE⟩
        obtain ⟨cws, cpz, b9, bo, cA, aP, bO, aE⟩ := dv
        have bG : QbP avM_fn lanes (k + 2) cpz cws := by rw [b9, bo]; exact bi
        have aY : cpz &&& gd = gd := QbH bL cA aP bG (bO ▸ bl) c4
        have bY : pz0 &&& gd = gd := by
          rw [QaR lanes.length pz0 bn]
          intro l hl
          have eK := (QaR lanes.length cpz bG.1).mp aY l hl
          have iw : Qad cpz l ≤ Qad pz0 l := by
            rw [bo]
            have au := QaQ a8; have aH := QaQ bg
            have fQ : ∀ j < lanes.length, 31 ≤ Qad pz0 j := by
              intro j hj
              have hq : Qad pz0 j + Qad nw.c j = Qad pz j + Qad (a.c &&& b.c) j := (fW.2.2 j hj).2
              have := bt j hj
              have := (QaQ b4).2 j hj |>.1
              omega
            cases a4 <;> cases keepB
            · exact le_refl _
            · rw [(Qak lanes.length pz0 b.c bn aH.1 (fun j hj => by
                have := fQ j hj; have := (aH.2 j hj).1; omega)).2 l hl]; omega
            · rw [(Qak lanes.length pz0 a.c bn au.1 (fun j hj => by
                have := fQ j hj; have := (au.2 j hj).1; omega)).2 l hl]; omega
            · have cZ := Qak lanes.length pz0 a.c bn au.1 (fun j hj => by
                have := fQ j hj; have := (au.2 j hj).1; omega)
              have eI := Qak lanes.length (pz0 - a.c) b.c cZ.1 aH.1 (fun j hj => by
                rw [cZ.2 j hj]; have := fQ j hj; have := (au.2 j hj).1; have := (aH.2 j hj).1; omega)
              rw [eI.2 l hl, cZ.2 l hl]; omega
          omega
        have dw : Qau d cws = aj := fT cws cA aP bO
        have bU : Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah) = Qau d r := by
          simp [r, Qdh, Nat.or_assoc]
        have h9 : ⟨z, cpz, cws⟩ ∈ Qa0 M aj gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) r ah ap := by
          unfold Qa0
          have cv : Qc5 ls a.tt b.tt (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qa8, QaP, ← bE] using fV
          have fe : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if ap then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if ap then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, Qa8, QaP, pz0, nw, zc, za, zb] using bY
          have fX : Qbd M (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qa8, QaP, ← bE] using iW
          simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fX]
          have dx : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr bY
          have cl : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah)) (if d then zs1 else zs0) =
              wsep d nw ||| Qau d r := by
            rw [bU, QaP, Nat.or_comm]; cases d <;> rfl
          have db : (⟨if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if ap then Nat.land a.a b.a else Nat.lor a.a b.a,
              if ap then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if ap then Nat.land a.a b.a else Nat.lor a.a b.a) (if ap then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases ap <;> simp [nw, bE, zlo, zhi, zs1, zs0, za, zb, zc]
          have hG : (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases ap <;> simp [bE]
          have eM : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if ap then Nat.land a.a b.a else Nat.lor a.a b.a) (if ap then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases ap <;> rfl
          simp only [eM, dx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have dS : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah))
              (if d then Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| Qau d r := by
            cases ap <;> simpa [zlo, zhi, zs1, zs0, Qa8, QaP, Qea] using cl
          rw [db, hG, dS]
          simp only [List.mem_append]
          cases hka : a4 <;> cases hkb : keepB <;> simp only [hka, hkb] at b9 bo
          · subst b9; subst bo
            left; left; left
            have b6 : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at aE; omega)
            have bH : Nat.beq (wsep d nw ||| Qau d r) aj = true := by simpa [Nat.beq_eq, Qa2] using dw
            simp only [b6, bH, Bool.and_self, ↓reduceIte]
            exact bh false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) cA aP bO (by simp)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst b9; subst bo
            left; right
            have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d b)) aj = true := by
              rw [Nat.beq_eq, QaP, ← dw, Qa2, Qa2]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qau d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [b6, cn, bH, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst b9; subst bo
            left; left; right
            have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d a)) aj = true := by
              rw [Nat.beq_eq, QaP, ← dw, Qa2, Qa2]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qau d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [b6, cn, bH, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst b9; subst bo
            right
            have b6 : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr aY
            simp only [b6, cn, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have dT : ⟨z, cpz, cws⟩ ∈ Qa3 M aj gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have fY : ⟨z, cpz, cws⟩ ∈ Qa3 M aj gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) [] 0 := by
            apply QcU l0 [] 0 l1 ah ⟨z, cpz, cws⟩
            have iX : rOfW (l0.reverse ++ []) l1.reverse ah = r := by simp [rOfW, r]
            rw [iX]
            cases ap
            · exact Or.inl h9
            · exact Or.inr h9
          rwa [← hws] at fY
        exact ⟨⟨z, cpz, cws⟩, dT, zs', c4, cA, aP, bG, bO ▸ b7⟩
      unfold Qdc; simp only [QdP]
      split_ifs with htight dH
      · have iY : ws.length = k + 4 := Nat.beq_eq.mp htight
        have co : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
            (cws.map W.tt).toFinset = insert z ag → Qau false cws = aj := by
          intro cws cA aP bO
          have d0 : ws.length ≤ ag.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) ag
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hH : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup cA, bO, Finset.card_insert_of_notMem bN]; omega
          exact Qbl hp cA aP (bO ▸ bl) c4 hH
        have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := QeA dP dQ h7
        · exact go hws hs hz bV co
        · exact go hws (by rw [hs, Finset.pair_comm]) (QeO M wa.tt wb.tt ▸ hz) (by tauto) co
      · exfalso
        have h0 := Qbl hp aR bu bB bv (Nat.beq_eq.mp htight)
        simp [h0] at dH
      · have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := QeA dP dQ h7
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz bV (fun _ _ aP bO => Qbk hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (QeO M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ aP bO => Qbk hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have bF : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, aX, rfl⟩ := List.mem_map.mp bF
      have aN := Finset.mem_filter.mp hz
      have bJ : z = M ^^^ a.tt := Finset.mem_singleton.mp aN.1
      have fZ : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) ag; rw [Finset.card_singleton] at this; omega
      have iW : Qbd M z ws = true :=
        QcX aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
      have gf : QdK ls a.tt z = true := QfF ls a.tt z (by
        rcases da with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, ah, hws⟩ := List.append_of_mem aX
      let r := l0 ++ ah
      have a9 : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have dU : ((a :: r).map W.tt).Nodup := (a9.map W.tt).nodup_iff.mp aR
      have bf : a.tt ∉ r.map W.tt := (List.nodup_cons.mp dU).1
      have cj : (r.map W.tt).Nodup := (List.nodup_cons.mp dU).2
      have fU : ws.length = r.length + 1 := by simpa using a9.length_eq
      have a8 : WWF M ad lanes a := bu a aX
      have aG : ∀ w ∈ r, WWF M ad lanes w := fun w hw => bu w (a9.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, aj ^^^ a.lo, aj ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have b4 : WWF M ad lanes nw := by
        subst bJ
        exact Qj3 (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (bL p h).1) a8
      have bM : ∀ v, v ∈ r.map W.tt ↔ v ∈ ag ∧ v ≠ a.tt := by
        intro v
        have dR : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(a9.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ ag := by rw [← dR, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have bD : v ≠ a.tt := fun h => bf (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 bD
          · exact ⟨hr, bD⟩
        · rintro ⟨hv, bD⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 bD
          · exact hr
      let a4 : Bool := decide (a.tt ∈ ag)
      have fW := QcW (nw := nw) (fun p h => (bL p h).1) a8 bJ rfl hz a9 ax bt a4
      have bi := fW.1
      have bn := fW.2.1
      have ck : z ∉ r.map W.tt := fun hm => bN (bM z |>.mp hm).1
      have dn : z ≠ a.tt := fun he => aU (hs ▸ by simp [he])
      let cws := if a4 then nw :: a :: r else nw :: r
      let cpz := if a4 then (pz - a.c) - a.c else pz - a.c
      have aJ : (cws.map W.tt).Nodup := by
        cases hka : a4 <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨ck, cj⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, dn, ck], List.nodup_cons.mpr ⟨bf, cj⟩⟩
      have aP : ∀ w ∈ cws, WWF M ad lanes w := by
        cases hka : a4 <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact b4; exact aG w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact b4; rcases List.mem_cons.mp hw with rfl | hw; exact a8; exact aG w hw
      have bO : (cws.map W.tt).toFinset = insert z ag := by
        cases hka : a4 <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ ag := by simpa [a4] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ ag := by simpa [a4] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have aE : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, bO, Finset.card_insert_of_notMem bN]; omega
      have aY : cpz &&& gd = gd := QbH bL aJ aP bi (bO ▸ bl) c4
      have bY : (pz - a.c) &&& gd = gd := by
        rw [QaR lanes.length (pz - a.c) bn]
        intro l hl
        have eK := (QaR lanes.length cpz bi.1).mp aY l hl
        cases hka : a4 <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at eK
        · exact eK
        · have au := QaQ a8
          have cZ := Qak lanes.length (pz - a.c) a.c bn au.1
            (fun j hj => by rw [(fW.2.2 j hj).2]; have := bt j hj; have := (au.2 j hj).1; omega)
          rw [cZ.2 l hl] at eK; omega
      have dw : Qau true cws = aj := Qbk hp aP (bO ▸ bl)
      have bU : Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true ah) = Qau true r := by
        simp [r, Qdh]
      have hun : ⟨z, cpz, cws⟩ ∈ Qcc M aj gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (Qau true l0)) r ah := by
        unfold Qcc
        have cv : QdK ls a.tt (Nat.xor M a.tt) = true := by simpa [Qea, ← bJ] using gf
        have fe : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr bY
        have fX : Qbd M (Nat.xor M a.tt) ws = true := by simpa [Qea, ← bJ] using iW
        simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fe, fX, List.mem_append]
        have db : (⟨Nat.xor M a.tt, Nat.xor aj a.lo, Nat.xor aj a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, bJ]
        have cl : Nat.lor (Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true ah)) a.s1 = wsep true nw ||| Qau true r := by
          rw [bU, QaP, Nat.or_comm]; rfl
        rw [db, cl, show Nat.xor M a.tt = z from bJ.symm]
        cases hka : a4 <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at aJ aP bO aE aY dw ⊢
        · left
          have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr fZ
          have bH : Nat.beq (wsep true nw ||| Qau true r) aj = true := by simpa [Nat.beq_eq, Qa2] using dw
          simp only [b6, bH, Bool.and_self, ↓reduceIte]
          exact bh (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) aJ aP bO
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have b6 : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
          have cn : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr aY
          simp only [b6, cn, Bool.and_self, ↓reduceIte]
          exact bh (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) aJ aP bO
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have eN : ⟨z, cpz, cws⟩ ∈ Qeq M aj gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have fY : ⟨z, cpz, cws⟩ ∈ Qeq M aj gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: ah)) [] 0 := by
          apply Qek l0 [] 0 ah ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at fY
      unfold Qdc; simp only [QdP]
      have eO : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [eO, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ eN, zs', c4, aJ, aP, bi, bO ▸ b7⟩
theorem Qfq (step source : ℕ) : Qbw step source 0 0 := by
 intro r
 simp
theorem QeJ (step source : ℕ) : Qbw step source source 1 := by
 intro r
 simp
theorem QcK {step src a b n m : ℕ}
  (ha : Qbw step src a n) (hb : Qbw step src b m) :
  Qbw step src (a ||| (b >>> (n * step))) (n + m) := by
 intro r
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
 constructor
 ·rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
  ·exact ⟨j, by omega, h⟩
  ·refine ⟨n+j, by omega, ?_⟩
   simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
 ·rintro ⟨j, hj, h⟩
  by_cases hlt : j < n
  ·exact Or.inl ⟨j, hlt, h⟩
  ·right
   refine ⟨j-n, by omega, ?_⟩
   have he : n + (j-n) = j := by omega
   have hw : r + j*step = n*step+r+(j-n)*step := by
    conv_lhs => rw [← he, Nat.add_mul]
    ac_rfl
   rwa [← hw]
theorem Qb6 (s x n : ℕ) : Qbw s x (QbU s x n) n := by
 induction n with
 | zero => exact Qfq _ _
 | succ n ih => exact QcK ih (QeJ _ _)
theorem QdQ (s x f n : ℕ) : Qbw s x (Qcu s x f n) n := by
 induction f generalizing n with
 | zero => exact Qb6 _ _ _
 | succ f ih =>
  simp only [Qcu]
  split
  ·exact Qb6 _ _ _
  ·have h := QcK (ih (n/2)) (ih (n/2))
   split
   ·rename_i hn
    have iZ : n/2+n/2 = n := by omega
    rwa [iZ] at h
   ·rename_i hn
    have iZ : n/2+n/2+1 = n := by omega
    have hh := QcK h (QeJ s x)
    rwa [iZ] at hh
theorem Qbx (step n x r : ℕ) :
  (QfN step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
 QdQ step x 5 n r
theorem Qbs (d n r : ℕ) :
  (Qac d n).testBit r = true ↔ ∃ i < n, r=i*d := by
 induction n with
 | zero => simp [Qac]
 | succ n ih =>
  rw [Qac, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  ·rintro (⟨i, hi, h⟩ | he)
   ·exact ⟨i, by omega, h⟩
   ·exact ⟨n, by omega, he.symm⟩
  ·rintro ⟨i, hi, h⟩
   by_cases hl : i < n
   ·exact Or.inl ⟨i, hl, h⟩
   ·have : i = n := by omega
    subst i
    exact Or.inr h.symm
theorem Qd4 {n d x y : ℕ}
  (h : QbD (Qac d n) d x &&& QbD (Qac d n) d y ≠ 0) :
  ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbD, Nat.testBit_land, Bool.and_eq_true, Qbs, Qbx, Nat.mul_one] at hr
 obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
 subst r
 exact ⟨i,hi,hx,hy⟩
theorem Qd5 {n d x y : ℕ}
  (h : QbE n d x &&& QbE n d y ≠ 0) :
  ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbE, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Qbx] at hr
 obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
 exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem QaJ (ps ns : List ℕ) : (Qav ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [Qav]
  | cons p ps ih => change (ns.map _ ++ Qav ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Qci {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  i * ns.length + j < (Qav ps ns).length := by
 rw [QaJ]
 calc
  _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
  _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem Qcb {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  (Qav ps ns)[i * ns.length + j]'(Qci hi hj) = (ps[i],ns[j]) := by
 induction ps generalizing i with
 | nil => simp at hi
 | cons p ps ih =>
  cases i with
  | zero =>
   simp only [Qav, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
   rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
  | succ i =>
   have h' : i < ps.length := by simpa using hi
   have hh := ih h'
   simp only [Qav, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
   rw [List.getElem_append_right (by simp; omega)]
   simpa only [Qav,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh
def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d
structure Q2Fact (ad : List (ℕ × ℕ)) (s : Finset ℕ) where
 word : ℕ
 color : ℕ → Option Bool
 mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
 covers : ∀ i j, (i,j) ∈ ad → word.testBit i ≠ word.testBit j ∨
  ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QeS (ad : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
 ∀ i j, (i,j) ∈ ad → ∃ w ∈ s, QDir (sg w) w i j
theorem QdF {ps s sg} (h : QeS ps s sg) : Nonempty (Q2Fact ps s) := by
 refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
 ·intro i j hh; simp [QDir] at hh
 ·intro i j eP; obtain ⟨w,hw,hd⟩ := h i j eP; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem QdD {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
 obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem Qdr {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
  QDir d a i j ∨ QDir d b i j := by
 cases d
 ·exact QeP M i j a b z hz h
 ·exact Qcy M i j a b z hz h
theorem Qi6 {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
  (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
  Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let color := fun w => if w = a ∨ w = b then old.color z else old.color w
 have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
   (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases Qdr hz hd with ha | hb
   ·exact ⟨a,by simp,by simp [color,hc],ha⟩
   ·exact ⟨b,by simp,by simp [color,hc],hb⟩
  ·have hna : w ≠ a := fun e => na (e ▸ hw)
   have hnb : w ≠ b := fun e => nb (e ▸ hw)
   exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
 refine ⟨⟨old.word,color,?_,?_⟩⟩
 ·intro i j hq
  obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
  exact move hw hc hd
 ·intro i j eP; rcases old.covers i j eP with hq | ⟨w,hw,d,hc,hd⟩
  ·exact Or.inl hq
  ·obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩
theorem Qf7 {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
  (hz : z ∈ uopM M a) (old : QeS ps (insert z r) sg) :
  Nonempty (Q2Fact ps (insert a r)) := by
 let c := fun v => if v = a then none else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·exact Or.inl (Qe8 M i j (hm _ eP).1 (hm _ eP).2 a v hz (QdD hd))
 ·by_cases eq : v = a
  ·exact Or.inl (eq ▸ QdD hd)
  ·exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem QdE {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (aT : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
  (old : QeS ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·rcases Qdr hz hd with ha | hb'
  ·exact Or.inl (QdD ha)
  ·exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm aT],hb'⟩
 ·by_cases ea : v = a
  ·exact Or.inl (ea ▸ QdD hd)
  ·refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
   by_cases eb : v = b
   ·subst v; simp [c,Ne.symm aT,hb hv]
   ·simp [c,ea,eb]
theorem Qdg {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ p ∈ ps, ac.testBit p.1 = true ∧ ac.testBit p.2 = false)
  (h : Qao (bopM M) (uopM M) ac zs s) (hc : s.card = zs.length+1) :
  QeS ps s (fun _ => true) := by
 intro i j him
 exact Qbr (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => Qdr hz h) h hc
theorem QbB {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (h : Qao (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card) : ∃ sg, QeS ps s sg := by
 have card := QaA h
 by_cases eq : s.card = zs.length+1
 ·exact ⟨_,Qdg (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
 ·obtain ⟨R,S,hR,hS,hd,fc⟩ := Qbu hp zs s h (by omega)
  refine ⟨fun w => decide (w ∈ R),?_⟩
  intro i j hm
  obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
  rcases fc idx hi with ⟨w,hw,hI⟩ | ⟨w,hw,hI⟩
  ·exact ⟨w,hR hw,by simpa [QDir,he,hw] using hI⟩
  ·have nr := Finset.disjoint_right.mp hd hw
   exact ⟨w,hS hw,by simpa [QDir,he,nr] using hI⟩
theorem QeY {M ac : ℕ} {ps : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {s : Finset ℕ}
  (h : Qao (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card+1) :
  Nonempty (Q2Fact ps s) := by
 induction zs generalizing s with
 | nil =>
  obtain ⟨sg,hs⟩ := QbB hp h (by simp); exact QdF hs
 | cons z zs ih =>
  by_cases small : (z::zs).length ≤ s.card
  ·obtain ⟨sg,hs⟩ := QbB hp h small; exact QdF hs
  have aK : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
  rcases h with ⟨s',⟨F,r,bA,aU,hs,rfl⟩,ht⟩
  have znot : z ∉ r := fun hz => aU (hs ▸ Finset.mem_union_right _ hz)
  have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
  rcases bA with ⟨a,b,aT,rfl,hz⟩ | ⟨a,rfl,hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   rw [aD] at aK ⊢
   by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
   ·have rc : r.card = zs.length := by simpa [ha,hb] using aK
    exact QdE aT hz (fun _ => rfl) (Qdg (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hJ⟩ := QbB hp ht (by omega)
    exact QdE aT hz (fun h => (hb h).elim) hJ
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hJ⟩ := QbB hp ht (by omega)
    have cH : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
    rw [Finset.insert_comm a b]
    exact QdE (Ne.symm aT) cH (fun h => (ha h).elim) hJ
   ·have rc : r.card+1+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨ft⟩ := ih ht (by omega)
    exact Qi6 ha hb hz ft
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   rw [aD] at aK ⊢
   have rc : zs.length ≤ r.card+1 := by rw [← aK]; exact Finset.card_insert_le _ _
   obtain ⟨sg,hJ⟩ := QbB hp ht (by omega)
   exact Qf7 (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hJ
def Qf3 (s : Finset ℕ) (w i j : ℕ) : Prop :=
 ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem QeV {ps s w i j} (q : Q2Fact ps s) (hu : Qf3 s w i j)
  (diff : q.word.testBit i ≠ q.word.testBit j) :
  q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
 cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
  have eq := hu v hv (by simp [v0,v1])
  subst w; exact ⟨vc,v0.symm,v1.symm⟩
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
  have eq := hu v hv (by simp [v1,v0])
  subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem QdC {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : Qf3 s w i j) :
  (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
  (∃ d, q.color w = some d ∧ QDir d w i j) := by
 rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
 ·exact Or.inl (QeV q hu hd)
 ·have eq := hu v hv (QdD vd)
  subst w; exact Or.inr ⟨d,vc,vd⟩
theorem QdX {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
  (hu : Qf3 s w i j) (et : Qf3 s w i' j') (opp : w.testBit i ≠ w.testBit i') :
  q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
 rcases QdC q hp hu with hh | ⟨d,hd,hi,_⟩
 ·exact hh.2
 ·rcases QdC q hp' et with hh | ⟨d',hI,gg,_⟩
  ·simp [hd] at hh
  ·have he : d = d' := Option.some.inj (hd.symm.trans hI)
   exact (opp (hi.trans (he.trans gg.symm))).elim
theorem Qeb {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
  (Qap ws).1.testBit r = true := by
 induction ws with
 | nil => simp at hm
 | cons a t ih =>
  rw [Qap, Nat.testBit_lor, Bool.or_eq_true]
  rcases List.mem_cons.mp hm with he | ht
  ·subst w; exact Or.inl hw
  ·exact Or.inr (ih ht)
theorem QcR {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (bD : a ≠ b)
  (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (Qap ws).2.testBit r = true := by
 induction ws with
 | nil => simp at ha
 | cons w t ih =>
  rw [Qap, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
  rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
  ·exact False.elim (bD (e1.trans e2.symm))
  ·subst a; exact Or.inl ⟨h1,Qeb t2 h2⟩
  ·subst b; exact Or.inl ⟨h2,Qeb t1 h1⟩
  ·exact Or.inr (ih t1 t2)
theorem QeC {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (Qc4 d (Qbf dup w)).testBit r = true) :
  w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
 cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
  simp_all [Qc4,Qbf,Nat.testBit_xor]
theorem Qf5 (d : Bool) (a b : ℕ × ℕ) :
  Qc4 d (QeX a b) = Qc4 d a ||| Qc4 d b := by cases d <;> rfl
theorem Qd0 {dup r : ℕ} {ws : List W} {d : Bool} :
  (Qc4 d (Qba dup ws)).testBit r = true →
  ∃ w ∈ ws, (Qc4 d (Qbf dup w)).testBit r = true ∧ Qc4 (!d) (Qbf dup w) ≠ 0 := by
 induction ws with
 | nil => cases d <;> simp [Qba,Qc4]
 | cons w t ih =>
  intro h
  simp only [Qba] at h
  split at h
  ·obtain ⟨u,ht,hb,hm⟩ := ih h
   exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
  ·rename_i hn
   rw [Qf5,Nat.testBit_lor,Bool.or_eq_true] at h
   rcases h with hw | ht
   ·refine ⟨w,List.mem_cons_self,hw,?_⟩
    cases d <;> simp_all [Qc4,Bool.or_eq_true]
   ·obtain ⟨u,hu,hb,hm⟩ := ih ht
    exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem Qcl {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
  (h : (Qc4 d (Qbf (Qap ws).2 w)).testBit r = true) : QbJ ws w r d := by
 obtain ⟨hw,hd,h0⟩ := QeC h
 refine ⟨hm,hw,h0,?_⟩
 intro u hu hb
 by_contra hn
 have hh := QcR hu hm hn hb hw
 simp_all
theorem QdY {ws : List W} {r : ℕ} {d : Bool}
  (h : (Qc4 d (Qbv ws)).testBit r = true) :
  ∃ w, QbJ ws w r d ∧ ∃ s, QbJ ws w s (!d) := by
 obtain ⟨w,hm,hw,hn⟩ := Qd0 h
 obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
 exact ⟨w,Qcl hm hw,s,Qcl hm hs⟩
theorem Qeo {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
  (hp : ∀ i < n, ∀ j < d, (Qbv ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
  (hn : ∀ i < n, ∀ j < d, (Qbv ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
  Qdb n d (Qac d n) ws = true := by
 simp only [Qdb,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·by_contra h
  obtain ⟨i,hi,⟨j,hj,h1⟩,j',hV,h2⟩ := Qd4 h
  have := (hp i hi j hj h1).1
  have := (hn i hi j' hV h2).1
  simp_all
 ·by_contra h
  obtain ⟨j,hj,⟨i,hi,h1⟩,i',gg,h2⟩ := Qd5 h
  have := (hp i hi j hj h1).2
  have := (hn i' gg j hj h2).2
  simp_all
theorem QbN {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
  (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QbJ ws w r d) :
  ∃ hr : r < ps.length,
   Qf3 (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
 obtain ⟨hm,h1,h0,hu⟩ := hp
 rw [QaK (hf w hm)] at h1
 by_cases hr : r < ps.length
 ·rw [dite_eq_left hr] at h1
  rw [QaB (hf w hm),dite_eq_left hr] at h0
  refine ⟨hr,?_,?_⟩
  ·intro v hv bD
   obtain ⟨u,j0,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
   have hot : u.s1.testBit r = true := by
    rw [QaK (hf u j0),dite_eq_left hr]
    simpa using bD
   exact congrArg W.tt (hu u j0 hot)
  ·unfold QDir
   cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
 ·simp [hr] at h1
theorem Qch {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (Qav ps ns) lanes v)
  {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
  (h : (Qc4 d (Qbv ws)).testBit (i*ns.length+j) = true) :
  q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
 obtain ⟨v,pv,r,pr⟩ := QdY h
 obtain ⟨_,u1,d1⟩ := QbN hf pv
 obtain ⟨hr,u2,d2⟩ := QbN hf pr
 rw [Qcb hi hj] at u1 d1
 have hm : (ps[i],ns[j]) ∈ Qav ps ns := Qcb hi hj ▸ List.getElem_mem (Qci hi hj)
 have hm' := List.getElem_mem hr
 have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (Qav ps ns)[r].1 := by
  rw [d1.1, d2.1]; cases d <;> decide
 obtain ⟨dV,gh⟩ := QdX q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
 exact ⟨dV.trans d1.1,gh.trans d1.2⟩
theorem QdZ {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaF M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaF M t ak) lanes v) :
  Qdb (Qbg M t ak).length (QaX M t ak).length
   (Qac (QaX M t ak).length (Qbg M t ak).length) ws = true := by
 let ps := Qbg M t ak; let ns := QaX M t ak
 let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
 let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
 apply Qeo rows cols
 ·intro i hi j hj h
  have hh := Qch (ps := ps) (ns := ns) (d := true) q hf hi hj h
  have gg : i < ps.length := hi
  have hV : j < ns.length := hj
  simpa [rows,cols,gg,hV] using hh
 ·intro i hi j hj h
  have hh := Qch (ps := ps) (ns := ns) (d := false) q hf hi hj h
  have gg : i < ps.length := hi
  have hV : j < ns.length := hj
  simpa [rows,cols,gg,hV] using hh
theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
 by_cases h : a = 0
 ·subst h; rfl
 ·have h1 : Nat.beq a 0 = false := by
   cases hh : Nat.beq a 0
   ·rfl
   ·exact absurd (Nat.eq_of_beq_eq_true hh) h
  rw [h1]; symm; simpa using h
theorem Qfe (ws : List W) : Qbb ws = Qap ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbb (w :: ws) = stP (Qbb ws)
   (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
  rw [e, Qck, ih]
  simp only [QaZ, Qap]
  rfl
theorem Qd1 (dup : ℕ) (ws : List W) : Qbn dup ws = Qba dup ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbn dup (w :: ws) = stP (Qbn dup ws)
   (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := rfl
  rw [e, Qck, ih]
  simp only [QaZ, Qba, Qbf, QeX, nbeq0]
  generalize Qba dup ws = tail
  obtain ⟨t1, t2⟩ := tail
  have e1 : Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0 = (w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 := rfl
  have e2 : Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)
    = (w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) := rfl
  simp only [e1, e2]
  by_cases hp : ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) = 0
  ·simp [hp]
  ·by_cases hq : ((w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)) = 0
   ·simp [hp, hq]
    cases ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 == 0) <;> rfl
   ·simp [hp, hq]
    rw [beq_false_of_ne hp, beq_false_of_ne hq]
theorem Qj2 {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
 have h' : (a ||| (a >>> s)).testBit r = true := h
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
 exact h'
theorem QeN {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
  ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
 intro r h
 rcases Qj2 h with h | h
 ·exact ha r h
 ·obtain ⟨t, ht⟩ := ha _ h
  refine ⟨c + t, ?_⟩
  have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
   show r + (c + t) * d = r + c * d + t * d
   rw [Nat.add_mul]; omega
  rw [e]; exact ht
theorem Qet {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
 QeN (QeN (QeN (QeN (QeN (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem Qeh {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
  (h : (rowT L x).testBit (i * d + (d - 1)) = true) : ∃ j < d, x.testBit (i * d + j) = true := by
 by_contra hc
 have hz : ∀ j < d, x.testBit (i * d + j) = false := by
  intro j hj
  cases hx : x.testBit (i * d + j)
  ·rfl
  ·exact absurd ⟨j, hj, hx⟩ hc
 have h' : (((x &&& L) + L) ||| x).testBit (i * d + (d - 1)) = true := h
 rw [Nat.testBit_lor, hz (d - 1) (by omega), Bool.or_false] at h'
 generalize hm : i * d = m at *
 have hA : ∀ r, m ≤ r → ((x &&& L) % 2 ^ (m + d)).testBit r = false := by
  intro r hr
  rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
  by_cases hr2 : r < m + d
  ·have := hz (r - m) (by omega)
   rw [show m + (r - m) = r by omega] at this
   simp [this]
  ·simp [hr2]
 have hB : L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
  apply Nat.lt_pow_two_of_testBit
  intro r hr
  rw [Nat.testBit_mod_two_pow]
  by_cases hr2 : r < m + d
  ·rw [show r = m + (d - 1) by omega, ← hm, hL i hi]; simp
  ·simp [hr2]
 have key : (x &&& L) % 2 ^ (m + d) + L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  ·have ix : m = 0 := by rw [← hm, h0]; simp
   have : (x &&& L) % 2 ^ (m + d) < 2 ^ 0 := Nat.lt_pow_two_of_testBit _ (fun r hr => hA r (by omega))
   have e : (2:ℕ) ^ 0 = 1 := rfl
   omega
  ·have ff : L.testBit (m - 1) = false := by
    have := hL (i - 1) (by omega)
    have e : (i - 1) * d + (d - 1) = m - 1 := by
     rw [Nat.sub_mul, hm]; have : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
     omega
    rwa [e] at this
   have hmd : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
   have hA' : (x &&& L) % 2 ^ (m + d) < 2 ^ (m - 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    by_cases e : r = m - 1
    ·rw [e, Nat.testBit_mod_two_pow, Nat.testBit_land, ff]; simp
    ·exact hA r (by omega)
   have hlo : (L % 2 ^ (m + d)) % 2 ^ m < 2 ^ (m - 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases e : r = m - 1
    ·rw [e, ff]; simp
    ·have : ¬ r < m := by omega
     simp [this]
   have hhi : (L % 2 ^ (m + d)) / 2 ^ m < 2 ^ (d - 1) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]; exact hB
   have hdm := Nat.div_add_mod (L % 2 ^ (m + d)) (2 ^ m)
   have e2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    omega
   have ja : 2 ^ m * ((L % 2 ^ (m + d)) / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hhi
   rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at ja
   omega
 have hlt : ((x &&& L) + L) % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
  rw [Nat.add_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) key
 have hf := Nat.testBit_lt_two_pow hlt
 rw [Nat.testBit_mod_two_pow] at hf
 have : m + (d - 1) < m + d := by omega
 simp [this, h'] at hf
theorem kwTop_bit {n d r : ℕ} : (QaE n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
 have e : QaE n d = (Qac d n * 2 ^ d) >>> 1 := rfl
 rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, Qbs]
 constructor
 ·rintro ⟨h1, i, hi, h2⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  ·subst h0; simp at h2
  ·exact ⟨i, hi, h0, by omega⟩
 ·rintro ⟨i, hi, h0, h⟩
  exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (Qal n d).testBit r = true ↔ r < n * d := by
 have e : Qal n d = 2 ^ (n * d) - 1 := rfl
 rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem Qe5 {n d : ℕ} {ws : List W} (h : Qdb n d (Qac d n) ws = true) :
  Qdu d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) ws = true := by
 unfold Qdu
 simp only [Qck, QaZ, Qfe, Qd1]
 unfold Qdb Qbv at h
 dsimp only at h
 rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
 obtain ⟨hr, hc⟩ := h
 generalize (Qba (Qap ws).2 ws).1 = a1 at *
 generalize (Qba (Qap ws).2 ws).2 = a2 at *
 have cw : ∀ a q : ℕ, (Nat.land a (Qal n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
  intro a q hq
  have j3 : (a &&& Qal n d).testBit q = true := hq
  rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at j3
  exact j3
 have dW : Nat.land (QaE n d) (Nat.land (rowT (Nat.xor (Qal n d) (QaE n d)) (Nat.land a1 (Qal n d)))
   (rowT (Nat.xor (Qal n d) (QaE n d)) (Nat.land a2 (Qal n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : (QaE n d &&& (rowT (Nat.xor (Qal n d) (QaE n d)) (Nat.land a1 (Qal n d)) &&&
   rowT (Nat.xor (Qal n d) (QaE n d)) (Nat.land a2 (Qal n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at dX
  obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := dX
  have hL : ∀ i < n, (Nat.xor (Qal n d) (QaE n d)).testBit (i * d + (d - 1)) = false := by
   intro i hi
   have e : (Nat.xor (Qal n d) (QaE n d)) = Qal n d ^^^ QaE n d := rfl
   have hlt : i * d + (d - 1) < n * d := by
    have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at this; omega
   rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  obtain ⟨j1, hj1, hx⟩ := Qeh hd hL hi h1
  obtain ⟨j2, hj2, hy⟩ := Qeh hd hL hi h2
  have b : (QbD (Qac d n) d a1 &&& QbD (Qac d n) d a2).testBit (i * d) = true := by
   simp only [QbD, Nat.testBit_land, Bool.and_eq_true, Qbs, Qbx, Nat.mul_one]
   exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (cw _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (cw _ _ hy).1⟩
  rw [hr] at b; simp at b
 have dY : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (Qal n d))) (colT d (Nat.land a2 (Qal n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (Qal n d)) &&& colT d (Nat.land a2 (Qal n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at dX
  obtain ⟨iy, h1, h2⟩ := dX
  obtain ⟨t1, hx⟩ := Qet h1
  obtain ⟨t2, hy⟩ := Qet h2
  have tn : ∀ t, r + t * d < n * d → t < n := by
   intro t ht
   exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
  have b : (QbE n d a1 &&& QbE n d a2).testBit r = true := by
   simp only [QbE, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Qbx]
   exact ⟨⟨iy, t1, tn _ (cw _ _ hx).2, (cw _ _ hx).1⟩, iy, t2, tn _ (cw _ _ hy).2, (cw _ _ hy).1⟩
  rw [hc] at b; simp at b
 rw [dW, dY]
 cases Nat.beq (Nat.land a1 (Qal n d)) 0 <;> cases Nat.beq (Nat.land a2 (Qal n d)) 0 <;> rfl
theorem Qka (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
  (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e, ih]; rfl
theorem QdI (M t : ℕ) (ak : List ℕ) :
  preD (Qbg M t ak).length (QaX M t ak).length = (QbW (QaF M t ak)).length := by
 have e : QaF M t ak = Qav (Qbg M t ak) (QaX M t ak) := rfl
 rw [QeH, e, QaJ]
 unfold preD
 cases h : Nat.ble (Nat.mul (Qbg M t ak).length (QaX M t ak).length) 64
 ·have : ¬ (Qbg M t ak).length * (QaX M t ak).length ≤ 64 := fun hh => by
   rw [← Nat.ble_eq] at hh
   exact Bool.false_ne_true (h.symm.trans hh)
  rw [if_neg this]
 ·have hh : (Qbg M t ak).length * (QaX M t ak).length ≤ 64 := Nat.ble_eq.mp h
  rw [if_pos hh]
theorem Qfp (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qas, Qas]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qfr (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qat, Qat]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qcr {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
  WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
 sub := h.sub
 hlo := by show w.lo >>> A.length = _; rw [h.hlo, Qfp]
 hhi := by show w.hi >>> A.length = _; rw [h.hhi, Qfr]
 hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
 hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
 ha := h.ha
 hb := h.hb
 hc := h.hc
theorem QeD {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaO M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaO M t ak) lanes v) :
  Qdb (Qbg M t ak).length (QaX M t ak).length
   (Qac (QaX M t ak).length (Qbg M t ak).length)
   (shW (preD (Qbg M t ak).length (QaX M t ak).length) ws) = true := by
 rw [QdI, Qka]
 have e : (ws.map fun w => (⟨w.tt, w.lo >>> (QbW (QaF M t ak)).length, w.hi >>> (QbW (QaF M t ak)).length,
   w.s0 >>> (QbW (QaF M t ak)).length, w.s1 >>> (QbW (QaF M t ak)).length, w.a, w.b, w.c⟩ : W)).map W.tt
   = ws.map W.tt := by
  rw [List.map_map]; rfl
 refine QdZ (lanes := lanes) ?_ ?_
 ·rw [e]
  exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
 ·intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact Qcr (hf u hu)
theorem bleS (D p : ℕ) : Nat.ble (Nat.pow 2 D) p = !Nat.beq (Nat.shiftRight p D) 0 := by
 have e : Nat.shiftRight p D = p / 2 ^ D := Nat.shiftRight_eq_div_pow p D
 rw [e]
 cases h : Nat.ble (Nat.pow 2 D) p
 ·have h1 : ¬ 2 ^ D ≤ p := fun hh => by
   have := Nat.ble_eq.mpr hh
   exact Bool.false_ne_true (h.symm.trans this)
  rw [Nat.div_eq_of_lt (by omega)]; rfl
 ·have h1 : 2 ^ D ≤ p := Nat.ble_eq.mp h
  have h2 : 0 < p / 2 ^ D := Nat.div_pos h1 (Nat.two_pow_pos D)
  cases h3 : Nat.beq (p / 2 ^ D) 0
  ·rfl
  ·have := Nat.beq_eq.mp h3; omega
theorem Qf6 (D : ℕ) (ws : List W) :
  Qbb (shW D ws) = (Nat.shiftRight (Qbb ws).1 D, Nat.shiftRight (Qbb ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e1 : ∀ (v : W) (vs : List W), Qbb (v :: vs) =
    (v.s1 ||| (Qbb vs).1, (v.s1 &&& (Qbb vs).1) ||| (Qbb vs).2) := by
   intro v vs
   have h : Qbb (v :: vs) = stP (Qbb vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
   rw [h]; simp only [Qck, QaZ]; rfl
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e2, e1, e1, ih]
  refine Prod.ext ?_ ?_
  ·exact (Nat.shiftRight_or_distrib).symm
  ·change ((w.s1 >>> D) &&& ((Qbb ws).1 >>> D)) ||| ((Qbb ws).2 >>> D) = ((w.s1 &&& (Qbb ws).1) ||| (Qbb ws).2) >>> D
   rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem QfD (D dup : ℕ) (ws : List W) :
  Qbn (Nat.shiftRight dup D) (shW D ws) =
   (Nat.shiftRight (Qbt (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (Qbt (Nat.pow 2 D) dup ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), Qbn dp (v :: vs) =
    stP (Qbn dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
  have f2 : ∀ (v : W) (vs : List W), Qbt (Nat.pow 2 D) dup (v :: vs) =
    stP (Qbt (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
      (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
  rw [e2, f1, f2, ih]
  simp only [Qck, QaZ, bleS]
  have eu : Nat.xor (Nat.shiftRight w.s1 D) (Nat.land (Nat.shiftRight w.s1 D) (Nat.shiftRight dup D)) =
    Nat.shiftRight (Nat.xor w.s1 (Nat.land w.s1 dup)) D := by
   change (w.s1 >>> D) ^^^ ((w.s1 >>> D) &&& (dup >>> D)) = (w.s1 ^^^ (w.s1 &&& dup)) >>> D
   rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib]
  rw [eu]
  generalize Nat.xor w.s1 (Nat.land w.s1 dup) = u
  have ep : Nat.land (Nat.shiftRight u D) (Nat.shiftRight w.s0 D) = Nat.shiftRight (Nat.land u w.s0) D := by
   change (u >>> D) &&& (w.s0 >>> D) = (u &&& w.s0) >>> D
   rw [Nat.shiftRight_and_distrib]
  rw [ep]
  generalize Nat.land u w.s0 = p
  have eq : Nat.xor (Nat.shiftRight u D) (Nat.shiftRight p D) = Nat.shiftRight (Nat.xor u p) D := by
   change (u >>> D) ^^^ (p >>> D) = (u ^^^ p) >>> D
   rw [Nat.shiftRight_xor_distrib]
  rw [eq]
  generalize Nat.xor u p = q
  have eo : ∀ a b : ℕ, Nat.lor (Nat.shiftRight a D) (Nat.shiftRight b D) = Nat.shiftRight (Nat.lor a b) D := by
   intro a b
   change (a >>> D) ||| (b >>> D) = (a ||| b) >>> D
   rw [Nat.shiftRight_or_distrib]
  rw [eo, eo]
  cases Nat.beq (Nat.shiftRight p D) 0 <;> cases Nat.beq (Nat.shiftRight q D) 0 <;> rfl
theorem Qe3 (d L H cm a3 D : ℕ) (ws : List W) :
  Qcv d L H cm a3 D ws = Qdu d L H cm a3 (shW D ws) := by
 unfold Qcv Qdu
 simp only [Qck, QaZ]
 rw [Qf6]
 simp only [QfD]

def Qkd (I : List W) : ℕ → List W :=
 List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
  (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def QfB (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (Qkd I m)), Qkd I m⟩
theorem Qcq {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
 subst e; exact h
theorem QbQ (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
 have e : ndf x y = x ^^^ (x &&& y) := rfl
 rw [e, Nat.testBit_xor, Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> rfl
theorem QaY (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem QaL (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem Qe9 (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem Qb0 (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
 apply Nat.exists_testBit_of_ne_zero
 intro e; subst e; exact Bool.noConfusion h
theorem QkA {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
  ∀ r, (z * (2 ^ d - 1)).testBit r = true → z.testBit (r / d * d) = true := by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro z hz hk r hr
  by_cases z0 : z = 0
  ·subst z0; simp at hr
  have hn : 0 < n := by
   rcases Nat.eq_zero_or_pos n with h | h
   ·subst h; simp at hz; omega
   ·exact h
  have jb : z % 2 ^ d ≤ 1 := by
   have : z % 2 ^ d < 2 ^ 1 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    by_cases h1 : i < d
    ·cases hb : z.testBit i
     ·simp
     ·have := hk i hb; rw [Nat.mod_eq_of_lt h1] at this; omega
    ·simp [h1]
   omega
  have dV : 0 < 2 ^ d := Nat.two_pow_pos d
  have hb : z % 2 ^ d * (2 ^ d - 1) < 2 ^ d := by
   calc _ ≤ 1 * (2 ^ d - 1) := Nat.mul_le_mul_right _ jb
    _ < 2 ^ d := by omega
  have e : z * (2 ^ d - 1) = 2 ^ d * (z / 2 ^ d * (2 ^ d - 1)) + z % 2 ^ d * (2 ^ d - 1) := by
   conv_lhs => rw [← Nat.div_add_mod z (2 ^ d)]
   rw [Nat.add_mul, Nat.mul_assoc]
  rw [e, Nat.testBit_two_pow_mul_add _ hb] at hr
  by_cases h : r < d
  ·rw [ite_eq_left h] at hr
   rw [Nat.div_eq_of_lt h, Nat.zero_mul]
   have : z % 2 ^ d = 1 := by
    rcases Nat.lt_or_ge (z % 2 ^ d) 1 with h0 | h0
    ·have : z % 2 ^ d = 0 := by omega
     rw [this, Nat.zero_mul, Nat.zero_testBit] at hr; exact Bool.noConfusion hr
    ·omega
   have h2 : (z % 2 ^ d).testBit 0 = true := by rw [this]; rfl
   rw [Nat.testBit_mod_two_pow] at h2
   simpa [hd] using h2
  ·rw [ite_eq_right h] at hr
   have hlt : z / 2 ^ d < 2 ^ (n - d) := by
    by_cases hdn : d ≤ n
    ·rw [Nat.div_lt_iff_lt_mul dV, ← Nat.pow_add]; rwa [Nat.sub_add_cancel hdn]
    ·have : z < 2 ^ d := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega))
     rw [Nat.div_eq_of_lt this]; exact Nat.two_pow_pos _
   have h3 := ih (n - d) (by omega) (z / 2 ^ d) hlt (by
    intro k j4
    rw [Nat.testBit_div_two_pow] at j4
    have := hk _ j4
    rwa [Nat.add_mod_right] at this) (r - d) hr
   rw [Nat.testBit_div_two_pow] at h3
   have e2 : (r - d) / d * d + d = r / d * d := by
    have : r / d = (r - d) / d + 1 := by
     conv_lhs => rw [show r = (r - d) + d by omega]
     exact Nat.add_div_right _ hd
    rw [this, Nat.add_mul, Nat.one_mul]
   rwa [e2] at h3
theorem Qei {n d x r : ℕ} (hd : 0 < d)
  (h : (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
 have hL : ∀ i < n, (Nat.xor (Qal n d) (QaE n d)).testBit (i * d + (d - 1)) = false := by
  intro i hi
  have hlt : i * d + (d - 1) < n * d := by
   have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
   rw [Nat.add_mul] at this; omega
  rw [Qe9, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
 generalize hz : Nat.shiftRight (Nat.land (QaE n d) (rowT (Nat.xor (Qal n d) (QaE n d)) x)) (Nat.pred d) = z at *
 have j5 : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
  intro k hk
  rw [← hz, Qb0, QaL, Bool.and_eq_true, kwTop_bit] at hk
  obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
  have e' : d - 1 + k = i * d + (d - 1) := e
  refine ⟨i, hi, by omega, ?_⟩
  have ik : (rowT (Nat.xor (Qal n d) (QaE n d)) x).testBit (d - 1 + k) = true := h2
  rw [e'] at ik
  exact Qeh hd hL hi ik
 have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
 have h1 := QkA hd z z Nat.lt_two_pow_self (fun k hk => by
  obtain ⟨i, _, e, _⟩ := j5 k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
 obtain ⟨i, hi, e, j, hj, hx⟩ := j5 _ h1
 have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
 refine ⟨?_, i * d + j, ?_, hx⟩
 ·rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
 ·rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem QkB {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * Qac d n < 2 ^ (n * d) ∧
  ∀ r, (c * Qac d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
 intro n
 induction n with
 | zero => exact ⟨by simp [Qac], fun r h => by simp [Qac] at h⟩
 | succ n ih =>
  have hlt : Qac d n < 2 ^ (n * d) := by
   apply Nat.lt_pow_two_of_testBit
   intro i hi
   cases hb : (Qac d n).testBit i
   ·rfl
   ·obtain ⟨j, hj, e⟩ := (Qbs d n i).mp hb
    have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
    omega
  have e0 : Qac d (n + 1) = 2 ^ (n * d) * 1 + Qac d n := by
   rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
  have e : c * Qac d (n + 1) = 2 ^ (n * d) * c + c * Qac d n := by
   rw [e0, Nat.mul_add, Nat.mul_one, Nat.mul_comm c]
  constructor
  ·rw [e, Nat.add_mul, Nat.one_mul, Nat.pow_add]
   calc _ < 2 ^ (n * d) * c + 2 ^ (n * d) := Nat.add_lt_add_left ih.1 _
    _ = 2 ^ (n * d) * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_left _ hc
  ·intro r hr
   rw [e, Nat.testBit_two_pow_mul_add _ ih.1] at hr
   by_cases h : r < n * d
   ·rw [ite_eq_left h] at hr
    obtain ⟨h1, h2⟩ := ih.2 r hr
    exact ⟨by rw [Nat.add_mul]; omega, h2⟩
   ·rw [ite_eq_right h] at hr
    have iy : r - n * d < d := by
     by_contra hge
     have : c < 2 ^ (r - n * d) := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
     rw [Nat.testBit_lt_two_pow this] at hr; exact Bool.noConfusion hr
    refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
    have : r % d = r - n * d := by
     conv_lhs => rw [show r = (r - n * d) + n * d by omega]
     rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt iy]
    rwa [this]
theorem Qeu {n d x r : ℕ} (hd : 0 < d)
  (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
 have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [QaL]
  have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
   have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
   rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [this]; rfl
 obtain ⟨h1, h2⟩ := (QkB hd hc n).2 r h
 refine ⟨h1, ?_⟩
 rw [QaL, Bool.and_eq_true] at h2
 obtain ⟨t, ht⟩ := Qet h2.2
 exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem Qi2 (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
 induction ws with
 | nil => intro acc; rfl
 | cons w ws ih =>
  intro acc
  have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
  rw [e, ih]; simp
theorem Qi0 (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
 induction vs with
 | nil => intro acc; rfl
 | cons v vs ih =>
  intro acc
  have e : vUpd on k (v :: vs) acc = vUpd on k vs (vUp1 on v :: acc) := rfl
  rw [e, ih]; simp
def orF (f : V → ℕ) : List V → ℕ → ℕ
 | [], a => a
 | v :: vs, a => orF f vs (Nat.lor a (f v))
def dupF : List V → ℕ → ℕ → ℕ
 | [], _, e => e
 | v :: vs, c, e => dupF vs (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))
theorem Qi3 (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
  vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
 induction vs with
 | nil => intros; rfl
 | cons v vs ih =>
  intro a b c e
  have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
  rw [h, ih]; rfl
theorem QeZ (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
  (orF f vs a).testBit r = true := by
 induction vs with
 | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
 | cons v vs ih =>
  intro a h
  apply ih
  rw [QaY, Bool.or_eq_true]
  rcases h with h | ⟨u, hu, hb⟩
  ·exact Or.inl (Or.inl h)
  ·rcases List.mem_cons.mp hu with rfl | hu
   ·exact Or.inl (Or.inr hb)
   ·exact Or.inr ⟨u, hu, hb⟩

theorem QiO {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
  e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
  ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
 induction L with
 | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
 | cons z L ih =>
  intro c e h
  obtain ⟨h1, h2, h3⟩ := ih _ _ h
  rw [QaY, QaL, Bool.or_eq_false_iff] at h1
  rw [QaY, Bool.or_eq_true] at h2
  have hz : c.testBit r = true → z.1.c.testBit r = false := by
   intro hc; have := h1.2; rw [hc, Bool.true_and] at this; exact this
  refine ⟨h1.1, ?_, ?_⟩
  ·intro hc x hx
   rcases List.mem_cons.mp hx with rfl | hx
   ·exact hz hc
   ·exact h2 (Or.inl hc) x hx
  ·intro x hx y hy bx by'
   rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp hy with ey | my
   ·rw [ex, ey]
   ·rw [ex] at bx; rw [h2 (Or.inr bx) y my] at by'; exact Bool.noConfusion by'
   ·rw [ey] at by'; rw [h2 (Or.inr by') x mx] at bx; exact Bool.noConfusion bx
   ·exact h3 x mx y my bx by'

structure QD (N d : ℕ) (T : List ℕ) where
 row : ℕ → Bool
 col : ℕ → Bool
 kap : ℕ → Option Bool
 sp : ℕ → ℕ → Bool
 sm : ℕ → ℕ → Bool
 h1 : ∀ r < N, row (r / d) = true → col (r % d) = false → ∃ t ∈ T, kap t = none ∧ sp t r = true
 h2 : ∀ r < N, row (r / d) = false → col (r % d) = true → ∃ t ∈ T, kap t = none ∧ sm t r = true
 h3 : ∀ r < N, row (r / d) = col (r % d) → ∃ t ∈ T, (kap t = some true ∧ sp t r = true) ∨ (kap t = some false ∧ sm t r = true)
 hx : ∀ t r, sp t r = true → sm t r = true → False
def VOk {N d : ℕ} {T : List ℕ} (q : QD N d T) (v : V) (t : ℕ) : Prop :=
 ((∀ r < N, v.p.testBit r = q.sp t r ∧ v.m.testBit r = q.sm t r) ∨ ((∀ r, v.p.testBit r = false ∧ v.m.testBit r = false) ∧ q.kap t ≠ none)) ∧
 (q.kap t = some true → ∀ r < N, q.sp t r = true → v.c.testBit r = true) ∧
 (q.kap t = some false → ∀ r < N, q.sm t r = true → v.c.testBit r = true)
theorem Qi1 {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
  (jc : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
   ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
  VOk q (vUp1 on v) t := by
 unfold vUp1
 cases hz : Nat.beq (Nat.land v.c on) 0
 ·show VOk q (vFix v (Nat.land v.c on)) t
  unfold vFix
  have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
   intro r hr
   rw [QaL, QaL, Bool.and_eq_true, Bool.and_eq_true] at hr
   obtain ⟨⟨hc, ho⟩, hp⟩ := hr
   obtain ⟨hN, hk⟩ := jc r ho hc
   rcases hv.1 with he | ⟨he, _⟩
   ·refine ⟨?_, fun r hr => (he r hr).1⟩
    rcases hk with hk | hk
    ·exact hk.1
    ·have := (he r hN).1; rw [hp] at this
     exact (q.hx t r this.symm hk.2).elim
   ·rw [(he r).1] at hp; exact Bool.noConfusion hp
  have um : ∀ r, (Nat.land (Nat.land v.c on) v.m).testBit r = true → q.kap t = some false ∧ ∀ r < N, v.m.testBit r = q.sm t r := by
   intro r hr
   rw [QaL, QaL, Bool.and_eq_true, Bool.and_eq_true] at hr
   obtain ⟨⟨hc, ho⟩, hp⟩ := hr
   obtain ⟨hN, hk⟩ := jc r ho hc
   rcases hv.1 with he | ⟨he, _⟩
   ·refine ⟨?_, fun r hr => (he r hr).2⟩
    rcases hk with hk | hk
    ·have := (he r hN).2; rw [hp] at this
     exact (q.hx t r hk.2 this.symm).elim
    ·exact hk.1
   ·rw [(he r).2] at hp; exact Bool.noConfusion hp
  cases hp : Nat.beq (Nat.land (Nat.land v.c on) v.p) 0 <;> cases hm : Nat.beq (Nat.land (Nat.land v.c on) v.m) 0
  ·obtain ⟨r, hr⟩ := bne0 hp
   obtain ⟨r', hr'⟩ := bne0 hm
   have a := (up r hr).1; have b := (um r' hr').1
   rw [a] at b; exact Bool.noConfusion (Option.some.inj b)
  ·obtain ⟨r, hr⟩ := bne0 hp
   obtain ⟨a, b⟩ := up r hr
   refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
   ·intro hk r hr hs
    show (Nat.land v.c v.p).testBit r = true
    rw [QaL, hv.2.1 hk r hr hs, b r hr, hs]; rfl
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
  ·obtain ⟨r, hr⟩ := bne0 hm
   obtain ⟨a, b⟩ := um r hr
   refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
   ·intro hk r hr hs
    show (Nat.land v.c v.m).testBit r = true
    rw [QaL, hv.2.2 hk r hr hs, b r hr, hs]; rfl
  ·exact hv
 ·exact hv
theorem Qez {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
  (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
  (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
  (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
  (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
  (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
  Qe7 d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qac d n)
   fuel (L.map Prod.fst) A B C E = true := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro L A B C E hL hT hA hB hC hE
  have e : Qe7 d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qac d n)
   (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qac d n)
   (Qe7 d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qac d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
  rw [e, Qi3]
  have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact QeZ _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
   ·exact (he hk).elim
  have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact QeZ _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
   ·exact (he hk).elim
  have gc0 : ∀ r < n * d, q.row (r / d) = q.col (r % d) → ∃ x ∈ L, x.1.c.testBit r = true ∧
    ((q.kap x.2 = some true ∧ q.sp x.2 r = true) ∨ (q.kap x.2 = some false ∧ q.sm x.2 r = true)) := by
   intro r hr h1
   obtain ⟨t, ht, hk⟩ := q.h3 r hr h1
   obtain ⟨x, hx, rfl⟩ := hT t ht
   refine ⟨x, hx, ?_, hk⟩
   rcases hk with hk | hk
   ·exact (hL x hx).2.1 hk.1 r hr hk.2
   ·exact (hL x hx).2.2 hk.1 r hr hk.2
  have gc : ∀ r < n * d, q.row (r / d) = q.col (r % d) → (orF V.c (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1
   obtain ⟨x, hx, hb, _⟩ := gc0 r hr h1
   exact QeZ _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
  have gu := fun r => QiO (r := r) L 0 0
  generalize orF V.p (L.map Prod.fst) 0 = a at *
  generalize orF V.m (L.map Prod.fst) 0 = b at *
  generalize orF V.c (L.map Prod.fst) 0 = c1 at *
  generalize dupF (L.map Prod.fst) 0 0 = c2 at *
  unfold vR0 vR1 vR2
  have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
   intro r hr h1 h2
   rw [QbQ, QaY, ga r hr h1 h2]
   cases hb : B.testBit r
   ·cases hc : C.testBit r
    ·rfl
    ·rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
  have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
   intro r hr h1 h2
   rw [QbQ, QaY, gb r hr h1 h2]
   cases hb : A.testBit r
   ·cases hc : E.testBit r
    ·rfl
    ·rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
  generalize ndf a (Nat.lor B C) = p at *
  generalize ndf b (Nat.lor A E) = m at *
  have cov : Nat.beq (ndf (Qal n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
   cases h : Nat.beq (ndf (Qal n d) (Nat.lor (Nat.lor p m) c1)) 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QbQ, QaY, QaY, Bool.and_eq_true, kwFull_bit] at hr
    obtain ⟨hN, hr⟩ := hr
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rfl
  rw [cov]
  show vR3 d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qac d n) _ _ A B C E a b _ _ _ = true
  have ffp : ∀ r, (ndf (Qal n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
   intro r hr
   rw [QbQ, QaY, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rw [gm r hN h1 h2] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have ffn : ∀ r, (ndf (Qal n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
   intro r hr
   rw [QbQ, QaY, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gp r hN h1 h2] at hr; simp at hr
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have fon : ∀ r, (ndf (Qal n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
   intro r hr
   rw [QbQ, QaY, QaY, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases hc : c2.testBit r
   ·refine ⟨?_, rfl⟩
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rfl
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rfl
   ·rw [hc] at hr; simp at hr
  generalize ndf (Qal n d) (Nat.lor m c1) = fp at *
  generalize ndf (Qal n d) (Nat.lor p c1) = fn at *
  generalize ndf (Qal n d) (Nat.lor (Nat.lor p m) c2) = on at *
  unfold vR3
  have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = true := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hA r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qei hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbQ, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hC r' hx
     cases h1 : q.row (r' / d)
     ·rw [gb r' dZ h1 dY] at hb; exact Bool.noConfusion hb
     ·rfl
  have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = false := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hB r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qei hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbQ, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hE r' hx
     cases h1 : q.row (r' / d)
     ·rfl
     ·rw [ga r' dZ h1 dY] at hb; exact Bool.noConfusion hb
  have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) (Nat.lor fn (ndf A a)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = true := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hC r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qeu hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbQ, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hA r' hx
     cases h1 : q.col (r' % d)
     ·rw [ga r' dZ dW h1] at hb; exact Bool.noConfusion hb
     ·rfl
  have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) (Nat.lor fp (ndf B b)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = false := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hE r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qeu hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbQ, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hB r' hx
     cases h1 : q.col (r' % d)
     ·rfl
     ·rw [gb r' dZ dW h1] at hb; exact Bool.noConfusion hb
  generalize Nat.lor A (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
  generalize Nat.lor B (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
  generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) (Nat.lor fn (ndf A a))) = C' at *
  generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) (Nat.lor fp (ndf B b))) = E' at *
  unfold vR4
  have z1 : Nat.beq (Nat.land A' B') 0 = true := by
   cases h : Nat.beq (Nat.land A' B') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaL, Bool.and_eq_true] at hr
    have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  have z2 : Nat.beq (Nat.land C' E') 0 = true := by
   cases h : Nat.beq (Nat.land C' E') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaL, Bool.and_eq_true] at hr
    have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  rw [z1, z2]
  cases jc : Nat.beq on 0
  ·show vUpd on _ (L.map Prod.fst) [] = true
   rw [Qi0, List.append_nil]
   have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map, List.map_map]; rfl
   rw [e2]
   apply ih
   ·intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply Qi1 (hL x hx)
    intro r ho hc
    obtain ⟨hN, aZ, jd⟩ := fon r ho
    obtain ⟨y, hy, hyc, hyk⟩ := gc0 r hN aZ
    have := (gu r jd).2.2 x hx y hy hc hyc
    subst this
    exact ⟨hN, hyk⟩
   ·intro t ht
    obtain ⟨x, hx, e⟩ := hT t ht
    exact ⟨(vUp1 on x.1, x.2), by rw [List.mem_reverse, List.mem_map]; exact ⟨x, hx, rfl⟩, e⟩
   ·exact nA
   ·exact nB
   ·exact nC
   ·exact nE
  ·exact ih L A' B' C' E' hL hT nA nB nC nE
def qdOf {ps ns T : List ℕ} (q : Q2Fact (Qav ps ns) T.toFinset) : QD (ps.length * ns.length) ns.length T where
 row i := q.word.testBit (ps.getD i 0)
 col j := q.word.testBit (ns.getD j 0)
 kap := q.color
 sp t r := t.testBit (ps.getD (r / ns.length) 0) && !t.testBit (ns.getD (r % ns.length) 0)
 sm t r := !t.testBit (ps.getD (r / ns.length) 0) && t.testBit (ns.getD (r % ns.length) 0)
 h1 := by
  intro r _ h1 h2
  obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h1, h2⟩
  exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
 h2 := by
  intro r _ h1 h2
  obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h2, h1⟩
  exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
 h3 := by
  intro r hr he
  have hd : 0 < ns.length := by
   rcases Nat.eq_zero_or_pos ns.length with h | h
   ·rw [h] at hr; simp at hr
   ·exact h
  have h1 : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have h2 : r % ns.length < ns.length := Nat.mod_lt _ hd
  have hm : (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∈ Qav ps ns := by
   rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
   unfold Qav
   exact List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, List.mem_map.mpr ⟨_, List.getElem_mem h2, rfl⟩⟩
  rcases q.covers _ _ hm with h | ⟨w, hw, dd, hc, a, b⟩
  ·exact (h he).elim
  ·refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
   cases dd
   ·exact Or.inr ⟨hc, by rw [a, b]; rfl⟩
   ·exact Or.inl ⟨hc, by rw [a, b]; rfl⟩
 hx := by
  intro t r h1 h2
  cases h : t.testBit (ps.getD (r / ns.length) 0)
  ·rw [h] at h1; exact Bool.noConfusion h1
  ·rw [h] at h2; exact Bool.noConfusion h2
theorem QeW {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset)
  (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 != w.tt.testBit (Qav ps ns)[r].2) else false)
  (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 && !w.tt.testBit (Qav ps ns)[r].2) else false) :
  QfC fuel ns.length (Nat.xor (Qal ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
   (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qac ns.length ps.length) D ws = true := by
 have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
   (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
  intro r hr
  have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have b : r % ns.length < ns.length := Nat.mod_lt _ hd
  have e := Qcb a b
  have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
  refine ⟨by rw [QaJ]; exact hr, ?_⟩
  rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
  congr 1; exact er.symm
 have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [Qb0, h0 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
 have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [Qb0, Qe9, h0 w hw, h1 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaJ]; exact hc), dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
 have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [Qb0, h0 w hw, dite_eq_left h, e]; rfl
 have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [Qb0, Qe9, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
  show _ = (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0))
  cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> rfl
 have es : ∀ w ∈ ws, ∀ r, ((qdOf q).sp w.tt r = true ∨ (qdOf q).sm w.tt r = true) → r < ps.length * ns.length → w.s1.testBit (D + r) = true := by
  intro w hw r hr hN
  obtain ⟨h, e⟩ := aV r hN
  rw [h1 w hw, dite_eq_left h, e]
  rcases hr with hr | hr
  ·have hr' : (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
   revert hr'
   cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
  ·have hr' : (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
   revert hr'
   cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
 unfold QfC
 rw [Qck, Qi2, Qfe, List.append_nil]

 have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
   (Nat.shiftRight (ndf (Qap ws).1 (Qap ws).2) D).testBit r = true →
   (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
    ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
  intro w hw r hN hs hU
  rw [Qb0, QbQ, Bool.and_eq_true] at hU
  have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
   intro t ht hb
   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
   by_contra bD
   have := QcR hu hw (fun e => bD (by rw [e])) (es u hu r hb hN) hs
   rw [this] at hU; simp at hU
  cases a : (qdOf q).row (r / ns.length) <;> cases b : (qdOf q).col (r % ns.length)
  ·obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
   rcases hk with hk | hk
   ·have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
   ·have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
  ·obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h2 r hN a b
   have := un t ht (Or.inr hh); subst this; exact Or.inl hk
  ·obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h1 r hN a b
   have := un t ht (Or.inl hh); subst this; exact Or.inl hk
  ·obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
   rcases hk with hk | hk
   ·have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
   ·have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
 generalize Nat.shiftRight (ndf (Qap ws).1 (Qap ws).2) D = U at *
 have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
  rw [List.map_reverse, List.map_map]; rfl
 rw [eL]
 apply Qez hd (qdOf q)
 ·intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨Or.inl fun r hr => ⟨ep w hw r hr, em w hw r hr⟩, ?_, ?_⟩
  ·intro hk r hr hs
   show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
   have hp := (ep w hw r hr).trans hs
   have hm : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 = true := by
    cases h : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
    ·obtain ⟨r', hr'⟩ := bne0 h
     rw [QaL, Bool.and_eq_true] at hr'
     have hN := bm w hw r' hr'.1
     have eX := (em w hw r' hN).symm.trans hr'.1
     rcases uq w hw r' hN (es w hw r' (Or.inr eX) hN) hr'.2 with hh | hh | hh
     ·rw [hk] at hh; exact absurd hh (by simp)
     ·exact ((qdOf q).hx _ _ hh.2 eX).elim
     ·rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
    ·rfl
   unfold vCol
   rw [hm]
   cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
   ·exact hp
   ·show (Nat.lor _ _).testBit r = true
    rw [QaY, hp]; rfl
  ·intro hk r hr hs
   show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
   have hp := (em w hw r hr).trans hs
   have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
    cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
    ·obtain ⟨r', hr'⟩ := bne0 h
     rw [QaL, Bool.and_eq_true] at hr'
     have hN := bp w hw r' hr'.1
     have eX := (ep w hw r' hN).symm.trans hr'.1
     rcases uq w hw r' hN (es w hw r' (Or.inl eX) hN) hr'.2 with hh | hh | hh
     ·rw [hk] at hh; exact absurd hh (by simp)
     ·rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
     ·exact ((qdOf q).hx _ _ eX hh.2).elim
    ·rfl
   unfold vCol
   rw [hm]
   cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
   ·exact hp
   ·show (Nat.lor _ _).testBit r = true
    rw [QaY, hp, Bool.or_true]
 ·intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
 all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem Qe2 {M ac k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (hf : ∀ v ∈ ws, WWF M (QaO M ac (List.range 36)) lanes v)
  (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaO M ac (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdt M ac k ws = true := by
 unfold Qdt
 simp only [QaZ]
 cases hb : Nat.beq k (Nat.succ (lenW ws))
 ·rfl
 ·obtain ⟨q⟩ := h hb
  have e1 : Qcv (QaX M ac (List.range 36)).length
    (Nat.xor (Qal (Qbg M ac (List.range 36)).length (QaX M ac (List.range 36)).length) (QaE (Qbg M ac (List.range 36)).length (QaX M ac (List.range 36)).length))
    (QaE (Qbg M ac (List.range 36)).length (QaX M ac (List.range 36)).length) (Nat.sub (Nat.pow 2 (QaX M ac (List.range 36)).length) 1)
    (Qal (Qbg M ac (List.range 36)).length (QaX M ac (List.range 36)).length)
    (preD (Qbg M ac (List.range 36)).length (QaX M ac (List.range 36)).length) ws = true := by
   rw [Qe3]; exact Qe5 (QeD q hf)
  rw [e1]
  cases hd : Nat.ble 1 (QaX M ac (List.range 36)).length
  ·rfl
  replace hd := Nat.ble_eq.mp hd
  show QfC 4 _ _ _ _ _ _ _ ws = true
  have e0 : QaF M ac (List.range 36) = Qav (Qbg M ac (List.range 36)) (QaX M ac (List.range 36)) := rfl
  have q' : Q2Fact (Qav (Qbg M ac (List.range 36)) (QaX M ac (List.range 36))) (ws.map W.tt).toFinset :=
   ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
  refine QeW (ps := Qbg M ac (List.range 36)) (ns := QaX M ac (List.range 36)) hd 4 q' ?_ ?_
  ·intro w hw r
   have := QaK (Qcr (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdI] at this
   exact this
  ·intro w hw r
   have := QaB (Qcr (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdI] at this
   exact this

def PQ (M t p q : ℕ) : Prop := M.testBit p = true ∧ t.testBit p = true ∧ M.testBit q = true ∧ t.testBit q = false

structure Own (M t : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (pol : ℕ → Bool) : Prop where
 mem : ∀ p q, PQ M t p q → f p q ∈ s ∧ QDir (pol (f p q)) (f p q) p q
 rect : ∀ p q p' q', PQ M t p q → PQ M t p' q' → f p q = f p' q' → f p q' = f p q
theorem Qi9 {M a b z : ℕ} (hz : z ∈ bopM M a b) (e : Bool) :
  ∃ D : ℕ → ℕ → Bool, (∀ p q, QDir e z p q → (D p q = true → QDir e a p q) ∧ (D p q = false → QDir e b p q)) ∧
   ∀ p q p' q', D p q = D p' q' → D p q' = D p q := by
 have cH : z = a &&& b ∨ z = a ||| b := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.1
 rcases cH with rfl | rfl <;> cases e
 ·refine ⟨fun p _ => !a.testBit p, fun p q h => ?_, fun _ _ _ _ _ => rfl⟩
  simp only [QDir, Nat.testBit_and] at h ⊢
  cases h1 : a.testBit p <;> cases h2 : b.testBit p <;> cases h3 : a.testBit q <;> cases h4 : b.testBit q <;> simp_all
 ·refine ⟨fun _ q => !a.testBit q, fun p q h => ?_, fun _ _ _ _ h => h.symm⟩
  simp only [QDir, Nat.testBit_and] at h ⊢
  cases h1 : a.testBit p <;> cases h2 : b.testBit p <;> cases h3 : a.testBit q <;> cases h4 : b.testBit q <;> simp_all
 ·refine ⟨fun _ q => a.testBit q, fun p q h => ?_, fun _ _ _ _ h => h.symm⟩
  simp only [QDir, Nat.testBit_or] at h ⊢
  cases h1 : a.testBit p <;> cases h2 : b.testBit p <;> cases h3 : a.testBit q <;> cases h4 : b.testBit q <;> simp_all
 ·refine ⟨fun p _ => a.testBit p, fun p q h => ?_, fun _ _ _ _ _ => rfl⟩
  simp only [QDir, Nat.testBit_or] at h ⊢
  cases h1 : a.testBit p <;> cases h2 : b.testBit p <;> cases h3 : a.testBit q <;> cases h4 : b.testBit q <;> simp_all
theorem QeF {M t a b z : ℕ} {r : Finset ℕ} {f' : ℕ → ℕ → ℕ} {pol' : ℕ → Bool}
  (na : a ∉ r) (nb : b ∉ r) (aT : a ≠ b) (hz : z ∈ bopM M a b) (old : Own M t (insert z r) f' pol') :
  ∃ f, Own M t (insert a (insert b r)) f (fun w => if w = a ∨ w = b then pol' z else pol' w) := by
 obtain ⟨D, hD, hc⟩ := Qi9 hz (pol' z)
 have hr : ∀ p q, PQ M t p q → f' p q ≠ z → f' p q ∈ r := fun p q h bD =>
  (Finset.mem_insert.mp (old.mem p q h).1).resolve_left bD
 have je : ∀ p q, PQ M t p q → f' p q ≠ z → f' p q ≠ a ∧ f' p q ≠ b := fun p q h bD =>
  ⟨fun e => na (e ▸ hr p q h bD), fun e => nb (e ▸ hr p q h bD)⟩
 refine ⟨fun p q => if f' p q = z then (if D p q = true then a else b) else f' p q, ?_, ?_⟩
 ·intro p q h
  by_cases e : f' p q = z
  ·have h2 := (old.mem p q h).2
   rw [e] at h2
   cases hd : D p q
   ·simp only [e, hd, if_true, if_false, Bool.false_eq_true]
    exact ⟨by simp, by simpa using (hD p q h2).2 hd⟩
   ·simp only [e, hd, if_true]
    exact ⟨by simp, by simpa using (hD p q h2).1 hd⟩
  ·obtain ⟨n1, n2⟩ := je p q h e
   simp only [e, if_false]
   refine ⟨by simp [hr p q h e], ?_⟩
   have : ¬ (f' p q = a ∨ f' p q = b) := by rintro (h | h); exacts [n1 h, n2 h]
   simp only [this, if_false]
   exact (old.mem p q h).2
 ·intro p q p' q' h h' aZ
  have hx : PQ M t p q' := ⟨h.1, h.2.1, h'.2.2⟩
  by_cases e1 : f' p q = z <;> by_cases e2 : f' p' q' = z
  ·have e3 : f' p q' = z := (old.rect p q p' q' h h' (e1.trans e2.symm)).trans e1
   simp only [e1, e2, e3, if_true] at aZ ⊢
   have hdd : D p q = D p' q' := by
    cases hd1 : D p q <;> cases jd : D p' q' <;> simp only [hd1, jd, if_true, if_false, Bool.false_eq_true] at aZ ⊢
    ·exact absurd aZ.symm aT
    ·exact absurd aZ aT
   rw [hc p q p' q' hdd]
  ·exfalso
   obtain ⟨n1, n2⟩ := je p' q' h' e2
   simp only [e1, e2, if_true, if_false] at aZ
   cases hd : D p q <;> simp only [hd, if_true, if_false, Bool.false_eq_true] at aZ
   ·exact n2 aZ.symm
   ·exact n1 aZ.symm
  ·exfalso
   obtain ⟨n1, n2⟩ := je p q h e1
   simp only [e1, e2, if_true, if_false] at aZ
   cases hd : D p' q' <;> simp only [hd, if_true, if_false, Bool.false_eq_true] at aZ
   ·exact n2 aZ
   ·exact n1 aZ
  ·simp only [e1, e2, if_false] at aZ ⊢
   have e3 := old.rect p q p' q' h h' aZ
   have : ¬ f' p q' = z := fun e => e1 (e3.symm.trans e)
   simp only [this, if_false]
   exact e3
theorem own0 {M t : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : Qao (bopM M) (uopM M) t zs s)
  (hc : s.card = zs.length + 1) : ∃ f, Own M t s f (fun _ => true) := by
 induction zs generalizing s with
 | nil =>
  change s = {t} at h; subst h
  exact ⟨fun _ _ => t, fun p q hd => ⟨by simp, hd.2.1, hd.2.2.2⟩, fun _ _ _ _ _ _ _ => rfl⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, bA, aU, hs, rfl⟩, ht⟩
  have bN : z ∉ r := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have fc := QaA ht
  have hi := Finset.card_insert_of_notMem bN
  rw [hi] at fc
  rw [List.length_cons] at hc
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hb1 := Finset.card_insert_le b r
   have ha1 := Finset.card_insert_le a (insert b r)
   rw [← aD] at ha1
   have na : a ∉ r := fun ha => by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at aD; rw [aD] at hc; omega
   have nb : b ∉ r := fun hb => by
    rw [Finset.insert_eq_of_mem hb] at aD; have := Finset.card_insert_le a r; rw [aD] at hc; omega
   obtain ⟨f', fg⟩ := ih ht (by rw [hi]; omega)
   obtain ⟨f, hf⟩ := QeF na nb aT hz fg
   rw [aD]
   exact ⟨f, by simpa using hf⟩
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   have := Finset.card_insert_le a r
   rw [← aD] at this; omega
theorem own1 {M t p0 q0 : ℕ} (hd0 : PQ M t p0 q0) {zs : List ℕ} {s : Finset ℕ}
  (h : Qao (bopM M) (uopM M) t zs s) (hc : s.card = zs.length)
  (hm : ∀ w ∈ s, ¬ QDir true w p0 q0) : ∃ f pol, Own M t s f pol := by
 induction zs generalizing s with
 | nil => change s = {t} at h; subst h; simp at hc
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, bA, aU, hs, rfl⟩, ht⟩
  have bN : z ∉ r := fun hx => aU (hs ▸ Finset.mem_union_right _ hx)
  have fc := QaA ht
  have hi := Finset.card_insert_of_notMem bN
  rw [hi] at fc
  rw [List.length_cons] at hc
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hm' : ∀ w ∈ insert z r, ¬ QDir true w p0 q0 := by
    intro w hw hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    ·rcases Qdr hz hq with h | h
     ·exact hm a (by rw [aD]; simp) h
     ·exact hm b (by rw [aD]; simp) h
    ·exact hm w (by rw [aD]; simp [hw]) hq
   have tight : r.card = zs.length → False := fun e => by
    obtain ⟨f, hf⟩ := own0 ht (by rw [hi, e])
    obtain ⟨h1, h2⟩ := hf.mem p0 q0 hd0
    exact hm' _ h1 h2
   by_cases ha : a ∈ r
   ·have hb1 := Finset.card_insert_le b r
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at aD
    rw [aD] at hc; exact (tight (by omega)).elim
   ·by_cases hb : b ∈ r
    ·have ha1 := Finset.card_insert_le a r
     rw [Finset.insert_eq_of_mem hb] at aD
     rw [aD] at hc; exact (tight (by omega)).elim
    ·have e2 : s.card = r.card + 2 := by
      rw [aD, Finset.card_insert_of_notMem (by simp [aT, ha]), Finset.card_insert_of_notMem hb]
     obtain ⟨f', pol', fg⟩ := ih ht (by rw [hi]; omega) hm'
     obtain ⟨f, hf⟩ := QeF ha hb aT hz fg
     rw [aD]
     exact ⟨f, _, hf⟩
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   have ha1 := Finset.card_insert_le a r
   have ha : a ∉ r := fun ha => by
    rw [Finset.insert_eq_of_mem ha] at aD; rw [aD] at hc; omega
   obtain ⟨f', fg⟩ := own0 ht (by rw [hi]; rw [aD] at hc; omega)
   have hr : ∀ p q, PQ M t p q → f' p q ≠ z → f' p q ∈ r := fun p q h bD =>
    (Finset.mem_insert.mp (fg.mem p q h).1).resolve_left bD
   rw [aD]
   refine ⟨fun p q => if f' p q = z then a else f' p q, fun w => !decide (w = a), ?_, ?_⟩
   ·intro p q h
    have h2 := (fg.mem p q h).2
    by_cases e : f' p q = z
    ·simp only [e, if_true]
     refine ⟨by simp, ?_⟩
     rw [e] at h2
     have cH : z = M ^^^ a := by
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz.1
     simp only [QDir, cH, Nat.testBit_xor, h.1, h.2.2.1] at h2 ⊢
     cases h1 : a.testBit p <;> cases h3 : a.testBit q <;> simp_all
    ·have bD : f' p q ≠ a := fun ee => ha (ee ▸ hr p q h e)
     simp only [e, if_false]
     refine ⟨by simp [hr p q h e], ?_⟩
     simp only [bD, decide_false, Bool.not_false]
     exact h2
   ·intro p q p' q' h h' aZ
    by_cases e1 : f' p q = z <;> by_cases e2 : f' p' q' = z
    ·have e3 : f' p q' = z := (fg.rect p q p' q' h h' (e1.trans e2.symm)).trans e1
     simp only [e1, e3, if_true]
    ·exfalso; simp only [e1, e2, if_true, if_false] at aZ
     exact ha (aZ ▸ hr p' q' h' e2)
    ·exfalso; simp only [e1, e2, if_true, if_false] at aZ
     exact ha (aZ ▸ hr p q h e1)
    ·simp only [e1, e2, if_false] at aZ ⊢
     have e3 := fg.rect p q p' q' h h' aZ
     have : ¬ f' p q' = z := fun e => e1 (e3.symm.trans e)
     simp only [this, if_false]
     exact e3
theorem Qdw (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) : ∀ (ws : List W) (acc : List ℕ) (a b : ℕ), ∃ A B,
  covK g k ws acc a b = k ((ws.map g).reverse ++ acc) A B ∧
  (∀ r, A.testBit r = true ↔ a.testBit r = true ∨ ∃ w ∈ ws, (g w).testBit r = true) ∧
  (∀ r, B.testBit r = false → b.testBit r = false ∧ (a.testBit r = true → ∀ w ∈ ws, (g w).testBit r = false) ∧
   ∀ w ∈ ws, ∀ w' ∈ ws, (g w).testBit r = true → (g w').testBit r = true → w = w')
 | [], acc, a, b => ⟨a, b, rfl, by simp, by simp⟩
 | w :: ws, acc, a, b => by
  obtain ⟨A, B, h1, h2, h3⟩ := Qdw g k ws (g w :: acc) (Nat.lor a (g w)) (Nat.lor b (Nat.land a (g w)))
  refine ⟨A, B, ?_, ?_, ?_⟩
  ·have e : covK g k (w :: ws) acc a b = stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' =>
    stT (Nat.lor a x) fun a' => covK g k ws (x :: acc) a' b' := rfl
   rw [e, QaZ, QaZ, QaZ, h1]; simp
  ·intro r
   rw [h2, QaY, Bool.or_eq_true]
   simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  ·intro r hr
   obtain ⟨g1, g2, g3⟩ := h3 r hr
   rw [QaY, Bool.or_eq_false_iff, QaL] at g1
   obtain ⟨g1, g4⟩ := g1
   have g5 : (g w).testBit r = true → ∀ w' ∈ ws, (g w').testBit r = false := fun h =>
    g2 (by rw [QaY, h, Bool.or_true])
   refine ⟨g1, fun ha => ?_, ?_⟩
   ·rw [ha, Bool.true_and] at g4
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    ·exact g4
    ·exact g2 (by rw [QaY, ha, Bool.true_or]) w' hw'
   ·intro u hu v hv h h'
    rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
    ·rfl
    ·exact absurd h' (by rw [g5 h v hv1]; exact Bool.false_ne_true)
    ·exact absurd h (by rw [g5 h' u hu1]; exact Bool.false_ne_true)
    ·exact g3 u hu1 v hv1 h h'
theorem Qdd {n d U : ℕ} (hd : 0 < d) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r) :
  ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), (xs.map Prod.fst).Nodup →
   (∀ p ∈ xs, ∀ r, p.2.testBit r = true → U.testBit r = true → r < n * d ∧ F r = p.1) →
   (∀ p ∈ xs, ∀ r, acc.testBit r = true → F r ≠ p.1) →
   hDis d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qac d n) U (xs.map Prod.snd) acc = true
 | [], _, _, _, _ => rfl
 | p :: xs, acc, hn, h1, h2 => by
  rw [List.map_cons, List.nodup_cons] at hn
  have e : ∀ L H cm RS, hDis d L H cm RS U ((p :: xs).map Prod.snd) acc = stT (Nat.land p.2 U) fun f =>
   Bool.rec (motive := fun _ => Bool)
    (stT (Nat.land (rowS d L H cm f) (colS d cm RS f)) fun h =>
     Bool.rec (motive := fun _ => Bool) false (stT (Nat.lor acc h) (hDis d L H cm RS U (xs.map Prod.snd))) (Nat.beq (Nat.land acc h) 0))
    (hDis d L H cm RS U (xs.map Prod.snd) acc) (Nat.beq f 0) := fun _ _ _ _ => rfl
  rw [e, QaZ]
  cases hf : Nat.beq (Nat.land p.2 U) 0
  ·show stT _ _ = true
   rw [QaZ]
   have hh : ∀ r, (Nat.land (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) (Nat.land p.2 U))).testBit r = true → F r = p.1 := by
    intro r h
    rw [QaL, Bool.and_eq_true] at h
    obtain ⟨_, r1, e1, b1⟩ := Qei hd h.1
    obtain ⟨_, r2, e2, b2⟩ := Qeu hd h.2
    rw [QaL, Bool.and_eq_true] at b1 b2
    obtain ⟨l1, f1⟩ := h1 p List.mem_cons_self r1 b1.1 b1.2
    obtain ⟨l2, f2⟩ := h1 p List.mem_cons_self r2 b2.1 b2.2
    have := hr r1 r2 l1 l2 (f1.trans f2.symm)
    rw [e1, e2, Nat.mul_comm, Nat.div_add_mod] at this
    exact this.trans f1
   have hz : Nat.beq (Nat.land acc (Nat.land (rowS d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qac d n) (Nat.land p.2 U)))) 0 = true := by
    by_contra hc
    obtain ⟨r, hr'⟩ := bne0 (Bool.eq_false_iff.mpr hc)
    rw [QaL, Bool.and_eq_true] at hr'
    exact h2 p List.mem_cons_self r hr'.1 (hh r hr'.2)
   rw [hz]
   show stT _ _ = true
   rw [QaZ]
   refine Qdd hd F hr xs _ hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
   intro q hq r h
   rw [QaY, Bool.or_eq_true] at h
   rcases h with h | h
   ·exact h2 q (List.mem_cons_of_mem _ hq) r h
   ·intro he
    exact hn.1 (List.mem_map.mpr ⟨q, hq, by rw [← he, hh r h]⟩)
  ·exact Qdd hd F hr xs acc hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
theorem Qc3 {n d : ℕ} (hd : 0 < d) {ws : List W} {g : W → ℕ} (aR : (ws.map W.tt).Nodup) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r)
  (hB : ∀ w ∈ ws, ∀ r, (g w).testBit r = true → r < n * d)
  (hO : ∀ r < n * d, ∃ w ∈ ws, w.tt = F r ∧ (g w).testBit r = true) :
  covK g (rEnd d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qac d n)) ws [] 0 0 = true := by
 obtain ⟨A, B, h1, h2, h3⟩ := Qdw g (rEnd d (Nat.xor (Qal n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1)
  (Qal n d) (Qac d n)) ws [] 0 0
 rw [h1, List.append_nil]
 unfold rEnd
 have hA : Nat.beq A (Qal n d) = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Bool.eq_iff_iff, h2, kwFull_bit]
  constructor
  ·rintro (h | ⟨w, hw, h⟩)
   ·simp at h
   ·exact hB w hw r h
  ·intro h
   obtain ⟨w, hw, _, h⟩ := hO r h
   exact Or.inr ⟨w, hw, h⟩
 rw [hA]
 show stT _ _ = true
 rw [QaZ]
 have e : (ws.map g).reverse = ((ws.map fun w => (w.tt, g w)).reverse).map Prod.snd := by simp [List.map_reverse, Function.comp_def]
 rw [e]
 apply Qdd hd F hr
 ·rw [List.map_reverse, List.nodup_reverse]; simpa [Function.comp_def] using aR
 ·intro p hp r h hU
  rw [List.mem_reverse, List.mem_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hl := hB w hw r h
  rw [QbQ, Bool.and_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨w0, dt, e0, b0⟩ := hO r hl
  have := (h3 r hU.2).2.2 w hw w0 dt h b0
  exact ⟨hl, by rw [← e0, this]⟩
 ·intro p _ r h; simp at h
theorem QkK {D U : ℕ} (w : W) (r : ℕ) : (gCol D U w).testBit r =
    (((gPos D w).testBit r && !((Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) != 0)) ||
     ((Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r && !((Nat.land (gPos D w) U) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gCol vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not]
  cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 <;> simp [QaY]
theorem QfT {D V : ℕ} (g : W → ℕ) (w : W) (r : ℕ) : (gNx D V g w).testBit r =
    ((((g w).testBit r && (gPos D w).testBit r) && !((Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) != 0)) ||
     (((g w).testBit r && (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r) && !((Nat.land (Nat.land (g w) (gPos D w)) V) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gNx vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not, QaZ, ← QaL, ← QaL]
  cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight w.s0 D)) V) 0 <;>
    cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) 0 <;> simp [QaY]
theorem rr_of {M t k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W} {zs : List ℕ} (aR : (ws.map W.tt).Nodup)
  (hf : ∀ v ∈ ws, WWF M (QaO M t (List.range 36)) lanes v)
  (hp : ∀ pq ∈ QaO M t (List.range 36), PQ M t pq.1 pq.2)
  (h : Qao (bopM M) (uopM M) t zs (ws.map W.tt).toFinset) (bv : zs.length ≤ k)
  (hQ : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaO M t (List.range 36)) (ws.map W.tt).toFinset)) :
  Qds (2 ^ (QaO M t (List.range 36)).length - 1) M t k ws = true := by
 have cF : (ws.map W.tt).toFinset.card = ws.length := by
  rw [List.toFinset_card_of_nodup aR, List.length_map]
 have hc := QaA h
 rw [cF] at hc
 have e0 : QaF M t (List.range 36) = Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36)) := rfl
 have b1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (preD (Qbg M t (List.range 36)).length (QaX M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36)))[r].1 !=
    w.tt.testBit (Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaK (Qcr (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdI] at this
  exact this
 have b0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (preD (Qbg M t (List.range 36)).length (QaX M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36)))[r].1 &&
    !w.tt.testBit (Qav (Qbg M t (List.range 36)) (QaX M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaB (Qcr (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdI] at this
  exact this
 have pq : ∀ p ∈ Qbg M t (List.range 36), ∀ q ∈ QaX M t (List.range 36), PQ M t p q := by
  intro p hp q hq
  simp only [Qbg, QaX, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp hq
  exact ⟨hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩
 generalize hD : preD (Qbg M t (List.range 36)).length (QaX M t (List.range 36)).length = D at b1 b0

 have key : 0 < (QaX M t (List.range 36)).length → ∀ f pol, Own M t (ws.map W.tt).toFinset f pol →
   ((∀ w, pol w = true) → rrG Qfc M t ws = true) ∧ rrG Qfb M t ws = true := by
  intro hd f pol ho
  have hb : Nat.ble 1 (QaX M t (List.range 36)).length = true := Nat.ble_eq.mpr hd
  unfold rrG Qfc Qfb
  simp only [QaZ]
  rw [hb, hD]
  generalize hps : Qbg M t (List.range 36) = ps at b1 b0 pq hd
  generalize hns : QaX M t (List.range 36) = ns at b1 b0 pq hd
  have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
    (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∧
    PQ M t (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
   have b : r % ns.length < ns.length := Nat.mod_lt _ hd
   have e := Qcb a b
   have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
   rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
   exact ⟨by rw [QaJ]; exact hr, by congr 1; exact er.symm, pq _ (List.getElem_mem a) _ (List.getElem_mem b)⟩
  have lt0 : ∀ w ∈ ws, ∀ r, (gPos D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gPos, Qb0, b0 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
  have lt1 : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gAll, Qb0, b1 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
  have e0 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gPos D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gPos, Qb0, b0 w hw, dite_eq_left h, e]
  have e1 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gAll D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) != w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gAll, Qb0, b1 w hw, dite_eq_left h, e]
  have em : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = ((gAll D w).testBit r ^^ (gPos D w).testBit r) := by
   intro w _ r; rw [Qb0, Qe9, gAll, gPos, Qb0, Qb0]
  have ec : ∀ r r', r < ps.length * ns.length → r' < ps.length * ns.length →
    f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) = f (ps.getD (r' / ns.length) 0) (ns.getD (r' % ns.length) 0) →
    f (ps.getD ((r / ns.length * ns.length + r' % ns.length) / ns.length) 0)
     (ns.getD ((r / ns.length * ns.length + r' % ns.length) % ns.length) 0) =
    f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r r' h h' e
   have m : r' % ns.length < ns.length := Nat.mod_lt _ hd
   have d1 : (r / ns.length * ns.length + r' % ns.length) / ns.length = r / ns.length := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt m, Nat.add_zero]
   have d2 : (r / ns.length * ns.length + r' % ns.length) % ns.length = r' % ns.length := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m]
   rw [d1, d2]
   exact ho.rect _ _ _ _ (aV r h).choose_spec.2 (aV r' h').choose_spec.2 e
  have own : ∀ r < ps.length * ns.length, ∃ w ∈ ws, w.tt = f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) ∧
    QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   obtain ⟨m, q⟩ := ho.mem _ _ (aV r hr).choose_spec.2
   rw [List.mem_toFinset, List.mem_map] at m
   obtain ⟨w, hw, e⟩ := m
   exact ⟨w, hw, e, by rw [e]; exact q⟩
  constructor
  ·intro jf
   refine Qc3 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec lt0 ?_
   intro r hr
   obtain ⟨w, hw, e, q⟩ := own r hr
   refine ⟨w, hw, e, ?_⟩
   rw [jf] at q
   rw [e0 w hw r hr, q.1, q.2]; rfl
  ·obtain ⟨A, B, c1, c2, c3⟩ := Qdw (gAll D) (fun _ a b => stT (ndf a b) fun U =>
    Bool.rec (motive := fun _ => Bool) false
     (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd ns.length (Nat.xor (Qal ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qac ns.length ps.length)) ws [] 0 0) ws [] 0 0)
     (covK (gCol D U) (rEnd ns.length (Nat.xor (Qal ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qac ns.length ps.length)) ws [] 0 0)) ws [] 0 0
   show covK (gAll D) _ ws [] 0 0 = true
   simp only [QaZ] at c1 ⊢
   rw [c1]
   have un : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → (ndf A B).testBit r = true →
     r < ps.length * ns.length ∧ QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    have hl := lt1 w hw r h
    rw [QbQ, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q⟩ := own r hl
    have b : (gAll D w0).testBit r = true := by
     rw [e1 w0 dt r hl, q.1, q.2]; cases pol w0.tt <;> rfl
    rw [(c3 r hU.2).2.2 w hw w0 dt h b]
    exact ⟨hl, q⟩
   have nz : ∀ x : ℕ, (x != 0) = true → ∃ r, x.testBit r = true := fun x hx =>
    Nat.exists_testBit_of_ne_zero (by simpa using hx)
   have hW : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → r < ps.length * ns.length := by
    intro w hw r h
    rw [QkK, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    ·exact lt0 w hw r h.1
    ·rw [em w hw] at h
     cases h1 : (gAll D w).testBit r
     ·rw [h1, Bool.false_xor] at h; exact lt0 w hw r h.1
     ·exact lt1 w hw r h1
   have jg : ∀ r < ps.length * ns.length, ∃ w ∈ ws, w.tt = f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) ∧
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) ∧ (gCol D (ndf A B) w).testBit r = true := by
    intro r hr
    obtain ⟨w, hw, e, q⟩ := own r hr
    refine ⟨w, hw, e, q, ?_⟩
    rw [QkK]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (gPos D w) (ndf A B) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaL, Bool.and_eq_true] at h1
      have l1 := lt0 w hw r1 h1.1
      have s0 := h1.1
      rw [e0 w hw r1 l1, Bool.and_eq_true, Bool.not_eq_true'] at s0
      have := (un w hw r1 (by rw [e1 w hw r1 l1, s0.1, s0.2]; rfl) h1.2).2.1
      rw [hq, s0.1] at this; exact Bool.noConfusion this
     rw [z, em w hw, e1 w hw r hr, e0 w hw r hr, q.1, q.2]; simp
    ·rw [hq] at q
     have z : (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) (ndf A B) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaL, Bool.and_eq_true, em w hw] at h1
      have l1 : r1 < ps.length * ns.length := by
       cases h2 : (gAll D w).testBit r1
       ·rw [h2, Bool.false_xor] at h1; exact lt0 w hw r1 h1.1
       ·exact lt1 w hw r1 h2
      have s1 := h1.1
      rw [e1 w hw r1 l1, e0 w hw r1 l1] at s1
      have hA : (gAll D w).testBit r1 = true := by
       rw [e1 w hw r1 l1]
       revert s1
       cases w.tt.testBit (ps.getD (r1 / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r1 % ns.length) 0) <;> simp
      have := (un w hw r1 hA h1.2).2
      rw [hq] at this
      rw [this.1, this.2] at s1; exact Bool.noConfusion s1
     rw [z, e0 w hw r hr, q.1, q.2]; simp
   have g2 := Qc3 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec hW (fun r hr => by
    obtain ⟨w, hw, e, _, b⟩ := jg r hr; exact ⟨w, hw, e, b⟩)
   rw [g2]
   obtain ⟨A', B', c1', _, c3'⟩ := Qdw (gCol D (ndf A B)) (fun _ a b => stT (ndf a b) fun V =>
    covK (gNx D V (gCol D (ndf A B))) (rEnd ns.length (Nat.xor (Qal ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qac ns.length ps.length)) ws [] 0 0) ws [] 0 0
   show covK (gCol D (ndf A B)) _ ws [] 0 0 = true
   simp only [QaZ] at c1' ⊢
   rw [c1']
   have un' : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → (ndf A' B').testBit r = true →
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    rw [QbQ, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q, b⟩ := jg r (hW w hw r h)
    rw [(c3' r hU.2).2.2 w hw w0 dt h b]
    exact q
   refine Qc3 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec ?_ ?_
   ·intro w hw r h
    rw [QfT, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact hW w hw r h.1.1
   ·intro r hr
    obtain ⟨w, hw, e, q, b⟩ := jg r hr
    refine ⟨w, hw, e, ?_⟩
    rw [QfT, b, Bool.true_and, Bool.true_and]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (gPos D w)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaL, QaL, Bool.and_eq_true, Bool.and_eq_true] at h1
      have s0 := h1.1.2
      rw [e0 w hw r1 (hW w hw r1 h1.1.1), Bool.and_eq_true, Bool.not_eq_true'] at s0
      have := (un' w hw r1 h1.1.1 h1.2).1
      rw [hq, s0.1] at this; exact Bool.noConfusion this
     rw [z, em w hw, e1 w hw r hr, e0 w hw r hr, q.1, q.2]; simp
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaL, QaL, Bool.and_eq_true, Bool.and_eq_true, em w hw] at h1
      have l1 := hW w hw r1 h1.1.1
      have s1 := h1.1.2
      rw [e1 w hw r1 l1, e0 w hw r1 l1] at s1
      have := un' w hw r1 h1.1.1 h1.2
      rw [hq] at this
      rw [this.1, this.2] at s1; exact Bool.noConfusion s1
     rw [z, e0 w hw r hr, q.1, q.2]; simp
 have nd : ∀ T, (0 < (QaX M t (List.range 36)).length → rrG T M t ws = true) → rrG T M t ws = true := by
  intro T h
  by_cases hd : 0 < (QaX M t (List.range 36)).length
  ·exact h hd
  ·have hb : Nat.ble 1 (QaX M t (List.range 36)).length = false := by
    rw [Bool.eq_false_iff]; intro hh; exact hd (Nat.ble_eq.mp hh)
   unfold rrG; simp only [QaZ]; rw [hb]
 unfold Qds
 rw [QaZ]
 cases h0 : Nat.beq (Nat.succ k) (lenW ws)
 ·cases h1 : Nat.beq k (lenW ws)
  ·exact Qe2 hf hQ
  ·cases h2 : Nat.beq (Qau false ws) (2 ^ (QaO M t (List.range 36)).length - 1)
   ·apply nd; intro hd
    rw [QdP, Nat.beq_eq] at h1

    have ex : ∃ pq ∈ QaO M t (List.range 36), ∀ w ∈ ws, ¬ QDir true w.tt pq.1 pq.2 := by
     by_contra hc
     push_neg at hc
     have : Qau false ws = 2 ^ (QaO M t (List.range 36)).length - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [QbG, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      ·rintro ⟨w, hw, h⟩
       have h' : w.s0.testBit r = true := h
       rw [QaB (hf w hw)] at h'
       by_contra hr
       rw [dite_eq_right hr] at h'; exact Bool.noConfusion h'
      ·intro hr
       obtain ⟨w, hw, q⟩ := hc _ (List.getElem_mem hr)
       refine ⟨w, hw, ?_⟩
       show w.s0.testBit r = true
       rw [QaB (hf w hw), dite_eq_left hr, q.1, q.2]; rfl
     rw [this] at h2
     rw [Nat.beq_eq.mpr rfl] at h2; exact Bool.noConfusion h2
    obtain ⟨pq', fE, iQ⟩ := ex
    have hm : ∀ w ∈ (ws.map W.tt).toFinset, ¬ QDir true w pq'.1 pq'.2 := by
     intro w hw
     rw [List.mem_toFinset, List.mem_map] at hw
     obtain ⟨u, hu, rfl⟩ := hw
     exact iQ u hu
    by_cases hz : zs.length = k
    ·obtain ⟨f, pol, ho⟩ := own1 (hp _ fE) h (by rw [cF]; omega) hm
     exact (key hd f pol ho).2
    ·obtain ⟨f, ho⟩ := own0 h (by rw [cF]; omega)
     obtain ⟨m, q⟩ := ho.mem _ _ (hp _ fE)
     exact (hm _ m q).elim
   ·rfl
 ·rw [QdP, Nat.beq_eq] at h0
  apply nd; intro hd
  obtain ⟨f, ho⟩ := own0 h (by rw [cF]; omega)
  exact (key hd f _ ho).1 (fun _ => rfl)
theorem Qd3 {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (dj : ac ≠ 0) (dk : ac ≠ M)
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (ed : ad = QaO M ac (List.range 36))
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
   (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
   QbP avM_fn lanes k pz ws →
   QbX (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k →
   Qb9 M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qaq lanes.length) k ls pz ws = true := by
 intro k; induction k with
 | zero =>
  intro ls pz zs ws aR _ _ aO bv
  have cC : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cC
  obtain ⟨x, rfl, hx⟩ := Qbc aR aO
  simp [Qb9, Qed, hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws aR _ _ aO bv
   exact Qcg aR (QaG aO) bv
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws aR bu _ aO bv
    exact Qdl aR (fun w hw => (bu w hw).sub) dj dk (QaG aO) bv
   | succ k =>
    intro ls pz zs ws aR bu ax aO bv
    change (Qen (2 ^ ad.length - 1) M ac (k + 3) ws && Qfz M ac (2 ^ ad.length - 1) (Qaq lanes.length) (k + 2)
     (Qb9 M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qaq lanes.length) (k + 2)) ls pz ws) = true
    rw [Bool.and_eq_true]
    constructor
    ·have cF : (ws.map W.tt).toFinset.card = ws.length := by
      rw [List.toFinset_card_of_nodup aR, List.length_map]
     subst ed
     refine (Qe1 _ _ _ _ _).trans (rr_of aR bu hp (QaG aO) bv fun hq => ?_)
     rw [QdP, Nat.beq_eq] at hq
     exact QeY hp (QaG aO) (by omega)
    ·have i4 := Qfa M ac (2 ^ ad.length - 1) (Qaq lanes.length) (k + 2)
      (Qb9 M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qaq lanes.length) (k + 2)) ⟨ls, pz, ws⟩
     rw [i4, Bool.or_eq_true]
     by_cases hg : ws.map W.tt = [ac]
     ·left; simp [Qed, hg]
     ·right; rw [List.any_eq_true]
      obtain ⟨c, hc, zs', c4, cA, aP, hX, hY⟩ := Qfl hp bL aR bu ax aO bv hg
      exact ⟨c, hc, ih c.ls c.pz zs' c.ws cA aP hX hY c4⟩
def QaT (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * QaT tt ag
def QaS (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * QaS tt ag
lemma Qc9 (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdR (QaT tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
 induction lanes with
 | nil => exact ⟨by simp [QaT], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaT
  have gi : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qay]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaT tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
    rw [hm]; refine ⟨gi, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa8] using he
   | succ l =>
    rw [Qaz]
    have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaT tt ag) / 64 =
      QaT tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qc8 (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdR (QaS tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
 induction lanes with
 | nil => exact ⟨by simp [QaS], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaS
  have gi : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qay]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaS tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
    rw [hm]; refine ⟨gi, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa8] using he
   | succ l =>
    rw [Qaz]
    have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaS tt ag) / 64 =
      QaS tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qfk {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (bu : ∀ w ∈ ws, WWF M ad lanes w) (aI : ws.length ≤ 63) :
  sumC ws < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qad (sumC ws) l = Qan ws l ∧ Qan ws l ≤ ws.length := by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, Qan, Qct], by simp [Qan]⟩⟩
 | cons w ag ih =>
  have bs := bu w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bu x (List.mem_cons_of_mem _ hx)
  have ⟨hZ, eQ⟩ := ih aG (by simp only [List.length_cons] at aI; omega)
  have ef := QaQ bs
  have du := QbT lanes.length w.c (sumC ag) ef.1 hZ (fun l hl => by
   have := (ef.2 l hl).1; have := (eQ l hl).1; have := (eQ l hl).2
   simp only [List.length_cons] at aI; omega)
  refine ⟨du.1, fun l hl => ?_⟩
  change Qad (w.c + sumC ag) l = Qad w.c l + Qan ag l ∧
   Qad w.c l + Qan ag l ≤ ag.length + 1
  rw [du.2 l hl, (eQ l hl).1]
  have := (ef.2 l hl).1; have := (eQ l hl).2
  exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def Qag : ℕ := 12529996754
lemma QfS : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma Qbo (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
 rw [QfS, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qke (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map Qke
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def QeR (M k : ℕ) : Prop := ¬ QbI (bopM M) (uopM M) (Qag &&& M) k (avM M)
def Qee (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
 Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
 Nat.beq w.lo (loOf ad w.tt) && Nat.beq w.hi (hiOf ad w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (QaT w.tt lanes) && Nat.beq w.b (QaS w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOf ad w
 let hi := hiOf ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaT w lanes
 let b := QaS w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def Qbe : List ℕ → List ℕ → List ℕ
 | [], acc => acc.reverse
 | x :: xs, acc => if acc.contains x then Qbe xs acc else Qbe xs (x :: acc)
lemma Qfu {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (h : Qee M ad lanes w = true) : WWF M ad lanes w := by
 unfold Qee at h
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Qa8, QaP, Qea] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a7, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
 refine ⟨a7, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
 ·rw [ha]; exact Qc9 w.tt lanes
 ·rw [hb]; exact Qc8 w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem QeM (W : List (List Bool)) (i r : ℕ) :
  (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem QaV (W : List (List Bool)) (i r : ℕ) :
  (beh W i).testBit r = (W.getD r []).getD i false := by
 rw [beh, QcC, QeM]
theorem QdA {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
 exact List.getElem_mem h
theorem QdB {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
 simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem QeK {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
  (step w g).getD i false = w.getD i false := by
 simp only [step, List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 ·rw [List.getElem?_append_left h]
 ·rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem QeL {w : List Bool} {g : Gate} :
  (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
 simp [step, List.getD_eq_getElem?_getD]
theorem QdO (W : List (List Bool)) (g : Gate) (r : ℕ) :
  (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < W.length
 ·simp [h]
 ·simp [h]
theorem Qe6 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
  (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaV, QaV, QdO]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]; rw [QeK (by rw [hl _ (QdA h)]; exact hi)]
 ·simp only [h, ↓reduceIte]; rw [QdB (Nat.le_of_not_lt h)]
theorem Qfv {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
  (hi : L ≤ i) : beh W i = 0 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaV, Nat.zero_testBit]
 by_cases h : r < W.length
 ·exact List.getD_eq_default _ _ (by rw [hl _ (QdA h)]; exact hi)
 ·rw [QdB (Nat.le_of_not_lt h)]; rfl
theorem QiQ {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
  (beh W i).testBit r = false := by
 rw [QaV, QdB (by omega)]; rfl
lemma QeI {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_land, Qbo]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma Qfh {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Qbo]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def Qe0 (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem Qcd {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (g : Gate) (z : ℕ)
  (hz : ∀ r, (r < NM → z.testBit r =
    g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
   (NM ≤ r → z.testBit r = false)) :
  beh (W.map (fun w => step w g)) L = z := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaV, QdO]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]
  have := QeL (w := W.getD r []) (g := g)
  rw [hl _ (QdA h)] at this
  rw [this, (hz r).1 (hN ▸ h)]
 ·simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem Qfs {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (av : Finset ℕ) (ax : ∀ i, Qaw CELL_FULL av (beh W i))
  (g : Gate) (hg : Qe0 g) :
  ∃ z, (Qaw CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
    (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
   beh (W.map (fun w => step w g)) L = z := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨iz, aI⟩ := hg
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at iz
 simp only at aI
 have hi := QiQ hN
 have i0 : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [Qbo]; simp; omega
 have eR : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [Qbo]; simp; omega
 match inputs, aI with
 | [], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qcd hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
  ·refine ⟨0, Or.inl (Or.inl rfl), Qcd hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qcd hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
 | [i], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i, Or.inl (ax i), Qcd hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaV, GateOp.eval], hi i r⟩
  ·refine ⟨beh W i, Or.inl (ax i), Qcd hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaV, GateOp.eval], hi i r⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qcd hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaV, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | [i, j], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i &&& beh W j, ?_, Qcd hl hN _ _ ?_⟩
   ·by_cases cC : beh W i &&& beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i &&& beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·simp [jh] at cC
      ·left; rw [hi1, Nat.and_comm, QeI (hi j)]; exact ax j
      ·rcases ax j with ji | hj1 | hjm
       ·simp [ji] at cC
       ·left; rw [hj1, QeI (hi i)]; exact ax i
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.and_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaV, GateOp.eval], fun hr => by simp [hi i r hr]⟩
  ·refine ⟨beh W i ||| beh W j, ?_, Qcd hl hN _ _ ?_⟩
   ·by_cases cC : beh W i ||| beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i ||| beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·left; rw [jh, Nat.zero_or]; exact ax j
      ·rw [hi1, Nat.or_comm, Qfh (hi j)] at bR; exact absurd rfl bR
      ·rcases ax j with ji | hj1 | hjm
       ·left; rw [ji, Nat.or_zero]; exact ax i
       ·rw [hj1, Qfh (hi i)] at bR; exact absurd rfl bR
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.or_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaV, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qcd hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaV, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | _ :: _ :: _ :: _, h => simp at h
def Qdz (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem Qfm (gs : List Gate) :
  ∀ W, Qdz gs W = W.map (fun w => gs.foldl step w) := by
 induction gs with
 | nil => intro W; simp [Qdz]
 | cons g gs ih => intro W; show Qdz gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem Qfy (gs : List Gate) (hg : ∀ g ∈ gs, Qe0 g)
  (dj : Qag ≠ 0) (dk : Qag ≠ CELL_FULL) :
  ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
   (∀ i, Qaw CELL_FULL av (beh W i)) → ∀ o, beh (Qdz gs W) o = Qag →
   QbI (bopM CELL_FULL) (uopM CELL_FULL) Qag gs.length av := by
 induction gs with
 | nil =>
  intro L W av _ _ ax o ho
  rcases (ho ▸ ax o) with h0 | h1 | hmem
  ·exact absurd h0 dj
  ·exact absurd h1 dk
  ·exact hmem
 | cons g gs ih =>
  intro L W av hl hN ax o ho
  obtain ⟨z, hz, jj⟩ := Qfs hl hN av ax g (hg g (by simp))
  have jk : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
   intro w hw; obtain ⟨w0, dt, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 dt]
  have dZ : (W.map (fun w => step w g)).length = NM := by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a, ha, b, hb, aT, hz⟩ | ⟨a, ha, hz⟩
  ·have aL : ∀ i, Qaw CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact hin
    ·rw [Qe6 hl g hi]; exact ax i
   exact Or.inl (ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ av jk dZ aL o ho)
  ·have aL : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe6 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
  ·have aL : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe6 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inr ⟨a, ha, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
lemma QkI : X_FULL.length = NM := by decide +kernel
lemma QfR : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma QbZ : Qag ≠ 0 ∧ Qag ≠ CELL_FULL ∧ Qag &&& CELL_FULL = Qag := by decide +kernel
lemma QiM : (List.range 12).all (fun i =>
  let x := beh X_FULL i
  Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma QiN : enc (allCells.map (fun p => (12529996754 : ℕ).testBit (6 * p.1.val + p.2.val))) = Qag := by decide +kernel
def QaM (i j w : Nat) : Nat :=
 if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem Qdj (i j w k : Nat) :
  (QaM i j w).testBit k = w.testBit (Equiv.swap i j k) := by
 by_cases eqij : i = j
 ·subst j
  simp [QaM]
 by_cases ki : k = i
 ·subst k
  simp only [Equiv.swap_apply_left]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaM, if_pos h] using h
  ·simp only [QaM, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.true_or]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 by_cases kj : k = j
 ·subst k
  simp only [Equiv.swap_apply_right]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaM, if_pos h] using h.symm
  ·simp only [QaM, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.or_true]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 ·rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  unfold QaM
  split
  ·rfl
  ·simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
    Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def Qaj : List (Nat × Nat) → Nat → Nat
 | [], w => w
 | (i,j)::xs, w => QaM i j (Qaj xs w)
def Qb8 : List (Nat × Nat) → Equiv.Perm Nat
 | [] => Equiv.refl _
 | (i,j)::xs => (Equiv.swap i j).trans (Qb8 xs)
theorem Qa9 (xs : List (Nat × Nat)) (w k : Nat) :
  (Qaj xs w).testBit k = w.testBit (Qb8 xs k) := by
 induction xs generalizing k with
 | nil => rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Qdj i j _ k).trans (ih _)
theorem Qdn (xs : List (Nat × Nat)) : Function.Injective (Qaj xs) := by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩ := (Qb8 xs).surjective k
 simpa only [Qa9] using congrArg (fun z : Nat => z.testBit j) eq
theorem Qdo (xs : List (Nat × Nat)) (a b : Nat) :
  Qaj xs (a &&& b) = Qaj xs a &&& Qaj xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa9, Nat.testBit_land]
theorem QdL (xs : List (Nat × Nat)) (a b : Nat) :
  Qaj xs (a ||| b) = Qaj xs a ||| Qaj xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa9, Nat.testBit_lor]
theorem Qdm (xs : List (Nat × Nat)) (a b : Nat) :
  Qaj xs (a ^^^ b) = Qaj xs a ^^^ Qaj xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa9, Nat.testBit_xor]
theorem Qc6 (xs : List (Nat × Nat)) : Qaj xs 0 = 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [Qa9]
theorem QcS (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
  QbI (bopM m) (uopM m) g k s →
  QbI (bopM (Qaj xs m)) (uopM (Qaj xs m))
   (Qaj xs g) k (s.image (Qaj xs)) := by
 let f := Qaj xs
 have fi : Function.Injective f := Qdn xs
 have z0 : f 0 = 0 := Qc6 xs
 have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
  ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
 induction k generalizing s with
 | zero =>
  intro h
  exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
  ·exact Or.inl (ih s skip)
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
    fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_insert.mp member with rfl | h
    ·exact Finset.mem_insert.mpr (Or.inl (Qdo xs a b))
    ·rcases Finset.mem_singleton.mp h with rfl
     exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (QdL xs a b)))
   ·simpa only [Finset.image_insert] using ih _ next
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
    ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_singleton.mp member with rfl
    exact Finset.mem_singleton.mpr (Qdm xs m a)
   ·simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Qar (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
 ¬ QbI (bopM M) (uopM M) (Qag &&& M) k (avMA M A)
def Qel : List ℕ → ℕ → List ℕ
 | [], _ => []
 | x :: xs, am => if am % 2 = 1 then x :: Qel xs (am / 2) else Qel xs (am / 2)
def inpA (am : ℕ) : List ℕ := Qel INP_ALL am
theorem Qdk {M k : ℕ} (h : Qar M INP_ALL k) : QeR M k := h
theorem Qf2 {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
 intro x hx
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
 exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem QcD {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
  (h' : Qar M A' k) : Qar M A k :=
 fun hb => h' (Qbp hb (Qf2 h))
theorem QbR {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
  (h' : Qar M A' k) : Qar M A k :=
 QcD (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def Qbz (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
 ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
  ¬ QbX (bopM M) (uopM M) (Qag &&& M) 0 zs S
theorem Qbj {M K : ℕ} {A : List ℕ} (h : Qbz M A K []) :
  Qar M A K := by
 intro hb
 obtain ⟨zs, bv, S, hS, aO⟩ := Qd6 hb
 exact h zs S bv hS (fun _ hr => nomatch hr) aO
theorem QdW (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
  (hA : A.all (fun a => a == w || A'.contains a) = true)
  (h1 : Qbz M A' K req) (h2 : Qbz M A K (w :: req)) : Qbz M A K req := by
 intro zs S bv hS eS aO
 by_cases hw : w &&& M ∈ S
 ·refine h2 zs S bv hS ?_ aO
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr'
  ·exact hw
  ·exact eS r hr'
 ·refine h1 zs S bv ?_ eS aO
  intro x hx
  have j6 := hS hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at j6 ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := j6
  refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
  have hb := List.all_eq_true.mp hA a ha
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
  rcases hb with rfl | hmem
  ·exact absurd hx hw
  ·exact hmem
def QcE (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def Qcm (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaO M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbe raw []).map (mkW ad lanes)
def Qcx (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) : Bool :=
 let ad := QaO M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land Qag M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qaq lanes.length) &&
 Nat.beq aq (QaN K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qag p.1) 0 && !Nat.beq (Nat.land Qag p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (Qee M ad lanes) &&
 A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem Qd2 {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
  {A req : List ℕ}
  (dc : Qcx M ac aw aj af aq K lanes inpw A = true)
  (hL : ∀ p ∈ lanes, Qar p.1 A (p.2 - 1))
  (cp : ((inpw.sublists.filter (fun l => QcE M req l && QbC aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qb9 M ac aw aj af K s.ls s.pz s.ws) = true) :
  Qbz M A K req := by
 unfold Qcx at dc
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, Qa8, Qea,
  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at dc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eg, bq⟩, ib⟩, ic⟩, gj⟩, gk⟩, eh⟩, gl⟩, hK13⟩, ej⟩,
  hnd_inpw⟩, hwf_inpw⟩, dy⟩, hsub_inpw⟩ := dc
 have dj : ac ≠ 0 := fun he => by simp [he] at ib
 have dk : ac ≠ M := fun he => by simp [he] at ic
 let ad := QaO M ac (List.range NM)
 have cq : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := Qeg M ac (List.range NM)
 have cr : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avMA p.1 A) := by
  intro p hp
  obtain ⟨⟨⟨⟨ek, jl⟩, jm⟩, jn⟩, _⟩ := ej p hp
  have de : ac &&& p.1 = Qag &&& p.1 := by
   rw [bq, Nat.and_assoc, Nat.and_comm M p.1, ek]
  refine ⟨ek, ?_, ?_, jn, ?_⟩
  ·rw [de]; intro he; simp [he] at jl
  ·rw [de]; intro he; simp [he] at jm
  ·rw [de]; exact hL p hp
 have c5 : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
  intro p hp
  have hc := ej p hp
  exact ⟨hc.1.2, hc.2⟩
 intro zs S c6 gn eS aO
 rw [← bq] at aO
 let l := inpw.filter (fun w => decide (w.tt ∈ S))
 have gq : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
 have cG : (l.map W.tt).Nodup := by
  have ie : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
  exact hnd_inpw.sublist ie
 have cs : ∀ w ∈ l, WWF M ad lanes w := fun w hw =>
  Qfu (hwf_inpw w (List.mem_filter.mp hw).1)
 have fh : (l.map W.tt).toFinset = S := by
  ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  ·rintro ⟨w, ⟨_, fG⟩, rfl⟩; exact fG
  ·intro j7
   have fj := gn j7
   simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at fj
   rcases fj with ⟨⟨u, el, rfl⟩, ev, i1⟩
   rcases dy u el with (h0 | h1) | hmem
   ·exact absurd h0 ev
   ·exact absurd h1 i1
   ·obtain ⟨w, ig, fk⟩ := List.mem_map.mp hmem
    exact ⟨w, ⟨ig, fk.symm ▸ j7⟩, fk⟩
 have cv : QbX (bopM M) (uopM M) ac 0 zs (l.map W.tt).toFinset := fh ▸ aO
 have dz := QaG cv
 have eT : l.length ≤ K + 1 := by
  have := QaA dz
  rw [List.toFinset_card_of_nodup cG, List.length_map] at this; omega
 have jo := Qc7 K lanes (by omega)
  (fun p hp => ⟨(c5 p hp).1, by have := (c5 p hp).2; omega⟩)
 have dl := Qfk cs (by omega)
 have dq := Qak lanes.length (QaN K lanes) (sumC l) jo.1 dl.1 (fun idx bW => by
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bW]; exact List.getElem_mem bW
  have := c5 _ hmem
  rw [jo.2 idx bW, (dl.2 idx bW).1]; have := (dl.2 idx bW).2; omega)
 have en : QbP (fun M' => avMA M' A) lanes K (aq - sumC l) l := by
  rw [gl]
  refine ⟨dq.1, fun idx bW => ?_⟩
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bW]; exact List.getElem_mem bW
  have hlp := cr _ hmem
  have hlb := c5 _ hmem
  rw [dq.2 idx bW, jo.2 idx bW, (dl.2 idx bW).1]
  have hsl := (dl.2 idx bW).2
  refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
  intro w hw
  have eU : w ∈ inpw := (List.mem_filter.mp hw).1
  obtain ⟨u, el, cg⟩ := List.mem_map.mp (hsub_inpw w eU)
  have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
   rw [← cg, Nat.and_assoc, Nat.and_comm M _, hlp.1]
  rw [hwm]
  by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
  ·exact Or.inl h0
  ·by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
   ·exact Or.inr (Or.inl h1)
   ·exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, el, rfl⟩), h0, h1⟩))
 have ii : (aq - sumC l) &&& af = af := by
  rw [eh]
  exact QbH (avM_fn := fun M' => avMA M' A) cr cG cs en dz c6
 have bD : l.isEmpty = false := by
  cases hl : l
  ·exfalso
   have h1 := Qbk cq cs dz
   rw [hl, Qb4] at h1
   have gr : 0 < ad.length := by
    have dV : ∃ b < NM, M.testBit b = true ∧ ac.testBit b = true := by
     by_contra hall; push Not at hall
     apply dj; apply Nat.eq_of_testBit_eq; intro b
     rw [Nat.zero_testBit]
     by_cases hb' : b < NM
     ·by_cases ez : M.testBit b = true
      ·exact Bool.eq_false_iff.mpr (hall b hb' ez)
      ·have ix : M.testBit b = false := Bool.eq_false_iff.mpr ez
       rw [bq, Nat.testBit_land, ix, Bool.and_false]
     ·have ez : M.testBit b = false := by
       have := congrArg (fun n => n.testBit b) eg
       rw [Nat.testBit_land, Qbo] at this; simp [hb'] at this; exact this
      rw [bq, Nat.testBit_land, ez, Bool.and_false]
    have gh : ∃ b < NM, M.testBit b = true ∧ ac.testBit b = false := by
     by_contra hall; push Not at hall
     apply dk; apply Nat.eq_of_testBit_eq; intro b
     by_cases hb' : b < NM
     ·by_cases ez : M.testBit b = true
      ·have htb : ac.testBit b = true := by
        cases h : ac.testBit b
        ·exact absurd h (hall b hb' ez)
        ·rfl
       rw [htb, ez]
      ·have ix : M.testBit b = false := Bool.eq_false_iff.mpr ez
       rw [bq, Nat.testBit_land, ix, Bool.and_false]
     ·have ez : M.testBit b = false := by
       have := congrArg (fun n => n.testBit b) eg
       rw [Nat.testBit_land, Qbo] at this; simp [hb'] at this; exact this
      rw [bq, Nat.testBit_land, ez, Bool.and_false]
    obtain ⟨p, jn, hp2, hp3⟩ := dV
    obtain ⟨q, hq1, hq2, hq3⟩ := gh
    have hmem : (p, q) ∈ ad := by
     simp only [ad, QaO, List.mem_append]
     right
     simp only [QaF, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true']
     exact ⟨p, ⟨jn, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
    exact List.length_pos_of_mem hmem
   have hpow : 1 < 2 ^ ad.length := Nat.one_lt_pow (Nat.ne_of_gt gr) (by decide)
   omega
  ·rfl
 have bA : QbC aj af aq K l = true := by
  unfold QbC
  simp only [bD, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Qa8]
  refine ⟨⟨⟨eT, ii⟩, ?_⟩, ?_⟩
  ·rw [gk]
   cases aI : Nat.beq l.length (K + 1)
   ·simp only [Bool.not_false]; exact Qbk cq cs dz
   ·simp only [Bool.not_true]; exact Qbl cq cG cs dz c6 (Nat.beq_eq.mp aI)
  ·split_ifs with h
   ·rw [gk]; exact Qcj cq cG cs dz c6 h
   ·rfl
 have gv : QcE M req l = true := by
  simp only [QcE, List.all_eq_true, Qa8, List.contains_iff_mem]
  intro r hr
  have j8 := eS r hr
  rw [← fh] at j8
  exact List.mem_toFinset.mp j8
 have eV : l ∈ inpw.sublists.filter (fun l => QcE M req l && QbC aj af aq K l) :=
  List.mem_filter.mpr ⟨gq, by simp [gv, bA]⟩
 have h1 := Qd3 (avM_fn := fun M' => avMA M' A) dj dk cq rfl cr K 0
  (aq - sumC l) zs l cG cs en cv c6
 rw [← gj, ← gk, ← eh] at h1
 have h2 := List.all_eq_true.mp cp ⟨0, Nat.sub aq (sumC l), l⟩ (List.mem_map.mpr ⟨l, eV, rfl⟩)
 change !Qb9 M ac aw aj af K 0 (aq - sumC l) l = true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
 cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
  (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem Qj9 (i j w : ℕ) : swF i j w = QaM i j w := by
 have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
  intro a
  change 1 &&& (w >>> a) = _
  rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
 unfold swF QaM
 rw [key i, key j]
 cases w.testBit i <;> cases w.testBit j <;> rfl
theorem QiU (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = Qaj xs w := by
 induction xs with
 | nil => rfl
 | cons p xs ih =>
  obtain ⟨i, j⟩ := p
  change swF i j (pgF xs w) = QaM i j (Qaj xs w)
  rw [Qj9, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
 !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
 Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land Qag M)) (Nat.land Qag M') &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem Qfj (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
  (hc : tbC xs M M' A A' = true) (h : Qar M' A' k) : Qar M A k := by
 intro hb
 simp only [tbC, Bool.and_eq_true, Nat.beq_eq, QiU, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := QcS xs M (Qag &&& M) k (avMA M A) hb
 have hT' : Qaj xs (Qag &&& M) = Qag &&& M' := hT
 rw [hM, hT'] at hb'
 refine h (Qbp hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, QiU] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (Qaj xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (Qaj xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def Qa4 (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
 let ad := QaO M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land Qag M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qaq lanes.length) &&
 Nat.beq aq (QaN K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qag p.1) 0 && !Nat.beq (Nat.land Qag p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem Qd9 (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) :
  Qcx M ac aw aj af aq K lanes inpw A =
   (Qa4 M ac aw aj af aq K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (Qee M (QaO M ac (List.range NM)) lanes) &&
   A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
   inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem Qdi : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ Qbe xs acc ↔ y ∈ xs ∨ y ∈ acc := by
 intro xs
 induction xs with
 | nil => intro acc y; simp [Qbe]
 | cons x xs ih =>
  intro acc y
  by_cases hc : acc.contains x = true
  ·have hx : x ∈ acc := List.contains_iff_mem.mp hc
   rw [Qbe, if_pos hc, ih, List.mem_cons]
   constructor
   ·rintro (h | h)
    ·exact Or.inl (Or.inr h)
    ·exact Or.inr h
   ·rintro ((rfl | h) | h)
    ·exact Or.inr hx
    ·exact Or.inl h
    ·exact Or.inr h
  ·rw [Qbe, if_neg hc, ih, List.mem_cons, List.mem_cons]
   tauto
theorem Qd8 : ∀ (xs acc : List ℕ), acc.Nodup → (Qbe xs acc).Nodup := by
 intro xs
 induction xs with
 | nil => intro acc h; rw [Qbe]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc : acc.contains x = true
  ·rw [Qbe, if_pos hc]; exact ih acc h
  ·rw [Qbe, if_neg hc]
   exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem QkC (ad lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW ad lanes w).tt = w := rfl
theorem Qfo (ad lanes : List (ℕ × ℕ)) :
  ∀ L : List ℕ, (L.map (mkW ad lanes)).map W.tt = L := by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons, ih, QkC]
theorem Qec (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  (Qcm M ac lanes A).map W.tt =
   Qbe ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
 Qfo _ _ _
theorem Qft {M : ℕ} {ad lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
  (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
  Qee M ad lanes (mkW ad lanes y) = true := by
 have e : Qee M ad lanes (mkW ad lanes y) =
   (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
   Nat.beq (loOf ad y) (loOf ad y) && Nat.beq (hiOf ad y) (hiOf ad y) &&
   Nat.beq (Nat.xor (loOf ad y) (hiOf ad y)) (Nat.xor (loOf ad y) (hiOf ad y)) &&
   Nat.beq (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y)))
    (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y))) &&
   Nat.beq (QaT y lanes) (QaT y lanes) && Nat.beq (QaS y lanes) (QaS y lanes) &&
   Nat.beq (Nat.lor (QaT y lanes) (QaS y lanes))
    (Nat.lor (QaT y lanes) (QaS y lanes))) := rfl
 rw [e, hy, h0, h1]
 simp [Nat.beq_refl]
theorem QdN {M ac : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
  (hw : w ∈ Qcm M ac lanes A) :
  ∃ x ∈ A, w = mkW (QaO M ac (List.range NM)) lanes (Nat.land x M) ∧
   Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
 simp only [Qcm, List.mem_map] at hw
 obtain ⟨y, hy, rfl⟩ := hw
 have h := (Qdi _ [] y).mp hy
 simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
 exact ⟨x, hx, rfl, h0, h1⟩
theorem Qev {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
  (h : Qa4 M ac aw aj af aq K lanes = true) :
  Qcx M ac aw aj af aq K lanes (Qcm M ac lanes A) A = true := by
 rw [Qd9, h, Bool.true_and]
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
 refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
 ·rw [Qec]; exact Qd8 _ _ List.nodup_nil
 ·intro w hw
  obtain ⟨x, _, rfl, h0, h1⟩ := QdN hw
  exact Qft (by rw [Qa8, Qa8, Nat.and_assoc, Nat.and_self]) h0 h1
 ·intro x hx
  show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
   ((Qcm M ac lanes A).map W.tt).contains (Nat.land x M)) = true
  rw [Qec]
  cases h0 : Nat.beq (Nat.land x M) 0
  ·cases h1 : Nat.beq (Nat.land x M) M
   ·simp only [Bool.false_or]
    apply List.contains_iff_mem.mpr
    apply (Qdi _ _ _).mpr
    left
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
   ·simp
  ·simp
 ·intro w hw
  obtain ⟨x, hx, rfl, _, _⟩ := QdN hw
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem QdG {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : Qa4 M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qar p.1 A (p.2 - 1))
  (cp : (((Qcm M ac lanes A).sublists.filter
   (fun l => QcE M req l && QbC aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qb9 M ac aw aj af K s.ls s.pz s.ws) = true) :
  Qbz M A K req :=
 Qd2 (Qev dc) hL cp
lemma Qf4 (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
 show (w.testBit i).toNat = (w >>> i) &&& 1
 rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
 rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def QiH (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) ad
def QiL (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) ad
theorem QiG (ad : List (ℕ × ℕ)) (w : ℕ) : QiH ad w = loOf ad w := by
 unfold loOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : QiH (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (QiH t w)) := rfl
  rw [e, ih, ← Qf4]; rfl
theorem QiK (ad : List (ℕ × ℕ)) (w : ℕ) : QiL ad w = hiOf ad w := by
 unfold hiOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : QiL (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (QiL t w)) := rfl
  rw [e, ih, ← Qf4]; rfl
def mkWS (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := QiH ad w
 let hi := QiL ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaT w lanes
 let b := QaS w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem QfL (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS ad lanes = mkW ad lanes := by
 funext w; unfold mkWS mkW; simp only [QiG, QiK]
def Qca (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaO M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbe raw []).map (mkWS ad lanes)
theorem Qfn (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  Qca M ac lanes A = Qcm M ac lanes A := by
 unfold Qca Qcm; simp only [QfL]
theorem Qa1 {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : Qa4 M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qar p.1 A (p.2 - 1))
  (cp : (((Qca M ac lanes A).sublists.filter
   (fun l => QcE M req l && QbC aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qb9 M ac aw aj af K s.ls s.pz s.ws) = true) :
  Qbz M A K req :=
 QdG dc hL (by rw [← Qfn]; exact cp)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := QfX ha hl
theorem QbV {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : Qar M A K) :
  Qbz M A K req := by
 intro zs S bv hS _ aO
 exact h (Qbp (Qde (QbS (QaG aO)) bv) hS)
abbrev X (m a k : ℕ) := Qar m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := Qbz m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (aj : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
 List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
  (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj))
  (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem QiT (aj : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq aj [] acc X out =
  Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj) := rfl
theorem QeT (aj : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq aj (w :: rem) acc X out =
  rq aj rem acc X (rq aj rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
 have h : rq aj (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
  (fun Y => rq aj rem acc X (rq aj rem (w :: acc) Y out)) := rfl
 rw [h, QaZ]
theorem QfA (aj : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
  l ∈ out → l ∈ rq aj rem acc X out
 | [], acc, X, out, h => by
  rw [QiT]
  cases Nat.beq (Nat.land X aj) aj
  ·exact h
  ·exact List.mem_cons_of_mem _ h
 | w :: rem, acc, X, out, h => by
  rw [QeT]
  exact QfA aj l rem _ _ _ (QfA aj l rem _ _ _ h)
theorem Qkb (aj : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
  (∀ b, aj.testBit b = true → X.testBit b = true ∨ ∃ w ∈ t, (w.s0 ||| w.s1).testBit b = true) →
  t.reverse ++ acc ∈ rq aj rem acc X out := by
 induction h with
 | slnil =>
  intro acc X out cov
  have e : Nat.land X aj = aj := by
   apply Nat.eq_of_testBit_eq; intro b
   have e1 : (Nat.land X aj).testBit b = (X.testBit b && aj.testBit b) := Nat.testBit_land X aj b
   rw [e1]
   cases hb : aj.testBit b
   ·exact Bool.and_false _
   ·rcases cov b hb with h | ⟨w, hw, _⟩
    ·rw [h]; rfl
    ·exact absurd hw List.not_mem_nil
  rw [QiT, Nat.beq_eq.mpr e]
  exact List.mem_cons_self
 | cons a _ ih =>
  intro acc X out cov
  rw [QeT]
  exact ih acc X _ cov
 | cons_cons a _ ih =>
  intro acc X out cov
  rw [QeT, List.reverse_cons, List.append_assoc]
  refine QfA aj _ _ _ _ _ (ih (a :: acc) _ out ?_)
  intro b hb
  have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
   Nat.testBit_lor X (a.s0 ||| a.s1) b
  rw [e1]
  rcases cov b hb with h | ⟨w, hw, h⟩
  ·left; rw [h]; rfl
  ·rcases List.mem_cons.mp hw with rfl | hw
   ·left; rw [h, Bool.or_true]
   ·exact Or.inr ⟨w, hw, h⟩
theorem QeG (d : Bool) (b : ℕ) : ∀ l : List W, (Qau d l).testBit b = true →
  ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
 | [], h => by
  have e : Qau d [] = 0 := rfl
  rw [e, Nat.zero_testBit] at h
  exact Bool.noConfusion h
 | w :: l, h => by
  have e : Qau d (w :: l) = wsep d w ||| Qau d l := rfl
  rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
  rcases h with h | h
  ·refine ⟨w, List.mem_cons_self, ?_⟩
   rw [Nat.testBit_lor]
   cases d
   ·have h' : w.s0.testBit b = true := h
    rw [h']; rfl
   ·have h' : w.s1.testBit b = true := h
    rw [h', Bool.or_true]
  ·obtain ⟨v, hv, h2⟩ := QeG d b l h
   exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def Qdf (aj : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq aj I.reverse [] 0 []).filter p
theorem QbK {M aj af aq K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
  (h : ((Qdf aj I (fun l => QcE M req l && QbC aj af aq K l)).map g).all f = true) :
  ((I.sublists.filter (fun l => QcE M req l && QbC aj af aq K l)).map g).all f = true := by
 rw [List.all_eq_true] at h ⊢
 intro s hs
 obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
 obtain ⟨hl1, jp⟩ := List.mem_filter.mp hl
 refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, jp⟩, rfl⟩)
 have a7 : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
 have bA : QbC aj af aq K l = true := by
  rw [Bool.and_eq_true] at jp; exact jp.2
 have hc : ∃ d, Qau d l = aj := by
  unfold QbC at bA
  simp only [Bool.and_eq_true] at bA
  exact ⟨_, Nat.beq_eq.mp bA.1.2⟩
 obtain ⟨d, hd⟩ := hc
 have := Qkb aj a7 [] 0 [] (by
  intro b hb
  rw [← hd] at hb
  obtain ⟨w, hw, h2⟩ := QeG d b l hb
  exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
 rwa [List.reverse_reverse, List.append_nil] at this
def Qdv (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 let ac := Qag &&& M
 let aw := M ^^^ ac
 let aj := 2 ^ (QaO M ac (List.range NM)).length - 1
 let af := Qaq lanes.length
 let aq := QaN K lanes
 let inpw := Qca M ac lanes A
 Qa4 M ac aw aj af aq K lanes &&
  (((Qdf aj inpw (fun l => QcE M req l && QbC aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qb9 M ac aw aj af K s.ls s.pz s.ws))
theorem QeB {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
  (hL : ∀ p ∈ lanes, Qar p.1 A (p.2 - 1)) (h : Qdv M K lanes A req = true)
  : Qbz M A K req := by
 simp only [Qdv, Bool.and_eq_true] at h
 exact Qa1 h.1 hL (QbK h.2)
theorem Qes (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
 induction a with
 | nil => simp [enc]
 | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem QfU (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
 induction l with
 | nil => simp [enc]
 | cons x l ih =>
  simp only [List.map_cons, enc, ih, List.length_cons, pow_succ]
  have := Nat.one_le_two_pow (n := l.length)
  cases b
  ·simp
  ·simp only [Bool.toNat_true]; omega
def cpr (w : ℕ) (L : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 ih)) L
theorem QfV (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
 induction L with
 | nil => rfl
 | cons c L ih =>
  have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
  rw [e, ih, ← Qf4]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem QkD (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
   Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
  have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
   unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qes, QfU, ih, ← Qf4, List.length_map]; rfl
theorem QkF (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
  have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
   unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qes, ih, QfV, List.length_map]; rfl
theorem QdH (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
  (QbW P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
 unfold QbW; rw [List.map_map]
 apply List.map_congr_left; intro r hr
 simp only [Function.comp]
 rw [hx, dif_pos (QfP hr), List.getD_eq_getElem _ _ (QfP hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) k
  (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem QkG (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
 induction Z with
 | nil => intro s; rfl
 | cons q Z ih =>
  intro s
  have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
   (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
  rw [e, QaZ, ih, List.map_cons, List.cons_append, hdL]
  cases hdP (p, q) <;> rfl
theorem QkH (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
 induction P with
 | nil => funext s; rfl
 | cons p P ih =>
  have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
  funext s; rw [e, ih, QkG]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (QbW P ++ P) w =
  cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
 rw [QfV, ← QdH P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qas P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbW P).map fun pq => w.testBit pq.1).length := by
  rw [QdH P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qas P w r), List.length_map]
 rw [this]; show enc ((QbW P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qes]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (QbW P ++ P) w =
  cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
 rw [QfV, ← QdH P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qat P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbW P).map fun pq => w.testBit pq.2).length := by
  rw [QdH P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qat P w r), List.length_map]
 rw [this]; show enc ((QbW P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qes]
def szK (M t : ℕ) (ak : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
  (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) ak k
theorem Qj8 (M t : ℕ) (ak : List ℕ) : ∀ k, szK M t ak k =
  k (ak.filter fun b => M.testBit b && t.testBit b) (ak.filter fun b => M.testBit b && !t.testBit b) := by
 induction ak with
 | nil => intro k; rfl
 | cons c ak ih =>
  intro k
  have e : szK M t (c :: ak) k = szK M t ak fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c) := rfl
  rw [e, ih, List.filter_cons, List.filter_cons]
  cases M.testBit c <;> cases t.testBit c <;> rfl
def lK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => st x fun x => k (x :: L)) l k
theorem lK_eq (l : List ℕ) : ∀ k, lK l k = k l := by
 induction l with
 | nil => intro k; rfl
 | cons x l ih =>
  intro k
  have e : lK (x :: l) k = lK l fun L => st x fun x => k (x :: L) := rfl
  rw [e, ih, Qcz]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
 st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
 st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
 st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (QaT x lanes) fun a => st (QaS x lanes) fun b =>
 st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem Qkc (M t : ℕ) (ak : List ℕ) : QaF M t ak =
  pr0 (ak.filter fun b => M.testBit b && t.testBit b) (ak.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem QfE (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
 unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
  wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
   k (mkW (QbW (pr0 P Z) ++ pr0 P Z) lanes x) := by
 unfold wK mkW
 simp only [Qcz, QkD, QkF]
 rw [loPre, hiPre, QfE]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem Qj5 (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
  wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
   k (xs.map (mkW (QbW (pr0 P Z) ++ pr0 P Z) lanes)) := by
 induction xs with
 | nil => intro k; rfl
 | cons x xs ih =>
  intro k
  have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
   wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
    fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
     fun w => k (w :: L) := rfl
  rw [e, ih, wK_eq]; rfl
def Qc0 (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 st (Nat.land Qag M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
 lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
 st (2 ^ (IX.length + n) - 1) fun aj => st (Qaq lanes.length) fun af => st (QaN K lanes) fun aq =>
 st (Nat.xor M t) fun ng =>
 lK (Qbe ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
 wsK P Z IX B F E lanes xs fun I =>
 (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land Qag p.1) 0 && !Nat.beq (Nat.land Qag p.1) p.1 &&
   Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
  (((Qdf aj I (fun l => QcE M req l && QbC aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qb9 M t ng aj af K s.ls s.pz s.ws))
theorem QfG (M t : ℕ) : (ixH (QaF M t (List.range NM)).length (hdL (QaF M t (List.range NM)) 0)).length + (QaF M t (List.range NM)).length =
  (QaO M t (List.range NM)).length := by
 have h := congrArg List.length (QdH (QaF M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (QaF M t (List.range NM)) 0)
  (fun r => Qas _ 0 r))
 rw [List.length_map, List.length_map] at h
 unfold QaO; rw [List.length_append, h]
theorem QkJ {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : Qc0 M K lanes A req = true) :
  Qdv M K lanes A req = true := by
 unfold Qc0 at h
 simp only [Qcz, Qj8, lK_eq, QkH, Qj5] at h
 rw [← QfE, ← Qkc, QfG] at h
 have e : QbW (QaF M (Nat.land Qag M) (List.range NM)) ++ QaF M (Nat.land Qag M) (List.range NM) =
  QaO M (Nat.land Qag M) (List.range NM) := rfl
 rw [e, ← QfL] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
 have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
 unfold Qdv Qa4
 simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := QiR
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  D a ((m,k+1)::ls) := cc (QbR hx h) t
theorem xx {m a k ls} (h : D a ls) (v : Qc0 m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
 Qbj (QeB h (QkJ v))
theorem zz {m a k q ls} (h : D a ls) (v : Qc0 m k ls (inpA a) q = true := by decide +kernel) : E m a k q := QeB h (QkJ v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
 QdW w hA (QbV _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := Qbj h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : Qar M' A' k)
  (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : Qar M A k := Qfj (uT n) hc h
def f0 : X 408944640 4095 2 := xx ee
def t0 : X 50343936 4095 2 := tP 0x31535655661b65c6dc f0
def f1 : X 460173312 4095 7 := xx (sm t0 (sm f0 ee))
def f2 : X 221565760 4093 6 := xx ee
def f3 : X 954204160 2047 3 := xx ee
def f4 : X 805306368 2047 0 := xx ee
def t1 : X 67109120 4093 0 := tP 0x21c69d71d f4
def t2 : X 2663040 4093 3 := tP 0x1d625735b3dc4dd55b59d5dd6dc f3
def t3 : X 119304640 4093 6 := tP 0x1881c931434f3923d34d561a65b f2
def f5 : X 255652800 4093 8 := xx (sm t1 (sm t2 (sm t3 (sm f2 ee))))
def t4 : X 255651840 4095 7 := tP 0x39051669c f1
def f6 : X 255652800 4095 8 := fin (sp 4032 f5 (zz (sm t4 ee)))
def f7 : X 10649600 2047 3 := xx ee
def f8 : X 15978300 2047 8 := xx (sm f7 ee)
def f9 : X 255652815 4092 9 := xx ee
def t5 : X 255651855 4094 8 := tP 0x404509a0ce11415a21b24f2952ce31b34f3983db4124544954d851955b5985da61b69b f8
def f10 : X 255652815 4094 9 := fin (sp 4032 f9 (zz (sm t5 ee)))
def t6 : X 511182750 4095 8 := tP 0x4608c0cd10e21925328f30e34f39c3d649651b61c f6
def t7 : X 528222175 4031 9 := tP 0x460980d210c21925328d39c3d651b59c f10
def f11 : X 528222175 4095 9 := fin (sp 1090785345 t7 (zz (sm t6 ee)))
def t8 : X 18258067456 4063 3 := tP 0x3d64624965565a25de7a2 f7
def f12 : X 29451202560 4063 8 := xx (sm t8 ee)
def t9 : X 460175040 4093 8 := tP 0x19e1df2612a2 f12
def f13 : X 460175040 4095 8 := fin (sp 4032 t9 (zz (sm f1 ee)))
def f14 : X 771940398 2047 5 := xx ee
def f15 : X 45097328682 2015 4 := xx ee
def f16 : X 63250341946 2015 8 := xx (sm f15 ee)
def f17 : X 392000983 3822 9 := xx ee
def t10 : X 392000960 3823 8 := tP 0x460d210c1581d220c29830f3583913d645c49b4dd51f5a162265b6a36dd7227e1 f16
def f18 : X 392000983 3823 9 := fin (sp 63 f17 (zz (sm t10 ee)))
def t11 : X 50343936 4079 3 := tP 0x30f3514585585d9 f7
def t12 : X 369190294 4079 5 := tP 0x440900ca10a15c1dc20f29135041b45a65a69b6dc71d f14
def f19 : X 392000983 4079 9 := fin (sp 4363141380 f18 (zz (sm t11 (sm t12 ee))))
def t13 : X 453097179 4095 8 := tP 0x120530d5116 f13
def t14 : X 520222687 3839 9 := tP 0x460980d210c21925328d39c3d451b59b f19
def f20 : X 520222687 4095 9 := fin (sp 4363141380 t14 (zz (sm t13 ee)))
def f21 : X 32220241950 4063 8 := xx ee
def f22 : X 32220243870 4061 9 := xx ee
def f23 : X 32220243870 4063 9 := fin (sp 4032 f22 (zz (sm f21 ee)))
def t15 : X 528349120 3839 9 := tP 0x460980d210c21925328d31839c3d651b65f6a06e1722 f23
def f24 : X 528349120 4095 9 := fin (sp 4363141380 t15 (zz (sm f13 ee)))
def f25 : X 477103872 4095 5 := xx ee
def f26 : X 426086400 4095 5 := xx ee
def t16 : X 5592384 4095 5 := tP 0x18931539a41b49c55c6dc f25
def t17 : X 221564928 4095 5 := tP 0x39051669c f26
def f27 : X 494262080 4095 8 := xx (sm t16 (sm t17 (sm f26 (sm f25 ee))))
def f28 : X 238609280 4095 6 := xx ee
def f29 : X 620910912 2047 6 := xx ee
def t18 : X 5591061 4091 6 := tP 0x608810b19620b2d031439041149851a59d69d f29
def t19 : X 119304192 4091 6 := tP 0x1932192cd31435339a45a49951a61965d69d f29
def t20 : X 318844947 4091 6 := tP 0x604810b1882192cd30d34e39c41161965a71d f29
def f30 : X 391999511 4091 9 := xx (sm t18 (sm t19 (sm t20 ee)))
def f31 : X 10488320 2039 3 := xx ee
def t21 : X 2662400 3959 3 := tP 0x24f2cd34f4d7 f31
def f32 : X 460175040 3959 9 := xx (sm t21 ee)
def f33 : X 520222687 3710 10 := xx ee
def t22 : X 453097179 3966 9 := tP 0x120530d5116 f32
def f34 : X 520222687 3966 10 := fin (sp 4363141380 f33 (zz (sm t22 ee)))
def t23 : X 486659933 4094 9 := tP 0x1004f08e0cf10c18d21225329434f3d649461c65b f30
def f35 : X 520222687 4094 10 := fin (sp 2181570690 f34 (zz (sm t23 ee)))
def f36 : X 528349151 4086 11 := xx ee
def f37 : X 528349151 4094 11 := fin (sp 16515072 f36 (zz (sm f35 ee)))
def f38 : X 698781696 2047 6 := xx ee
def t24 : X 14180155392 4087 6 := tP 0x1a121b2d531e3984524a151b6206de75e7a0821 f29
def t25 : X 22554084672 4087 6 := tP 0x18c20f29131e3de4524a25155625976206de7627a0 f38
def t26 : X 27269529600 4087 6 := tP 0x1a121b2d531e3984524a155b59b62269c6de72275e7a1862 f29
def t27 : X 30072112896 4087 6 := tP 0x20c24f2913214554a25225976206e1762 f38
def f39 : X 31632656192 4087 9 := xx (sm t24 (sm t25 (sm t26 (sm t27 ee))))
def f40 : X 528349120 3703 10 := xx ee
def f41 : X 528349120 3959 10 := fin (sp 4363141380 f40 (zz (sm f32 ee)))
def t28 : X 494262080 4087 9 := tP 0x31e3a03e1422 f39
def f42 : X 528349120 4087 10 := fin (sp 2181570690 f41 (zz (sm t28 ee)))
def f43 : X 528349151 4087 11 := fin (sp 63 f36 (zz (sm f42 ee)))
def t29 : X 87381 4095 5 := tP 0xf09211519621829b31839c3d641b55661c6dc f26
def t30 : X 108186 4095 5 := tP 0x480d41151d621635a3db41c516556 f25
def t31 : X 1863687 4095 5 := tP 0xf0500953143563983d34124984db51c55659c61c6dc f26
def t32 : X 5592405 4095 7 := tP 0xd08f11319521829931335939b3d64994d551c5595996196dc f1
def t33 : X 477103900 4095 7 := tP 0x8c0cd10f21025229330f3533d641c49351859b61b65c69c f1
def t34 : X 6125015 4095 8 := tP 0x904f09511818f21925328d31839b3d64934d651c5565986dc f13
def t35 : X 7989150 4095 8 := tP 0x4608c0d211821925328d31839b3d651c6dc f13
def t36 : X 511303710 4095 8 := tP 0x460880c910a21925328d30d39c3d649351b619 f27
def t37 : X 255652815 4095 9 := tP 0x460980d210c21925328d3963dc51b59c f11
def t38 : X 392000983 4095 9 := tP 0x460980d210c21925328d39c3d651659b f20
def t39 : X 511305630 4095 9 := tP 0x4608c0d211821925328d31839c3d651b f24
def t40 : X 528349151 4031 11 := tP 0x460980d210c21925328d39c3d651b f37
def t41 : X 528349151 3583 11 := tP 0x460980d210c21925328d39c3d651b f43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f44 : X 528349151 4095 11 := fin (sp 8726282760 t41 (sp 1090785345 t40 (sp 16515072 f43 (sp 63 f37 (zz (sm t29 (sm t30 (sm t31 (sm t32 (sm t4 (sm f1 (sm t33 (sm f28 (sm t34 (sm t35 (sm t13 (sm f27 (sm t36 (sm t37 (sm t38 (sm t39 (sm f20 (sm f11 (sm f24 ee))))))))))))))))))))))))
def t42 : X 805306416 4095 2 := tP 0x1151565566dd f0
def t43 : X 5506389 4095 5 := tP 0x909511a19b21425629249c55c59b69c6dc f25
def t44 : X 630458688 4095 5 := tP 0x1892142572922d249559761b6dd71d f25
def t45 : X 834931776 4095 5 := tP 0x18c28f2d03163d741249755761c6dd f26
def f45 : X 903089525 4095 8 := xx (sm t42 (sm t43 (sm t44 (sm t45 ee))))
def f46 : X 357827904 4095 4 := xx ee
def f47 : X 681738240 2047 4 := xx ee
def f48 : X 62159585337 2015 8 := xx ee
def f49 : X 903089525 1790 9 := xx ee
def t46 : X 834931825 2046 8 := tP 0x180d210615819229b2de4a15a25e361c6e27227617a18638a3 f48
def f50 : X 903089525 2046 9 := fin (sp 4363141380 f49 (zz (sm t46 ee)))
def t47 : X 603982080 2031 3 := tP 0x20955a5dd f31
def f51 : X 903089472 2031 8 := xx (sm t47 ee)
def f52 : X 903089525 2030 9 := xx ee
def f53 : X 903089525 2031 9 := fin (sp 63 f52 (zz (sm f51 ee)))
def t48 : X 817889328 2047 4 := tP 0x10f15155c59c5dd6dc f47
def t49 : X 630458688 2047 6 := tP 0x18c20f2d149851555a5dd69b f38
def f54 : X 903089525 2047 9 := fin (sp 1056964608 f53 (sp 63 f50 (zz (sm t48 (sm t49 ee)))))
def f55 : X 55630049331 4071 10 := xx ee
def t50 : X 55616679987 4079 9 := tP 0x100420a215c18c21e2902d835e45849e51f5a25d965e6a379f7e2 f54
def f56 : X 55630049331 4079 10 := fin (sp 16515072 f55 (zz (sm t50 ee)))
def t51 : X 98328 3071 3 := tP 0xd1115417457557 f7
def t52 : X 805306416 3071 3 := tP 0x10f1513dd45c55c5dd f7
def f57 : X 956534841 3071 8 := xx (sm t51 (sm t52 ee))
def f58 : X 613419264 2039 4 := xx ee
def t53 : X 817889328 2039 4 := tP 0x10814b51669c f58
def f59 : X 886050100 2039 8 := xx (sm f58 (sm t53 ee))
def f60 : X 55629840435 3927 9 := xx ee
def t54 : X 55616471091 3935 8 := tP 0x204808511d16321d29c2e251d5995df61c6626a375e7e2 f59
def f61 : X 55629840435 3935 9 := fin (sp 16515072 f60 (zz (sm t54 ee)))
def t55 : X 53448278065 4063 8 := tP 0xd211e15831e3d642245c59e5de6de7237a28a3 f57
def f62 : X 55629840435 4063 9 := fin (sp 2181570690 f61 (zz (sm t55 ee)))
def f63 : X 55630049331 4059 10 := xx ee
def f64 : X 55630049331 4063 10 := fin (sp 258048 f63 (zz (sm f62 ee)))
def t56 : X 13045809 4091 6 := tP 0x610814b1962d031739049859a5dd f29
def t57 : X 323825664 4091 6 := tP 0x1932192cd31635339c4194594934dc59961c65a69c71d f29
def t58 : X 587345955 4091 6 := tP 0x604814b1992cd31d34e65a f29
def f65 : X 869216307 4091 9 := xx (sm t56 (sm t57 (sm t58 ee)))
def f66 : X 55630049331 4091 10 := fin (sp 67645734912 f63 (zz (sm f65 ee)))
def f67 : X 956534841 3583 7 := xx ee
def f68 : X 630458688 2039 6 := xx ee
def t59 : X 6292992 3581 3 := tP 0x25628b2d5597 f31
def t60 : X 204473088 3581 4 := tP 0x21424b2d55576dd f58
def t61 : X 477103872 3581 6 := tP 0x19621425628b2d549559761c6dc71d f68
def f69 : X 494262080 3581 9 := xx (sm t59 (sm t60 (sm t61 ee)))
def f70 : X 55630049331 3958 10 := xx ee
def t62 : X 55630049280 3959 9 := tP 0x19921f25328d31d3593a33d741145f49851e55859d5d961c6636a26dd71f763 f69
def f71 : X 55630049331 3959 10 := fin (sp 63 f70 (zz (sm t62 ee)))
def t63 : X 20406153216 4087 6 := tP 0x34f3de4114524d556259761e6df762 f38
def t64 : X 37590282240 4087 6 := tP 0x34f3de4524d556361e6df763 f38
def t65 : X 835129393 4087 7 := tP 0xd210c1583d645c5db f67
def t66 : X 53448278065 4087 7 := tP 0xd211e15831e3d642245c59e5de6de7237a28a3 f67
def f72 : X 55630049331 4087 10 := fin (sp 2181570690 f71 (zz (sm t63 (sm t64 (sm t65 (sm t66 ee))))))
def t67 : X 100663296 3967 0 := tP 0x65c69d71d f4
def t68 : X 301989888 3967 0 := tP 0x65d f4
def f73 : X 905973174 3967 7 := xx (sm t67 (sm t68 ee))
def f74 : X 42960158720 2015 3 := xx ee
def t69 : X 402653208 3582 3 := tP 0xd511755c5db6e1723 f74
def f75 : X 956534841 3582 8 := xx (sm t69 ee)
def f76 : X 55616679987 3931 9 := xx ee
def t70 : X 834931825 4023 8 := tP 0xd210615819228c2cf3123d641245c59c5db f75
def t71 : X 903089525 3767 9 := tP 0xa05609615c18c20d2902d135245849951e59f5e26626a37a27e2 f76
def f77 : X 903089525 4023 9 := fin (sp 4363141380 t71 (zz (sm t70 ee)))
def f78 : X 55616679987 3935 9 := fin (sp 258048 f76 (zz (sm t54 ee)))
def f79 : X 903089525 1975 9 := xx ee
def f80 : X 903089525 2039 9 := fin (sp 1090785345 f79 (zz (sm f59 ee)))
def t72 : X 4457536 4087 3 := tP 0x18f291452495597 f7
def t73 : X 8652864 4087 3 := tP 0x18f2d1452495 f7
def t74 : X 834931825 4087 7 := tP 0xd210615819228c2cf3123d641245c59c5db f67
def t75 : X 886050100 4087 7 := tP 0x5410815a1d62dc5d9 f73
def t76 : X 903089525 3831 9 := tP 0xa05609615c18c20d2902d135245849951e59f5e26626a37a27e2 f78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f81 : X 903089525 4087 9 := fin (sp 34905131040 f80 (sp 4363141380 t76 (sp 1090785345 f77 (zz (sm t72 (sm t73 (sm t74 (sm t75 ee))))))))
def t77 : X 855850227 3967 9 := tP 0x1004208a15c18c1c820c2902d83123544164574945d961965a f81
def t78 : X 869219571 3959 10 := tP 0x19e1df2a22e3 f71
def f82 : X 869219571 3967 10 := fin (sp 16515072 t78 (zz (sm t77 ee)))
def t79 : X 5059776 4095 5 := tP 0x1881c920931435541a49b4dc51c55b69b6dc f25
def t80 : X 9320640 4095 5 := tP 0x1881c920928b31435545649a4db51b55a5975dc f25
def t81 : X 13045809 4095 5 := tP 0xf1151583173d641245b49b55b5975dc f26
def t82 : X 318844947 4095 5 := tP 0xf0521153153563d241255661c65b f26
def t83 : X 587345955 4095 5 := tP 0xf05015231d3553d941845649659d61d65b6dd71d f26
def t84 : X 839065650 4095 4 := tP 0x4610814a18835241445649c51959d61969c71d f46
def t85 : X 13581555 4095 8 := tP 0x804910e14f1891d421425328d2d530e3583983d645a4944db51b55b5985dc69b6dc f27
def t86 : X 855850227 4095 8 := tP 0x1004208a15c18c1c820c2902d83123544164574945d961965a f45
def t87 : X 869219520 4095 8 := tP 0x1991c825328d2d331d34e3933d74114574984d451955859d5d861c65a6dd f27
def t88 : X 869219571 4094 10 := tP 0x1805911d15c19e1df2a22e34115978a3 f56
def t89 : X 869219571 4093 10 := tP 0x19e1df2a22e3 f64
def t90 : X 869219571 4091 10 := tP 0x19e1df2a22e3 f66
def t91 : X 869219571 4087 10 := tP 0x19e1df2a22e3 f72
def t92 : X 869219571 4079 10 := tP 0x19e1df2a22e3 f56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f83 : X 869219571 4095 10 := fin (sp 2181570690 f82 (sp 1056964608 t92 (sp 16515072 t91 (sp 258048 t90 (sp 4032 t89 (sp 63 t88 (zz (sm t79 (sm t80 (sm t81 (sm t82 (sm t83 (sm t45 (sm t84 (sm t85 (sm t86 (sm t87 ee)))))))))))))))))
def f84 : X 1005567739 3519 11 := xx ee
def t93 : X 988524218 3583 10 := tP 0x460c810c14e1d921925328d2d235c39c3d64544994db51b5d861c65d69d6dc f42
def f85 : X 1005567739 3583 11 := fin (sp 1090785345 f84 (zz (sm t93 ee)))
def t94 : X 55630049331 4095 10 := tP 0x19e1df2a22e3 f83
def t95 : X 64356331579 3583 11 := tP 0x19e1df2612a22e3 f85
def f86 : X 64356331579 4095 11 := fin (sp 8726282760 t95 (zz (sm t94 ee)))
def f87 : X 749734700 4095 6 := xx ee
def t96 : X 1105 4031 3 := tP 0xf1111952973d1557 f7
def t97 : X 8652864 4031 3 := tP 0x18f2d13d7452495 f7
def t98 : X 553650240 4031 3 := tP 0x18f2d13dd4585585dd f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f88 : X 834931825 4031 8 := xx (sm t96 (sm t97 (sm t98 ee)))
def f89 : X 1022365500 4086 9 := xx ee
def t99 : X 1006636860 4094 8 := tP 0x20c610815a1882122562dc5db61a69b f88
def f90 : X 1022365500 4094 9 := fin (sp 16515072 f89 (zz (sm t99 ee)))
def t100 : X 553783296 2031 3 := tP 0x24c2d15585dd f31
def f91 : X 766955520 2031 8 := xx (sm t100 ee)
def f92 : X 1022365500 1789 9 := xx ee
def t101 : X 477103900 3837 8 := tP 0x8c0ce10f21125229730f39c3d645749c51b5985dc71d f91
def f93 : X 1022365500 3837 9 := fin (sp 34905131040 f92 (zz (sm t101 ee)))
def f94 : X 620910912 2031 7 := xx ee
def f95 : X 630610240 2023 8 := xx ee
def f96 : X 630610240 2031 8 := fin (sp 16515072 f95 (zz (sm f94 ee)))
def f97 : X 1022365500 3325 9 := xx ee
def t102 : X 954207800 3581 8 := tP 0xc610814c19621724e2912d531739745649c51d55c59d5db61d69c6dd f96
def f98 : X 1022365500 3581 9 := fin (sp 4363141380 f97 (zz (sm t102 ee)))
def f99 : X 44722028544 2015 7 := xx ee
def f100 : X 62174527488 991 8 := xx ee
def f101 : X 62174527488 2015 8 := fin (sp 17452565520 f100 (zz (sm f99 ee)))
def f102 : X 1022365500 1021 9 := xx ee
def t103 : X 477103900 3069 8 := tP 0x920d711821d25e2a149752259b5de61e6a36e27238628a3 f101
def f103 : X 1022365500 3069 9 := fin (sp 34905131040 f102 (zz (sm t103 ee)))
def f104 : X 61083746360 2015 8 := xx (sm f74 ee)
def t104 : X 954207800 2045 8 := tP 0x2612a22e3 f104
def f105 : X 1022365500 2045 9 := fin (sp 4363141380 f92 (zz (sm t104 ee)))
def f106 : X 1022365500 4093 9 := fin (sp 34905131040 f105 (sp 17452565520 f103 (sp 8726282760 f98 (sp 4363141380 f93 (zz ee)))))
def t105 : X 10488320 4093 3 := tP 0x24f2d13d7 f7
def t106 : X 553650240 4093 3 := tP 0x18f2d13dd5585dd f7
def t107 : X 603982080 4093 3 := tP 0x20f2d13dd55a5dd f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f107 : X 766774080 4093 8 := xx (sm t105 (sm t106 (sm t107 ee)))
def t108 : X 1022365440 4087 8 := tP 0x1962142572962d549661c6dd f107
def f108 : X 1022365500 4087 9 := fin (sp 63 f89 (zz (sm t108 ee)))
def t109 : X 14683704 4095 5 := tP 0xcc10f1502522982db3173d641549b55859b5dc f26
def t110 : X 939527736 4095 5 := tP 0xcc10f1502522952d631d3db41c49c55d59b61b6dc71d f26
def t111 : X 954204216 4095 5 := tP 0xc810914a21725629551d55c59b5dd69c71d f25
def t112 : X 954207744 4095 5 := tP 0x21d25b29c2dd51769d f25
def t113 : X 1022365500 4079 9 := tP 0x8521d25b29c2da517 f106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f109 : X 1022365500 4095 9 := fin (sp 1056964608 t113 (sp 16515072 f108 (sp 4032 f106 (sp 63 f90 (zz (sm t109 (sm t110 (sm t111 (sm t112 (sm t33 (sm f87 ee)))))))))))
def f110 : X 971477049 4086 9 := xx ee
def t114 : X 956534841 4094 8 := tP 0xc610c15818c2902dc3103dc41245659c5db f88
def f111 : X 971477049 4094 9 := fin (sp 16515072 f110 (zz (sm t114 ee)))
def f112 : X 1039404925 3775 10 := xx ee
def t115 : X 971247225 4031 9 := tP 0xd210615818c24f2902d13d645c5db f111
def f113 : X 1039404925 4031 10 := fin (sp 4363141380 f112 (zz (sm t115 ee)))
def f114 : X 1039404925 4095 10 := fin (sp 1090785345 f113 (zz (sm f109 ee)))
def f115 : X 40349206848 2015 6 := xx ee
def t116 : X 30064772892 3039 6 := tP 0x860cb11818925a29d2dd61d7a18a3 f115
def t117 : X 61069066296 3039 6 := tP 0xc610814b19b21d2dc61b69c7a18238a3 f115
def f116 : X 65431146300 3039 9 := xx (sm t116 (sm t117 ee))
def t118 : X 1006636860 3071 8 := tP 0x220c24f2902d161a f57
def t119 : X 1006882620 3067 9 := tP 0x3a03e1422463 f116
def f117 : X 1006882620 3071 9 := fin (sp 258048 t119 (zz (sm t118 ee)))
def f118 : X 57811406197 4061 10 := xx ee
def t120 : X 57811402805 4063 9 := tP 0x30830d211e15821e2562a22dc3923d442045a49e5165a25dc61e69e6dc7237a2 f117
def f119 : X 57811406197 4063 10 := fin (sp 4032 f118 (zz (sm t120 ee)))
def f120 : X 494143325 3006 9 := xx ee
def t121 : X 477103900 3070 8 := tP 0x860cb10c18924e2912d131b39a45c49559761c6dc71d f96
def f121 : X 494143325 3070 9 := fin (sp 1090785345 f120 (zz (sm t121 ee)))
def f122 : X 1022611260 3577 10 := xx ee
def t122 : X 1022607420 3579 9 := tP 0xe0910d010f14e1942172562953943d741645549a51d55c59b5da61c69d6dd71d f121
def f123 : X 1022611260 3579 10 := fin (sp 4032 f122 (zz (sm t122 ee)))
def f124 : X 1039654781 3515 11 := xx ee
def f125 : X 1039654781 3579 11 := fin (sp 1090785345 f124 (zz (sm f123 ee)))
def t123 : X 903306613 4091 10 := tP 0x31e3a0422463 f119
def f126 : X 1039654781 4091 11 := fin (sp 8726282760 f125 (zz (sm t123 ee)))
def t124 : X 66537656189 4063 11 := tP 0x31e3a03e1422463 f126
def f127 : X 66537656189 4095 11 := fin (sp 67645734912 t124 (zz (sm f114 ee)))
def t125 : X 805306416 2031 3 := tP 0x10914b55c5dd f31
def t126 : X 749731840 2031 4 := tP 0x2142da5175575dd69d6dd f58
def f128 : X 1022361660 2031 8 := xx (sm t125 (sm t126 ee))
def f129 : X 460175040 3517 9 := xx ee
def t127 : X 323826880 4029 8 := tP 0x9c0d011614a19c1d02963163544154974da51955959a5d961b65d69b71d f128
def f130 : X 460175040 4029 9 := fin (sp 8726282760 f129 (zz (sm t127 ee)))
def f131 : X 664697280 1903 9 := xx ee
def f132 : X 664697280 2031 9 := fin (sp 2181570690 f131 (zz (sm f96 ee)))
def f133 : X 903089472 1021 8 := xx ee
def t128 : X 630458688 2045 7 := tP 0x19521b2de49852155a5dd6a36e17a3 f99
def f134 : X 903089472 2045 8 := fin (sp 17452565520 f133 (zz (sm t128 ee)))
def f135 : X 460175040 3511 9 := xx ee
def t129 : X 323826880 4023 8 := tP 0x18c1c820c2982d23123544174944da5995da61a65d f134
def f136 : X 460175040 4023 9 := fin (sp 8726282760 f135 (zz (sm t129 ee)))
def f137 : X 988520506 1918 9 := xx ee
def t130 : X 954433592 2046 8 := tP 0xd010f1513e142246355c59b5dd f104
def f138 : X 988520506 2046 9 := fin (sp 2181570690 f137 (zz (sm t130 ee)))
def t131 : X 4526080 4031 3 := tP 0x30f3d6411452495597 f7
def t132 : X 50343936 4031 3 := tP 0x30f3513d94585585d9 f7
def t133 : X 460175040 4027 9 := tP 0x19321925928b2cd31639c3dc4114954d951b55b5975dc61b69b71d f132
def t134 : X 460175040 4015 9 := tP 0x460d210c1581d224c2983113583d645c4974dc5db61d65b6dc71d f138
def f139 : X 460175040 4031 9 := fin (sp 1056964608 t134 (sp 16515072 f136 (sp 258048 t133 (sp 4032 f130 (zz (sm t131 (sm t132 ee)))))))
def f140 : X 698781737 2046 7 := xx ee
def f141 : X 61069066296 2015 5 := xx ee
def t135 : X 11182122 2046 5 := tP 0x440cd10f15135b3dc45d4e15625e36e1722763862 f141
def t136 : X 587345955 2046 5 := tP 0x30440cd10c15131b35c4616226636e3722863 f141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f142 : X 732868651 2046 9 := xx (sm t135 (sm t136 (sm f140 ee)))
def f143 : X 16510910 1790 10 := xx ee
def t137 : X 15445690 2046 9 := tP 0x110570cb1111cc2522982d930f3553d241b45949b4d655859d5d965d f142
def f144 : X 16510910 2046 10 := fin (sp 4363141380 f143 (zz (sm t137 ee)))
def t138 : X 664697280 4079 9 := tP 0x19920925328d2cd31d38f3d74114984d951555859d5dd61a69b71d f139
def t139 : X 937393600 3055 10 := tP 0x5909a0d811d15c19925928b31a3da41149855859761d65c69c f144
def f145 : X 937393600 4079 10 := fin (sp 17452565520 t139 (zz (sm t138 ee)))
def f146 : X 1056694334 1535 10 := xx ee
def t140 : X 511303710 3583 9 := tP 0x460880c910a21925328d3523983de4204934e151b59e6196627227a1822 f39
def f147 : X 1056694334 3583 10 := fin (sp 34905131040 f146 (zz (sm t140 ee)))
def t141 : X 16640 4093 0 := tP 0x21c39d71d f4
def t142 : X 4294967552 4093 0 := tP 0x21c720760 f4
def f148 : X 32212379550 4093 8 := xx (sm t141 (sm t142 ee))
def f149 : X 494262080 4093 8 := xx (sm t1 ee)
def f150 : X 3728270 3965 7 := xx ee
def f151 : X 238609294 3949 8 := xx ee
def f152 : X 238609294 3965 8 := fin (sp 1056964608 f151 (zz (sm f150 ee)))
def f153 : X 698613760 2039 3 := xx ee
def t143 : X 681738240 2031 4 := tP 0x20f2d151b55b5dd69b f58
def t144 : X 570566784 2031 3 := tP 0x1d22d53574584985dd61d65b6dd f153
def f154 : X 715827840 2031 7 := xx (sm t143 (sm t144 ee))
def f155 : X 238609294 3836 8 := xx ee
def t145 : X 238609280 3837 7 := tP 0x1d920b25b2da39151769d f154
def f156 : X 238609294 3837 8 := fin (sp 63 f155 (zz (sm t145 ee)))
def t146 : X 2097664 4093 0 := tP 0x25c55d71d f4
def t147 : X 3728270 4093 6 := tP 0x4608c0d21881d820925831435a3953d34954db51b55a61b f2
def f157 : X 238609294 4093 8 := fin (sp 4363141380 f156 (sp 2181570690 f152 (zz (sm t146 (sm t1 (sm t147 ee))))))
def f158 : X 749912064 2031 6 := xx ee
def t148 : X 436314138 3951 6 := tP 0x4e0d111435539041745565a69c71d f158
def t149 : X 443129856 3951 6 := tP 0x34e3904114d451659765a69c71d f158
def f159 : X 511303710 3951 9 := xx (sm t148 (sm t149 ee))
def f160 : X 1056694334 1903 10 := xx ee
def t150 : X 869219520 3965 9 := tP 0x5909c0d811d1991dc2982dd30e3903d041149451655659761a65c6dc71d f159
def t151 : X 937393600 3709 10 := tP 0x5909c0d811d15a1991dc21829d2da30f39041149551659761b65c69d6dc71d f160
def f161 : X 937393600 3965 10 := fin (sp 4363141380 t151 (zz (sm t150 ee)))
def t152 : X 603982080 2045 3 := tP 0x2152d755a5dd6a1763 f74
def f162 : X 654473664 2045 8 := xx (sm t152 ee)
def f163 : X 32220241950 2939 9 := xx ee
def t153 : X 15036112910 3963 8 := tP 0x460870c81931df2132cd31436039f3e045f4d451f55866169f7607e1821 f162
def f164 : X 32220241950 3963 9 := fin (sp 17452565520 f163 (zz (sm t153 ee)))
def f165 : X 1056694334 1915 10 := xx ee
def t154 : X 869219520 3963 9 := tP 0x5909c0d811d1991dc2982dd30e3903d041149451655659761f6607217627e1821 f164
def t155 : X 937393600 3707 10 := tP 0x5909c0d811d15a1991dc21829d2da30f39041149551659761b65c69d6dc71d f165
def f166 : X 937393600 3963 10 := fin (sp 4363141380 t155 (zz (sm t154 ee)))
def t156 : X 41610 3581 4 := tP 0x480cb1d425735a3dd f58
def f167 : X 234939278 3581 7 := xx (sm t156 ee)
def t157 : X 798720 3959 3 := tP 0x24c2cd4954d7 f31
def t158 : X 5059776 3959 6 := tP 0x18c1c820c28b2d23143574184974da59d5da f68
def t159 : X 391906752 3959 7 := tP 0x460980d221925329835839c3d651859c61c6dc f167
def f168 : X 392000960 3959 9 := xx (sm t157 (sm t158 (sm t159 ee)))
def f169 : X 937393600 1911 10 := xx ee
def f170 : X 937393600 3959 10 := fin (sp 34905131040 f169 (zz (sm f168 ee)))
def f171 : X 937393600 2927 10 := xx ee
def t160 : X 664697280 3951 9 := tP 0x19920925328d2cd31d38f3d74114984d951555859d5dd61a69b71d f130
def f172 : X 937393600 3951 10 := fin (sp 17452565520 f171 (zz (sm t160 ee)))
def t161 : X 798720 3967 3 := tP 0x30f3514954d7 f7
def t162 : X 50343936 3967 3 := tP 0x30f3515585d9 f7
def t163 : X 937168320 3967 8 := tP 0x5609c0ca1961d321925329c2dc3523983d64934d751d55c5975d865d6dd f157
def t164 : X 392000960 3967 8 := tP 0x460980d210c21925328d31839c3d64d851861f6606a17227e0821 f148
def t165 : X 664697280 3967 8 := tP 0x18f1d02152d631d35639b3d741145c4984d751e55859d5df61a65a6a16de71e7627a17e1 f12
def t166 : X 869219520 3967 8 := tP 0x1991c825328d2d331d34e3933d74114574984d451955859d5d861c65a6dd f149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f173 : X 937393600 3967 10 := fin (sp 1056964608 f172 (sp 16515072 f170 (sp 258048 f166 (sp 4032 f161 (zz (sm t161 (sm t162 (sm t163 (sm t164 (sm t165 (sm t166 ee)))))))))))
def f174 : X 20719939584 4063 4 := xx ee
def f175 : X 749912108 2031 7 := xx ee
def f176 : X 783999022 1903 8 := xx ee
def f177 : X 783999022 2031 8 := fin (sp 2181570690 f176 (zz (sm f175 ee)))
def t167 : X 603979776 2047 0 := tP 0x69c f4
def t168 : X 749731884 2047 4 := tP 0x8c0cd15031435a4145185595dc61965b69e6df71e7627e2 f174
def f178 : X 783999022 2047 8 := fin (sp 1056964608 f177 (zz (sm t167 (sm f7 (sm t168 ee)))))
def f179 : X 255651840 4079 7 := xx ee
def f180 : X 255651855 3822 9 := xx ee
def t169 : X 255651840 3823 8 := tP 0xd210c1583123523983d64974dc51d5db6216626a36dc762862 f104
def f181 : X 255651855 3823 9 := fin (sp 63 f180 (zz (sm t169 ee)))
def f182 : X 1056694334 1918 10 := xx ee
def t170 : X 1022607420 2046 9 := tP 0xe0540da10e15430f35539a3db41b45549b4d651a55c59b5db61c65b6dd f181
def f183 : X 1056694334 2046 10 := fin (sp 2181570690 f182 (zz (sm t170 ee)))
def f184 : X 65446871100 1759 9 := xx ee
def f185 : X 65446871100 2015 9 := fin (sp 4363141380 f184 (zz (sm f104 ee)))
def t171 : X 1022607420 2043 9 := tP 0x3a03e1422463 f185
def f186 : X 1056694334 2043 10 := fin (sp 2181570690 f165 (zz (sm t171 ee)))
def f187 : X 255651855 3950 9 := xx ee
def t172 : X 255651840 3951 8 := tP 0x3514d765d f91
def f188 : X 255651855 3951 9 := fin (sp 63 f187 (zz (sm t172 ee)))
def f189 : X 1056694334 1911 10 := xx ee
def t173 : X 1022607420 2039 9 := tP 0xe0540da10e15430f35539a3db41b45549b4d651a55c59b5db61c65b6dd f188
def f190 : X 1056694334 2039 10 := fin (sp 2181570690 f189 (zz (sm t173 ee)))
def f191 : X 65446871100 1775 9 := xx ee
def t174 : X 61083746360 2031 8 := tP 0xcc10e14f30e3a23d645c4a252159c5db61c6a3722 f91
def f192 : X 65446871100 2031 9 := fin (sp 4363141380 f191 (zz (sm t174 ee)))
def t175 : X 1022607420 2031 9 := tP 0x3a03e1422463 f192
def f193 : X 1056694334 2031 10 := fin (sp 2181570690 f160 (zz (sm t175 ee)))
def t176 : X 805306416 2047 3 := tP 0x10f15155c5dd f7
def t177 : X 954433592 2047 7 := tP 0xcc10d14e30d35c3903d641245349c4db5165d861c65d69b6dc71d f179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f194 : X 1056694334 2047 10 := fin (sp 1056964608 f193 (sp 16515072 f190 (sp 258048 f186 (sp 63 f183 (zz (sm t176 (sm t177 (sm f178 ee))))))))
def f195 : X 604129536 2047 3 := xx ee
def t178 : X 10485760 2047 0 := tP 0x55c5dd f4
def t179 : X 10488360 2047 3 := tP 0xc814e20925139155a5dd f195
def f196 : X 12250030 2047 8 := xx (sm t178 (sm t179 ee))
def f197 : X 15445690 2047 8 := xx ee
def f198 : X 191406 2047 6 := xx ee
def f199 : X 191406 2045 6 := xx ee
def f200 : X 224694 2045 6 := xx ee
def t180 : X 10488320 2045 3 := tP 0x2612e3 f74
def t181 : X 14683704 2045 6 := tP 0xc610815819625a29d2dd55e5a05e361e6a07607a3823 f115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f201 : X 16510910 2045 10 := xx (sm t180 (sm t181 (sm f199 (sm f200 ee))))
def t182 : X 10649600 2043 3 := tP 0x3e1463 f74
def t183 : X 11182122 2043 6 := tP 0x460c814b1932132cd3583da45d4de5605e362069e75e7a3 f115
def f202 : X 62292467770 2043 9 := xx (sm t182 (sm t183 ee))
def f203 : X 16510910 1787 10 := xx ee
def t184 : X 15445690 2043 9 := tP 0x1df2612a22e3 f202
def f204 : X 16510910 2043 10 := fin (sp 4363141380 f203 (zz (sm t184 ee)))
def f205 : X 62292467770 1015 9 := xx ee
def t185 : X 45108338730 2039 8 := tP 0x460c814a18f2212a12d53553d24544954d651f5585985d861f6a372175f7e3 f51
def f206 : X 62292467770 2039 9 := fin (sp 17452565520 f205 (zz (sm t185 ee)))
def f207 : X 16510910 1783 10 := xx ee
def t186 : X 15445690 2039 9 := tP 0x1df2612a22e3 f206
def f208 : X 16510910 2039 10 := fin (sp 4363141380 f207 (zz (sm t186 ee)))
def t187 : X 10488320 2047 3 := tP 0x24f2d1 f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f209 : X 16510910 2047 10 := fin (sp 16515072 f208 (sp 258048 f204 (sp 4032 f201 (sp 63 f144 (zz (sm t178 (sm t187 (sm f7 (sm f198 (sm f196 (sm f197 (sm f8 ee))))))))))))
def f210 : X 664697280 1917 9 := xx ee
def t188 : X 630610240 2045 8 := tP 0x1952162db31c39e46149852255859c5d861a6a36e271e75e8638a3 f101
def f211 : X 664697280 2045 9 := fin (sp 2181570690 f210 (zz (sm t188 ee)))
def t189 : X 8785920 2047 3 := tP 0x30f495 f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f212 : X 664697280 2047 9 := fin (sp 1056964608 f132 (sp 4032 f211 (zz (sm t189 (sm f29 (sm t49 ee))))))
def f213 : X 937393600 1023 10 := xx ee
def f214 : X 937393600 2047 10 := fin (sp 17452565520 f213 (zz (sm f212 ee)))
def t190 : X 9853248 4095 5 := tP 0x18928b31539645a49b55b5975dc69c f25
def t191 : X 119304192 4095 5 := tP 0x31434f3903d34124d551661a65b69c f26
def t192 : X 620910912 4095 5 := tP 0x18f2102d231039541245649a55859d69b71d f26
def t193 : X 637692288 4095 4 := tP 0x1881c828b35239445649a51959d61971d f46
def t194 : X 630610240 4095 7 := tP 0x18d20f2d031d3503933d74114554984d551655859d5d961a69b6dd71d f1
def t195 : X 937393600 4031 10 := tP 0x5909c0d811d15a1991dc21829d2da30f39041149551659761b65c69d6dc71d f147
def t196 : X 937393600 3839 10 := tP 0x5909c0d811d15a1991dc21829d2da30f39041149551659761b65c69d6dc71d f194
def t197 : X 937393600 3071 10 := tP 0x5909a0d811d15c19925928b31a3da41149855859761d65c69c f209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f215 : X 937393600 4095 10 := fin (sp 34905131040 f214 (sp 17452565520 t197 (sp 4363141380 t196 (sp 2181570690 f173 (sp 1090785345 t195 (sp 1056964608 f145 (zz (sm t79 (sm t16 (sm t190 (sm t191 (sm t192 (sm t44 (sm t45 (sm t193 (sm t194 (sm t87 ee)))))))))))))))))
def t198 : X 187478016 4095 5 := tP 0x21b25929831b3593d84944d651855959b61a65c69c f25
def t199 : X 587348160 4095 5 := tP 0x1881c920928b31435545651955859d61a65b71d f25
def t200 : X 698616384 4095 5 := tP 0x18821b25d2982d849451d55859b5db61a71d f25
def f216 : X 732871360 4095 8 := xx (sm t80 (sm t198 (sm t199 (sm t200 ee))))
def f217 : X 766958400 4093 8 := xx ee
def t201 : X 766955520 4095 7 := tP 0x3513914114d751759765d69d71d f1
def f218 : X 766958400 4095 8 := fin (sp 4032 f217 (zz (sm t201 ee)))
def f219 : X 749734656 4095 5 := xx ee
def f220 : X 204473088 4095 3 := xx ee
def t202 : X 637536640 4095 3 := tP 0x1c92092592d451955a65a6dd f220
def t203 : X 11717376 4095 5 := tP 0x28b3963da45b5975dc69c6dc f25
def t204 : X 715827840 4095 6 := tP 0x1d921d25b2dd39151769d f28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f221 : X 784001920 4095 8 := xx (sm t202 (sm t203 (sm f219 (sm t193 (sm f28 (sm t204 ee))))))
def f222 : X 49085156160 4061 9 := xx ee
def t205 : X 766958400 4089 9 := tP 0x31e3a03e1463 f222
def f223 : X 766958400 4093 9 := fin (sp 258048 t205 (zz (sm f107 ee)))
def t206 : X 38168309760 3935 6 := tP 0x30e34f3913d151d5585d961d65d6a36de75f79f7e3 f158
def t207 : X 45108338688 3935 6 := tP 0x34e3914d45176a36e175f7e3 f158
def f224 : X 46903767040 3935 9 := xx (sm t206 (sm t207 ee))
def f225 : X 801045440 3709 10 := xx ee
def t208 : X 732871360 3965 9 := tP 0x19e1df2612e3 f224
def f226 : X 801045440 3965 10 := fin (sp 4363141380 f225 (zz (sm t208 ee)))
def f227 : X 801045440 4093 10 := fin (sp 2181570690 f226 (zz (sm f223 ee)))
def f228 : X 47994374912 4063 7 := xx ee
def f229 : X 49085156160 3487 9 := xx ee
def t209 : X 49085153280 3999 8 := tP 0x19721d2e331439a46049551b5575e16216a16dd75e7a3823 f96
def t210 : X 49085156160 3997 9 := tP 0x1a121b2d54a351d620 f229
def f230 : X 49085156160 3999 9 := fin (sp 4032 t210 (zz (sm t209 ee)))
def t211 : X 12888047616 4063 3 := tP 0x3d44605e1 f7
def t212 : X 40358903808 4063 6 := tP 0x19721d2e331439a46049751d5e36236a375e823 f29
def t213 : X 44722028544 4063 6 := tP 0x3173dd4635585de761 f38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f231 : X 49085156160 4063 9 := fin (sp 1090785345 f230 (zz (sm t211 (sm t212 (sm t213 (sm f228 ee))))))
def f232 : X 46903590912 1887 8 := xx ee
def f233 : X 46903590912 2015 8 := fin (sp 2181570690 f232 (zz (sm f99 ee)))
def f234 : X 46903767040 2011 9 := xx ee
def f235 : X 46903767040 2015 9 := fin (sp 258048 f234 (zz (sm f233 ee)))
def f236 : X 801045440 3707 10 := xx ee
def t214 : X 732871360 3963 9 := tP 0x19e1df2612e33173633dd4de558661 f235
def f237 : X 801045440 3963 10 := fin (sp 4363141380 f236 (zz (sm t214 ee)))
def t215 : X 766958400 4091 9 := tP 0x31e3a03e1463 f231
def f238 : X 801045440 4091 10 := fin (sp 2181570690 f237 (zz (sm t215 ee)))
def t216 : X 603982080 2047 3 := tP 0x20f2d155a5dd f7
def f239 : X 766774080 2047 8 := xx (sm t187 (sm t216 ee))
def f240 : X 49085156160 2013 9 := xx ee
def t217 : X 49085153280 2015 8 := tP 0x51669c822 f101
def f241 : X 49085156160 2015 9 := fin (sp 4032 f240 (zz (sm t217 ee)))
def t218 : X 766958400 2043 9 := tP 0x31e3a03e1463 f241
def f242 : X 766958400 2047 9 := fin (sp 258048 t218 (zz (sm f239 ee)))
def f243 : X 698616384 2039 6 := xx ee
def t219 : X 587348160 2031 6 := tP 0x18c1c924c2d83123554574975585dd65b6dd f243
def t220 : X 698781696 2031 6 := tP 0x18c20f2d149851b55b5dd69b f68
def f244 : X 732871360 2031 9 := xx (sm t219 (sm t220 ee))
def f245 : X 801045440 3703 10 := xx ee
def t221 : X 732871360 3959 9 := tP 0x18f1db2d53584524dd f244
def f246 : X 801045440 3959 10 := fin (sp 4363141380 f245 (zz (sm t221 ee)))
def t222 : X 766958400 4087 9 := tP 0x18f21b2d539845251d f242
def f247 : X 801045440 4087 10 := fin (sp 2181570690 f246 (zz (sm t222 ee)))
def t223 : X 4526080 4087 3 := tP 0x30f411452495597 f7
def t224 : X 6923904 4087 6 := tP 0x1cc25129230f3573d14184554984db55859d5dd61d6dd f38
def t225 : X 425985600 4087 6 := tP 0x18921b25b28b2d531b39845249b55859b69c6dc71d f29
def t226 : X 443129856 4087 6 := tP 0x30f34f3db4114554954d555c59761b65b71d f38
def f248 : X 460175040 4087 9 := xx (sm t223 (sm t224 (sm t225 (sm t226 ee))))
def f249 : X 801045440 3519 10 := xx ee
def t227 : X 664697280 4031 9 := tP 0x19920925328d2cd31d38f3d74114984d951555859d5dd61a69b71d f248
def f250 : X 801045440 4031 10 := fin (sp 8726282760 f249 (zz (sm t227 ee)))
def f251 : X 49085156160 3821 9 := xx ee
def t228 : X 49085153280 3823 8 := tP 0xd211e15851e5a15db6a17237a3822863 f104
def f252 : X 49085156160 3823 9 := fin (sp 4032 f251 (zz (sm t228 ee)))
def t229 : X 204472320 4079 3 := tP 0x3d445a5db f7
def t230 : X 553650240 4079 3 := tP 0x18f2d14585585dd f7
def t231 : X 40349206848 4079 6 := tP 0x21e2d831e3a045a6a3 f29
def t232 : X 49085153280 4079 7 := tP 0x3143553923d74a04e151e5635de61a65b6dd7637a0 f179
def f253 : X 49085156160 4079 9 := fin (sp 4363141380 f252 (zz (sm t229 (sm t230 (sm t231 (sm t232 ee))))))
def f254 : X 801045440 3711 10 := xx ee
def t233 : X 766958400 3839 9 := tP 0x18f21b2d531e3a03e14634a351d620 f253
def f255 : X 801045440 3839 10 := fin (sp 2181570690 f254 (zz (sm t233 ee)))
def f256 : X 784001920 3455 9 := xx ee
def t234 : X 749914880 3583 8 := tP 0x18f20925b2d538f3d245851b55a5db6dd f107
def f257 : X 784001920 3583 9 := fin (sp 2181570690 f256 (zz (sm t234 ee)))
def f258 : X 801045440 3583 10 := fin (sp 1090785345 f249 (zz (sm f257 ee)))
def f259 : X 801045440 1919 10 := xx ee
def f260 : X 801045440 2047 10 := fin (sp 2181570690 f259 (zz (sm f242 ee)))
def t235 : X 664697280 4095 8 := tP 0x19920925328d2cd31d38f3d74114984d951555859d5dd61a69b71d f13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f261 : X 801045440 4095 10 := fin (sp 34905131040 f260 (sp 8726282760 f258 (sp 4363141380 f255 (sp 1090785345 f250 (sp 16515072 f247 (sp 258048 f238 (sp 4032 f227 (zz (sm t199 (sm f219 (sm t4 (sm t235 (sm f216 (sm f218 (sm f221 ee)))))))))))))))
def f262 : X 1022611260 3819 10 := xx ee
def t236 : X 15978300 3835 9 := tP 0x8521a25b29c2dd3a03e142246351769d823 f185
def f263 : X 1022611260 3835 10 := fin (sp 1056964608 f262 (zz (sm t236 ee)))
def t237 : X 477102108 3582 6 := tP 0x860c810b1962142d551855d59e61c6e07237607a0 f115
def f264 : X 494143325 3582 9 := xx (sm t69 (sm t237 ee))
def f265 : X 1022611260 3065 10 := xx ee
def t238 : X 1022607420 3067 9 := tP 0xe0910d010f14e1942172562953943d741645549a51d55c59b5da61c69d6dd71d f264
def f266 : X 1022611260 3067 10 := fin (sp 4032 f265 (zz (sm t238 ee)))
def t239 : X 7454748 4091 6 := tP 0x860c810b19620b2d03143963d441145651855a59d61a69d f29
def t240 : X 14909496 4091 6 := tP 0xc610814b1962d03173903d755859a5dd f29
def t241 : X 749914880 4091 7 := tP 0x3a03e1463 f228
def t242 : X 1022611260 2043 10 := tP 0x8521d25b29c2da391517 f263
def f267 : X 1022611260 4091 10 := fin (sp 34905131040 t242 (sp 17452565520 f266 (sp 8726282760 f123 (sp 4363141380 f263 (zz (sm t239 (sm t240 (sm t241 ee))))))))
def t243 : X 65446874940 4063 10 := tP 0x3a03e1422463 f267
def f268 : X 65446874940 4095 10 := fin (sp 67645734912 t243 (zz (sm f109 ee)))
def f269 : X 385971648 4095 5 := xx ee
def f270 : X 357827904 4079 4 := xx ee
def f271 : X 39258687744 2015 3 := xx ee
def t244 : X 172074 2046 3 := tP 0x480cb15a20f35d3e046369d760823 f271
def t245 : X 603982116 2046 3 := tP 0xa0163 f271
def f272 : X 771943342 2046 8 := xx (sm t244 (sm t245 ee))
def t246 : X 174762 2047 4 := tP 0x460c814a1d221225428d2d63583da45c59a f270
def t247 : X 771943342 2043 8 := tP 0x4f08e0cd1511c965b f272
def f273 : X 771943342 2047 8 := fin (sp 258048 t247 (sp 63 f272 (zz (sm t167 (sm t216 (sm t246 ee))))))
def f274 : X 221512512 4093 4 := xx ee
def t248 : X 536870944 4079 0 := tP 0x15c f4
def t249 : X 537001984 4079 0 := tP 0x45c f4
def t250 : X 637536640 4079 4 := tP 0x1cf2112d53d145a5dd65d69b f47
def t251 : X 738200320 4079 4 := tP 0x20f2512d545a5dd69d6dd f47
def t252 : X 234938382 4079 4 := tP 0x4c0900d835839c3de65e69f6e27e2 f174
def t253 : X 704815146 4079 4 := tP 0x460c814919d21925b3523d445549b51d55961969b6dd f274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f275 : X 771943342 4079 8 := xx (sm t248 (sm t249 (sm t250 (sm t251 (sm t252 (sm t253 ee))))))
def t254 : X 738200320 4095 3 := tP 0x20925b2d451b55a69b6dd f220
def t255 : X 174762 4095 4 := tP 0x460c814a1d221225428d2d63583da45c59a f46
def t256 : X 234938382 4095 4 := tP 0x460880ca21928d3523943d651b6196dc f46
def t257 : X 637692326 4095 5 := tP 0x4608a14c1871d921928d2d031935a39a41a45861a65d69d71d f269
def t258 : X 738380588 4095 5 := tP 0x860c714a1891db20f24c29b2cd30f35a3d045861a65d6dd71d f269
def t259 : X 771943342 4094 8 := tP 0x4808e0da14e1c920f25b2da35a3913dd65b f273
def t260 : X 771943342 4093 8 := tP 0x851d921d25b2da391 f275
def t261 : X 771943342 4091 8 := tP 0x480da14e2592cd3dd f273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f276 : X 771943342 4095 8 := fin (sp 1056964608 f275 (sp 258048 t261 (sp 4032 t260 (sp 63 t259 (zz (sm t202 (sm t254 (sm t255 (sm t256 (sm t257 (sm t258 ee)))))))))))
def f277 : X 906194358 4095 7 := xx ee
def f278 : X 357913920 4095 6 := xx ee
def f279 : X 64340623419 3454 9 := xx ee
def t262 : X 55616471091 3966 8 := tP 0x204809811e15821d2a32d851959f5dd62366369c72275e7a38a3 f59
def f280 : X 64340623419 3966 9 := fin (sp 8726282760 f279 (zz (sm t262 ee)))
def t263 : X 62159585337 4094 8 := tP 0x50c611d16319d29c2e249d59b5e16236dc72375e7a28628a3 f88
def f281 : X 64340623419 4094 9 := fin (sp 2181570690 f280 (zz (sm t263 ee)))
def f282 : X 1040445374 4090 10 := xx ee
def t264 : X 1040191422 4094 9 := tP 0x50851d821e25f2a12e26226626a36df72175e7e2862 f281
def f283 : X 1040445374 4094 10 := fin (sp 258048 f282 (zz (sm t264 ee)))
def f284 : X 749912108 2047 6 := xx ee
def f285 : X 835129344 2047 5 := xx ee
def f286 : X 872418560 2047 4 := xx ee
def f287 : X 64340623419 3423 9 := xx ee
def f288 : X 64340623419 3935 9 := fin (sp 8726282760 f287 (zz (sm t54 ee)))
def f289 : X 1040445374 3947 10 := xx ee
def t265 : X 1040191422 3951 9 := tP 0x50851d821e25f2a12e26226626a36df72175e7e2862 f288
def f290 : X 1040445374 3951 10 := fin (sp 258048 f289 (zz (sm t265 ee)))
def f291 : X 64340623419 1887 9 := xx ee
def f292 : X 64340623419 2015 9 := fin (sp 2181570690 f291 (zz (sm f48 ee)))
def f293 : X 1040445374 2041 10 := xx ee
def t266 : X 1040191422 2045 9 := tP 0x21d821e25f2a12e261a6a37e38638a3 f292
def f294 : X 1040445374 2045 10 := fin (sp 258048 f293 (zz (sm t266 ee)))
def f295 : X 1040445374 3311 10 := xx ee
def t267 : X 973319866 3567 9 := tP 0x460c810c14e1d921925228d2d335c39c3d44564994db51959961c65d69b6dc71d f168
def f296 : X 1040445374 3567 10 := fin (sp 4363141380 f295 (zz (sm t267 ee)))
def f297 : X 922975680 1021 9 := xx ee
def f298 : X 922975680 2045 9 := fin (sp 17452565520 f297 (zz (sm f162 ee)))
def f299 : X 1040445374 3053 10 := xx ee
def t268 : X 1040441406 3055 9 := tP 0x460870c810a14b19b1d921d29a2dc30f39141161d65b69c6dd71d f298
def f300 : X 1040445374 3055 10 := fin (sp 4032 f299 (zz (sm t268 ee)))
def f301 : X 903086133 2031 7 := xx ee
def t269 : X 49932 3837 3 := tP 0x920d521725839b3dd55b61b6dd f153
def t270 : X 100688256 3837 3 := tP 0x1d221535739849855a5da61a65b69d f153
def t271 : X 201327372 3837 3 := tP 0x920d521725855a61a69d f153
def f302 : X 234939278 3837 7 := xx (sm t269 (sm t270 (sm t271 ee)))
def t272 : X 637692326 2031 7 := tP 0xe04e10815a1c82122d43563974584965175d965c f301
def t273 : X 704817834 2031 7 := tP 0x851d921d25b2dd39169d f302
def t274 : X 738380588 2031 7 := tP 0x208e0ce10815a2522d43963d74584965175db61a6dc f301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f303 : X 771943342 2031 9 := xx (sm t47 (sm t272 (sm t273 (sm t274 ee))))
def f304 : X 1040445374 1007 10 := xx ee
def f305 : X 1040445374 2031 10 := fin (sp 17452565520 f304 (zz (sm f303 ee)))
def t275 : X 604129536 4079 4 := tP 0x28e2da45c f286
def t276 : X 805309488 4079 4 := tP 0x10815a2dc f286
def t277 : X 939753528 4079 5 := tP 0xcc1121563123d745c5975db61b f285
def t278 : X 503439390 4079 6 := tP 0x4508e0ce11115a3543903d141545c51c5db65b69c6dc71d f284
def t279 : X 1040445374 3823 10 := tP 0x851d921d25b29c2da391 f294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f306 : X 1040445374 4079 10 := fin (sp 34905131040 f305 (sp 17452565520 f300 (sp 8726282760 f296 (sp 4363141380 t279 (sp 2181570690 f290 (zz (sm t275 (sm t276 (sm t277 (sm t278 ee))))))))))
def f307 : X 698613801 2046 4 := xx ee
def t280 : X 158118 2045 4 := tP 0x110510830c514b1d22152d735839b45d49b5576dd f307
def t281 : X 174762 2045 4 := tP 0x1df2612e3 f15
def t282 : X 183084 2045 4 := tP 0x50850d114b2122552d73983db45d49755861d f307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f308 : X 12250030 2045 9 := xx (sm t180 (sm t280 (sm t281 (sm t282 (sm f199 ee)))))
def f309 : X 1040445374 3707 10 := xx ee
def t283 : X 973319866 3963 9 := tP 0x5d08b0c510b1511d921925d2992cd35c3993dc4194594db51d5595dc65b6dd71d f308
def f310 : X 1040445374 3963 10 := fin (sp 4363141380 f309 (zz (sm t283 ee)))
def f311 : X 906194358 2043 8 := xx ee
def f312 : X 12250030 2046 8 := xx ee
def f313 : X 11717420 2046 6 := xx ee
def t284 : X 939753528 2043 5 := tP 0x3e1422463 f141
def t285 : X 241338 2043 6 := tP 0x4208b0c51081511ce20e24b2942cd3553943d4417457515557 f313
def t286 : X 973319866 2043 8 := tP 0x5d08b0c510b1511d921925d2992cd35c3993dc4194594db51d5595dc65b6dd71d f312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f314 : X 1040445374 2043 10 := xx (sm t284 (sm t285 (sm t247 (sm f311 (sm t286 ee)))))
def f315 : X 1039401021 3006 9 := xx ee
def t287 : X 1022361660 3070 8 := tP 0x860c810a14b19b21d29a2dc49551759761d69c6dd71d f51
def f316 : X 1039401021 3070 9 := fin (sp 1090785345 f315 (zz (sm t287 ee)))
def f317 : X 1040445374 3577 10 := xx ee
def t288 : X 1040441406 3579 9 := tP 0xe04e0910d010f14d3523943d541645749a51d55c59b5d96196dc f316
def f318 : X 1040445374 3579 10 := fin (sp 4032 f317 (zz (sm t288 ee)))
def f319 : X 1040445374 2939 10 := xx ee
def f320 : X 1040445374 3067 10 := fin (sp 2181570690 f319 (zz (sm t119 ee)))
def t289 : X 32776 4091 0 := tP 0xdc3dd f4
def t290 : X 40970 4091 3 := tP 0x510d53573d1457 f7
def t291 : X 98328 4091 3 := tP 0xd11153d5417457557 f7
def t292 : X 637692288 4091 4 := tP 0x1881c828b35239445649a51959d61971d f270
def t293 : X 369190294 4091 6 := tP 0x4409c0ca10a1501ca21924a2902cd35c39a3d945a65c69c f198
def t294 : X 839068850 4091 6 := tP 0x4408a0dc10a1501ca20a25929c2cd3503903dd41c f198
def t295 : X 503441310 4091 8 := tP 0x4809a0da10514e21925928b2cd39c3dc4114d951b55a5dc69b f196
def t296 : X 973319866 4091 8 := tP 0x5d08b0c510b1511d921925d2992cd35c3993dc4194594db51d5595dc65b6dd71d f196
def t297 : X 1040445374 3835 10 := tP 0x851d921d25b29c2da391 f314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f321 : X 1040445374 4091 10 := fin (sp 34905131040 f314 (sp 17452565520 f320 (sp 8726282760 f318 (sp 4363141380 t297 (sp 2181570690 f310 (zz (sm t289 (sm t290 (sm t291 (sm t292 (sm t293 (sm t294 (sm t295 (sm t261 (sm t296 ee)))))))))))))))
def t298 : X 4457536 4093 3 := tP 0x18f2913d6495597 f7
def t299 : X 392000960 3837 8 := tP 0x5909c0d815a1991dc21829a30f39041149551659761b65c6dc71d f177
def f322 : X 392000960 4093 8 := fin (sp 4363141380 t299 (zz (sm t1 (sm t298 ee))))
def f323 : X 1039401021 1967 9 := xx ee
def f324 : X 1039401021 2031 9 := fin (sp 1090785345 f323 (zz (sm f128 ee)))
def f325 : X 1040445374 3964 10 := xx ee
def t300 : X 1040441406 3966 9 := tP 0xe04e0910d010f14d3523943d541645749a51d55c59b5d96196dc f324
def f326 : X 1040445374 3966 10 := fin (sp 4032 f325 (zz (sm t300 ee)))
def t301 : X 40970 3967 3 := tP 0x510d5357457 f7
def t302 : X 41610 3967 4 := tP 0x510d51d725b35d45d5dd f47
def t303 : X 167813130 3967 4 := tP 0x510d535745765d f47
def t304 : X 503441310 3967 8 := tP 0x4608c0d211321925428d31339c3d64d451b61b f322
def t305 : X 973319866 3967 8 := tP 0x460c810c14e1d921925228d2d335c39c3d44564994db51959961c65d69b6dc71d f322
def t306 : X 1040445374 3965 10 := tP 0x851d921d25b29c2da391 f290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f327 : X 1040445374 3967 10 := fin (sp 1056964608 f290 (sp 258048 f310 (sp 4032 t306 (sp 63 f326 (zz (sm t301 (sm t302 (sm t303 (sm f73 (sm t304 (sm t305 ee)))))))))))
def f328 : X 1040445374 2943 10 := xx ee
def f329 : X 1040445374 3071 10 := fin (sp 2181570690 f328 (zz (sm f117 ee)))
def t307 : X 116508 4095 5 := tP 0x8c0d211521625829b31639c3d841b49655661c6dc f26
def t308 : X 436314138 4095 5 := tP 0x480c910a21925b29c3543d541651955b59c65a f25
def t309 : X 469763868 4095 5 := tP 0x8c0cf1102122552963123d541661a f26
def t310 : X 939753528 4095 5 := tP 0xcc11215531d3db41c45649555d59d61d f26
def t311 : X 241338 4095 6 := tP 0x460c810c14e1d221225428d2d63583983da45c59a f278
def t312 : X 503439390 4095 6 := tP 0x460880ca10c21928d35239c3d451b59b61965b f278
def t313 : X 1040445374 4093 10 := tP 0x851d921d25b29c2da391 f306
abbrev QaC (k : ℕ) (s : St) : Bool := !Qb9 1040445374 704676754 335768620 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Qfg := Qdc 1040445374 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev QiZ : List St := ((Qdf 0x7ffffffffffffffffffffffffffffffffffffffff (Qca 1040445374 704676754 [(738200320,4),(116508,6),(436314138,6),(469763868,6),(939527736,6),(939753528,6),(241338,7),(503439390,7),(771943342,9),(906194358,8)] (inpA 4095)) (fun l => QcE 1040445374 [63,4032,258048,1056964608,2181570690,17452565520] l && QbC 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 621934599631685926 10 l)).map (fun l => (⟨0, Nat.sub 621934599631685926 (sumC l), l⟩ : St)))
abbrev Qkz : List W := [⟨62, 0x3fffff030180e070180c07, 0x700e01c0380700e01c038071300206ab0980103, 0x3fc7f80001808040000c04, 0x700e01c0380700e01ffc7f81001a08ac0800d04, 1, 0, 1⟩, ⟨3968, 0x7fffffffc000001c0e070180e07038, 0x180300600c0180300600c0180c0f041000607820, 0x7e7fcff9c000001000030180800018, 0x180300600c7e7fcff9c0c0181001031180800818, 4399120257024, 0, 4399120257024⟩, ⟨253952, 0x3ff800000000000002010080601008040, 0x1e03c0780f01e03c0780f01e060108b840b00845c, 0x30f800000000000000000000200000000, 0x1e03c07830f9e03c0780f01e0400083820a00041c, 17039361, 0, 17039361⟩, ⟨1040187392, 0x7fffffffc0000000000000000c0e070180e070380, 0x600c0180300600c018030060080e0500144070280, 0x1ff3fe7fc0000000000000000400020180a000100, 0x1ff3fe7ff00600c0180300600400020194a000100, 68719476800, 0, 68719476800⟩, ⟨33562754, 0x1ffc00000001ffc007ff4522912012291489, 0x2004008010020040080100206000810003000408, 0x1f7c00000001f7c007df0522102010291081, 0x20041f7c10020041f7c107df2522102011291081, 1090781249, 0, 1090781249⟩, ⟨67125508, 0xffe000000000804020180402010, 0x24148290520a4148290520a4180b0026184058013, 0xb7c000000000804000000402000, 0x24148290520a41b7c90520a4188b400600445a003, 69809999872, 0, 69809999872⟩, ⟨134251016, 0xffe003fffff00000000000b0580c0e0582c060, 0x200400801002004008010021000000a30800000, 0xffa003feffd00000000000a0580c040502c060, 0x2ffa00bfeffd00400801002a0580c043502c060, 18014398509481984, 0, 18014398509481984⟩, ⟨268502032, 0x3ff800020100c060100806, 0x48891122244488911222444880c49588040624ac4, 0x1bb8000200004020100002, 0x48891122244488911221bbc880e485840207242c2, 281474976710657, 0, 281474976710657⟩, ⟨537004064, 0x7ff00000000000000000000000080601008040300, 0x1142284508a1142284508a1140306241408183120, 0x6eb00000000000000000000000080400000040200, 0x6eb2284508a1142284508a11403864404001c3220, 4398046777408, 0, 4398046777408⟩]
abbrev n330_R : List St := [255,447,479,511].map (QfB 621934599631685926 Qkz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkx : QiZ = n330_R := by decide +kernel
abbrev n330_Y1 : List St := (n330_R.take 1).flatMap (Qfg 9)
def QjV : (n330_Y1.take 28).all (QaC 9) = true := by decide +kernel
def QjU : (n330_Y1.drop 28).all (QaC 9) = true := by decide +kernel
def QjW : (n330_R.take 1).all (QaC 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n330_Y1 (QaC 9) 28 QjV QjU)
abbrev QjY : List St := ((n330_R.drop 1).take 1).flatMap (Qfg 9)
def QjS : (QjY).all (QaC 9) = true := by decide +kernel
def QjT : ((n330_R.drop 1).take 1).all (QaC 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) QjS
abbrev n330_Y6 : List St := ((n330_R.drop 2).take 1).flatMap (Qfg 9)
def QjQ : (n330_Y6.take 23).all (QaC 9) = true := by decide +kernel
def QjP : (n330_Y6.drop 23).all (QaC 9) = true := by decide +kernel
def QjR : ((n330_R.drop 2).take 1).all (QaC 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n330_Y6 (QaC 9) 23 QjQ QjP)
abbrev n330_Y9 : List St := (n330_R.drop 3).flatMap (Qfg 9)
def QiD : (n330_Y9.take 9).all (QaC 9) = true := by decide +kernel
def QiC : ((n330_Y9.drop 9).take 2).all (QaC 9) = true := by decide +kernel
def QiB : ((n330_Y9.drop 11).take 4).all (QaC 9) = true := by decide +kernel
def QiA : ((n330_Y9.drop 15).take 1).all (QaC 9) = true := by decide +kernel
def Qiz : ((n330_Y9.drop 16).take 6).all (QaC 9) = true := by decide +kernel
def Qiy : ((n330_Y9.drop 22).take 12).all (QaC 9) = true := by decide +kernel
def Qix : ((n330_Y9.drop 34).take 9).all (QaC 9) = true := by decide +kernel
def Qiw : ((n330_Y9.drop 43).take 11).all (QaC 9) = true := by decide +kernel
def Qiv : ((n330_Y9.drop 54).take 2).all (QaC 9) = true := by decide +kernel
def Qiu : ((n330_Y9.drop 56).take 2).all (QaC 9) = true := by decide +kernel
def Qit : ((n330_Y9.drop 58).take 8).all (QaC 9) = true := by decide +kernel
def Qis : ((n330_Y9.drop 66).take 24).all (QaC 9) = true := by decide +kernel
def Qir : ((n330_Y9.drop 90).take 8).all (QaC 9) = true := by decide +kernel
def Qiq : (n330_Y9.drop 98).all (QaC 9) = true := by decide +kernel
def QjO : (n330_R.drop 3).all (QaC 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n330_Y9 (QaC 9) 9 QiD (Qaa n330_Y9 (QaC 9) 9 2 QiC (Qaa n330_Y9 (QaC 9) 11 4 QiB (Qaa n330_Y9 (QaC 9) 15 1 QiA (Qaa n330_Y9 (QaC 9) 16 6 Qiz (Qaa n330_Y9 (QaC 9) 22 12 Qiy (Qaa n330_Y9 (QaC 9) 34 9 Qix (Qaa n330_Y9 (QaC 9) 43 11 Qiw (Qaa n330_Y9 (QaC 9) 54 2 Qiv (Qaa n330_Y9 (QaC 9) 56 2 Qiu (Qaa n330_Y9 (QaC 9) 58 8 Qit (Qaa n330_Y9 (QaC 9) 66 24 Qis (Qaa n330_Y9 (QaC 9) 90 8 Qir Qiq)))))))))))))
def QjX : (QiZ).all (QaC 10) = true := Qcq Qkx (Qam n330_R (QaC 10) 1 QjW (Qaa n330_R (QaC 10) 1 1 QjT (Qaa n330_R (QaC 10) 2 1 QjR QjO)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qky : Qa4 1040445374 704676754 335768620 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 621934599631685926 10 [(738200320,4),(116508,6),(436314138,6),(469763868,6),(939527736,6),(939753528,6),(241338,7),(503439390,7),(771943342,9),(906194358,8)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qkw : E 1040445374 4095 10 [63,4032,258048,1056964608,2181570690,17452565520] := Qa1 Qky (sm t254 (sm t307 (sm t308 (sm t309 (sm t110 (sm t310 (sm t311 (sm t312 (sm f276 (sm f277 ee)))))))))) (QbK QjX)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f330 : X 1040445374 4095 10 := fin (sp 17452565520 f329 (sp 2181570690 f327 (sp 1056964608 f306 (sp 258048 f321 (sp 4032 t313 (sp 63 f283 Qkw))))))
def f331 : X 31632656192 4087 8 := xx ee
def t314 : X 15445690 3583 9 := tP 0x460c81121541d821825328d2da35b3dc41e4604984e152159c5e26216e27207a1822862 f39
def f332 : X 15711995 3519 9 := xx (sm t314 ee)
def t315 : X 15445690 3583 8 := tP 0x460c81121541d821825328d2da35b3dc41e4604984e152159c5e26216e27207a1822862 f331
def f333 : X 15711995 3583 9 := fin (sp 1090785345 f332 (zz (sm t315 ee)))
def t316 : X 62292467770 4095 8 := tP 0x460c810914a21f25328d3133533a23d646249f4df5215e161f6a36e17228638a3 f27
def t317 : X 63366475835 4031 9 := tP 0x31a11df25e2a22e330f4957a1 f333
def f334 : X 63366475835 4095 9 := fin (sp 1090785345 t317 (zz (sm t316 ee)))
def t318 : X 40358906176 4095 7 := tP 0x18c20d2cf31d34f3d74234984dd52355859e5dd61a65d6e372075e823 f1
def t319 : X 57811406144 3071 8 := tP 0x9a0d811d15c19a25a28b3a03de42346249855859761d69c760823 f8
def f335 : X 57811406144 4095 8 := fin (sp 17452565520 t319 (zz (sm t318 ee)))
def f336 : X 869219520 2047 8 := xx ee
def f337 : X 494262109 4090 9 := xx ee
def t320 : X 494262080 4091 8 := tP 0x1941c824b29a2ce31635a39a3d141c45c4954da51a55759b5dc61c65a6dd f336
def f338 : X 494262109 4091 9 := fin (sp 63 f337 (zz (sm t320 ee)))
def t321 : X 494143325 4095 8 := tP 0xb0970dd11e1962142602922d55625e061c6e3763 f335
def t322 : X 31632656221 4063 9 := tP 0x31e3a03e1422 f338
def f339 : X 31632656221 4095 9 := fin (sp 67645734912 t322 (zz (sm t321 ee)))
def f340 : X 511303710 4094 8 := xx ee
def f341 : X 801042479 1791 9 := xx ee
def t323 : X 732868651 2047 8 := tP 0x205d0850d111715730e3583973d74124524944d951d5585995d961a65b69d71d f340
def f342 : X 801042479 2047 9 := fin (sp 4363141380 f341 (zz (sm t323 ee)))
def t324 : X 255651855 4095 8 := tP 0x604808a0cb18f21b28b2d531635739c3dd4974de51956059b5de61c6626e37207627a3 f335
def f343 : X 801042479 4095 9 := fin (sp 34905131040 f342 (zz (sm t324 ee)))
def t325 : X 604129536 3839 3 := tP 0x21d2da391 f195
def f344 : X 906194358 3839 8 := xx (sm t325 ee)
def f345 : X 922975735 3775 9 := xx ee
def f346 : X 922975735 3839 9 := fin (sp 1090785345 f345 (zz (sm f344 ee)))
def f347 : X 922975735 4095 9 := fin (sp 4363141380 f346 (zz (sm t86 ee)))
def f348 : X 869010675 3958 8 := xx ee
def t326 : X 869010624 3959 7 := tP 0x5609c0ca1961d321925329c2dc3523983d64994d751d55c5975d971d f150
def f349 : X 869010675 3959 8 := fin (sp 63 f348 (zz (sm t326 ee)))
def t327 : X 855641331 3967 7 := tP 0x218861a f73
def f350 : X 869010675 3967 8 := fin (sp 16515072 f349 (zz (sm t327 ee)))
def f351 : X 937168375 3711 9 := xx ee
def f352 : X 937168375 3967 9 := fin (sp 4363141380 f351 (zz (sm f350 ee)))
def f353 : X 937168375 4095 9 := fin (sp 2181570690 f352 (zz (sm f45 ee)))
def f354 : X 889195893 2046 8 := xx ee
def f355 : X 889412981 2042 9 := xx ee
def f356 : X 889412981 2046 9 := fin (sp 258048 f355 (zz (sm f354 ee)))
def f357 : X 53435433009 2015 7 := xx ee
def f358 : X 57797509173 1759 8 := xx ee
def f359 : X 57797509173 2015 8 := fin (sp 4363141380 f358 (zz (sm f357 ee)))
def f360 : X 57797512565 2013 9 := xx ee
def f361 : X 57797512565 2015 9 := fin (sp 4032 f360 (zz (sm f359 ee)))
def f362 : X 889412928 1007 8 := xx ee
def f363 : X 889412928 2031 8 := fin (sp 17452565520 f362 (zz (sm f94 ee)))
def f364 : X 889412981 2030 9 := xx ee
def f365 : X 889412981 2031 9 := fin (sp 63 f364 (zz (sm f363 ee)))
def t328 : X 889412981 2043 9 := tP 0x31e3a0422463 f361
def f366 : X 889412981 2047 9 := fin (sp 1056964608 f365 (sp 258048 t328 (sp 63 f356 (zz (sm t216 (sm f29 ee))))))
def f367 : X 53448278016 2015 6 := xx ee
def t329 : X 822086769 2045 7 := tP 0x19e2a22e3 f357
def t330 : X 872418612 2045 7 := tP 0x221829e2e261a6a37a38a3 f357
def t331 : X 620910912 2045 6 := tP 0x1922162d731c39e46249859c5d861a6a371e75e f367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f368 : X 889412981 2045 10 := xx (sm t329 (sm t330 (sm t331 ee)))
def f369 : X 66521665405 3518 11 := xx ee
def t332 : X 57797512565 4030 10 := tP 0xb0a311d21e29831e3a041a4636a2 f368
def f370 : X 66521665405 4030 11 := fin (sp 8726282760 f369 (zz (sm t332 ee)))
def t333 : X 872418612 2046 7 := tP 0xa08a10814b21829e2e261c6a37237a38a3 f357
def t334 : X 939527736 2046 6 := tP 0xc610815819b20925a29e2db61c69e6e072375e f115
def t335 : X 61069066296 2046 6 := tP 0xc610814b19b2212db61c6a26dc7227617a18238a3 f115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f371 : X 65431146300 2046 10 := xx (sm t333 (sm t334 (sm t335 ee)))
def f372 : X 66521665405 3774 11 := xx ee
def t336 : X 65431146300 3838 10 := tP 0x8521d25b29c2da823 f371
def f373 : X 66521665405 3838 11 := fin (sp 1090785345 f372 (zz (sm t336 ee)))
def f374 : X 40349358400 2027 8 := xx ee
def t337 : X 40349206848 2031 7 := tP 0x31e3a0463 f94
def f375 : X 40349358400 2031 8 := fin (sp 258048 f374 (zz (sm t337 ee)))
def t338 : X 5591061 4027 7 := tP 0x608810b1962142d231239441145649851a59d61d f94
def t339 : X 323825664 4027 7 := tP 0x1932162d231935339c4164584dc59861c65a69c71d f94
def t340 : X 119304199 4027 8 := tP 0x604808b1932142d231435139245349d4de52061e66369d7607a3 f375
def t341 : X 385970199 4027 8 := tP 0x604808a10b18820b31935139c41a45865d f363
def f376 : X 391999511 4027 10 := xx (sm t338 (sm t339 (sm t340 (sm t341 ee))))
def f377 : X 1023663997 1022 11 := xx ee
def t342 : X 486659933 3070 10 := tP 0x1004f08e0cf10c18d21225329434f3d649461c65b f376
def f378 : X 1023663997 3070 11 := fin (sp 34905131040 f377 (zz (sm t342 ee)))
def t343 : X 822086769 2046 7 := tP 0xa10614b19e2a22e361c f357
def t344 : X 822284337 2046 7 := tP 0x1010c15131e42246361c f357
def f379 : X 889412981 2046 10 := xx (sm t343 (sm t344 (sm t333 ee)))
def f380 : X 66521665405 1534 11 := xx ee
def t345 : X 57797512565 2046 10 := tP 0x31e3a0422463 f379
def f381 : X 66521665405 2046 11 := fin (sp 8726282760 f380 (zz (sm t345 ee)))
def t346 : X 469763868 4094 6 := tP 0x860cb10c18921b24e29131b39a45a61a69c6dc71d f29
def t347 : X 27262976025 4094 6 := tP 0x60c810b1a121b2db31e39846162269c6de72275e7a1862 f29
def t348 : X 30064772892 4094 6 := tP 0x860cb10c18922124e2913213a04606206a2761862 f29
def t349 : X 31625054045 4094 9 := tP 0x220610a00e111e18c20d24e29031e3613a04224a24e052159e61c65b6e27a0821 f30
def t350 : X 57797512565 4094 9 := tP 0xb0a311d21e29831e3a041a4636a2 f366
def t351 : X 66521665405 3070 11 := tP 0x31e3a03e1422463 f378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f382 : X 66521665405 4094 11 := fin (sp 34905131040 f381 (sp 17452565520 t351 (sp 4363141380 f373 (sp 1090785345 f370 (zz (sm t346 (sm t347 (sm t348 (sm t99 (sm t263 (sm t349 (sm t350 ee))))))))))))
def f383 : X 922750455 3887 9 := xx ee
def t352 : X 905973174 3951 8 := tP 0x5410815a1d62dc5d9 f59
def f384 : X 922750455 3951 9 := fin (sp 1090785345 f383 (zz (sm t352 ee)))
def t353 : X 238551040 3951 4 := tP 0x2142da4d455a5d96dd f58
def t354 : X 436207642 3951 4 := tP 0x480cb1142142dc5d969c6dc71d f58
def t355 : X 443023360 3951 4 := tP 0x2162dc4d651655c5d969c6dc71d f58
def f385 : X 511180830 3951 8 := xx (sm t353 (sm t354 (sm t355 ee)))
def f386 : X 42540466215 3934 9 := xx ee
def t356 : X 42540466176 3935 8 := tP 0x5909a0d811d4995595975da65f6a06de72379f7e0 f385
def f387 : X 42540466215 3935 9 := fin (sp 63 f386 (zz (sm t356 ee)))
def f388 : X 55616474355 3949 9 := xx ee
def t357 : X 55616471091 3951 8 := tP 0x204811e15821e2a22dc51e59f5d962265c6a27238a3 f59
def f389 : X 55616474355 3951 9 := fin (sp 4032 f388 (zz (sm t357 ee)))
def f390 : X 58888031670 3933 9 := xx ee
def t358 : X 905973174 3965 8 := tP 0x5408511d14b1d621d29c2dc5995d969c f59
def f391 : X 58888031670 3965 9 := fin (sp 67645734912 f390 (zz (sm t358 ee)))
def f392 : X 56720624948 2007 9 := xx ee
def f393 : X 56720624948 2039 9 := fin (sp 67645734912 f392 (zz (sm f59 ee)))
def f394 : X 221565773 3836 9 := xx ee
def t359 : X 221565760 3837 8 := tP 0x460980d210c2182523933d64994d951b61c65c f385
def f395 : X 221565773 3837 9 := fin (sp 63 f394 (zz (sm t359 ee)))
def t360 : X 59978547255 3951 9 := tP 0x804a08811e15821e2a22dc52259f5d961c66269c72379f7e2822 f393
def t361 : X 59978550720 3951 9 := tP 0x2209c0ca19f1e221926229c2dc31e3983df4a351d55c6206626e271e76079f7e38a3 f395
def t362 : X 42530245095 3951 9 := tP 0x51921d32142d749762365f6a075e f387
def t363 : X 58888031670 3951 9 := tP 0x851d921d29c2da823 f391
def f396 : X 59978550775 3951 11 := xx (sm f384 (sm t360 (sm t361 (sm t362 (sm f389 (sm t363 ee))))))
def f397 : X 68702703615 3454 12 := xx ee
def t364 : X 59978550775 3966 11 := tP 0x1805909a11d15c28b8a3 f396
def f398 : X 68702703615 3966 12 := fin (sp 8726282760 f397 (zz (sm t364 ee)))
def f399 : X 68702703615 4094 12 := fin (sp 2181570690 f398 (zz (sm f382 ee)))
def f400 : X 68719476735 4090 14 := xx ee
def f401 : X 68719476735 4086 14 := xx ee
def f402 : X 68719476735 4094 14 := fin (sp 258048 f400 (sp 16515072 f401 (zz (sm f399 ee))))
def f403 : X 903089525 3836 9 := xx ee
def t365 : X 903089472 3837 8 := tP 0x9c0d811d15a19c21829d2da49551659761b69d6dc71d f128
def f404 : X 903089525 3837 9 := fin (sp 63 f403 (zz (sm t365 ee)))
def f405 : X 55616471091 2015 8 := xx ee
def f406 : X 55616679987 2011 9 := xx ee
def f407 : X 55616679987 2015 9 := fin (sp 258048 f406 (zz (sm f405 ee)))
def t366 : X 18253611025 4063 3 := tP 0xf1113d14625625de7a2 f7
def t367 : X 38168166400 4063 4 := tP 0x3dd4635585de61d6636e375f79f f47
def t368 : X 55616679936 4063 6 := tP 0x900dc16231035c3913dd4224635225585de62365d69c6dd72275f7a37e3 f284
def t369 : X 55616679987 3999 9 := tP 0x100420a215c18c21e2902d835e45849e51f5a25d965e6a379f7e2 f404
def t370 : X 55616679987 3039 9 := tP 0x1805911d15c4118a3 f407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f408 : X 55616679987 4063 9 := fin (sp 34905131040 f407 (sp 17452565520 t370 (sp 2181570690 f78 (sp 1090785345 t369 (zz (sm t366 (sm t367 (sm t368 ee))))))))
def t371 : X 477102108 3567 7 := tP 0x860c810b1962142d531539645451555661c6dc71d f94
def t372 : X 436314138 3567 6 := tP 0x460c810b18b20b3523d441749c5195db61b65b69c6dc71d f68
def t373 : X 443129856 3567 6 := tP 0x1962132d53563d341549c4dc5195595975db61969b71d f68
def t374 : X 238608398 3567 8 := tP 0x440ce11415a35a3963d74dc55a59c5d965d69c6dd f128
def f409 : X 511303710 3567 10 := xx (sm t371 (sm t372 (sm t373 (sm t374 ee))))
def f410 : X 55630049331 3998 11 := xx ee
def t375 : X 55630049280 3999 10 := tP 0x5909c0d811d3193903d941145c4985165585975dd61c65f6a26de72375f79f7e3 f409
def f411 : X 55630049331 3999 11 := fin (sp 63 f410 (zz (sm t375 ee)))
def t376 : X 54774202419 3935 8 := tP 0x20850c549451755765f6a36de72279f7e38a3 f385
def t377 : X 55629840384 3935 8 := tP 0x5909c0d811d4995165595975dc65f6a26de7237a3 f385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f412 : X 55629840435 3935 10 := xx (sm t376 (sm t54 (sm t377 ee)))
def f413 : X 55630049331 3931 11 := xx ee
def f414 : X 55630049331 3935 11 := fin (sp 258048 f413 (zz (sm f412 ee)))
def f415 : X 62277263418 2015 6 := xx ee
def f416 : X 61083746304 2015 5 := xx ee
def t378 : X 35442130944 2015 3 := tP 0x4957a1 f74
def t379 : X 35987128320 2015 3 := tP 0x5585dd7a1 f74
def t380 : X 52626194481 2015 6 := tP 0x610814b1962e249859a5dd75e822 f115
def t381 : X 37590282240 2015 5 := tP 0x31535645b49c4dd55c59c5de6dd75f7a17e2 f416
def t382 : X 54761041971 2015 6 := tP 0x330f7a1 f415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f417 : X 55630049331 2015 11 := xx (sm t378 (sm t379 (sm f357 (sm t380 (sm f367 (sm t381 (sm t382 ee)))))))
def t383 : X 35442130944 4063 3 := tP 0x3d74634975575de7a3 f7
def t384 : X 35987128320 4063 3 := tP 0x3dd4635585de61d7637a3 f7
def t385 : X 52626194481 4063 6 := tP 0x610814b1962e23173a24634975a25e36236a275e7a3 f29
def t386 : X 53448278016 4063 6 := tP 0x19721d2e331639c46249759d5e36236a371d75e f29
def t387 : X 54761041971 4063 6 := tP 0x20430910c510e16330f3543903d04154625155625de6a26e375f7e28a3 f284
def t388 : X 55630049331 3039 11 := tP 0x1805911d15c4115978a3 f417
abbrev Qah (k : ℕ) (s : St) : Bool := !Qb9 55630049331 3804762130 51825287201 0xfffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev QdM := Qdc 55630049331 0xfffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev QiY : List St := ((Qdf 0xfffffffffffffffffffffffffffffffffffffffff (Qca 55630049331 3804762130 [(18253611025,4),(18258067456,4),(35442130944,4),(35987128320,4),(52626194481,7),(53448278016,7),(53448278065,9),(54761041971,7),(55616679987,10),(55629840435,10)] (inpA 4063)) (fun l => QcE 55630049331 [1090785345,2181570690,17452565520,34905131040] l && QbC 0xfffffffffffffffffffffffffffffffffffffffff 585610922974906400 603924530450037223 11 l)).map (fun l => (⟨0, Nat.sub 603924530450037223 (sumC l), l⟩ : St)))
abbrev Qkv : List W := [⟨51, 0xfffff003801c006003801, 0xc0300c0300c0300c0300c031130018081113001, 0xff3fc0008004006000800, 0xc0300c0300c0300c03ff3fc1108004087110800, 1074008128, 0, 1074008128⟩, ⟨208896, 0x3ff000008006003001800600, 0x701c0701c0701c0701c0701cc005122306c00512, 0x3e3000000002001001000200, 0x701c0701c0701c073e30701c4003121307400312, 18014468319744065, 0, 18014468319744065⟩, ⟨13369344, 0xfffffffc00000007801c00e007801c0, 0x8020080200802008020080202000401820200040, 0xf7fdff7c00000005801800600580180, 0x802008020f7fdff7c20080205801801620580180, 285873023483905, 0, 285873023483905⟩, ⟨855638016, 0xfffff00000000000000006003801c0060038, 0x300c0300c0300c0300c0300c00602244440060224, 0xcff3f0000000000000000000180180000018, 0x300c0cff3f300c0300c0300c000021c458000021c, 4398063292481, 0, 4398063292481⟩, ⟨1090785281, 0x3ff0000000000003ff000008186043031818604, 0x18461184611846118461184612302659821230265, 0x39e00000000000039e000008084002010808400, 0x1879e18461184611879e18461a28461a810a28461, 0, 0, 0⟩, ⟨2181570562, 0xffc00003ff00000ffc00003ff446023090c446023, 0x1004010040100401004010044000022104400002, 0xfec00003fb00000fec00003fb0460210808046021, 0xfec04013fb01004fec04013fb0460212808046021, 69810262081, 0, 69810262081⟩, ⟨17452564496, 0x3ff00000ffc00201980c402201980, 0x621886218862188621886218804cd80444204cd80, 0x277000009dc002010008000201000, 0x621886218862277621889dd8824d400804024d400, 266240, 0, 266240⟩, ⟨34905128992, 0xffc00ffc0000000000001a005802c01a0058, 0x84a1284a1284a1284a1284a129830180298983018, 0x7b4007b40000000000000200400040020040, 0x84a127b6127b61284a1284a128230400058823040, 65, 0, 65⟩]
abbrev QfK : List St := [255].map (QfB 603924530450037223 Qkv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkt : QiY = QfK := by decide +kernel
abbrev n418_Y1 : List St := (QfK).flatMap (QdM 10)
def QjL : (n418_Y1.take 1).all (Qah 10) = true := by decide +kernel
abbrev n418_Y3 : List St := ((n418_Y1.drop 1).take 1).flatMap (QdM 9)
def QjJ : (n418_Y3.take 11).all (Qah 9) = true := by decide +kernel
def QjI : ((n418_Y3.drop 11).take 8).all (Qah 9) = true := by decide +kernel
def QjH : (n418_Y3.drop 19).all (Qah 9) = true := by decide +kernel
def QjK : ((n418_Y1.drop 1).take 1).all (Qah 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n418_Y3 (Qah 9) 11 QjJ (Qaa n418_Y3 (Qah 9) 11 8 QjI QjH))
def QjG : ((n418_Y1.drop 2).take 1).all (Qah 10) = true := by decide +kernel
def QjF : ((n418_Y1.drop 3).take 1).all (Qah 10) = true := by decide +kernel
def QjE : ((n418_Y1.drop 4).take 1).all (Qah 10) = true := by decide +kernel
def Qip : ((n418_Y1.drop 5).take 2).all (Qah 10) = true := by decide +kernel
def Qio : ((n418_Y1.drop 7).take 1).all (Qah 10) = true := by decide +kernel
def Qin : ((n418_Y1.drop 8).take 6).all (Qah 10) = true := by decide +kernel
def Qim : ((n418_Y1.drop 14).take 2).all (Qah 10) = true := by decide +kernel
abbrev n418_Y14 : List St := ((n418_Y1.drop 16).take 1).flatMap (QdM 9)
def Qik : (n418_Y14.take 12).all (Qah 9) = true := by decide +kernel
def Qij : ((n418_Y14.drop 12).take 8).all (Qah 9) = true := by decide +kernel
abbrev n418_Y17 : List St := ((n418_Y14.drop 20).take 1).flatMap (QdM 8)
def Qih : (n418_Y17.take 13).all (Qah 8) = true := by decide +kernel
def Qig : (n418_Y17.drop 13).all (Qah 8) = true := by decide +kernel
def Qii : ((n418_Y14.drop 20).take 1).all (Qah 9) = true := Qae _ _ _ _ _ 6 _ (by decide +kernel) (Qam n418_Y17 (Qah 8) 13 Qih Qig)
def Qif : ((n418_Y14.drop 21).take 4).all (Qah 9) = true := by decide +kernel
def Qie : (n418_Y14.drop 25).all (Qah 9) = true := by decide +kernel
def Qil : ((n418_Y1.drop 16).take 1).all (Qah 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n418_Y14 (Qah 9) 12 Qik (Qaa n418_Y14 (Qah 9) 12 8 Qij (Qaa n418_Y14 (Qah 9) 20 1 Qii (Qaa n418_Y14 (Qah 9) 21 4 Qif Qie))))
abbrev n418_Y22 : List St := ((n418_Y1.drop 17).take 1).flatMap (QdM 9)
def Qic : (n418_Y22.take 23).all (Qah 9) = true := by decide +kernel
def Qib : ((n418_Y22.drop 23).take 1).all (Qah 9) = true := by decide +kernel
def Qia : (n418_Y22.drop 24).all (Qah 9) = true := by decide +kernel
def Qid : ((n418_Y1.drop 17).take 1).all (Qah 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n418_Y22 (Qah 9) 23 Qic (Qaa n418_Y22 (Qah 9) 23 1 Qib Qia))
def Qh9 : ((n418_Y1.drop 18).take 1).all (Qah 10) = true := by decide +kernel
def Qh8 : ((n418_Y1.drop 19).take 2).all (Qah 10) = true := by decide +kernel
def Qh7 : ((n418_Y1.drop 21).take 1).all (Qah 10) = true := by decide +kernel
abbrev n418_Y29 : List St := ((n418_Y1.drop 22).take 1).flatMap (QdM 9)
def Qh5 : (n418_Y29.take 15).all (Qah 9) = true := by decide +kernel
def Qh4 : (n418_Y29.drop 15).all (Qah 9) = true := by decide +kernel
def Qh6 : ((n418_Y1.drop 22).take 1).all (Qah 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n418_Y29 (Qah 9) 15 Qh5 Qh4)
abbrev n418_Y32 : List St := ((n418_Y1.drop 23).take 1).flatMap (QdM 9)
def Qh2 : (n418_Y32.take 8).all (Qah 9) = true := by decide +kernel
def Qh1 : ((n418_Y32.drop 8).take 17).all (Qah 9) = true := by decide +kernel
def Qh0 : ((n418_Y32.drop 25).take 4).all (Qah 9) = true := by decide +kernel
def QhZ : (n418_Y32.drop 29).all (Qah 9) = true := by decide +kernel
def Qh3 : ((n418_Y1.drop 23).take 1).all (Qah 10) = true := Qae _ _ _ _ _ 7 _ (by decide +kernel) (Qam n418_Y32 (Qah 9) 8 Qh2 (Qaa n418_Y32 (Qah 9) 8 17 Qh1 (Qaa n418_Y32 (Qah 9) 25 4 Qh0 QhZ)))
def QhY : ((n418_Y1.drop 24).take 2).all (Qah 10) = true := by decide +kernel
def QhX : ((n418_Y1.drop 26).take 1).all (Qah 10) = true := by decide +kernel
def QhW : ((n418_Y1.drop 27).take 1).all (Qah 10) = true := by decide +kernel
def QhV : ((n418_Y1.drop 28).take 2).all (Qah 10) = true := by decide +kernel
def QhU : ((n418_Y1.drop 30).take 6).all (Qah 10) = true := by decide +kernel
def QhT : ((n418_Y1.drop 36).take 8).all (Qah 10) = true := by decide +kernel
def QhS : (n418_Y1.drop 44).all (Qah 10) = true := by decide +kernel
def QjM : (QfK).all (Qah 11) = true := Qae _ _ _ _ _ 8 _ (by decide +kernel) (Qam n418_Y1 (Qah 10) 1 QjL (Qaa n418_Y1 (Qah 10) 1 1 QjK (Qaa n418_Y1 (Qah 10) 2 1 QjG (Qaa n418_Y1 (Qah 10) 3 1 QjF (Qaa n418_Y1 (Qah 10) 4 1 QjE (Qaa n418_Y1 (Qah 10) 5 2 Qip (Qaa n418_Y1 (Qah 10) 7 1 Qio (Qaa n418_Y1 (Qah 10) 8 6 Qin (Qaa n418_Y1 (Qah 10) 14 2 Qim (Qaa n418_Y1 (Qah 10) 16 1 Qil (Qaa n418_Y1 (Qah 10) 17 1 Qid (Qaa n418_Y1 (Qah 10) 18 1 Qh9 (Qaa n418_Y1 (Qah 10) 19 2 Qh8 (Qaa n418_Y1 (Qah 10) 21 1 Qh7 (Qaa n418_Y1 (Qah 10) 22 1 Qh6 (Qaa n418_Y1 (Qah 10) 23 1 Qh3 (Qaa n418_Y1 (Qah 10) 24 2 QhY (Qaa n418_Y1 (Qah 10) 26 1 QhX (Qaa n418_Y1 (Qah 10) 27 1 QhW (Qaa n418_Y1 (Qah 10) 28 2 QhV (Qaa n418_Y1 (Qah 10) 30 6 QhU (Qaa n418_Y1 (Qah 10) 36 8 QhT QhS))))))))))))))))))))))
def QjN : (QiY).all (Qah 11) = true := Qcq Qkt QjM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qku : Qa4 55630049331 3804762130 51825287201 0xfffffffffffffffffffffffffffffffffffffffff 585610922974906400 603924530450037223 11 [(18253611025,4),(18258067456,4),(35442130944,4),(35987128320,4),(52626194481,7),(53448278016,7),(53448278065,9),(54761041971,7),(55616679987,10),(55629840435,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qks : E 55630049331 4063 11 [1090785345,2181570690,17452565520,34905131040] := Qa1 Qku (sm t366 (sm t8 (sm t383 (sm t384 (sm t385 (sm t386 (sm t55 (sm t387 (sm f408 (sm f62 ee)))))))))) (QbK QjN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f418 : X 55630049331 4063 11 := fin (sp 34905131040 f417 (sp 17452565520 t388 (sp 2181570690 f414 (sp 1090785345 f411 Qks))))
def f419 : X 528349120 3703 11 := xx ee
def t389 : X 494262080 3831 10 := tP 0x460980d210c21825228c30d39c3d649351b619 f409
def f420 : X 528349120 3831 11 := fin (sp 2181570690 f419 (zz (sm t389 ee)))
def f421 : X 64356331579 3487 12 := xx ee
def t390 : X 63265546298 3551 11 := tP 0x460c71081491d921f25328d31f35c3a23d645c4994db5215df61b65d6a36df7627e2 f420
def f422 : X 64356331579 3551 12 := fin (sp 1090785345 f421 (zz (sm t390 ee)))
def f423 : X 64356331579 4063 12 := fin (sp 8726282760 f422 (zz (sm f418 ee)))
def f424 : X 68719476735 4061 14 := xx ee
def f425 : X 520220703 3695 9 := xx ee
def t391 : X 453095451 3951 8 := tP 0xe0510d211435539041745549755765a69c71d f91
def f426 : X 520220703 3951 9 := fin (sp 4363141380 f425 (zz (sm t391 ee)))
def f427 : X 57797512565 3837 8 := xx ee
def t392 : X 1300 3837 3 := tP 0x8910b21524b297557 f31
def t393 : X 603982080 3837 3 := tP 0x20925d2da55a5dd f31
def t394 : X 5506389 3837 6 := tP 0xb09711819821629a2da49759d5dd61a69d f68
def t395 : X 630458688 3837 6 := tP 0x19d21749a f68
def t396 : X 22554084672 3837 6 := tP 0x18e20f2913a23de4604955165976a06e275e7a0822 f158
def t397 : X 39738149184 3837 6 := tP 0x18e20f2d13a33de4604955176a06e375e7a0823 f158
def t398 : X 22906406229 3837 9 := tP 0x460980d211e21228c31e35e39c3d642249e51c65e6dc7207a2822 f426
def t399 : X 40358906213 3837 9 := tP 0x180460980d211e14619221e2cc31d35d3923d742349d51d61a65e6dd720763823 f426
def t400 : X 56922213749 3837 9 := tP 0x308519521a29b2dc49d51755d69c6dd71d7a1823 f192
def t401 : X 57811406144 3837 9 := tP 0x9c0d811d15a19c21829d2da49551659761b69d6dc71d7a18228a3 f192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f428 : X 57811406197 3837 11 := xx (sm t392 (sm t393 (sm t394 (sm t395 (sm t396 (sm t397 (sm t398 (sm t399 (sm f404 (sm t400 (sm t401 (sm f427 ee))))))))))))
def f429 : X 59992968695 3709 12 := xx ee
def f430 : X 59992968695 3837 12 := fin (sp 2181570690 f429 (zz (sm f428 ee)))
def f431 : X 68719476735 3833 14 := xx ee
def f432 : X 68719476735 3325 14 := xx ee
def f433 : X 68719476735 3837 14 := fin (sp 258048 f431 (sp 8726282760 f432 (zz (sm f430 ee))))
def t402 : X 1005567739 4093 12 := tP 0x19e1df2612a22e3 f423
def f434 : X 68719476735 4093 14 := fin (sp 67645734912 f424 (sp 4363141380 f433 (zz (sm t402 ee))))
def t403 : X 698781696 2043 7 := tP 0x31e3e1463 f99
def t404 : X 9318435 2043 6 := tP 0x604814b1932cd31835a45d49e4e05e361e6a075e7a3 f115
def t405 : X 587345955 2043 6 := tP 0x604814b1992cd31a35e4606636a37637a3823 f115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f435 : X 732868651 2043 10 := xx (sm t403 (sm t404 (sm t183 (sm t405 ee))))
def t406 : X 7456512 3575 7 := tP 0x21225729839b3dd41e49e52155b5a35dd6de7a3 f99
def t407 : X 221564928 3575 6 := tP 0x3163973dc49751d55e5dc61a6a26e37227637a3 f367
def t408 : X 426086400 3575 6 := tP 0x3173dd41e49e5625975dd61c6e37637a38a3 f367
def t409 : X 494143296 3575 8 := tP 0x19621424b2922d555761c6dd f134
def f436 : X 494262080 3575 10 := xx (sm t406 (sm t407 (sm t408 (sm t409 ee))))
def f437 : X 654473664 1903 8 := xx ee
def f438 : X 654473664 2031 8 := fin (sp 2181570690 f437 (zz (sm f94 ee)))
def t410 : X 426086400 3063 7 := tP 0x18f20c2d031b39841b45c49b55859c69b71d f94
def t411 : X 5592384 3063 6 := tP 0x18c20924c28b2d231539741849851b55859d5dd61d6dd f243
def t412 : X 7456512 3063 6 := tP 0x18f20f28b2d53923d741849851b59d5dd6dd f243
def t413 : X 494143296 3063 8 := tP 0x1891c820928b31b35a39845c49b51a55859c65a69b71d f438
def f439 : X 494262080 3063 10 := xx (sm t410 (sm t411 (sm t412 (sm t413 ee))))
def t414 : X 6292992 4087 3 := tP 0x24f291455597 f7
def t415 : X 204472320 4087 3 := tP 0x3db45551b55a5db f7
def t416 : X 5370019840 4087 3 := tP 0x3de45249e51e5605de7a0 f7
def t417 : X 5506368 4087 4 := tP 0x18f21129545249751b59d5dd6dd f47
def t418 : X 477103872 4087 6 := tP 0x20c24f29131b45549c51c59761a71d f38
def t419 : X 31632656192 4023 10 := tP 0x1c05b0da15819c21b25a2983163553d44524a24e15165605a05de65a6a07227627a1821 f435
def t420 : X 31632656192 3831 10 := tP 0x460980d211e21825229e35e39c3d642249e4de51b5a161c65c7207a1822 f409
def t421 : X 31632656192 3575 10 := tP 0x31e3a03e1422 f436
def t422 : X 31632656192 3063 10 := tP 0x31e3a03e1422 f439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f440 : X 31632656192 4087 10 := fin (sp 17452565520 t422 (sp 8726282760 t421 (sp 4363141380 t420 (sp 1090785345 t419 (zz (sm t414 (sm t415 (sm t416 (sm t417 (sm t225 (sm t418 (sm t24 (sm t25 (sm t26 (sm t27 ee)))))))))))))))
def t423 : X 53435433009 3039 7 := tP 0x1811d15c8a3 f357
def t424 : X 27269529600 3039 6 := tP 0x49555759b5e16216dd72175e8638a3 f367
def t425 : X 60144222264 3039 6 := tP 0xd211815c49555d59761d7a18a3 f367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f441 : X 62174527545 3039 10 := xx (sm t423 (sm t424 (sm t425 ee)))
def f442 : X 1005563963 2939 11 := xx ee
def t426 : X 971477049 3067 10 := tP 0x31e3e1422463 f441
def f443 : X 1005563963 3067 11 := fin (sp 2181570690 f442 (zz (sm t426 ee)))
def t427 : X 732868651 4091 10 := tP 0x60480c914a19d21b2592983143563da45c49c4de51a55659a5e06616a171d7627a0821 f440
def f444 : X 1005563963 4091 11 := fin (sp 17452565520 f443 (zz (sm t427 ee)))
def t428 : X 5591061 3835 6 := tP 0x608810b19620b2d031839a41d49e5205a361e6a375e7a0 f115
def t429 : X 119304192 3835 6 := tP 0x1932192cd31335939949d4de52061d66369d75e7a0 f115
def f445 : X 391999511 3835 9 := xx (sm t428 (sm t429 ee))
def t430 : X 14180155392 3807 6 := tP 0x49551655759b5e162169c6dd72175e8228638a3 f367
def t431 : X 30072111132 3807 6 := tP 0x860c810b19620b2e251855a59d61a6a27617a28218628a3 f115
def f446 : X 31632654365 3807 9 := xx (sm t430 (sm t431 ee))
def t432 : X 425985600 3055 6 := tP 0x18920928b49a55d59e61d6e072375e7a0 f115
def t433 : X 469763868 3055 6 := tP 0x860cb11818925d29e2de61e69d6e072375e7a0 f115
def t434 : X 357827925 3055 7 := tP 0x180830da10515c18c20f29149851555a5975dc69b71d f140
def t435 : X 31625054045 3055 9 := tP 0x460980c611e18c20d24e29031e35039c42249e4dc51b5a16626de7207a0 f445
def t436 : X 31632654365 3055 9 := tP 0x980d211e51b5a1720 f446
def t437 : X 31632656192 3055 9 := tP 0x460d211e15821225e2983583d642245c4984de5165a15db62269c6de71e79f7e28238a3 f202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f447 : X 31632656221 3055 11 := xx (sm t432 (sm t433 (sm t434 (sm t435 (sm t436 (sm t437 ee))))))
def f448 : X 1073737791 1787 12 := xx ee
def t438 : X 528347167 3835 11 := tP 0x460980d210c21925328d3193533933de4204e151b59e6627217a2821862 f447
def f449 : X 1073737791 3835 12 := fin (sp 34905131040 f448 (zz (sm t438 ee)))
def f450 : X 1073737791 4091 12 := fin (sp 4363141380 f449 (zz (sm f444 ee)))
def f451 : X 68719476735 4089 14 := xx ee
def f452 : X 68719476735 4059 14 := xx ee
def f453 : X 68719476735 4091 14 := fin (sp 4032 f451 (sp 67645734912 f452 (zz (sm f450 ee))))
def f454 : X 1056440382 1903 9 := xx ee
def t439 : X 3728270 3581 8 := tP 0x480ce1141d421625935a39b3dc4d451655a69b6dc f385
def t440 : X 238609294 3565 9 := tP 0x480ce11415a1d421a25635739c3dd4d451a55759a5d965a69c6dd f454
def f455 : X 238609294 3581 9 := fin (sp 1056964608 t440 (zz (sm t439 ee)))
def t441 : X 6923904 3959 6 := tP 0x18f1cf20928b2d53523d44174d855a59d5d8 f68
def t442 : X 187478016 3959 6 := tP 0x18c24f2cd34f4d765d f243
def t443 : X 238608384 3959 6 := tP 0x18f21b2d534f39b3d54954d551955761b65b6dd f68
def t444 : X 443129856 3959 6 := tP 0x18f21b2d534f3db41549b4db5195595975db61969c6dc71d f68
def t445 : X 528222144 3959 9 := tP 0x460980d221925329835839c3d651b59861c f455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f456 : X 528349120 3959 11 := xx (sm t158 (sm t441 (sm t442 (sm t443 (sm t444 (sm t445 (sm f168 ee)))))))
def t446 : X 494262080 4087 10 := tP 0x31e3a03e1422 f440
def f457 : X 528349120 4087 11 := fin (sp 2181570690 f456 (zz (sm t446 ee)))
def f458 : X 33814345664 4055 12 := xx ee
def f459 : X 33814345664 4087 12 := fin (sp 67645734912 f458 (zz (sm f457 ee)))
def f460 : X 749734656 2039 7 := xx ee
def t447 : X 954204216 2039 6 := tP 0xce10f15151b55c59b5dd69c f158
def t448 : X 954207800 2039 8 := tP 0xcc10e14f2512922d43113913db45551555c5985d861c69b6dd71d f91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f461 : X 1022365500 2039 10 := xx (sm f460 (sm t447 (sm f59 (sm t448 ee))))
def f462 : X 1056444350 1911 11 := xx ee
def f463 : X 1056444350 2039 11 := fin (sp 2181570690 f462 (zz (sm f461 ee)))
def f464 : X 1073483775 1975 12 := xx ee
def f465 : X 1073483775 2039 12 := fin (sp 1090785345 f464 (zz (sm f463 ee)))
def f466 : X 68719476735 2035 14 := xx ee
def f467 : X 68719476735 2007 14 := xx ee
def f468 : X 68719476735 2039 14 := fin (sp 258048 f466 (sp 67645734912 f467 (zz (sm f465 ee))))
def f469 : X 68719476735 4087 14 := fin (sp 63 f401 (sp 34905131040 f468 (zz (sm f459 ee))))
def f470 : X 31632654365 4079 8 := xx ee
def f471 : X 32220119070 4063 7 := xx ee
def f472 : X 528347167 2799 10 := xx ee
def f473 : X 528347167 3823 10 := fin (sp 17452565520 f472 (zz (sm f181 ee)))
def f474 : X 520220703 2799 9 := xx ee
def t449 : X 453095451 3055 8 := tP 0x50550c510c1583163573dd42155859d5db6226636e27227638638a3 f104
def f475 : X 520220703 3055 9 := fin (sp 4363141380 f474 (zz (sm t449 ee)))
def f476 : X 528347167 3047 10 := xx ee
def f477 : X 528347167 3055 10 := fin (sp 16515072 f476 (zz (sm f475 ee)))
def t450 : X 453095451 4079 7 := tP 0xe0520d31143143533d24154954d561c65b69c f179
def t451 : X 511180830 4079 7 := tP 0x65f6a06e1722 f471
def t452 : X 494260253 4079 8 := tP 0x31e3a03e1422 f470
def f478 : X 528347167 4079 10 := fin (sp 17452565520 f477 (sp 4363141380 f473 (zz (sm t11 (sm f179 (sm t450 (sm t451 (sm t452 ee))))))))
def f479 : X 49085156205 4078 10 := xx ee
def f480 : X 49085156205 4079 10 := fin (sp 63 f479 (zz (sm f253 ee)))
def f481 : X 971477049 2030 9 := xx ee
def t453 : X 971476992 2031 8 := tP 0x39051669c f91
def f482 : X 971477049 2031 9 := fin (sp 63 f481 (zz (sm t453 ee)))
def f483 : X 971477049 2047 9 := fin (sp 1056964608 f482 (zz (sm t189 (sm t176 (sm f38 (sm t177 ee))))))
def f484 : X 49085153325 3822 9 := xx ee
def f485 : X 49085153325 3823 9 := fin (sp 63 f484 (zz (sm t228 ee)))
def f486 : X 66537652285 2799 10 := xx ee
def f487 : X 66537652285 3823 10 := fin (sp 17452565520 f486 (zz (sm f485 ee)))
def t454 : X 62174527545 4079 9 := tP 0xd211e15831e3d642245c5a15db723 f483
def f488 : X 66537652285 4079 10 := fin (sp 4363141380 f487 (zz (sm t454 ee)))
def f489 : X 49085340480 4075 10 := xx ee
def f490 : X 49085340480 4079 10 := fin (sp 258048 f489 (zz (sm f253 ee)))
def f491 : X 57811406197 4071 10 := xx ee
def t455 : X 57797512565 4079 9 := tP 0xa0a215c21e2d831e3a042245a6a3 f366
def f492 : X 57811406197 4079 10 := fin (sp 16515072 f491 (zz (sm t455 ee)))
def f493 : X 62174761017 4075 10 := xx ee
def f494 : X 62174761017 4079 10 := fin (sp 258048 f493 (zz (sm t454 ee)))
def t456 : X 44711280640 3551 4 := tP 0x21d2e351b5e161d69d6e375e7a3 f58
def t457 : X 44722028544 3551 6 := tP 0x19721d2e349551b5575e16216a16dd75e7a3863 f68
def t458 : X 45108338688 3551 6 := tP 0x1972132d53573d34554a34e351f55f5e161f6a1763 f68
def f495 : X 46903767040 3551 9 := xx (sm t456 (sm t457 (sm t458 ee)))
def t459 : X 44711280640 4063 4 := tP 0x3dd4635585de61d7617a3 f47
def t460 : X 45108166656 4063 4 := tP 0x3d74634d75e16e175f7e3 f47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f496 : X 46903767040 4063 9 := fin (sp 34905131040 f235 (sp 8726282760 f495 (sp 2181570690 f224 (zz (sm t383 (sm t367 (sm t459 (sm t460 (sm t213 ee)))))))))
def f497 : X 68719476735 4078 14 := xx ee
def f498 : X 68719476735 4077 14 := xx ee
def f499 : X 68719476735 4075 14 := xx ee
def f500 : X 68719476735 4071 14 := xx ee
def f501 : X 68719476735 4047 14 := xx ee
def f502 : X 937393600 3759 11 := xx ee
def t461 : X 869219520 4015 10 := tP 0x100560ca15c1901d62dc3523d04584984d755c59c5dd65d6dc f435
def f503 : X 937393600 4015 11 := fin (sp 4363141380 f502 (zz (sm t461 ee)))
def f504 : X 1073741760 3503 12 := xx ee
def f505 : X 1073741760 4015 12 := fin (sp 8726282760 f504 (zz (sm f503 ee)))
def f506 : X 68719476735 4014 14 := xx ee
def f507 : X 68719476735 3983 14 := xx ee
def f508 : X 68719476735 4015 14 := fin (sp 63 f506 (sp 67645734912 f507 (zz (sm f505 ee))))
def f509 : X 68702703615 3439 12 := xx ee
def f510 : X 68702703615 3951 12 := fin (sp 8726282760 f509 (zz (sm f396 ee)))
def f511 : X 68719476735 3947 14 := xx ee
def f512 : X 68719476735 3943 14 := xx ee
def f513 : X 68719476735 3951 14 := fin (sp 258048 f511 (sp 16515072 f512 (zz (sm f510 ee))))
def f514 : X 766958445 3822 10 := xx ee
def t462 : X 766958400 3823 9 := tP 0x31e3a03e1463 f252
def f515 : X 766958445 3823 10 := fin (sp 63 f514 (zz (sm t462 ee)))
def f516 : X 66537656128 3311 10 := xx ee
def t463 : X 57811406144 3823 9 := tP 0x2205609c0ca1a221629c2dc31e3523983e24a34d751d55c59e5e362065d6de7207627a3 f181
def f517 : X 66537656128 3823 10 := fin (sp 8726282760 f516 (zz (sm t463 ee)))
def t464 : X 872418612 3823 7 := tP 0x508521829e2e26226a371e7627a2 f357
def t465 : X 494143325 3823 9 := tP 0x460980d210618c20d24e28f34f39c3d64dc51b59c65c f181
def t466 : X 49085156205 3823 10 := tP 0x31e3a03e1463 f515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f518 : X 66537656189 3823 12 := xx (sm t464 (sm t465 (sm t466 (sm f487 (sm f517 ee)))))
def f519 : X 68719476735 3819 14 := xx ee
def f520 : X 68719476735 3695 14 := xx ee
def f521 : X 68719476735 3823 14 := fin (sp 258048 f519 (sp 2181570690 f520 (zz (sm f518 ee))))
def f522 : X 1056694334 1519 11 := xx ee
def f523 : X 1056694334 3567 11 := fin (sp 34905131040 f522 (zz (sm f409 ee)))
def f524 : X 1073737791 3503 12 := xx ee
def f525 : X 1073737791 3567 12 := fin (sp 1090785345 f524 (zz (sm f523 ee)))
def f526 : X 68719476735 3565 14 := xx ee
def f527 : X 68719476735 3535 14 := xx ee
def f528 : X 68719476735 3567 14 := fin (sp 4032 f526 (sp 67645734912 f527 (zz (sm f525 ee))))
def f529 : X 528349151 2927 12 := xx ee
def t467 : X 494262109 3055 11 := tP 0x31e3a03e1422 f447
def f530 : X 528349151 3055 12 := fin (sp 2181570690 f529 (zz (sm t467 ee)))
def f531 : X 68719476735 3023 14 := xx ee
def f532 : X 68719476735 1007 14 := xx ee
def f533 : X 68719476735 3055 14 := fin (sp 67645734912 f531 (sp 34905131040 f532 (zz (sm f530 ee))))
def f534 : X 755161920 1519 8 := xx ee
def f535 : X 755161920 2031 8 := fin (sp 8726282760 f534 (zz (sm f94 ee)))
def t468 : X 749734656 2031 7 := tP 0x20951b55a5dd f460
def f536 : X 766958400 2031 10 := xx (sm t468 (sm t220 (sm f96 (sm f535 ee))))
def f537 : X 66537656128 1007 11 := xx ee
def t469 : X 49085156160 2031 10 := tP 0x31e3a03e1463 f536
def f538 : X 66537656128 2031 11 := fin (sp 17452565520 f537 (zz (sm t469 ee)))
def f539 : X 66537656189 2030 12 := xx ee
def f540 : X 66537656189 2031 12 := fin (sp 63 f539 (zz (sm f538 ee)))
def f541 : X 68719476735 2027 14 := xx ee
def f542 : X 68719476735 1903 14 := xx ee
def f543 : X 68719476735 2031 14 := fin (sp 258048 f541 (sp 2181570690 f542 (zz (sm f540 ee))))
def t470 : X 889412981 4079 9 := tP 0xa09015c20c2d845a f366
def t471 : X 46903767040 4079 9 := tP 0x3173553d34526236616df75e f496
def t472 : X 766958445 4079 10 := tP 0x31e3a03e1463 f480
def t473 : X 1039650877 4079 10 := tP 0x31e3a03e1422463 f488
def t474 : X 62174531193 4079 10 := tP 0x18c24f2902d1 f494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f544 : X 68719476735 4079 14 := fin (sp 34905131040 f543 (sp 17452565520 f533 (sp 8726282760 f528 (sp 4363141380 f521 (sp 2181570690 f513 (sp 1090785345 f508 (sp 67645734912 f501 (sp 16515072 f500 (sp 258048 f499 (sp 4032 f498 (sp 63 f497 (zz (sm t470 (sm t471 (sm f478 (sm t472 (sm t92 (sm t473 (sm f306 (sm f480 (sm f490 (sm f56 (sm f492 (sm t474 ee))))))))))))))))))))))))
def f545 : X 63265308730 1887 9 := xx ee
def f546 : X 63265308730 2015 9 := fin (sp 2181570690 f545 (zz (sm f104 ee)))
def f547 : X 63265546298 2011 10 := xx ee
def f548 : X 63265546298 2015 10 := fin (sp 258048 f547 (zz (sm f546 ee)))
def f549 : X 630607909 2046 6 := xx ee
def t475 : X 7633661952 3807 4 := tP 0x4c0cd14e3583983d945a7a17e1823 f15
def t476 : X 31625052189 3807 6 := tP 0x209a0c510c16039c4624a051b5e161a6dc72275e7a0822 f549
def t477 : X 32212377630 3807 6 := tP 0x85391823 f415
def f550 : X 33806217247 3807 9 := xx (sm t475 (sm t476 (sm t477 ee)))
def f551 : X 33806219231 3805 10 := xx ee
def f552 : X 33806219231 3807 10 := fin (sp 4032 f551 (zz (sm f550 ee)))
def f553 : X 63265546240 2015 8 := xx (sm f74 ee)
def f554 : X 664694823 2046 8 := xx ee
def t478 : X 22554083349 3807 6 := tP 0x608810b19620b2e249851a59d69d75e8228a3 f115
def t479 : X 24702092759 3807 9 := tP 0x30851951d721929b49c51d55c5dd65d6dc7a1823 f546
def t480 : X 24696157655 3807 8 := tP 0x308518f1d121929b31c39d3dc45d65d6dc7a1823 f16
def t481 : X 24702186944 3807 8 := tP 0x18f1d121529731939b3d945b49c51d55c5dd65b71d7a1823 f553
def t482 : X 31625054045 3807 8 := tP 0x204809a0c810516018c20d24e29132035139c4624a24dc51b5e161a6606e275e7a2821 f554
def t483 : X 32220243840 3807 8 := tP 0x1d121725929b39c45c51d5dd65c6dc823 f553
def t484 : X 32220243870 3807 10 := tP 0x851d121725929b39c45c51d5dd65c6dc823 f548
abbrev Qaf (k : ℕ) (s : St) : Bool := !Qb9 33814345695 11984737234 21829608461 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev QcT := Qdc 33814345695 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820
abbrev QiX : List St := ((Qdf 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qca 33814345695 11984737234 [(14180155392,7),(22554083349,7),(30072111132,7),(24702092759,10),(31632654365,10),(24696157655,9),(24702186944,9),(31625054045,9),(32220243840,9),(32220243870,11),(33806217247,10),(33806219231,11)] (inpA 3807)) (fun l => QcE 33814345695 [] l && QbC 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8a38a49249238e69a6 13 l)).map (fun l => (⟨0, Nat.sub 0x8a38a49249238e69a6 (sumC l), l⟩ : St)))
abbrev Qkr : List W := [⟨31, 0xfffffff00002aa000000555, 0x1c007001c007001c007001c007001c007001c007001c007001c007302082200048005d, 0xffe3ff80000288000000500, 0x1c007001c007001c007001c007001c007001c007001c007ffe3ff83020a88000480508, 281543696187393, 0, 281543696187393⟩, ⟨1984, 0xffffffffffffff00000000aaa800001555000, 0x2000800200080020008002000800200080020008002000800200080808080000041200, 0xffdfff7ffdfff7000000002a2800001514000, 0x200080020008002000800200080020008ffdfff7ffdfff7002000802a2880001514200, 0x1000000001001041, 0, 0x1000000001001041⟩, ⟨126976, 0xfffffff000000000000000000000a000000554000000, 0x1c007001c007001c007001c007001c007001c007001c007001c00708080419534018100, 0xfe3ff8f0000000000000000000002000000040000000, 0x1c007001c007001c007001c0070fe3ff8f01c007001c007001c00702080419060018100, 4398063554625, 0, 4398063554625⟩, ⟨8126464, 0x3ffffffffff00000000000000000000000000000005555000002aaa, 0x60018006001800600180060018006001800600180060018006001800103044203000822, 0x3e7ff9ffe7f00000000000000000000000000000004511000002288, 0x60018006001800603e7ff9ffe7f06001800600180060018006001800106511203002288, 0x41000040040000000, 0, 0x41000040040000000⟩, ⟨520093696, 0x3ffffffc000000000000000000000000000000000000000550000000aa8000, 0x3800e003800e003800e003800e003800e003800e003800e003800e004450200040b26080, 0x31ffc7fc000000000000000000000000000000000000000100000000088000, 0x3800e0038031ffc7fce003800e003800e003800e003800e003800e00410020004018e080, 18295943279677504, 0, 18295943279677504⟩, ⟨1090785345, 0xfffc000000000000000000003fff00000000003fff0000000f00280005e005000, 0xa042810a042810a042810a042810a042810a042810a042810a042817012800042204833, 0xf5f8000000000000000000003d7e00000000003d7e0000000800000001c001000, 0xa04281f5f82810a042810a042810a07d7e0a042810a07d7e0a04281801000001c201833, 18295873486196736, 0, 18295873486196736⟩, ⟨2181570690, 0x3fff0000000fffc0000003fff00000000000000fffc0000003fff005800f0a0038007, 0x4001000400100040010004001000400100040010004001000400100000009124018000, 0x3fef0000000ffbc0000003fef00000000000000ffbc0000003fef0058006080020007, 0x43fef0040010ffbc0100043fef00400100040010ffbc0100043fef0058006184020007, 4398063292481, 0, 4398063292481⟩, ⟨8726282760, 0xfffc0000003fff00000000000000fffc000fffc000000000000000000d00000f01e80000, 0x41010404101040410104041010404101040410104041010404101040101044201480044, 0xfbec0000003efb00000000000000fbec000fbec000000000000000000c00000d00a00000, 0xfbec1040413efb04101040410104fbec104fbec104041010404101040c01044d00a00044, 69793480768, 0, 69793480768⟩, ⟨17452565520, 0x3fff0000000000000000000000000000fffc00000056a0000002f50, 0xa122848a122848a122848a122848a122848a122848a122848a122848084c680c90843700, 0x17b700000000000000000000000000005edc0000001020000000850, 0xa122848a122848a1217b7a122848a122848a122848a1228485ede8480849020c90841850, 1, 0, 1⟩]
abbrev QfJ : List St := [511].map (QfB 0x8a38a49249238e69a6 Qkr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkp : QiX = QfJ := by decide +kernel
abbrev n555_Y1 : List St := (QfJ).flatMap (QcT 12)
abbrev n555_Y2 : List St := (n555_Y1.take 1).flatMap (QcT 11)
def QjA : (n555_Y2.take 5).all (Qaf 11) = true := by decide +kernel
def Qjz : (n555_Y2.drop 5).all (Qaf 11) = true := by decide +kernel
def QjB : (n555_Y1.take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y2 (Qaf 11) 5 QjA Qjz)
abbrev n555_Y5 : List St := ((n555_Y1.drop 1).take 1).flatMap (QcT 11)
def Qjx : (n555_Y5.take 4).all (Qaf 11) = true := by decide +kernel
def Qjw : (n555_Y5.drop 4).all (Qaf 11) = true := by decide +kernel
def Qjy : ((n555_Y1.drop 1).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y5 (Qaf 11) 4 Qjx Qjw)
abbrev n555_Y8 : List St := ((n555_Y1.drop 2).take 1).flatMap (QcT 11)
def Qju : (n555_Y8.take 4).all (Qaf 11) = true := by decide +kernel
def QhR : ((n555_Y8.drop 4).take 3).all (Qaf 11) = true := by decide +kernel
def QhQ : (n555_Y8.drop 7).all (Qaf 11) = true := by decide +kernel
def Qjv : ((n555_Y1.drop 2).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y8 (Qaf 11) 4 Qju (Qaa n555_Y8 (Qaf 11) 4 3 QhR QhQ))
abbrev n555_Y12 : List St := ((n555_Y1.drop 3).take 1).flatMap (QcT 11)
def QhO : (n555_Y12.take 4).all (Qaf 11) = true := by decide +kernel
def QhN : ((n555_Y12.drop 4).take 1).all (Qaf 11) = true := by decide +kernel
def QhM : ((n555_Y12.drop 5).take 1).all (Qaf 11) = true := by decide +kernel
def QhL : ((n555_Y12.drop 6).take 1).all (Qaf 11) = true := by decide +kernel
def QhK : ((n555_Y12.drop 7).take 3).all (Qaf 11) = true := by decide +kernel
def QhJ : ((n555_Y12.drop 10).take 1).all (Qaf 11) = true := by decide +kernel
def QhI : ((n555_Y12.drop 11).take 1).all (Qaf 11) = true := by decide +kernel
def QhH : ((n555_Y12.drop 12).take 2).all (Qaf 11) = true := by decide +kernel
def QhG : (n555_Y12.drop 14).all (Qaf 11) = true := by decide +kernel
def QhP : ((n555_Y1.drop 3).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y12 (Qaf 11) 4 QhO (Qaa n555_Y12 (Qaf 11) 4 1 QhN (Qaa n555_Y12 (Qaf 11) 5 1 QhM (Qaa n555_Y12 (Qaf 11) 6 1 QhL (Qaa n555_Y12 (Qaf 11) 7 3 QhK (Qaa n555_Y12 (Qaf 11) 10 1 QhJ (Qaa n555_Y12 (Qaf 11) 11 1 QhI (Qaa n555_Y12 (Qaf 11) 12 2 QhH QhG))))))))
def QhF : ((n555_Y1.drop 4).take 1).all (Qaf 12) = true := by decide +kernel
def QhE : ((n555_Y1.drop 5).take 1).all (Qaf 12) = true := by decide +kernel
def QhD : ((n555_Y1.drop 6).take 1).all (Qaf 12) = true := by decide +kernel
def QhC : ((n555_Y1.drop 7).take 1).all (Qaf 12) = true := by decide +kernel
def QhB : ((n555_Y1.drop 8).take 1).all (Qaf 12) = true := by decide +kernel
abbrev n555_Y27 : List St := ((n555_Y1.drop 9).take 1).flatMap (QcT 11)
def Qhz : (n555_Y27.take 2).all (Qaf 11) = true := by decide +kernel
def Qhy : ((n555_Y27.drop 2).take 2).all (Qaf 11) = true := by decide +kernel
def Qhx : ((n555_Y27.drop 4).take 5).all (Qaf 11) = true := by decide +kernel
def Qhw : ((n555_Y27.drop 9).take 5).all (Qaf 11) = true := by decide +kernel
def Qhv : (n555_Y27.drop 14).all (Qaf 11) = true := by decide +kernel
def QhA : ((n555_Y1.drop 9).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y27 (Qaf 11) 2 Qhz (Qaa n555_Y27 (Qaf 11) 2 2 Qhy (Qaa n555_Y27 (Qaf 11) 4 5 Qhx (Qaa n555_Y27 (Qaf 11) 9 5 Qhw Qhv))))
def Qhu : ((n555_Y1.drop 10).take 1).all (Qaf 12) = true := by decide +kernel
abbrev n555_Y34 : List St := ((n555_Y1.drop 11).take 1).flatMap (QcT 11)
def Qhs : (n555_Y34.take 5).all (Qaf 11) = true := by decide +kernel
def Qhr : ((n555_Y34.drop 5).take 8).all (Qaf 11) = true := by decide +kernel
def Qhq : (n555_Y34.drop 13).all (Qaf 11) = true := by decide +kernel
def Qht : ((n555_Y1.drop 11).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y34 (Qaf 11) 5 Qhs (Qaa n555_Y34 (Qaf 11) 5 8 Qhr Qhq))
def Qhp : ((n555_Y1.drop 12).take 1).all (Qaf 12) = true := by decide +kernel
def Qho : ((n555_Y1.drop 13).take 1).all (Qaf 12) = true := by decide +kernel
def Qhn : ((n555_Y1.drop 14).take 2).all (Qaf 12) = true := by decide +kernel
abbrev n555_Y41 : List St := ((n555_Y1.drop 16).take 1).flatMap (QcT 11)
def Qhl : (n555_Y41.take 6).all (Qaf 11) = true := by decide +kernel
def Qhk : (n555_Y41.drop 6).all (Qaf 11) = true := by decide +kernel
def Qhm : ((n555_Y1.drop 16).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y41 (Qaf 11) 6 Qhl Qhk)
abbrev n555_Y44 : List St := ((n555_Y1.drop 17).take 1).flatMap (QcT 11)
def Qhi : (n555_Y44.take 2).all (Qaf 11) = true := by decide +kernel
def Qhh : ((n555_Y44.drop 2).take 7).all (Qaf 11) = true := by decide +kernel
def Qhg : (n555_Y44.drop 9).all (Qaf 11) = true := by decide +kernel
def Qhj : ((n555_Y1.drop 17).take 1).all (Qaf 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n555_Y44 (Qaf 11) 2 Qhi (Qaa n555_Y44 (Qaf 11) 2 7 Qhh Qhg))
def Qhf : ((n555_Y1.drop 18).take 1).all (Qaf 12) = true := by decide +kernel
def Qhe : ((n555_Y1.drop 19).take 3).all (Qaf 12) = true := by decide +kernel
def Qhd : ((n555_Y1.drop 22).take 2).all (Qaf 12) = true := by decide +kernel
def Qhc : (n555_Y1.drop 24).all (Qaf 12) = true := by decide +kernel
def QjC : (QfJ).all (Qaf 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n555_Y1 (Qaf 12) 1 QjB (Qaa n555_Y1 (Qaf 12) 1 1 Qjy (Qaa n555_Y1 (Qaf 12) 2 1 Qjv (Qaa n555_Y1 (Qaf 12) 3 1 QhP (Qaa n555_Y1 (Qaf 12) 4 1 QhF (Qaa n555_Y1 (Qaf 12) 5 1 QhE (Qaa n555_Y1 (Qaf 12) 6 1 QhD (Qaa n555_Y1 (Qaf 12) 7 1 QhC (Qaa n555_Y1 (Qaf 12) 8 1 QhB (Qaa n555_Y1 (Qaf 12) 9 1 QhA (Qaa n555_Y1 (Qaf 12) 10 1 Qhu (Qaa n555_Y1 (Qaf 12) 11 1 Qht (Qaa n555_Y1 (Qaf 12) 12 1 Qhp (Qaa n555_Y1 (Qaf 12) 13 1 Qho (Qaa n555_Y1 (Qaf 12) 14 2 Qhn (Qaa n555_Y1 (Qaf 12) 16 1 Qhm (Qaa n555_Y1 (Qaf 12) 17 1 Qhj (Qaa n555_Y1 (Qaf 12) 18 1 Qhf (Qaa n555_Y1 (Qaf 12) 19 3 Qhe (Qaa n555_Y1 (Qaf 12) 22 2 Qhd Qhc))))))))))))))))))))
def QjD : (QiX).all (Qaf 13) = true := Qcq Qkp QjC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkq : Qa4 33814345695 11984737234 21829608461 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8a38a49249238e69a6 13 [(14180155392,7),(22554083349,7),(30072111132,7),(24702092759,10),(31632654365,10),(24696157655,9),(24702186944,9),(31625054045,9),(32220243840,9),(32220243870,11),(33806217247,10),(33806219231,11)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qko : E 33814345695 3807 13 [] := Qa1 Qkq (sm t430 (sm t478 (sm t431 (sm t479 (sm f446 (sm t480 (sm t481 (sm t482 (sm t483 (sm t484 (sm f550 (sm f552 ee)))))))))))) (QbK QjD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f555 : X 33814345695 3807 13 := fin Qko
def f556 : X 68719476735 1759 14 := xx ee
def f557 : X 68719476735 3807 14 := fin (sp 34905131040 f556 (zz (sm f555 ee)))
def f558 : X 68719476735 4063 14 := fin (sp 4032 f424 (sp 4363141380 f557 (zz (sm f423 ee))))
def f559 : X 1056694334 1535 11 := xx ee
def t485 : X 511303710 3583 10 := tP 0x460880c910a21925328d3523983de4204934e151b59e6196627227a1822 f440
def f560 : X 1056694334 3583 11 := fin (sp 34905131040 f559 (zz (sm t485 ee)))
def f561 : X 1073741760 3519 12 := xx ee
def t486 : X 937393600 4031 11 := tP 0x5909c0d811d15a1991dc21829d2da30f39041149551659761b65c69d6dc71d f560
def f562 : X 1073741760 4031 12 := fin (sp 8726282760 f561 (zz (sm t486 ee)))
def f563 : X 68702703615 3902 12 := xx ee
def f564 : X 68702703615 4030 12 := fin (sp 2181570690 f563 (zz (sm f370 ee)))
def f565 : X 68719476735 4026 14 := xx ee
def f566 : X 68719476735 4022 14 := xx ee
def f567 : X 68719476735 4030 14 := fin (sp 258048 f565 (sp 16515072 f566 (zz (sm f564 ee))))
def f568 : X 64356331579 3999 12 := fin (sp 8726282760 f421 (zz (sm f411 ee)))
def f569 : X 68719476735 3997 14 := xx ee
def f570 : X 68719476735 3743 14 := xx ee
def f571 : X 68719476735 3999 14 := fin (sp 4032 f569 (sp 4363141380 f570 (zz (sm f568 ee))))
def f572 : X 68719476735 4031 14 := fin (sp 63 f567 (sp 67645734912 f571 (zz (sm f562 ee))))
def t487 : X 50344128 3965 4 := tP 0x1881cb20c2cd31435761a65d f58
def t488 : X 6923904 3965 6 := tP 0x1ce25129435739041a4574db51659d5db69d f158
def f573 : X 460175040 3965 9 := xx (sm t487 (sm t488 ee))
def f574 : X 988520506 1903 9 := xx ee
def t489 : X 954433592 2031 8 := tP 0xcc10e15230e3903d641445c4945165985db69c f91
def f575 : X 988520506 2031 9 := fin (sp 2181570690 f574 (zz (sm t489 ee)))
def t490 : X 2662400 3967 3 := tP 0x3514d7 f7
def t491 : X 187478016 3967 6 := tP 0x3514d765d f38
def t492 : X 460175040 3963 9 := tP 0x19321925928b2cd31639c3dc4114954d951b55b5975dc61b69b71d f211
def t493 : X 460175040 3951 9 := tP 0x460d210c1581d224c2983113583d645c4974dc5db61d65b6dc71d f575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f576 : X 460175040 3967 9 := fin (sp 1056964608 t493 (sp 258048 t492 (sp 4032 f573 (zz (sm t490 (sm t162 (sm t491 ee)))))))
def f577 : X 1005567680 1919 10 := xx ee
def f578 : X 1005567680 3967 10 := fin (sp 34905131040 f577 (zz (sm f576 ee)))
def f579 : X 221512525 4093 6 := xx ee
def f580 : X 922750455 3901 9 := xx ee
def f581 : X 922750455 3965 9 := fin (sp 1090785345 f580 (zz (sm t358 ee)))
def f582 : X 59978550775 3933 10 := xx ee
def f583 : X 59978550775 3965 10 := fin (sp 67645734912 f582 (zz (sm f581 ee)))
def t494 : X 59978547255 3935 9 := tP 0x804a08511d16321d29c2e251c5995df62265c69d72275e7a2823 f393
def f584 : X 59978550775 3935 10 := fin (sp 4032 f582 (zz (sm t494 ee)))
def t495 : X 55616471091 3967 7 := tP 0x20851d921d29c2d861965f6a372275e7e2 f73
def t496 : X 24696063447 3967 6 := tP 0x904c08e10f19f1d220c25229431e3923df4a251f55f6206a26de79f7e0822 f2
def t497 : X 25081937943 3967 6 := tP 0x1a0430e010619922025f49c5195626606de71f79f7e0822 f579
def t498 : X 42530242599 3967 6 := tP 0x204309a0e01461a021925f4a051d56361a6de75f7a0823 f579
def t499 : X 42530245056 3967 6 := tP 0x19f1c92192cc31e3983df4a351d55e6206606e075f7a3823 f2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f585 : X 59978550775 3967 10 := fin (sp 67645734912 f584 (sp 4032 f583 (zz (sm f73 (sm t495 (sm t496 (sm t497 (sm t498 (sm t499 ee)))))))))
def f586 : X 68719476735 3962 14 := xx ee
def f587 : X 68719476735 3958 14 := xx ee
def f588 : X 68719476735 3966 14 := fin (sp 258048 f586 (sp 16515072 f587 (zz (sm f398 ee))))
def f589 : X 64356089915 3423 11 := xx ee
def f590 : X 64356089915 3935 11 := fin (sp 8726282760 f589 (zz (sm f412 ee)))
def f591 : X 1073483775 3709 12 := xx ee
def t500 : X 1005326075 3965 11 := tP 0x19e1df2612a22e3 f590
def f592 : X 1073483775 3965 12 := fin (sp 4363141380 f591 (zz (sm t500 ee)))
def f593 : X 68719476735 3961 14 := xx ee
def f594 : X 68719476735 3933 14 := xx ee
def f595 : X 68719476735 3965 14 := fin (sp 258048 f593 (sp 67645734912 f594 (zz (sm f592 ee))))
def t501 : X 732868651 3963 10 := tP 0x60480c914a19d21b25929831734e3953d34124524d459765a71d f436
def f596 : X 1005563963 3963 11 := fin (sp 17452565520 f442 (zz (sm t501 ee)))
def f597 : X 1073737791 3707 12 := xx ee
def f598 : X 1073737791 3963 12 := fin (sp 4363141380 f597 (zz (sm f596 ee)))
def f599 : X 68719476735 3931 14 := xx ee
def f600 : X 68719476735 3963 14 := fin (sp 4032 f593 (sp 67645734912 f599 (zz (sm f598 ee))))
def f601 : X 33814345664 3927 12 := xx ee
def f602 : X 33814345664 3959 12 := fin (sp 67645734912 f601 (zz (sm f456 ee)))
def f603 : X 68719476735 1911 14 := xx ee
def f604 : X 68719476735 3959 14 := fin (sp 63 f587 (sp 34905131040 f603 (zz (sm f602 ee))))
def f605 : X 68719214655 3679 12 := xx ee
def f606 : X 68719214655 3935 12 := fin (sp 4363141380 f605 (zz (sm f590 ee)))
def f607 : X 68719476735 3935 14 := fin (sp 4032 f594 (sp 258048 f599 (zz (sm f606 ee))))
def f608 : X 68719476735 3903 14 := xx ee
def f609 : X 68719476735 3711 14 := xx ee
def f610 : X 68719476735 3455 14 := xx ee
def f611 : X 68719476735 2943 14 := xx ee
def f612 : X 68719476735 1919 14 := xx ee
def t502 : X 453097179 3967 9 := tP 0x120530d5116 f576
def t503 : X 14646775 3967 10 := tP 0x1805909a11c15d28b41159771d f173
def t504 : X 1056694334 3967 10 := tP 0x460870c810a14b19b1d921d29a2dc30f39141149551759761d65b69c6dd71d f173
def t505 : X 51266908160 3967 10 := tP 0x19e1df2612a02e339e41e51f59f6a17217a07e3863 f578
def t506 : X 55630049331 3967 10 := tP 0x19e1df2a22e3 f82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f613 : X 68719476735 3967 14 := fin (sp 34905131040 f612 (sp 17452565520 f611 (sp 8726282760 f610 (sp 4363141380 f609 (sp 1090785345 f608 (sp 67645734912 f607 (sp 1056964608 f513 (sp 16515072 f604 (sp 258048 f600 (sp 4032 f595 (sp 63 f588 (zz (sm t502 (sm t503 (sm t504 (sm t505 (sm t506 (sm f585 ee))))))))))))))))))
def f614 : X 1039654781 1791 11 := xx ee
def t507 : X 494262109 3839 10 := tP 0x460980d210c20d25329935939c3d651b f478
def f615 : X 1039654781 3839 11 := fin (sp 34905131040 f614 (zz (sm t507 ee)))
def f616 : X 988524218 2044 10 := xx ee
def f617 : X 988524218 2046 10 := fin (sp 4032 f616 (zz (sm f138 ee)))
def f618 : X 988520506 1915 9 := xx ee
def t508 : X 954433592 2043 8 := tP 0x3e1422463 f104
def f619 : X 988520506 2043 9 := fin (sp 2181570690 f618 (zz (sm t508 ee)))
def t509 : X 988524218 2041 10 := tP 0x1df2612a22e3 f547
def f620 : X 988524218 2043 10 := fin (sp 4032 t509 (zz (sm f619 ee)))
def f621 : X 988520506 1911 9 := xx ee
def t510 : X 954433592 2039 8 := tP 0xcc10e15230f38f3db41445549451b55c5985d861c69b6dd71d f91
def f622 : X 988520506 2039 9 := fin (sp 2181570690 f621 (zz (sm t510 ee)))
def f623 : X 988524218 2037 10 := xx ee
def f624 : X 988524218 2039 10 := fin (sp 4032 f623 (zz (sm f622 ee)))
def f625 : X 988524218 2029 10 := xx ee
def f626 : X 988524218 2031 10 := fin (sp 4032 f625 (zz (sm f575 ee)))
def t511 : X 681576960 2047 4 := tP 0x24f2d1 f47
def t512 : X 988524218 2045 10 := tP 0x1df2612a22e3 f548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f627 : X 988524218 2047 10 := fin (sp 1056964608 f626 (sp 16515072 f624 (sp 258048 f620 (sp 4032 t512 (sp 63 f617 (zz (sm f7 (sm t511 (sm t48 (sm t177 ee))))))))))
def f628 : X 67628687422 1791 11 := xx ee
def t513 : X 63265546298 2047 10 := tP 0x1df2612a22e3 f627
def f629 : X 67628687422 2047 11 := fin (sp 4363141380 f628 (zz (sm t513 ee)))
def t514 : X 85217280 3823 3 := tP 0x20c2ce49d52062369d760823 f271
def t515 : X 335545620 3823 3 := tP 0x8b11d21d2a06a0723823 f271
def f630 : X 357913941 3823 8 := xx (sm t514 (sm t515 ee))
def f631 : X 749734700 2046 7 := xx ee
def f632 : X 64424513340 2046 6 := xx ee
def t516 : X 749734700 3838 7 := tP 0x830c521b25d2da51d55a5db f631
def t517 : X 221564941 3838 6 := tP 0x409a0ce11415a21b24f2952ce31a39b49551b5606216a26e3821862 f632
def t518 : X 630610277 3838 8 := tP 0x1809a11d15d28b41159771d f630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f633 : X 766958445 3838 10 := xx (sm t516 (sm t517 (sm t518 ee)))
def f634 : X 766958445 3839 10 := fin (sp 63 f633 (zz (sm t233 ee)))
def f635 : X 903306613 3834 10 := xx ee
def t519 : X 903306560 3835 9 := tP 0x9c0d811d15a19c21829d2da31539b4204614a251656259762369d6dc71d763862 f185
def f636 : X 903306613 3835 10 := fin (sp 63 f635 (zz (sm t519 ee)))
def t520 : X 903089525 3839 9 := tP 0xa05609615c18c20d2902d135245849951e59f5e26626a37a27e2 f408
def f637 : X 903306613 3839 10 := fin (sp 258048 f636 (zz (sm t520 ee)))
def f638 : X 1022365500 1790 9 := xx ee
def t521 : X 477103900 3838 8 := tP 0x850dc11b15a21725d2a152256159d6a36dd721762862 f104
def f639 : X 1022365500 3838 9 := fin (sp 34905131040 f638 (zz (sm t521 ee)))
def f640 : X 1022365500 1783 9 := xx ee
def f641 : X 1022365500 2039 9 := fin (sp 4363141380 f640 (zz (sm t448 ee)))
def t522 : X 1022365500 3831 9 := tP 0x8521d25b29c2da517 f641
def t523 : X 1022365500 3823 9 := tP 0x8521d25b29c2da517 f105
def f642 : X 1022365500 3839 9 := fin (sp 1056964608 t523 (sp 16515072 t522 (sp 4032 f93 (sp 63 f639 (zz ee)))))
def t524 : X 65446874940 3807 10 := tP 0x3a03e1422463 f263
def f643 : X 65446874940 3839 10 := fin (sp 67645734912 t524 (zz (sm f642 ee)))
def f644 : X 956534841 2046 8 := xx ee
def f645 : X 64340623419 1918 9 := xx ee
def t525 : X 62159585337 2046 8 := tP 0x31e3e1422463 f644
def f646 : X 64340623419 2046 9 := fin (sp 2181570690 f645 (zz (sm t525 ee)))
def f647 : X 1040445374 2042 10 := xx ee
def t526 : X 1040191422 2046 9 := tP 0x21d821e25f2a12e261a6a37e38638a3 f646
def f648 : X 1040445374 2046 10 := fin (sp 258048 f647 (zz (sm t526 ee)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f649 : X 1040445374 2047 10 := fin (sp 1056964608 f305 (sp 258048 f314 (sp 4032 f294 (sp 63 f648 (zz (sm t216 (sm t176 (sm f273 ee))))))))
def f650 : X 33806219231 3839 10 := fin (sp 67645734912 f552 (zz (sm t14 ee)))
def f651 : X 33814218688 3711 9 := xx ee
def t527 : X 31632656192 3839 8 := tP 0x460980d211e21825229e35e39c3d642249e4de51b5a161c6a16e271e79f821862 f21
def f652 : X 33814218688 3839 9 := fin (sp 2181570690 f651 (zz (sm t527 ee)))
def f653 : X 33814345664 3835 10 := xx ee
def f654 : X 33814345664 3839 10 := fin (sp 258048 f653 (zz (sm f652 ee)))
def f655 : X 31632654365 3807 8 := xx ee
def f656 : X 31632773149 3803 9 := xx (sm f446 ee)
def t528 : X 494260253 3835 8 := tP 0x31e3a03e1422 f655
def f657 : X 31632773149 3835 9 := fin (sp 67645734912 f656 (zz (sm t528 ee)))
def t529 : X 31632654365 3839 8 := tP 0x980d211e51b5a1720 f470
def f658 : X 31632773149 3839 9 := fin (sp 258048 f657 (zz (sm t529 ee)))
def f659 : X 66537902141 1791 10 := xx ee
def f660 : X 66537902141 3839 10 := fin (sp 34905131040 f659 (zz (sm f658 ee)))
def f661 : X 12516335 3775 9 := xx ee
def t530 : X 12250030 3839 8 := tP 0x851d921a25b2dd39151769d f178
def f662 : X 12516335 3839 9 := fin (sp 1090785345 f661 (zz (sm t530 ee)))
def f663 : X 66521915261 3834 12 := xx ee
def f664 : X 66521915261 3838 12 := fin (sp 258048 f663 (zz (sm f373 ee)))
def f665 : X 68719476735 3830 14 := xx ee
def f666 : X 68719476735 3710 14 := xx ee
def f667 : X 68719476735 3838 14 := fin (sp 16515072 f665 (sp 2181570690 f666 (zz (sm f664 ee))))
def f668 : X 68719476735 3803 14 := xx ee
def f669 : X 68719476735 3835 14 := fin (sp 4032 f431 (sp 67645734912 f668 (zz (sm f449 ee))))
def t531 : X 5059776 3063 6 := tP 0x18c1c924c28b2d23153574184984db55859d5dd61d6dd f243
def t532 : X 6923904 3063 6 := tP 0x18f1cf28b2d53523d74184984db59d5dd6dd f243
def t533 : X 460064448 3063 8 := tP 0x1891c820928b31b3983d945c49b4d855959c61965a69b71d f535
def f670 : X 460175040 3063 10 := xx (sm t410 (sm t531 (sm t532 (sm t533 ee))))
def f671 : X 16361779215 3830 11 := xx ee
def t534 : X 16361779200 3831 10 := tP 0x19e1df2612a039e41e51f59f6a17217a07e0 f670
def f672 : X 16361779215 3831 11 := fin (sp 63 f671 (zz (sm t534 ee)))
def f673 : X 33814343711 2807 12 := xx ee
def f674 : X 33814343711 3831 12 := fin (sp 17452565520 f673 (zz (sm f672 ee)))
def f675 : X 68719476735 3829 14 := xx ee
def f676 : X 68719476735 1783 14 := xx ee
def f677 : X 68719476735 3831 14 := fin (sp 4032 f675 (sp 34905131040 f676 (zz (sm f674 ee))))
def f678 : X 68719476735 3775 14 := xx ee
def f679 : X 68719476735 3327 14 := xx ee
def f680 : X 68719476735 2815 14 := xx ee
def f681 : X 68719476735 1791 14 := xx ee
def t535 : X 14646775 3839 10 := tP 0x308518f1d521929a2db31c3913dc49d51755d65d69b6dc f194
def t536 : X 16510910 3839 10 := tP 0x851d921a25b29c2dd39151769d f194
def t537 : X 511305630 3839 10 := tP 0x851d920b25b29c2da39151769d f627
def t538 : X 1022611260 3839 10 := tP 0x3a03e1422463 f643
def t539 : X 1040445374 3839 10 := tP 0x851d921d25b29c2da391 f649
def t540 : X 1056694334 3839 10 := tP 0x851d921d25b29c2da39151769d f209
def t541 : X 24702186967 3839 10 := tP 0x30851891df20b25e2a22e030f39149551765f6de72276079f822 f627
def t542 : X 31632656221 3839 10 := tP 0x460980d211e20c24d28e31e34e39c3d64224dc51b5a165e7207a1822862 f478
def t543 : X 32220243870 3839 10 := tP 0x851df20b2612a22e039151765f6e1722760821862 f627
def t544 : X 42540628416 3839 10 := tP 0x590d811d15a1991df21825e2a32e031d39a3dd41145a49e52355e5975e361d65f6df7207e3823 f627
def t545 : X 49085156205 3839 10 := tP 0x31e3a03e1463 f634
def t546 : X 57811406197 3839 10 := tP 0x31e3a0422463 f637
def t547 : X 59070447095 3839 11 := tP 0x308518f1d521929a2db31c3913dc49d51755d65d69b6dc7a1823 f629
def t548 : X 59993193920 3839 11 := tP 0x5909c0d811d15a1991dc21829d2da30f39041149551659761b65c69d6dc71d7a18228a3 f629
def t549 : X 66537656189 3839 11 := tP 0x31e3a03e1422463 f615
def t550 : X 66588503998 3839 11 := tP 0x851d921a25b29c2dd39151769d823 f629
abbrev Qbq (k : ℕ) (s : St) : Bool := !Qb9 68719476735 12529996754 56189479981 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev Qkk := Qdc 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820
abbrev QiW : List St := ((Qdf 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qca 68719476735 12529996754 [(14646775,11),(16510910,11),(494262109,11),(511305630,11),(766958445,11),(801045440,11),(903306613,11),(937393600,11),(1022611260,11),(1040445374,11),(1056694334,11),(24702186967,11),(31632656221,11),(32220243870,11),(42540628416,11),(49085156205,11),(57811406197,11),(65446874940,11),(55630049331,11),(12516335,10),(1039654781,12),(59070447095,12),(59993193920,12),(66537656189,12),(66588503998,12),(33806219231,11),(33814345664,11),(66537902141,11)] (inpA 3839)) (fun l => QcE 68719476735 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040] l && QbC 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 0x8e38e28a28a29238e38e38e38e38e38e38e38e38e3 14 l)).map (fun l => (⟨0, Nat.sub 0x8e38e28a28a29238e38e38e38e38e38e38e38e38e3 (sumC l), l⟩ : St)))
abbrev Qkn : List W := [⟨63, 0xfffffffff1010808404202101, 0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f8000008a84086105, 0xfffc3fff01010800400200000, 0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000ffffc3fff09010800e80284004, 0x1000001000000000001000000000040040000000, 0, 0x1000001000000000001000000000040040000000⟩, ⟨4032, 0xffffffffffffffffff0000000008084042021010848, 0xc00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c000300080040000229808, 0xfff3fffcffff3fffcf0000000008004002021010040, 0xc00030000c00030000c00030000c00030000c00030000c00030fff3fffcffff3fffcf000c000308004002021239040, 0x40000000000001000000000001000000000000000, 0, 0x40000000000001000000000001000000000000000⟩, ⟨258048, 0xfffffffff0000000000000000000000000000420210108084002, 0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c0043121055b000000, 0xff0fffc3f0000000000000000000000000000000000000084002, 0xf0003c000f0003c000f0003c000f0003c000f0003c0ff0fffc3f00f0003c000f0003c000f0003c00011000453084002, 0x40000000041040001000000000000000000, 0, 0x40000000041040001000000000000000000⟩, ⟨16515072, 0xffffffffffffffffff0000000000000000000000000000000000002109084842421210, 0x30000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c002108584000410640, 0xfcffff3fffcffff3ff0000000000000000000000000000000000000001000842021010, 0x30000c00030000c00030000c00fcffff3fffcffff3ff030000c00030000c00030000c00030000c000001500842031450, 0x40000000000000000000000040000000000000, 0, 0x40000000000000000000000040000000000000⟩, ⟨1056964608, 0x3fffffffffffff0000000000000000000000000000000000000000000000000000000840420210108084, 0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070000840822020900082, 0x38fffe3fff8fff0000000000000000000000000000000000000000000000000000000000400210008004, 0x1c00070001c0038fffe3fff8fff1c00070001c00070001c00070001c00070001c00070001c00070000000c02230808006, 0x1000040040000000040040000000000000041, 0, 0x1000040040000000040040000000000000041⟩, ⟨67645734912, 0xfffffffffffffc00000000000000000000000000000000000000000000000000000000000000000004202101080840420, 0xe00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000e000380005206001000040030, 0x1fffc7fff1fffc00000000000000000000000000000000000000000000000000000000000000000000000100080800400, 0x1fffc7fff1ffff8000e00038000e00038000e00038000e00038000e00038000e00038000e000380001004100080800410, 0x1040000000000001041041041041041, 0, 0x1040000000000001041041041041041⟩, ⟨1090785345, 0xffffc000000000000000000000000000000000003ffff00000000000003ffff000000000440220112089040a, 0x5004140105004140105004140105004140105004140105004140105004140105004140105004140128000a4020890603, 0xfaff8000000000000000000000000000000000003ebfe00000000000003ebfe0000000004402201100000008, 0x50041401faff8140105004140105004140105004140105007ebfe05004140105007ebfe0500414016c022a5100000209, 0x1000000000040000040001041000000040040, 0, 0x1000000000040000040001041000000040040⟩, ⟨2181570690, 0x3ffff00000000000003ffff00000000000003ffff000000000000000000ffffc000000003ffff00900480045422a1, 0x10000400010000400010000400010000400010000400010000400010000400010000400010000400010000108000000, 0x3ffbf00000000000003ffbf00000000000003ffbf000000000000000000ffefc000000003ffbf00800480045422a1, 0x103ffbf00100004000103ffbf00100004000103ffbf001000040001000040ffefc004000103ffbf008004810c5422a1, 0x40000040001000041040001000001001001001000, 0, 0x40000040001000041040001000001001001001000⟩, ⟨8726282760, 0xffffc0000000000000ffffc0000000000000000000000ffffc0000ffffc00000000000000000000008a20510288004040, 0x201008040201008040201008040201008040201008040201008040201008040201008040201008048108500284404040, 0xfdfec0000000000000fdfec0000000000000000000000fdfec0000fdfec00000000000000000000000a20010008000000, 0xfdfec0804020100804fdfec0804020100804020100804fdfec0804fdfec08040201008040201008040b2801000c400000, 0x1040001001001000040000041000000001, 0, 0x1040001001001000040000041000000001⟩, ⟨17452565520, 0x3ffff000000000000000000000000000000000000ffffc00001100880440220100, 0x5044141105044141105044141105044141105044141105044141105044141105044141105044141101422840440320020, 0x2beef000000000000000000000000000000000000afbbc00000100080000000100, 0x50441411050441411050441411050442beef504414110504414110504414110504414110afbbd411005220c0000100120, 0x40000041000000000000041000000, 0, 0x40000041000000000000041000000⟩, ⟨34905131040, 0x3ffff000000000ffffc00000000000000000000000000000000000000000000000000048024012009004, 0x808a20228808a20228808a20228808a20228808a20228808a20228808a20228808a20228808a20228408000801204990c, 0x1fdd70000000007f75c00000000000000000000000000000000000000000000000000048024000000000, 0x808a20228808a1fdd7808a202287f75e0228808a20228808a20228808a20228808a20228808a2022840c802c000040908, 0x1040000000000000000041040000000000041000, 0, 0x1040000000000000000041040000000000041000⟩]
abbrev QfI : List St := [2047].map (QfB 0x8e38e28a28a29238e38e38e38e38e38e38e38e38e3 Qkn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkl : QiW = QfI := by decide +kernel
abbrev n682_Y1 : List St := (QfI).flatMap (Qkk 13)
def Qjr : (n682_Y1.take 1).all (Qbq 13) = true := by decide +kernel
def Qjq : ((n682_Y1.drop 1).take 3).all (Qbq 13) = true := by decide +kernel
def Qjp : ((n682_Y1.drop 4).take 1).all (Qbq 13) = true := by decide +kernel
def Qjo : ((n682_Y1.drop 5).take 1).all (Qbq 13) = true := by decide +kernel
def Qjn : ((n682_Y1.drop 6).take 3).all (Qbq 13) = true := by decide +kernel
def Qjm : ((n682_Y1.drop 9).take 1).all (Qbq 13) = true := by decide +kernel
def Qjl : ((n682_Y1.drop 10).take 2).all (Qbq 13) = true := by decide +kernel
def Qjk : ((n682_Y1.drop 12).take 1).all (Qbq 13) = true := by decide +kernel
def Qhb : (n682_Y1.drop 13).all (Qbq 13) = true := by decide +kernel
def Qjs : (QfI).all (Qbq 14) = true := Qae _ _ _ _ _ 11 _ (by decide +kernel) (Qam n682_Y1 (Qbq 13) 1 Qjr (Qaa n682_Y1 (Qbq 13) 1 3 Qjq (Qaa n682_Y1 (Qbq 13) 4 1 Qjp (Qaa n682_Y1 (Qbq 13) 5 1 Qjo (Qaa n682_Y1 (Qbq 13) 6 3 Qjn (Qaa n682_Y1 (Qbq 13) 9 1 Qjm (Qaa n682_Y1 (Qbq 13) 10 2 Qjl (Qaa n682_Y1 (Qbq 13) 12 1 Qjk Qhb))))))))
def Qjt : (QiW).all (Qbq 14) = true := Qcq Qkl Qjs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkm : Qa4 68719476735 12529996754 56189479981 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 0x8e38e28a28a29238e38e38e38e38e38e38e38e38e3 14 [(14646775,11),(16510910,11),(494262109,11),(511305630,11),(766958445,11),(801045440,11),(903306613,11),(937393600,11),(1022611260,11),(1040445374,11),(1056694334,11),(24702186967,11),(31632656221,11),(32220243870,11),(42540628416,11),(49085156205,11),(57811406197,11),(65446874940,11),(55630049331,11),(12516335,10),(1039654781,12),(59070447095,12),(59993193920,12),(66537656189,12),(66588503998,12),(33806219231,11),(33814345664,11),(66537902141,11)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qkj : E 68719476735 3839 14 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040] := Qa1 Qkm (sm t535 (sm t536 (sm t507 (sm t537 (sm f634 (sm f255 (sm f637 (sm t196 (sm t538 (sm t539 (sm t540 (sm t541 (sm t542 (sm t543 (sm t544 (sm t545 (sm t546 (sm f643 (sm t94 (sm f662 (sm f615 (sm t547 (sm t548 (sm t549 (sm t550 (sm f650 (sm f654 (sm f660 ee)))))))))))))))))))))))))))) (QbK Qjt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f682 : X 68719476735 3839 14 := fin (sp 34905131040 f681 (sp 17452565520 f680 (sp 8726282760 f679 (sp 2181570690 f609 (sp 1090785345 f678 (sp 67645734912 f557 (sp 1056964608 f521 (sp 16515072 f677 (sp 258048 f669 (sp 4032 f433 (sp 63 f667 Qkj)))))))))))
def f683 : X 1073737791 3519 12 := xx ee
def f684 : X 1073737791 3583 12 := fin (sp 1090785345 f683 (zz (sm f560 ee)))
def f685 : X 68719476735 3549 14 := xx ee
def t551 : X 1005567739 3581 12 := tP 0x19e1df2612a22e3 f422
def f686 : X 68719476735 3581 14 := fin (sp 67645734912 f685 (sp 4363141380 f432 (zz (sm t551 ee))))
def f687 : X 68719476735 3295 14 := xx ee
def f688 : X 68719476735 3551 14 := fin (sp 4032 f685 (sp 4363141380 f687 (zz (sm f422 ee))))
def f689 : X 68719476735 3583 14 := fin (sp 4032 f686 (sp 67645734912 f688 (zz (sm f684 ee))))
def f690 : X 1040191422 2943 9 := xx ee
def f691 : X 1040191422 3071 9 := fin (sp 2181570690 f690 (zz (sm t118 ee)))
def t552 : X 855846963 2043 8 := tP 0x100430cd10c15134f61c65b f644
def t553 : X 855850227 2041 9 := tP 0x19e1df2a22e3 f406
def f692 : X 855850227 2043 9 := fin (sp 4032 t553 (zz (sm t552 ee)))
def f693 : X 990101243 2555 10 := xx ee
def t554 : X 855850227 3067 9 := tP 0x1805911d15c28b411 f692
def f694 : X 990101243 3067 10 := fin (sp 8726282760 f693 (zz (sm t554 ee)))
def t555 : X 989859579 3071 9 := tP 0x218861a f691
def f695 : X 990101243 3071 10 := fin (sp 258048 f694 (zz (sm t555 ee)))
def f696 : X 971477049 3062 9 := xx ee
def t556 : X 971476992 3063 8 := tP 0x18f21b2d539841b45251d59861b69c6dd f96
def f697 : X 971477049 3063 9 := fin (sp 63 f696 (zz (sm t556 ee)))
def f698 : X 971477049 3071 9 := fin (sp 16515072 f697 (zz (sm f57 ee)))
def f699 : X 1005326075 2943 10 := xx ee
def t557 : X 971247225 3071 9 := tP 0x18c24f2902d1 f698
def f700 : X 1005326075 3071 10 := fin (sp 2181570690 f699 (zz (sm t557 ee)))
def f701 : X 68702703615 2942 12 := xx ee
def f702 : X 68702703615 3070 12 := fin (sp 2181570690 f701 (zz (sm t351 ee)))
def f703 : X 68719476735 3066 14 := xx ee
def f704 : X 68719476735 3062 14 := xx ee
def f705 : X 68719476735 3070 14 := fin (sp 258048 f703 (sp 16515072 f704 (zz (sm f702 ee))))
def f706 : X 1023663997 2557 11 := xx ee
def t558 : X 889412981 3069 10 := tP 0x1809a11d15c28b411 f368
def f707 : X 1023663997 3069 11 := fin (sp 8726282760 f706 (zz (sm t558 ee)))
def f708 : X 68702703615 2941 12 := xx ee
def t559 : X 66521665405 3069 11 := tP 0x31e3a03e1422463 f707
def f709 : X 68702703615 3069 12 := fin (sp 2181570690 f708 (zz (sm t559 ee)))
def f710 : X 68719476735 3065 14 := xx ee
def f711 : X 68719476735 3061 14 := xx ee
def f712 : X 68719476735 3069 14 := fin (sp 258048 f710 (sp 16515072 f711 (zz (sm f709 ee))))
def f713 : X 66537652285 2783 11 := xx ee
def f714 : X 66537652285 3039 11 := fin (sp 4363141380 f713 (zz (sm f441 ee)))
def f715 : X 1073737791 2939 12 := xx ee
def t560 : X 1039650877 3067 11 := tP 0x31e3a03e1422463 f714
def f716 : X 1073737791 3067 12 := fin (sp 2181570690 f715 (zz (sm t560 ee)))
def f717 : X 68719476735 3035 14 := xx ee
def f718 : X 68719476735 3067 14 := fin (sp 4032 f710 (sp 67645734912 f717 (zz (sm f716 ee))))
def f719 : X 33814343711 3062 12 := xx ee
def t561 : X 29451202560 3063 10 := tP 0x19e1df2612a2 f670
def f720 : X 33814343711 3063 12 := fin (sp 4363141380 f673 (sp 63 f719 (zz (sm t561 ee))))
def f721 : X 68719476735 1015 14 := xx ee
def f722 : X 68719476735 3063 14 := fin (sp 4032 f711 (sp 34905131040 f721 (zz (sm f720 ee))))
def f723 : X 68719214655 2911 12 := xx ee
def f724 : X 68719214655 3039 12 := fin (sp 2181570690 f723 (zz (sm f714 ee)))
def f725 : X 68719476735 3037 14 := xx ee
def f726 : X 68719476735 3039 14 := fin (sp 4032 f725 (sp 258048 f717 (zz (sm f724 ee))))
def f727 : X 68719476735 3007 14 := xx ee
def f728 : X 68719476735 2559 14 := xx ee
def f729 : X 68719476735 1023 14 := xx ee
def t562 : X 6125015 3071 9 := tP 0xb0510971182992d941a45a59d5dd61965a69d f212
def t563 : X 31625054045 3071 9 := tP 0x460980c611e18c20d24e29031e35039c42249e4dc51b5a16626de7207a0 f30
def t564 : X 16510910 3071 10 := tP 0x4608c0d211815918925a28b30f3dc41149555d59761d65a69c f214
def t565 : X 1056694334 3071 10 := tP 0x460870c810a14b19b1d921d29a2dc30f39141149551759761d65b69c6dd71d f214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f730 : X 68719476735 3071 14 := fin (sp 34905131040 f729 (sp 8726282760 f728 (sp 4363141380 f680 (sp 2181570690 f611 (sp 1090785345 f727 (sp 67645734912 f726 (sp 1056964608 f533 (sp 16515072 f722 (sp 258048 f718 (sp 4032 f712 (sp 63 f705 (zz (sm t562 (sm t563 (sm t564 (sm t197 (sm f695 (sm f700 (sm t565 ee)))))))))))))))))))
def t566 : X 698616425 2046 7 := tP 0x18c24f2d1 f140
def f731 : X 766774125 2046 9 := xx (sm t566 (sm f631 ee))
def f732 : X 49085156205 2014 10 := xx ee
def t567 : X 766958445 2042 10 := tP 0x31e3a03e1463 f732
def f733 : X 766958445 2046 10 := fin (sp 258048 t567 (zz (sm f731 ee)))
def f734 : X 766958445 2047 10 := fin (sp 63 f733 (zz (sm f242 ee)))
def t568 : X 732871360 2041 9 := tP 0x19e1df2612e3 f234
def t569 : X 732871360 1915 9 := tP 0x19e1df2612e33173633dd4de558661 f234
def f735 : X 732871360 2043 9 := fin (sp 4032 t568 (sp 2181570690 t569 (zz (sm t403 ee))))
def t570 : X 553783296 2047 3 := tP 0x30f5585dd f7
def t571 : X 698616384 2047 6 := tP 0x18c24f2d1 f38
def t572 : X 732871360 2045 9 := tP 0x19e1df2612e3 f235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f736 : X 732871360 2047 9 := fin (sp 258048 f735 (sp 4032 t572 (zz (sm f7 (sm t570 (sm f47 (sm t571 ee)))))))
def f737 : X 1005567680 1023 10 := xx ee
def f738 : X 1005567680 2047 10 := fin (sp 17452565520 f737 (zz (sm f736 ee)))
def f739 : X 1023663997 1535 10 := xx ee
def f740 : X 1023663997 2047 10 := fin (sp 8726282760 f739 (zz (sm f366 ee)))
def f741 : X 46903767083 2014 10 := xx ee
def t573 : X 732871403 2044 10 := tP 0x19e1df2612e3 f741
def f742 : X 732871403 2046 10 := fin (sp 4032 t573 (zz (sm f142 ee)))
def f743 : X 732871403 2047 10 := fin (sp 63 f742 (zz (sm f736 ee)))
def f744 : X 51266908207 1791 11 := xx ee
def t574 : X 46903767083 2047 10 := tP 0x19e1df2612e3 f743
def f745 : X 51266908207 2047 11 := fin (sp 4363141380 f744 (zz (sm t574 ee)))
def f746 : X 68702703615 1918 12 := xx ee
def f747 : X 68702703615 2046 12 := fin (sp 2181570690 f746 (zz (sm f381 ee)))
def f748 : X 68719476735 2042 14 := xx ee
def f749 : X 68719476735 2038 14 := xx ee
def f750 : X 68719476735 2046 14 := fin (sp 258048 f748 (sp 16515072 f749 (zz (sm f747 ee))))
def f751 : X 44722028585 2014 8 := xx ee
def f752 : X 44722028585 2015 8 := fin (sp 63 f751 (zz (sm f99 ee)))
def t575 : X 630458725 2045 8 := tP 0x8319521b2de49852155a5dd6a36e17a3 f752
def f753 : X 903089525 2045 10 := xx (sm t329 (sm t330 (sm t575 (sm f134 ee))))
def f754 : X 1039404925 1533 11 := xx ee
def f755 : X 1039404925 2045 11 := fin (sp 8726282760 f754 (zz (sm f753 ee)))
def f756 : X 1073483775 1917 12 := xx ee
def f757 : X 1073483775 2045 12 := fin (sp 2181570690 f756 (zz (sm f755 ee)))
def f758 : X 68719476735 2041 14 := xx ee
def f759 : X 68719476735 2013 14 := xx ee
def f760 : X 68719476735 2045 14 := fin (sp 258048 f758 (sp 67645734912 f759 (zz (sm f757 ee))))
def t576 : X 60144222264 2015 6 := tP 0xc610814b1962e255859a5dd7617a1822 f115
def f761 : X 62174527545 2015 10 := xx (sm f357 (sm t576 (sm f752 (sm f101 ee))))
def f762 : X 66537652285 1759 11 := xx ee
def f763 : X 66537652285 2015 11 := fin (sp 4363141380 f762 (zz (sm f761 ee)))
def f764 : X 1073737791 1915 12 := xx ee
def t577 : X 1039650877 2043 11 := tP 0x31e3a03e1422463 f763
def f765 : X 1073737791 2043 12 := fin (sp 2181570690 f764 (zz (sm t577 ee)))
def f766 : X 68719476735 2011 14 := xx ee
def f767 : X 68719476735 2043 14 := fin (sp 4032 f758 (sp 67645734912 f766 (zz (sm f765 ee))))
def f768 : X 68719214655 1887 12 := xx ee
def f769 : X 68719214655 2015 12 := fin (sp 2181570690 f768 (zz (sm f763 ee)))
def f770 : X 68719476735 2015 14 := fin (sp 4032 f759 (sp 258048 f766 (zz (sm f769 ee))))
def f771 : X 68719476735 1983 14 := xx ee
def f772 : X 68719476735 1535 14 := xx ee
def t578 : X 971247225 2047 9 := tP 0x18c24f2902d1 f483
def t579 : X 14646775 2047 10 := tP 0x318930f495 f209
def t580 : X 49085156205 2047 10 := tP 0x31e3a03e1463 f734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f773 : X 68719476735 2047 14 := fin (sp 17452565520 f729 (sp 8726282760 f772 (sp 4363141380 f681 (sp 2181570690 f612 (sp 1090785345 f771 (sp 67645734912 f770 (sp 1056964608 f543 (sp 16515072 f468 (sp 258048 f767 (sp 4032 f760 (sp 63 f750 (zz (sm t578 (sm t579 (sm f734 (sm f214 (sm f738 (sm f740 (sm t580 (sm f629 (sm f745 ee)))))))))))))))))))))
def t581 : X 14646775 4095 10 := tP 0x1805909a11c15d28b41159771d f215
def t582 : X 16510910 4095 10 := tP 0x4608c0d211815918925a28b30f3dc41149555d59761d65a69c f215
def t583 : X 1022611260 4095 10 := tP 0x3a03e1422463 f268
def t584 : X 1056694334 4095 10 := tP 0x460870c810a14b19b1d921d29a2dc30f39141149551759761d65b69c6dd71d f215
def t585 : X 15711995 4095 9 := tP 0x19e1df2612a22e3 f334
def t586 : X 528347167 4095 9 := tP 0x460980d210c21925328d3193533933de4204e151b59e6627217a2821862 f339
def t587 : X 1005567739 4095 11 := tP 0x19e1df2612a22e3 f86
def t588 : X 1039654781 4095 11 := tP 0x31e3a03e1422463 f127
abbrev Qab (k : ℕ) (s : St) : Bool := !Qb9 68719476735 12529996754 56189479981 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev Qb5 := Qdc 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820
abbrev QiV : List St := ((Qdf 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qca 68719476735 12529996754 [(1022365500,10),(14646775,11),(16510910,11),(801045440,11),(869219571,11),(937393600,11),(1022611260,11),(1039404925,11),(1040445374,11),(1056694334,11),(55630049331,11),(65446874940,11),(15711995,10),(520222687,10),(528222175,10),(528347167,10),(528349120,10),(801042479,10),(922975735,10),(937168375,10),(528349151,12),(1005567739,12),(1039654781,12),(64356331579,12),(66537656189,12)] (inpA 4095)) (fun l => QcE 68719476735 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] l && QbC 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 0x228a28a29249249249248e38e38e38e38e38e4 14 l)).map (fun l => (⟨0, Nat.sub 0x228a28a29249249249248e38e38e38e38e38e4 (sumC l), l⟩ : St)))
abbrev Qki : List W := [⟨63, 0xfffffffff1010808404202101, 0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f8000008a84086105, 0xfffc3fff01010800400200000, 0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000ffffc3fff09010800e80284004, 0x1000000000000000040040000, 0, 0x1000000000000000040040000⟩, ⟨4032, 0xffffffffffffffffff0000000008084042021010848, 0xc00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c000300080040000229808, 0xfff3fffcffff3fffcf0000000008004002021010040, 0xc00030000c00030000c00030000c00030000c00030000c00030fff3fffcffff3fffcf000c000308004002021239040, 0x40000000040040000001040000000000000, 0, 0x40000000040040000001040000000000000⟩, ⟨258048, 0xfffffffff0000000000000000000000000000420210108084002, 0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c0043121055b000000, 0xff0fffc3f0000000000000000000000000000000000000084002, 0xf0003c000f0003c000f0003c000f0003c000f0003c0ff0fffc3f00f0003c000f0003c000f0003c00011000453084002, 0x1000000040000001000040000040000000001, 0, 0x1000000040000001000040000040000000001⟩, ⟨16515072, 0xffffffffffffffffff0000000000000000000000000000000000002109084842421210, 0x30000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c002108584000410640, 0xfcffff3fffcffff3ff0000000000000000000000000000000000000001000842021010, 0x30000c00030000c00030000c00fcffff3fffcffff3ff030000c00030000c00030000c00030000c000001500842031450, 0x1000000040000001000000000000, 0, 0x1000000040000001000000000000⟩, ⟨1056964608, 0x3fffffffffffff0000000000000000000000000000000000000000000000000000000840420210108084, 0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070000840822020900082, 0x38fffe3fff8fff0000000000000000000000000000000000000000000000000000000000400210008004, 0x1c00070001c0038fffe3fff8fff1c00070001c00070001c00070001c00070001c00070001c00070000000c02230808006, 0x1000000000000001040, 0, 0x1000000000000001040⟩, ⟨67645734912, 0xfffffffffffffc00000000000000000000000000000000000000000000000000000000000000000004202101080840420, 0xe00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000e000380005206001000040030, 0x1fffc7fff1fffc00000000000000000000000000000000000000000000000000000000000000000000000100080800400, 0x1fffc7fff1ffff8000e00038000e00038000e00038000e00038000e00038000e00038000e000380001004100080800410, 0x1041041041041041000041041041041041, 0, 0x1041041041041041000041041041041041⟩, ⟨1090785345, 0xffffc000000000000000000000000000000000003ffff00000000000003ffff000000000440220112089040a, 0x5004140105004140105004140105004140105004140105004140105004140105004140105004140128000a4020890603, 0xfaff8000000000000000000000000000000000003ebfe00000000000003ebfe0000000004402201100000008, 0x50041401faff8140105004140105004140105004140105007ebfe05004140105007ebfe0500414016c022a5100000209, 0x40041001000001001, 0, 0x40041001000001001⟩, ⟨2181570690, 0x3ffff00000000000003ffff00000000000003ffff000000000000000000ffffc000000003ffff00900480045422a1, 0x10000400010000400010000400010000400010000400010000400010000400010000400010000400010000108000000, 0x3ffbf00000000000003ffbf00000000000003ffbf000000000000000000ffefc000000003ffbf00800480045422a1, 0x103ffbf00100004000103ffbf00100004000103ffbf001000040001000040ffefc004000103ffbf008004810c5422a1, 0x1001000000000000000040000041000000001, 0, 0x1001000000000000000040000041000000001⟩, ⟨4363141380, 0xffffc000000000000000003ffff0000000000000000002005002801000810, 0x28208a08228208a08228208a08228208a08228208a08228208a08228208a08228208a08228208a0820245213801002090, 0xd7df40000000000000000035f7d0000000000000000002000000000000800, 0x28208a08228208a08228208a08228208a082d7df4a08228208a0822820b5f7d28208a08228208a0822240211000002880, 0x40040000000000001001000000001000000, 0, 0x40040000000000001001000000001000000⟩, ⟨8726282760, 0xffffc0000000000000ffffc0000000000000000000000ffffc0000ffffc00000000000000000000008a20510288004040, 0x201008040201008040201008040201008040201008040201008040201008040201008040201008048108500284404040, 0xfdfec0000000000000fdfec0000000000000000000000fdfec0000fdfec00000000000000000000000a20010008000000, 0xfdfec0804020100804fdfec0804020100804020100804fdfec0804fdfec08040201008040201008040b2801000c400000, 0x41000000000001000000041000040, 0, 0x41000000000001000000041000040⟩, ⟨17452565520, 0x3ffff000000000000000000000000000000000000ffffc00001100880440220100, 0x5044141105044141105044141105044141105044141105044141105044141105044141105044141101422840440320020, 0x2beef000000000000000000000000000000000000afbbc00000100080000000100, 0x50441411050441411050441411050442beef504414110504414110504414110504414110afbbd411005220c0000100120, 0x40000000000000000000040000, 0, 0x40000000000000000000040000⟩, ⟨34905131040, 0x3ffff000000000ffffc00000000000000000000000000000000000000000000000000048024012009004, 0x808a20228808a20228808a20228808a20228808a20228808a20228808a20228808a20228808a20228408000801204990c, 0x1fdd70000000007f75c00000000000000000000000000000000000000000000000000048024000000000, 0x808a20228808a1fdd7808a202287f75e0228808a20228808a20228808a20228808a20228808a2022840c802c000040908, 0x1000001041040000000000000000000, 0, 0x1000001041040000000000000000000⟩]
abbrev QfH : List St := [4095].map (QfB 0x228a28a29249249249248e38e38e38e38e38e4 Qki)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkg : QiV = QfH := by decide +kernel
abbrev n774_Y1 : List St := (QfH).flatMap (Qb5 13)
abbrev n774_Y2 : List St := (n774_Y1.take 1).flatMap (Qb5 12)
def Qjg : (n774_Y2.take 2).all (Qab 12) = true := by decide +kernel
def Qjf : ((n774_Y2.drop 2).take 4).all (Qab 12) = true := by decide +kernel
def Qje : ((n774_Y2.drop 6).take 2).all (Qab 12) = true := by decide +kernel
def Qjd : ((n774_Y2.drop 8).take 1).all (Qab 12) = true := by decide +kernel
def Qjc : ((n774_Y2.drop 9).take 1).all (Qab 12) = true := by decide +kernel
abbrev n774_Y8 : List St := ((n774_Y2.drop 10).take 1).flatMap (Qb5 11)
def Qja : (n774_Y8.take 6).all (Qab 11) = true := by decide +kernel
def Qha : (n774_Y8.drop 6).all (Qab 11) = true := by decide +kernel
def Qjb : ((n774_Y2.drop 10).take 1).all (Qab 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n774_Y8 (Qab 11) 6 Qja Qha)
def Qg9 : ((n774_Y2.drop 11).take 1).all (Qab 12) = true := by decide +kernel
abbrev n774_Y12 : List St := ((n774_Y2.drop 12).take 1).flatMap (Qb5 11)
def Qg7 : (n774_Y12.take 9).all (Qab 11) = true := by decide +kernel
def Qg6 : ((n774_Y12.drop 9).take 1).all (Qab 11) = true := by decide +kernel
def Qg5 : ((n774_Y12.drop 10).take 4).all (Qab 11) = true := by decide +kernel
def Qg4 : (n774_Y12.drop 14).all (Qab 11) = true := by decide +kernel
def Qg8 : ((n774_Y2.drop 12).take 1).all (Qab 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n774_Y12 (Qab 11) 9 Qg7 (Qaa n774_Y12 (Qab 11) 9 1 Qg6 (Qaa n774_Y12 (Qab 11) 10 4 Qg5 Qg4)))
def Qg3 : (n774_Y2.drop 13).all (Qab 12) = true := by decide +kernel
def Qjh : (n774_Y1.take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y2 (Qab 12) 2 Qjg (Qaa n774_Y2 (Qab 12) 2 4 Qjf (Qaa n774_Y2 (Qab 12) 6 2 Qje (Qaa n774_Y2 (Qab 12) 8 1 Qjd (Qaa n774_Y2 (Qab 12) 9 1 Qjc (Qaa n774_Y2 (Qab 12) 10 1 Qjb (Qaa n774_Y2 (Qab 12) 11 1 Qg9 (Qaa n774_Y2 (Qab 12) 12 1 Qg8 Qg3))))))))
def Qg2 : ((n774_Y1.drop 1).take 1).all (Qab 13) = true := by decide +kernel
abbrev n774_Y19 : List St := ((n774_Y1.drop 2).take 1).flatMap (Qb5 12)
def Qg0 : (n774_Y19.take 6).all (Qab 12) = true := by decide +kernel
def QgZ : ((n774_Y19.drop 6).take 4).all (Qab 12) = true := by decide +kernel
def QgY : (n774_Y19.drop 10).all (Qab 12) = true := by decide +kernel
def Qg1 : ((n774_Y1.drop 2).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y19 (Qab 12) 6 Qg0 (Qaa n774_Y19 (Qab 12) 6 4 QgZ QgY))
def QgX : ((n774_Y1.drop 3).take 3).all (Qab 13) = true := by decide +kernel
def QgW : ((n774_Y1.drop 6).take 1).all (Qab 13) = true := by decide +kernel
abbrev n774_Y25 : List St := ((n774_Y1.drop 7).take 1).flatMap (Qb5 12)
def QgU : (n774_Y25.take 8).all (Qab 12) = true := by decide +kernel
def QgT : ((n774_Y25.drop 8).take 5).all (Qab 12) = true := by decide +kernel
def QgS : (n774_Y25.drop 13).all (Qab 12) = true := by decide +kernel
def QgV : ((n774_Y1.drop 7).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y25 (Qab 12) 8 QgU (Qaa n774_Y25 (Qab 12) 8 5 QgT QgS))
def QgR : ((n774_Y1.drop 8).take 2).all (Qab 13) = true := by decide +kernel
def QgQ : ((n774_Y1.drop 10).take 2).all (Qab 13) = true := by decide +kernel
abbrev n774_Y31 : List St := ((n774_Y1.drop 12).take 1).flatMap (Qb5 12)
def QgO : (n774_Y31.take 5).all (Qab 12) = true := by decide +kernel
def QgN : ((n774_Y31.drop 5).take 2).all (Qab 12) = true := by decide +kernel
def QgM : ((n774_Y31.drop 7).take 2).all (Qab 12) = true := by decide +kernel
def QgL : (n774_Y31.drop 9).all (Qab 12) = true := by decide +kernel
def QgP : ((n774_Y1.drop 12).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y31 (Qab 12) 5 QgO (Qaa n774_Y31 (Qab 12) 5 2 QgN (Qaa n774_Y31 (Qab 12) 7 2 QgM QgL)))
def QgK : ((n774_Y1.drop 13).take 1).all (Qab 13) = true := by decide +kernel
abbrev n774_Y37 : List St := ((n774_Y1.drop 14).take 1).flatMap (Qb5 12)
def QgI : (n774_Y37.take 7).all (Qab 12) = true := by decide +kernel
def QgH : ((n774_Y37.drop 7).take 2).all (Qab 12) = true := by decide +kernel
def QgG : ((n774_Y37.drop 9).take 1).all (Qab 12) = true := by decide +kernel
def QgF : (n774_Y37.drop 10).all (Qab 12) = true := by decide +kernel
def QgJ : ((n774_Y1.drop 14).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y37 (Qab 12) 7 QgI (Qaa n774_Y37 (Qab 12) 7 2 QgH (Qaa n774_Y37 (Qab 12) 9 1 QgG QgF)))
def QgE : ((n774_Y1.drop 15).take 1).all (Qab 13) = true := by decide +kernel
def QgD : ((n774_Y1.drop 16).take 1).all (Qab 13) = true := by decide +kernel
def QgC : ((n774_Y1.drop 17).take 1).all (Qab 13) = true := by decide +kernel
abbrev n774_Y45 : List St := ((n774_Y1.drop 18).take 1).flatMap (Qb5 12)
def QgA : (n774_Y45.take 4).all (Qab 12) = true := by decide +kernel
def Qgz : ((n774_Y45.drop 4).take 3).all (Qab 12) = true := by decide +kernel
def Qgy : ((n774_Y45.drop 7).take 3).all (Qab 12) = true := by decide +kernel
def Qgx : (n774_Y45.drop 10).all (Qab 12) = true := by decide +kernel
def QgB : ((n774_Y1.drop 18).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y45 (Qab 12) 4 QgA (Qaa n774_Y45 (Qab 12) 4 3 Qgz (Qaa n774_Y45 (Qab 12) 7 3 Qgy Qgx)))
abbrev n774_Y50 : List St := ((n774_Y1.drop 19).take 1).flatMap (Qb5 12)
def Qgv : (n774_Y50.take 4).all (Qab 12) = true := by decide +kernel
def Qgu : ((n774_Y50.drop 4).take 4).all (Qab 12) = true := by decide +kernel
def Qgt : ((n774_Y50.drop 8).take 5).all (Qab 12) = true := by decide +kernel
def Qgs : (n774_Y50.drop 13).all (Qab 12) = true := by decide +kernel
def Qgw : ((n774_Y1.drop 19).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y50 (Qab 12) 4 Qgv (Qaa n774_Y50 (Qab 12) 4 4 Qgu (Qaa n774_Y50 (Qab 12) 8 5 Qgt Qgs)))
def Qgr : ((n774_Y1.drop 20).take 1).all (Qab 13) = true := by decide +kernel
abbrev n774_Y56 : List St := ((n774_Y1.drop 21).take 1).flatMap (Qb5 12)
def Qgp : (n774_Y56.take 1).all (Qab 12) = true := by decide +kernel
def Qgo : ((n774_Y56.drop 1).take 1).all (Qab 12) = true := by decide +kernel
def Qgn : ((n774_Y56.drop 2).take 2).all (Qab 12) = true := by decide +kernel
def Qgm : ((n774_Y56.drop 4).take 1).all (Qab 12) = true := by decide +kernel
def Qgl : (n774_Y56.drop 5).all (Qab 12) = true := by decide +kernel
def Qgq : ((n774_Y1.drop 21).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y56 (Qab 12) 1 Qgp (Qaa n774_Y56 (Qab 12) 1 1 Qgo (Qaa n774_Y56 (Qab 12) 2 2 Qgn (Qaa n774_Y56 (Qab 12) 4 1 Qgm Qgl))))
def Qgk : ((n774_Y1.drop 22).take 2).all (Qab 13) = true := by decide +kernel
def Qgj : ((n774_Y1.drop 24).take 1).all (Qab 13) = true := by decide +kernel
def Qgi : ((n774_Y1.drop 25).take 1).all (Qab 13) = true := by decide +kernel
abbrev n774_Y65 : List St := ((n774_Y1.drop 26).take 1).flatMap (Qb5 12)
def Qgg : (n774_Y65.take 8).all (Qab 12) = true := by decide +kernel
def Qgf : ((n774_Y65.drop 8).take 1).all (Qab 12) = true := by decide +kernel
abbrev n774_Y68 : List St := ((n774_Y65.drop 9).take 1).flatMap (Qb5 11)
def Qgd : (n774_Y68.take 5).all (Qab 11) = true := by decide +kernel
def Qgc : (n774_Y68.drop 5).all (Qab 11) = true := by decide +kernel
def Qge : ((n774_Y65.drop 9).take 1).all (Qab 12) = true := Qae _ _ _ _ _ 9 _ (by decide +kernel) (Qam n774_Y68 (Qab 11) 5 Qgd Qgc)
def Qgb : (n774_Y65.drop 10).all (Qab 12) = true := by decide +kernel
def Qgh : ((n774_Y1.drop 26).take 1).all (Qab 13) = true := Qae _ _ _ _ _ 10 _ (by decide +kernel) (Qam n774_Y65 (Qab 12) 8 Qgg (Qaa n774_Y65 (Qab 12) 8 1 Qgf (Qaa n774_Y65 (Qab 12) 9 1 Qge Qgb)))
def Qga : ((n774_Y1.drop 27).take 2).all (Qab 13) = true := by decide +kernel
def Qf9 : (n774_Y1.drop 29).all (Qab 13) = true := by decide +kernel
def Qji : (QfH).all (Qab 14) = true := Qae _ _ _ _ _ 11 _ (by decide +kernel) (Qam n774_Y1 (Qab 13) 1 Qjh (Qaa n774_Y1 (Qab 13) 1 1 Qg2 (Qaa n774_Y1 (Qab 13) 2 1 Qg1 (Qaa n774_Y1 (Qab 13) 3 3 QgX (Qaa n774_Y1 (Qab 13) 6 1 QgW (Qaa n774_Y1 (Qab 13) 7 1 QgV (Qaa n774_Y1 (Qab 13) 8 2 QgR (Qaa n774_Y1 (Qab 13) 10 2 QgQ (Qaa n774_Y1 (Qab 13) 12 1 QgP (Qaa n774_Y1 (Qab 13) 13 1 QgK (Qaa n774_Y1 (Qab 13) 14 1 QgJ (Qaa n774_Y1 (Qab 13) 15 1 QgE (Qaa n774_Y1 (Qab 13) 16 1 QgD (Qaa n774_Y1 (Qab 13) 17 1 QgC (Qaa n774_Y1 (Qab 13) 18 1 QgB (Qaa n774_Y1 (Qab 13) 19 1 Qgw (Qaa n774_Y1 (Qab 13) 20 1 Qgr (Qaa n774_Y1 (Qab 13) 21 1 Qgq (Qaa n774_Y1 (Qab 13) 22 2 Qgk (Qaa n774_Y1 (Qab 13) 24 1 Qgj (Qaa n774_Y1 (Qab 13) 25 1 Qgi (Qaa n774_Y1 (Qab 13) 26 1 Qgh (Qaa n774_Y1 (Qab 13) 27 2 Qga Qf9)))))))))))))))))))))))
def Qjj : (QiV).all (Qab 14) = true := Qcq Qkg Qji
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkh : Qa4 68719476735 12529996754 56189479981 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 0x228a28a29249249249248e38e38e38e38e38e4 14 [(1022365500,10),(14646775,11),(16510910,11),(801045440,11),(869219571,11),(937393600,11),(1022611260,11),(1039404925,11),(1040445374,11),(1056694334,11),(55630049331,11),(65446874940,11),(15711995,10),(520222687,10),(528222175,10),(528347167,10),(528349120,10),(801042479,10),(922975735,10),(937168375,10),(528349151,12),(1005567739,12),(1039654781,12),(64356331579,12),(66537656189,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qkf : E 68719476735 4095 14 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := Qa1 Qkh (sm f109 (sm t581 (sm t582 (sm f261 (sm f83 (sm f215 (sm t583 (sm f114 (sm f330 (sm t584 (sm t94 (sm f268 (sm t585 (sm f20 (sm f11 (sm t586 (sm f24 (sm f343 (sm f347 (sm f353 (sm f44 (sm t587 (sm t588 (sm f86 (sm f127 ee))))))))))))))))))))))))) (QbK Qjj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f774 : X 68719476735 4095 14 := fin (sp 34905131040 f773 (sp 17452565520 f730 (sp 8726282760 f689 (sp 4363141380 f682 (sp 2181570690 f613 (sp 1090785345 f572 (sp 67645734912 f558 (sp 1056964608 f544 (sp 16515072 f469 (sp 258048 f453 (sp 4032 f434 (sp 63 f402 Qkf))))))))))))
lemma main_refute : QeR CELL_FULL 14 := Qdk (QbR (by decide +kernel) f774)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, Qe0 g) (hs : C.size ≤ 14)
    (jq : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (12529996754 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have ax : ∀ i, Qaw CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp QiM i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases ev : beh X_FULL i = 0
        · exact Or.inl ev
        · by_cases i1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl i1)
          · obtain ⟨u, hu, aZ⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, aZ⟩), ev, i1⟩))
    · exact Or.inl (Qfv QfR (Nat.le_of_not_lt h))
  have jr : beh (Qdz C.gates X_FULL) C.output = Qag := by
    rw [← QiN, beh, Qfm, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact jq p.1 p.2
  have hb := Qde (Qfy C.gates hF QbZ.1 QbZ.2.1 12 X_FULL (avM CELL_FULL) QfR QkI ax C.output jr) hs
  rw [← QbZ.2.2] at hb
  exact main_refute hb
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 11]⟩,
      ⟨GateOp.and, [4, 12]⟩,
      ⟨GateOp.or, [3, 13]⟩,
      ⟨GateOp.or, [6, 9]⟩,
      ⟨GateOp.or, [2, 15]⟩,
      ⟨GateOp.or, [10, 15]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.or, [1, 17]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.and, [19, 20]⟩,
      ⟨GateOp.or, [18, 21]⟩,
      ⟨GateOp.or, [15, 22]⟩,
      ⟨GateOp.and, [16, 22]⟩,
      ⟨GateOp.not, [24]⟩,
      ⟨GateOp.and, [23, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125412__k15_aux
theorem PEqualNP.Outside.V_meta_125412__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12529996754 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12529996754 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125412__k15_aux.wit, PEqualNP.Outside.V_meta_125412__k15_aux.legal, PEqualNP.Outside.V_meta_125412__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125412__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
