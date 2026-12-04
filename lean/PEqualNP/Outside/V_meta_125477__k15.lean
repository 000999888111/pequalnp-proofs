import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125477__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (az : α)
def QbI : ℕ → Finset α → Prop
 | 0, av => az ∈ av
 | k + 1, av => QbI k av ∨
   (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, QbI k (insert z av)) ∨
   (∃ a ∈ av, ∃ z ∈ uop a, QbI k (insert z av))
def QaV : ℕ → Finset α → Finset α → Prop
 | 0, av0, av => av ⊆ av0
 | u + 1, av0, av => QaV u av0 av ∨
   (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, QaV u (insert z av0) av) ∨
   (∃ a ∈ av0, ∃ z ∈ uop a, QaV u (insert z av0) av)
def Qjj (A : Finset α) (z : α) : Prop :=
 (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def Qbn (s : Finset α) (z : α) (s' : Finset α) : Prop :=
 ∃ A ag : Finset α, Qjj bop uop A z ∧ z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def Qam : List α → Finset α → Prop
 | [], s => s = {az}
 | z :: zs, s => ∃ s', Qbn bop uop s z s' ∧ Qam zs s'
variable {bop uop az}
theorem Qdb {k n : ℕ} {av : Finset α} (h : QbI bop uop az k av) (bv : k ≤ n) :
  QbI bop uop az n av := by
 induction bv with
 | refl => exact h
 | step _ ih => exact Or.inl ih
theorem Qbq {k : ℕ} {av1 av2 : Finset α} (h : QbI bop uop az k av1) (a7 : av1 ⊆ av2) :
  QbI bop uop az k av2 := by
 induction k generalizing av1 av2 with
 | zero => exact a7 h
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip a7)
  ·exact Or.inr (Or.inl ⟨a, a7 ha, b, a7 hb, aT, z, hz, ih tail (Finset.insert_subset_insert z a7)⟩)
  ·exact Or.inr (Or.inr ⟨a, a7 ha, z, hz, ih tail (Finset.insert_subset_insert z a7)⟩)
theorem Qbj {u : ℕ} {av0 av1 av2 : Finset α}
  (h : QaV bop uop u av0 av1) (a7 : av2 ⊆ av1) : QaV bop uop u av0 av2 := by
 induction u generalizing av0 with
 | zero => exact a7.trans h
 | succ u ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem QcO {u m : ℕ} {av0 av : Finset α}
  (hr : QaV bop uop u av0 av) (hb : QbI bop uop az m av) :
  QbI bop uop az (u + m) av0 := by
 induction u generalizing av0 with
 | zero => simpa using Qbq hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a, ha, b, hb', aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb', aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem Qb3 {u : ℕ} {av0 av : Finset α} (h : QaV bop uop u av0 av) :
  QaV bop uop (u + 1) av0 av := Or.inl h
theorem Qcc {u : ℕ} {av0 av : Finset α} (h : QaV bop uop u av0 av)
  {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (aT : a ≠ b) (hz : z ∈ bop a b) :
  QaV bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a, h ha, b, h hb, aT, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qcb {u : ℕ} {av0 av : Finset α} (h : QaV bop uop u av0 av)
  {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
  QaV bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qdl {u : ℕ} {av0 s s' : Finset α} {z : α}
  (hr : QaV bop uop u av0 s) (hs : Qbn bop uop s z s') :
  QaV bop uop (u + 1) av0 s' := by
 rcases hs with ⟨A, ag, bA, _, cx, rfl⟩
 have a7 : ag ⊆ s := cx ▸ Finset.subset_union_right
 rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbj (Qcc hr ha hb aT hz) (Finset.insert_subset_insert z a7)
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbj (Qcb hr ha hz) (Finset.insert_subset_insert z a7)
theorem Qcz {k : ℕ} {av : Finset α} (h : QbI bop uop az k av) :
  ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, Qam bop uop az zs s := by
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
theorem QbR {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) :
  QbI bop uop az zs.length s := by
 induction zs generalizing s with
 | nil => change s = {az} at h; rw [h]; exact Finset.mem_singleton_self az
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, cx, rfl⟩, bC⟩
  have hb := ih bC
  have a7 : insert z ag ⊆ insert z s := Finset.insert_subset_insert z (cx ▸ Finset.subset_union_right)
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·exact Or.inr (Or.inl ⟨a, cx ▸ Finset.mem_union_left _ (by simp),
    b, cx ▸ Finset.mem_union_left _ (by simp), aT, z, hz, Qbq hb a7⟩)
  ·exact Or.inr (Or.inr ⟨a, cx ▸ Finset.mem_union_left _ (by simp), z, hz, Qbq hb a7⟩)
theorem Qay {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) :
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
theorem QcD (D : α → Prop) (hd : D az)
  (fl : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  (i2 : ∀ a, ∀ z ∈ uop a, D z → D a)
  {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) : ∃ w ∈ s, D w := by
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
  {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) (hc : s.card = zs.length + 1) :
  ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {az} at h; exact ⟨az, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, aU, rfl, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (Finset.mem_union_right _ hm)
  have ht := Qay bC; rw [Finset.card_insert_of_notMem bN] at ht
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
def QcE (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
 ∃ A ag : Finset ℕ, Qjj bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
  z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def QbW : ℕ → List ℕ → Finset ℕ → Prop
 | _, [], s => s = {az}
 | ls, z :: zs, s => ∃ s', QcE bop uop ls s z s' ∧ QbW z zs s'
variable {bop uop az}
theorem QaD {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : QbW bop uop az ls zs s) :
  Qam bop uop az zs s := by
 induction zs generalizing ls s with
 | nil => exact h
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, hz, hs, bP⟩, bC⟩
  exact ⟨s', ⟨A, ag, bA, hz, hs, bP⟩, ih bC⟩
lemma Qdv {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
  (h1 : Qbn bop uop s0 z1 s1) (h2 : Qbn bop uop s1 z2 s2)
  (fo : ¬ QcE bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0, Qbn bop uop s' z1 s2) ∨
  (z2 < z1 ∧ ∃ sm, Qbn bop uop s0 z2 sm ∧ Qbn bop uop sm z1 s2) := by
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
def Qc8 : List ℕ → List ℕ → Prop
 | [], [] => False
 | a :: xs, b :: ys => a < b ∨ (a = b ∧ Qc8 xs ys)
 | _, _ => False
lemma QcF (pfx : List ℕ) {xs ys : List ℕ} (h : Qc8 xs ys) :
  Qc8 (pfx ++ xs) (pfx ++ ys) := by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma Qd4 : ∀ (t : ℕ) (P : List ℕ → Prop),
  (∃ xs, xs.length = t ∧ P xs) →
  ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ Qc8 ys xs := by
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
def QaA (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
 | [], s0, s => s = s0
 | z :: zs, s0, s => ∃ sm, Qbn bop uop s0 z sm ∧ QaA bop uop zs sm s
lemma QcZ {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
  (h1 : QaA bop uop p s0 s1) (h2 : QaA bop uop q s1 s2) :
  QaA bop uop (p ++ q) s0 s2 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bB⟩
  exact ⟨sm, hs, ih bB⟩
lemma Qdu {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
  (h1 : QaA bop uop p s0 s1) (h2 : Qbn bop uop s1 z s2) :
  QaA bop uop (p ++ [z]) s0 s2 :=
 QcZ h1 ⟨s2, h2, rfl⟩
lemma Qb6 {p q : List ℕ} {s0 s1 : Finset ℕ}
  (h1 : QaA bop uop p s0 s1) (h2 : Qam bop uop az q s1) :
  Qam bop uop az (p ++ q) s0 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bB⟩
  exact ⟨sm, hs, ih bB⟩
lemma QcK {p : List ℕ} {av0 s0 s : Finset ℕ}
  (a7 : s0 ⊆ av0) (h : QaA bop uop p s0 s) :
  QaV bop uop p.length av0 s := by
 have h0 : QaV bop uop 0 av0 s0 := a7
 have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
   QaV bop uop u av0 s1 → QaA bop uop p s1 s2 → QaV bop uop (u + p.length) av0 s2 := by
  intro p; induction p with
  | nil => intro u s1 s2 hr aZ; subst aZ; simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm, i4, bB⟩
   have hr' := Qdl hr i4
   have res := ih (u + 1) sm s2 hr' bB
   simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Qc0 {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
  (bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qam bop uop az zs s)
  (d9 : ∀ ys, ys.length = t → (∃ s' ⊆ av0, Qam bop uop az ys s') → ¬ Qc8 ys full_zs) :
  ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
   pfx ++ sfx = full_zs →
   full_zs.length = t →
   QaA bop uop pfx s0 s →
   Qam bop uop az sfx s →
   QbW bop uop az (pfx.getLastD 0) sfx s := by
 intro sfx; induction sfx with
 | nil => intro pfx s _ _ _ bB; exact bB
 | cons z2 sfx ih =>
  intro pfx s bI aI cL bB
  rcases bB with ⟨s_next, fw, cM⟩
  have g7 : QcE bop uop (pfx.getLastD 0) s z2 s_next := by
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
    have cN : ∃ s_prev, QaA bop uop prev_rev.reverse s0 s_prev ∧ Qbn bop uop s_prev z1 s := by
     rw [hp] at cL
     have go : ∀ L s_cur, QaA bop uop (L ++ [z1]) s_cur s →
       ∃ s_prev, QaA bop uop L s_cur s_prev ∧ Qbn bop uop s_prev z1 s := by
      intro L; induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold QaA at hr
       rcases hr with ⟨sm, hs1, eX⟩
       unfold QaA at eX; subst eX
       exact ⟨s_cur, rfl, hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm, Qbn bop uop s_cur u sm ∧ QaA bop uop (us ++ [z1]) sm s at hr
       rcases hr with ⟨sm, hsu, g9⟩
       obtain ⟨s_prev, gA, fx⟩ := ihp sm g9
       exact ⟨s_prev, ⟨sm, hsu, gA⟩, fx⟩
     exact go prev_rev.reverse s0 cL
    obtain ⟨s_prev, dg, fx⟩ := cN
    rcases Qdv fx fw fo with ⟨s', fy, dr⟩ | ⟨hlt, sm, gB, gC⟩
    ·have bw : QaV bop uop prev_rev.reverse.length av0 s' :=
      Qbj (QcK hs0 dg) fy
     have ds : Qam bop uop az (z1 :: sfx) s' := ⟨s_next, dr, cM⟩
     have gD : QbI bop uop az (1 + sfx.length) s' := by
      simpa [Nat.add_comm] using QbR ds
     have cO : QbI bop uop az (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
      QcO bw gD
     obtain ⟨zs', ij, s_w, i5, gE⟩ := Qcz cO
     have gF : zs'.length < t := by
      rw [← bI, hp] at aI; simp only [List.length_append, List.length_cons, List.length_nil] at aI; omega
     exact bZ zs' gF s_w i5 gE
    ·let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
     have fz : Qam bop uop az ys s0 :=
      Qb6 dg ⟨sm, gB, ⟨s_next, gC, cM⟩⟩
     have e8 : ys.length = t := by
      rw [← bI, hp] at aI; simp only [ys, List.length_append, List.length_cons, List.length_nil] at aI ⊢; omega
     have fv : Qc8 ys full_zs := by
      have aZ : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← bI, hp]; simp
      rw [aZ]; exact QcF prev_rev.reverse (Or.inl hlt)
     exact d9 ys e8 ⟨s0, hs0, fz⟩ fv
  have e9 : QaA bop uop (pfx ++ [z2]) s0 s_next := Qdu cL fw
  have bQ : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using bI
  have fA : (pfx ++ [z2]).getLastD 0 = z2 := by simp
  have b7 := ih (pfx ++ [z2]) s_next bQ aI e9 cM
  rw [fA] at b7
  exact ⟨s_next, g7, b7⟩
theorem Qd3 {k : ℕ} {av0 : Finset ℕ} (h : QbI bop uop az k av0) :
  ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, QbW bop uop az 0 zs s := by
 classical
 obtain ⟨zs0, i6, s0, hs0, gG⟩ := Qcz h
 have gw : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qam bop uop az zs s :=
  ⟨zs0.length, zs0, rfl, s0, hs0, gG⟩
 let t := Nat.find gw
 have gH : t ≤ k := le_trans (Nat.find_min' gw ⟨zs0, rfl, s0, hs0, gG⟩) i6
 have eA : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qam bop uop az zs s := Nat.find_spec gw
 have bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qam bop uop az zs s := by
  intro zs hlt s hs bB
  exact Nat.find_min gw hlt ⟨zs, rfl, s, hs, bB⟩
 obtain ⟨zs, dh, ⟨s, hs, bB⟩, dA⟩ :=
  Qd4 t (fun xs => ∃ s ⊆ av0, Qam bop uop az xs s) eA
 refine ⟨zs, dh ▸ gH, s, hs, ?_⟩
 have aO := Qc0 hs bZ dA zs [] s rfl dh rfl bB
 simpa using aO
end Por
section Lists
theorem Qag {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
  (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
 rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem Qab {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
  (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
  (L.drop s).all f = true := by
 have ik : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s), List.all_append, h1, ik]; rfl
theorem Qji {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem Qg3 {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem Qbb {α : Type} {f : α → ℕ} {az : ℕ} {ws : List α}
  (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {az}) :
  ∃ a, ws = [a] ∧ f a = az := by
 have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
  cases ws with
  | nil => exact ⟨w, rfl, by simpa using hs⟩
  | cons => simp at hc
lemma Qex {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (aT : a ≠ b) :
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
lemma Qa6 (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma QaN (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma Qd7 (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
  (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
 cases c <;> rfl
def Qae (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma Qcr (x l : ℕ) : Qae x l = (x / 64 ^ l) % 64 := by
 unfold Qae
 have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
 have dB : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, dB]
lemma Qaw (x : ℕ) : Qae x 0 = x % 64 := by rw [Qcr]; simp
lemma Qax (x l : ℕ) : Qae x (l + 1) = Qae (x / 64) l := by
 rw [Qcr, Qcr, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma Qa4 (x y l : ℕ) : Qae (x &&& y) l = Qae x l &&& Qae y l := by
 unfold Qae
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbN (x y l : ℕ) : Qae (x ||| y) l = Qae x l ||| Qae y l := by
 unfold Qae
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbS : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qae x l + Qae y l < 64) →
  x + y < 64 ^ L ∧ ∀ l < L, Qae (x + y) l = Qae x l + Qae y l := by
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
  have h0 : x % 64 + y % 64 < 64 := by simpa [Qaw] using gI 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qae (x / 64) l + Qae (y / 64) l < 64 := fun l hl => by
   simpa [Qax] using gI (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gx il di
  have dC : (x + y) / 64 = x / 64 + y / 64 := by omega
  have fB : (x + y) % 64 = x % 64 + y % 64 := by omega
  refine ⟨?_, fun l hl => ?_⟩
  ·have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
   omega
  ·cases l with
   | zero => rw [Qaw, Qaw, Qaw, fB]
   | succ l => rw [Qax, Qax, Qax, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
lemma Qaj : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qae y l ≤ Qae x l) →
  x - y < 64 ^ L ∧ ∀ l < L, Qae (x - y) l = Qae x l - Qae y l := by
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
  have h0 : y % 64 ≤ x % 64 := by simpa [Qaw] using bv 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qae (y / 64) l ≤ Qae (x / 64) l := fun l hl => by
   simpa [Qax] using bv (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gx il di
  have im : y / 64 ≤ x / 64 := by
   by_contra hlt
   have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
   have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, Qae b l ≤ Qae a l) → b ≤ a := by
    intro k; induction k with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ k ihk =>
     intro a b ha hb h
     have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
     have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
     have hhd : b % 64 ≤ a % 64 := by simpa [Qaw] using h 0 (Nat.zero_lt_succ k)
     have bC := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [Qax] using h (l + 1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x / 64) (y / 64) gx il di) (Nat.not_le_of_gt hgt)
  have dC : (x - y) / 64 = x / 64 - y / 64 := by omega
  have fB : (x - y) % 64 = x % 64 - y % 64 := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
  cases l with
  | zero => rw [Qaw, Qaw, Qaw, fB]
  | succ l => rw [Qax, Qax, Qax, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
def Qao : ℕ → ℕ
 | 0 => 0
 | L + 1 => 32 + 64 * Qao L
def QaL (K : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (_, lb) :: ag => (32 + K - lb) + 64 * QaL K ag
lemma QaP : ∀ (L x : ℕ), x < 64 ^ L →
  (x &&& Qao L = Qao L ↔ ∀ l < L, 32 ≤ Qae x l) := by
 intro L; induction L with
 | zero =>
  intro x hx
  have ev : x = 0 := by simp at hx; omega
  subst ev; simp [Qao]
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
  unfold Qao
  have hm : (32 + 64 * Qao L) % 64 = 32 := by omega
  have hd : (32 + 64 * Qao L) / 64 = Qao L := by omega
  rw [hm, hd, ih (x / 64) gx]
  have fC : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
  rw [fC (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  ·rintro ⟨h0, bC⟩ l hl
   cases l with
   | zero => rw [Qaw]; exact h0
   | succ l => rw [Qax]; exact bC l (Nat.lt_of_succ_lt_succ hl)
  ·intro h; exact ⟨by simpa [Qaw] using h 0 (Nat.zero_lt_succ L),
    fun l hl => by simpa [Qax] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma Qc5 (K : ℕ) (lanes : List (ℕ × ℕ))
  (hK : K ≤ 30) (jt : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
  QaL K lanes < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qae (QaL K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
 induction lanes with
 | nil => exact ⟨by simp [QaL], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  have hp := jt p (by simp)
  obtain ⟨hlt, c8⟩ := ih (fun q hq => jt q (List.mem_cons_of_mem _ hq))
  have hval : 32 + K - p.2 < 64 := by omega
  unfold QaL
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
  ·cases l with
   | zero => rw [Qaw]; simp only [List.getD_cons_zero]; omega
   | succ l =>
    rw [Qax]
    have dC : ((32 + K - p.2) + 64 * QaL K ag) / 64 = QaL K ag := by omega
    rw [dC]; simpa [List.getD_cons_succ] using c8 l (Nat.lt_of_succ_lt_succ hl)
lemma QaT {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Qet {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma QdQ {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma Qev {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
  (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
  (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qdn {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma QdP {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma Qeu {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u ||| x) ||| (v &&& y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma QeO {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u &&& x) ||| (v ||| y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qa5 {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
 have dB : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [dB] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def Qau (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma QeM (M a b : ℕ) : bopM M a b = bopM M b a := by
 simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma Qav (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QaF (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QbA {M M' : ℕ} (a7 : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) a7
 simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma Qa3 {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) h
 simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma Qb2 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
  (ha : Qau M' av (a &&& M')) (hb : Qau M' av (b &&& M'))
  (hz : z ∈ bopM M a b) :
  Qau M' av (z &&& M') ∨
  (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 by_cases h0 : z &&& M' = 0
 ·exact Or.inl (Or.inl h0)
 ·by_cases h1 : z &&& M' = M'
  ·exact Or.inl (Or.inr (Or.inl h1))
  ·rcases hz.1 with rfl | rfl
   ·rw [Qav] at h0 h1 ⊢
    rcases ha with fu | ha1 | ham
    ·simp [fu] at h0
    ·left; rw [ha1, Nat.and_comm, Qav]; simpa [Nat.and_self] using hb
    ·rcases hb with i9 | hb1 | hbm
     ·simp [i9] at h0
     ·left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
   ·rw [QaF] at h0 h1 ⊢
    rcases ha with fu | ha1 | ham
    ·left; rw [fu, Nat.zero_or]; exact hb
    ·rw [ha1, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])] at h1
     exact absurd rfl h1
    ·rcases hb with i9 | hb1 | hbm
     ·left; rw [i9, Nat.or_zero]; exact Or.inr (Or.inr ham)
     ·rw [hb1, Qa3 (by rw [Nat.and_assoc, Nat.and_self])] at h1
      exact absurd rfl h1
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma Qb1 {M M' : ℕ} (a7 : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
  (ha : Qau M' av (a &&& M')) (hz : z ∈ uopM M a) :
  Qau M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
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
def Qah (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma QaE (M' w : ℕ) : Qah M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
 unfold Qah; simp
theorem Qcm {M M' ac : ℕ} (a7 : M' &&& M = M')
  (dj : ac &&& M' ≠ 0) (dk : ac &&& M' ≠ M') :
  ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
   Qam (bopM M) (uopM M) ac zs s →
   (∀ w ∈ s, Qau M' av (w &&& M')) →
   ∃ m, m + (s.filter (fun w => Qah M' w = true)).card ≤ zs.length ∧
    QbI (bopM M') (uopM M') (ac &&& M') m av := by
 intro zs; induction zs with
 | nil =>
  intro s av bB ax
  change s = {ac} at bB; subst bB
  have hnf : Qah M' ac = false := by
   cases h : Qah M' ac
   ·rfl
   ·rcases (QaE M' ac).mp h with h0 | h1
    ·exact absurd h0 dj
    ·exact absurd h1 dk
  have bO : ({ac} : Finset ℕ).filter (fun w => Qah M' w = true) = ∅ := by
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
  have aQ : ∀ w ∈ ag, Qau M' av (w &&& M') := fun w hw =>
   ax w (hs ▸ Finset.mem_union_right _ hw)
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have bF : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have cP : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ca := ax a bF
   have cQ := ax b cP
   have b8 : (s.filter (fun w => Qah M' w = true)).card ≤
     (ag.filter (fun w => Qah M' w = true)).card +
     (if Qah M' a = true then 1 else 0) + (if Qah M' b = true then 1 else 0) := by
    rw [hs, Finset.filter_union]
    have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => Qah M' w = true))
     (ag.filter (fun w => Qah M' w = true))
    have aV : (({a, b} : Finset ℕ).filter (fun w => Qah M' w = true)).card ≤
      (if Qah M' a = true then 1 else 0) + (if Qah M' b = true then 1 else 0) := by
     rw [Finset.filter_insert, Finset.filter_singleton]
     split_ifs
     ·exact le_trans (Finset.card_insert_le _ _) (by simp)
     ·simp
     ·simp
     ·simp
    omega
   have be : ((insert z ag).filter (fun w => Qah M' w = true)).card =
     (ag.filter (fun w => Qah M' w = true)).card + (if Qah M' z = true then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => bN (Finset.mem_filter.mp hm).1)]
    ·simp
   have cR : Qah M' a = true → Qah M' b = true → Qah M' z = true := by
    intro cS hfb
    rw [QaE] at cS hfb ⊢
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    ·rw [Qav]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
    ·rw [QaF]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
   by_cases dD : Qah M' a = true ∨ Qah M' b = true ∨ Qah M' z = true
   ·have aS : Qau M' av (z &&& M') := by
     rcases dD with cS | hfb | hfz
     ·rcases (QaE M' a).mp cS with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qav, h0]; left; simp
       ·rw [QaF, h0, Nat.zero_or]; exact cQ
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qav, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact cQ
       ·rw [QaF, h1, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaE M' b).mp hfb with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qav, h0]; left; simp
       ·rw [QaF, h0, Nat.or_zero]; exact ca
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qav, h1, Nat.and_assoc, Nat.and_self]; exact ca
       ·rw [QaF, h1, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaE M' z).mp hfz with h0 | h1
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qau M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    refine ⟨m', ?_, hb'⟩
    simp only [List.length_cons]
    cases cS : Qah M' a <;> cases hfb : Qah M' b
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b8 be; omega
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b8 be; omega
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b8 be; omega
    ·have hfz := cR cS hfb
     simp only [cS, hfb, hfz, ↓reduceIte] at b8 be; omega
   ·push Not at dD
    obtain ⟨cS, hfb, hfz⟩ := dD
    have iA : Qah M' a = false := Bool.eq_false_iff.mpr cS
    have iB : Qah M' b = false := Bool.eq_false_iff.mpr hfb
    have iC : Qah M' z = false := Bool.eq_false_iff.mpr hfz
    simp only [iA, iB, iC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at b8 be
    rcases Qb2 av ca cQ hz with aS | ⟨a', ha', b', hb', dE, cH⟩
    ·have aL : ∀ w ∈ insert z ag, Qau M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
     obtain ⟨m', hm', fD⟩ := ih (insert z ag) av bC aL
     exact ⟨m', by simp only [List.length_cons]; omega, fD⟩
    ·have aL : ∀ w ∈ insert z ag, Qau M' (insert (z &&& M') av) (w &&& M') := by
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
   have c9 : Qah M' z = Qah M' a := by
    rw [bJ, Bool.eq_iff_iff, QaE, QaE, QbA a7]
    constructor
    ·rintro (h0 | h1)
     ·right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
     ·left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
    ·rintro (h0 | h1)
     ·right; simp [h0]
     ·left; simp [h1]
   have b8 : (s.filter (fun w => Qah M' w = true)).card ≤
     (ag.filter (fun w => Qah M' w = true)).card + (if Qah M' a = true then 1 else 0) := by
    rw [hs, Finset.filter_union, Finset.filter_singleton]
    have hu := Finset.card_union_le (if Qah M' a = true then {a} else ∅)
     (ag.filter (fun w => Qah M' w = true))
    split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
   have be : ((insert z ag).filter (fun w => Qah M' w = true)).card =
     (ag.filter (fun w => Qah M' w = true)).card + (if Qah M' a = true then 1 else 0) := by
    rw [Finset.filter_insert, c9]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => bN (Finset.mem_filter.mp hm).1)]
    ·simp
   by_cases cS : Qah M' a = true
   ·have aS : Qau M' av (z &&& M') := by
     rcases (QaE M' z).mp (c9 ▸ cS) with h0 | h1
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qau M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
   ·rcases Qb1 a7 av ca hz with aS | ⟨a', ha', cH⟩
    ·have aL : ∀ w ∈ insert z ag, Qau M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
     obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
     exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
    ·have aL : ∀ w ∈ insert z ag, Qau M' (insert (z &&& M') av) (w &&& M') := by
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
theorem QcA (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma QcV {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
  (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < l.length
 ·simp [h]
 ·simp [h]
lemma Qaq (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (loOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].1 else false := by
 rw [loOf, QcA, QcV]
lemma Qar (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (hiOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].2 else false := by
 rw [hiOf, QcA, QcV]
lemma Qi6 (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a &&& b) = loOf ad a &&& loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qaq, Qaq, Qaq]
 split_ifs <;> simp
lemma Qkg (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a ||| b) = loOf ad a ||| loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qaq, Qaq, Qaq]
 split_ifs <;> simp
lemma Qja (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a &&& b) = hiOf ad a &&& hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qar, Qar, Qar]
 split_ifs <;> simp
lemma Qkh (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a ||| b) = hiOf ad a ||| hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qar, Qar, Qar]
 split_ifs <;> simp
lemma Qi5 {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.1 = true) (a : ℕ) :
  loOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ loOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qaq, Qaq]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
lemma Qi9 {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.2 = true) (a : ℕ) :
  hiOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ hiOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qar, Qar]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
def QaC (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 (ak.filter fun b => M.testBit b && ac.testBit b).flatMap fun p =>
  (ak.filter fun b => M.testBit b && !ac.testBit b).map fun q => (p, q)
def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
 | [], _ => []
 | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * 37) % h.length) 0
def QbV (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def QaM (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 QbV (QaC M ac ak) ++ QaC M ac ak
lemma QgW (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
 | [], s, h => by simp [hdL] at h
 | x :: l, s, h => by
  simp only [hdL, List.length_cons] at h ⊢
  cases hx : hdP x
  ·rw [hx] at h; have := QgW r l (s + 1) h; omega
  ·rw [hx] at h
   rcases List.mem_cons.mp h with rfl | h
   ·omega
   ·have := QgW r l (s + 1) h; omega
lemma QgV {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
 unfold ixH at h
 split_ifs at h with hl
 ·simp at h
 ·obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  by_cases hb : t * 37 % (hdL P 0).length < (hdL P 0).length
  ·rw [List.getD_eq_getElem _ _ hb]
   have := QgW _ P 0 (List.getElem_mem hb); omega
  ·rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma QeF (P : List (ℕ × ℕ)) : (QbV P).length = if P.length ≤ 64 then 0 else 64 := by
 unfold QbV ixH; split_ifs <;> simp
lemma QgS {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ QbV P) : x ∈ P := by
 unfold QbV at h
 obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
 rw [List.getD_eq_getElem _ _ (QgV hr)]
 exact List.getElem_mem _
lemma Qcy (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaC M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fE
 simp only [QaC, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at fE
 rcases fE with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
 exact ⟨hMp, htp, hMq, htq⟩
lemma Qed (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaM M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fE
 rcases List.mem_append.mp fE with h | h
 ·exact Qcy M ac ak pq (QgS h)
 ·exact Qcy M ac ak pq h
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
theorem Qcx (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem QaY {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem QbE (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def Qc3 (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def QdI (ls a s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Qhf (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : Qc3 ls a b s = true := by
 unfold Qc3; simp only [brec]
 rcases h with rfl | h | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·subst h; simp [Nat.beq_eq]
 ·have iD : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
theorem QfB (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : QdI ls a s = true := by
 unfold QdI; simp only [brec]
 rcases h with rfl | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·have iD : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def Qas (d : Bool) (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem Qb4 (d : Bool) : Qas d [] = 0 := rfl
theorem Qa1 (d : Bool) (w : W) (ws : List W) : Qas d (w :: ws) = (wsep d w) ||| Qas d ws := rfl
theorem Qdd (d : Bool) (l1 l2 : List W) : Qas d (l1 ++ l2) = Qas d l1 ||| Qas d l2 := by
 induction l1 with
 | nil => simp [Qb4]
 | cons x xs ih => simp [Qa1, ih, Nat.or_assoc]
theorem QbG (d : Bool) (ws : List W) (r : ℕ) :
  (Qas d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
 induction ws with
 | nil => simp [Qb4]
 | cons w ws ih => simp [Qa1, ih]
def QbK (aj : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) aj)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (Qas true tl) (fun suf =>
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
def Qcu (aj : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) (QbK aj ws 0 0) true (Nat.beq (Qas false ws) aj)
def memW (z : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
  ws
theorem Qkf (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
  change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
  rw [brec, ih, List.map_cons, List.contains_cons]
  have hq : Nat.beq z x.tt = (z == x.tt) := rfl
  rw [hq]; cases z == x.tt <;> simp
def Qbc (ai z : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
   false (Nat.beq z ai))
  false (Nat.beq z 0)
theorem QcU {ai z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ ai) (hm : z ∉ ws.map W.tt) :
  Qbc ai z ws = true := by
 unfold Qbc; simp only [brec, Qkf]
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
theorem QeS (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def Qcn (ac : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt ac) (fun _ _ _ => false) t) ws
theorem Qea (ac : ℕ) (ws : List W) : Qcn ac ws = (ws.map W.tt == [ac]) := by
 cases ws with
 | nil => rfl
 | cons a t =>
  cases t with
  | nil => simp [Qcn]; rfl
  | cons _ _ => simp [Qcn]
def QbL (ac aw : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool)
   (orB (Nat.beq a.tt ac) (Nat.beq a.tt aw))
   (fun b t2 _ => List.rec (motive := fun _ => Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) ac) (Nat.beq (Nat.lor a.tt b.tt) ac))
    (fun _ _ _ => false) t2)
   t)
  ws
def QcC (ai ac aw : ℕ) (ws : List W) : Bool :=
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
theorem QdM (ws : List W) : lenW ws = ws.length := by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def Qco (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Qcu aj c)) chkS)
  (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (Qas false c) aj))
  chkT
def Qg6 (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (a b : W) (sa sb : ℕ) (pre mid ah : List W) (tt pz0 : ℕ) (z : W) (aF : ℕ) : Bool :=
  revK mid ah fun m => revK pre m fun r =>
   orB
    (Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
      (Qco aj false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) next tt pz0 (z :: r))
      (Nat.beq aF aj))
     (Nat.ble (Nat.sub sz 1) ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qco aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pza (z :: a :: r))
        (Nat.beq (Nat.lor aF sa) aj))
       (Nat.beq (Nat.land pza af) af))
     (Nat.ble sz ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qco aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pzb (z :: b :: r))
        (Nat.beq (Nat.lor aF sb) aj))
       (Nat.beq (Nat.land pzb af) af))
     (Nat.ble sz ae))
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive := fun _ => Bool) false
       (Qco aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pzab (z :: a :: b :: r))
       (Nat.beq (Nat.land pzab af) af))
     (Nat.ble (Nat.succ sz) ae))))
def Qfu (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) ap) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) ap) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor ao (Qas d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun aF =>
    Qg6 aj af d ae sz next a b sa sb pre mid ah tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ aF)
def Qft (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt : ℕ) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) ap) fun x =>
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) ap) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (Qfu aj af d ae sz next a b sa sb ao pre mid ah ap tt x y zc pz0)
    (Qbc ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def bOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) ap) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (Qft ai aj af d ae sz pz next ws a b sa sb ao pre mid ah ap tt)
   (Qc3 ls a.tt b.tt tt)
def QdH (ls a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) true
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) (Nat.beq ls 0) true (Nat.beq a ls)) true (Nat.beq b ls))
  (Nat.ble (Nat.lor a b) ls)
def Qfb (aj af ae sz : ℕ) (a b : W) (sa sb pz0 aF : ℕ) : Bool :=
 orB (Nat.beq (Nat.lor aF sa) aj) (orB (Nat.beq (Nat.lor aF sb) aj) (orB (Nat.beq aF aj)
  (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) af) af)
   (Nat.ble (Nat.succ sz) ae))))
theorem QdR {aj af : ℕ} {d : Bool} {ae sz : ℕ} {next : ℕ → ℕ → List W → Bool}
  {a b : W} {sa sb : ℕ} {pre mid ah : List W} {tt pz0 : ℕ} {z : W} {aF : ℕ}
  (h : Qfb aj af ae sz a b sa sb pz0 aF = false) :
  Qg6 aj af d ae sz next a b sa sb pre mid ah tt pz0 z aF = false := by
 unfold Qfb at h
 simp only [QbE, brec, Bool.or_eq_false_iff] at h
 obtain ⟨h1, h2, h3, h4⟩ := h
 unfold Qg6
 simp only [Qcx, brec, QeS, QbE, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_or]
 cases h5 : Nat.ble (Nat.succ sz) ae
 ·rfl
 ·rw [h5] at h4; simp only [↓reduceIte] at h4; rw [h4]; rfl
def preA (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfb aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b)))
    (Nat.lor (Nat.lor ao (Qas d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af))
  (Qc3 ls a.tt b.tt (Nat.land a.tt b.tt))
def preO (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfb aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b)))
    (Nat.lor (Nat.lor ao (Qas d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af))
  (Qc3 ls a.tt b.tt (Nat.lor a.tt b.tt))
theorem Qfd {p g f k q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = false)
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
  (Qg6 aj af d ae sz next a b sa sb pre mid ah tt (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor x y))
   ⟨tt, lo, hi, Nat.land lo (Nat.xor lo hi), Nat.xor lo hi, x, y, Nat.lor x y⟩
   (Nat.lor (Nat.lor ao (Qas d ah)) (Bool.rec (motive := fun _ => ℕ) (Nat.land lo (Nat.xor lo hi)) (Nat.xor lo hi) d)))
  (Qbc ai tt ws)
theorem QeB {p g x q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = true) :
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false x g) p) = x := by
 cases p
 ·exact Bool.noConfusion h
 ·cases g
  ·exact Bool.noConfusion h
  ·rfl
theorem Qjy (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah false := by
 cases h : preA aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preA at h
  unfold bOne Qft Qfu
  simp only [Qcx]
  exact (Qfd h fun hq => QdR hq).symm
 ·unfold preA at h
  unfold bOne Qft Qfu bNew
  simp only [Qcx]
  exact (QeB h).symm
theorem Qjx (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
   (preO aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah true := by
 cases h : preO aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preO at h
  unfold bOne Qft Qfu
  simp only [Qcx]
  exact (Qfd h fun hq => QdR hq).symm
 ·unfold preO at h
  unfold bOne Qft Qfu bNew
  simp only [Qcx]
  exact (QeB h).symm
def bIn2 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (b : W) (ah : List W) (ih : List W → ℕ → Bool) (mid : List W) (ao : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b))) true
   (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
    (preO aj af d ae sz ls pz a b sa (wsep d b) ao ah)))
  true
  (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa (wsep d b) ao ah))
def QdS (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (ao : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun b ah ih mid ao =>
   Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b)))
    (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah ih mid ao) (QdH ls a.tt b.tt))
  rem mid ao
def Qff (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ag ih pre al =>
   st (wsep d a) fun sa =>
    Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al sa)) true
     (QdS ai aj af d ae sz ls pz next ws a sa pre ag [] al))
  rem pre al
def Qkn (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (al : ℕ) (pre ah : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor aj a.lo) fun zlo =>
   st (Nat.xor aj a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor al (Qas d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun aF =>
    revK pre ah fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Qco aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq aF aj))
          (Nat.ble sz ae))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Qco aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza af) af))
          (Nat.ble (Nat.succ sz) ae)))
def Qkm (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) (tt : ℕ) : Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (Qkn aj af d ae sz next a al pre ah tt pz0)
    (Qbc ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def uOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) : Bool :=
 st (Nat.xor ai a.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (Qkm ai aj af d ae sz pz next ws a al pre ah tt)
   (QdI ls a.tt tt)
def uAux (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ah ih pre al =>
   Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al (wsep d a))) true
    (uOne ai aj af d ae sz ls pz next ws a al pre ah))
  rem pre al
def Qfw (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun ae =>
      orB (Qcn ac ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (Qff ai aj af true ae sz ls pz next ws ws [] 0)
               (uAux ai aj af true ae sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (Qff ai aj af false ae sz ls pz next ws ws [] 0)
            (Nat.beq (Qas false ws) aj))
          (Nat.beq sz (Nat.succ ae)))
def Qbw (step source packed n : ℕ) : Prop :=
 ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def QbT (s x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => QbT s x n ||| (x >>> (n*s))
def Qcs (s x : ℕ) : ℕ → ℕ → ℕ
 | 0, n => QbT s x n
 | f+1, n =>
  if n ≤ 1 then QbT s x n else
  let h := n/2
  let a := Qcs s x f h
  let b := a ||| (a >>> (h*s))
  if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def QgT (step n x : ℕ) : ℕ := Qcs step x 5 n
def Qad (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => Qad d n ||| 2 ^ (n*d)
def QbC (rowStarts d x : ℕ) : ℕ := rowStarts &&& QgT 1 d x
def QbD (n d x : ℕ) : ℕ := (2^d-1) &&& QgT d n x
def Qat (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def Qbh (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && t.testBit b
def QaW (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && !t.testBit b
def Qan : List W → ℕ × ℕ
 | [] => (0,0)
 | w :: ag =>
  let c := Qan ag
  (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def Qbe (dup : ℕ) (w : W) : ℕ × ℕ :=
 let u := w.s1 ^^^ (w.s1 &&& dup)
 let p := u &&& w.s0
 (p,u ^^^ p)
def Qc2 (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def QeV (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def Qa8 (dup : ℕ) : List W → ℕ × ℕ
 | [] => (0,0)
 | w::ws =>
  let x := Qbe dup w
  let tail := Qa8 dup ws
  if x.1 == 0 || x.2 == 0 then tail else QeV x tail
def Qbv (ws : List W) := Qa8 (Qan ws).2 ws
def QbJ (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
 w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def Qc9 (n d rowStarts : ℕ) (ws : List W) : Bool :=
 let a := Qbv ws
 (QbC rowStarts d a.1 &&& QbC rowStarts d a.2 == 0) &&
 (QbD n d a.1 &&& QbD n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem Qci {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def Qba (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def Qbo (dup : ℕ) (ws : List W) : ℕ × ℕ :=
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
def Qdr (d L H cm a3 : ℕ) (ws : List W) : Bool :=
 stP (Qba ws) fun _ dp => stT dp fun dup =>
  stP (Qbo dup ws) fun a1 a2 => stT (Nat.land a1 a3) fun x => stT (Nat.land a2 a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)
def QaB (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (Qad d n) (Nat.pow 2 d)) 1
def Qak (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1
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
def Qct (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 stP (Qba ws) fun _ dp => stT dp fun dup =>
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
def Qe5 (d L H cm a3 RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
 Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
  (fun _ ih vs A B C E => vAcc (vR0 d L H cm a3 RS ih vs A B C E) vs 0 0 0 0)
def Qfy (fuel d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 stP (Qba ws) fun u1 u2 =>
   vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => Qe5 d L H cm a3 RS fuel vs 0 0 0 0) ws []
def Qdq (ai ac k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (Qbh ai ac (List.range 36)).length fun n =>
     stT (QaW ai ac (List.range 36)).length fun d =>
     stT (QaB n d) fun H => stT (Qak n d) fun a3 =>
     stT (Nat.xor a3 H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (Qad d n) fun RS => Qfy 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qct d L H cm a3 D ws))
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
def Qfa (d L H cm a3 RS D : ℕ) (ws : List W) : Bool := covK (gPos D) (rEnd d L H cm a3 RS) ws [] 0 0
def gNx (D V : ℕ) (g : W → ℕ) (w : W) : ℕ :=
 stT (g w) fun x => vCol (Nat.land x (Nat.shiftRight w.s0 D)) (Nat.land x (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V
def Qe9 (d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 covK (gAll D) (fun _ a b => stT (ndf a b) fun U =>
  Bool.rec (motive := fun _ => Bool) false
   (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd d L H cm a3 RS) ws [] 0 0) ws [] 0 0)
   (covK (gCol D U) (rEnd d L H cm a3 RS) ws [] 0 0)) ws [] 0 0
def rrG (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (ai ac : ℕ) (ws : List W) : Bool :=
 stT (Qbh ai ac (List.range 36)).length fun n =>
 stT (QaW ai ac (List.range 36)).length fun d =>
 stT (QaB n d) fun H => stT (Qak n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qad d n) fun RS =>
 Bool.rec (motive := fun _ => Bool) true (T d L H cm a3 RS D ws) (Nat.ble 1 d)
def Qdp (aj ai ac k : ℕ) (ws : List W) : Bool :=
 stT (lenW ws) fun l =>
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (Qdq ai ac k ws)
   (Bool.rec (motive := fun _ => Bool) (rrG Qe9 ai ac ws) true (Nat.beq (Qas false ws) aj))
   (Nat.beq k l))
  (rrG Qfa ai ac ws)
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
theorem Qg2 (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (a b : ℕ), covL k ws a b =
  k (Nat.lor a (Qba ws).1) (Nat.lor b (Nat.lor (Qba ws).2 (Nat.land a (Qba ws).1)))
 | [], a, b => by
  show k a b = k (a ||| 0) (b ||| (0 ||| (a &&& 0)))
  simp
 | w :: ws, a, b => by
  have e : Qba (w :: ws) = (Nat.lor w.s1 (Qba ws).1, Nat.lor (Nat.land w.s1 (Qba ws).1) (Qba ws).2) := by
   have h : Qba (w :: ws) = stP (Qba ws) fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd) := rfl
   rw [h, Qci, QaY, QaY]
  show covL k ws (Nat.lor a w.s1) (Nat.lor b (Nat.land a w.s1)) = _
  rw [Qg2 k ws, e]
  congr 1 <;> apply Nat.eq_of_testBit_eq <;> intro i
  ·show ((a ||| w.s1) ||| (Qba ws).1).testBit i = (a ||| (w.s1 ||| (Qba ws).1)).testBit i
   rw [Nat.or_assoc]
  ·show ((b ||| (a &&& w.s1)) ||| ((Qba ws).2 ||| ((a ||| w.s1) &&& (Qba ws).1))).testBit i =
    (b ||| (((w.s1 &&& (Qba ws).1) ||| (Qba ws).2) ||| (a &&& (w.s1 ||| (Qba ws).1)))).testBit i
   simp only [Nat.testBit_lor, Nat.testBit_land]
   cases a.testBit i <;> cases b.testBit i <;> cases w.s1.testBit i <;> cases (Qba ws).1.testBit i <;>
    cases (Qba ws).2.testBit i <;> rfl
theorem Qeo (B dup : ℕ) (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (x y : ℕ), frcL B dup k ws x y =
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
   rw [h, Qci]
   simp only [QaY]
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
  ·exact Qeo B dup k ws x y
  ·cases Nat.ble B q
   ·exact Qeo B dup k ws x y
   ·show frcL B dup k ws (Nat.lor x p) (Nat.lor y q) = k (Nat.lor x (Nat.lor p (Qbt B dup ws).1)) (Nat.lor y (Nat.lor q (Qbt B dup ws).2))
    rw [Qeo B dup k ws]
    have o : ∀ a b c : ℕ, Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc
    rw [o, o]
def Qem (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 covL (fun _ b => stT b fun dup => frcL (Nat.pow 2 D) dup (fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) a3) fun x => stT (Nat.land (Nat.shiftRight a2 D) a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)) ws 0 0) ws 0 0
theorem Qe2 (d L H cm a3 D : ℕ) (ws : List W) : Qem d L H cm a3 D ws = Qct d L H cm a3 D ws := by
 have z : ∀ x : ℕ, Nat.lor 0 x = x := Nat.zero_or
 have z2 : ∀ x : ℕ, Nat.lor x 0 = x := Nat.or_zero
 have z3 : ∀ x : ℕ, Nat.land 0 x = 0 := Nat.zero_and
 unfold Qem Qct
 rw [Qg2, Qci]
 simp only [QaY, Qci, Qeo, z, z2, z3]
structure KC where
 d : ℕ
 L : ℕ
 H : ℕ
 cm : ℕ
 a3 : ℕ
 RS : ℕ
 D : ℕ
def QkP (ai ac : ℕ) : KC :=
 stT (Qbh ai ac (List.range 36)).length fun n =>
 stT (QaW ai ac (List.range 36)).length fun d =>
 stT (QaB n d) fun H => stT (Qak n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qad d n) fun RS => ⟨d, L, H, cm, a3, RS, D⟩
def Qej (aj ai ac k : ℕ) (ws : List W) : Bool :=
 match QkP ai ac with
 | ⟨d, L, H, cm, a3, RS, D⟩ =>
  stT (lenW ws) fun l =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (Qfy 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qem d L H cm a3 D ws))
      (Nat.beq k (Nat.succ l)))
     (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true (Qe9 d L H cm a3 RS D ws) (Nat.ble 1 d)) true (Nat.beq (Qas false ws) aj))
     (Nat.beq k l))
    (Bool.rec (motive := fun _ => Bool) true (Qfa d L H cm a3 RS D ws) (Nat.ble 1 d))
    (Nat.beq (Nat.succ k) l)
theorem QeZ (aj ai ac k : ℕ) (ws : List W) : Qej aj ai ac k ws = Qdp aj ai ac k ws := by
 unfold Qej QkP Qdp Qdq rrG
 simp only [QaY, Qe2]
def Qek (aj ai ac k : ℕ) (ws : List W) : Bool := Qej aj ai ac k ws
lemma QgU (c w : Bool) (h : !w = true) : !(c && w) = true := by
 cases c <;> simp_all
def Qch (ai ac aw aj af : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
  (fun _ _ ws => Qcn ac ws)
  (fun k ih =>
   Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => QbL ac aw ws)
    (fun k1 _ =>
     Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
      (fun _ _ ws => QcC ai ac aw ws)
      (fun k2 _ ls pz ws => Qek aj ai ac (k2+3) ws && Qfw ai ac aj af (Nat.succ (Nat.succ k2)) ih ls pz ws)
      k1)
    k)
def rOfW (pre mid ah : List W) : List W := pre.reverse ++ (mid.reverse ++ ah)
def QbX (aj : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
 if chkT then (if Nat.beq (Qas false c) aj then [⟨ls, pz, c⟩] else [])
 else if chkS then (if Qcu aj c then [⟨ls, pz, c⟩] else [])
 else [⟨ls, pz, c⟩]
theorem Qec (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
  Qco aj chkT chkS next ls pz c = (QbX aj chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
 unfold Qco QbX; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (Qas false c) aj <;> cases Qcu aj c <;> simp
def Qa0 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb ao : ℕ) (r ah : List W) (ap : Bool) : List St :=
  let tt := if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !Qc3 ls a.tt b.tt tt then [] else
  let x := if ap then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if ap then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbc ai tt ws then [] else
  let zlo := if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let aF := Nat.lor (Nat.lor ao (Qas d ah)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) ae && Nat.beq aF aj then QbX aj false (d && Nat.beq sz ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz ae && Nat.beq (Nat.land pza af) af && Nat.beq (Nat.lor aF sa) aj
   then QbX aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz ae && Nat.beq (Nat.land pzb af) af && Nat.beq (Nat.lor aF sb) aj
   then QbX aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pzab af) af
   then QbX aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pzab (nw :: a :: b :: r) else [])
def Qbi (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  List W → List W → ℕ → List St
 | [], _, _ => []
 | b :: ah, mid, ao =>
  let sb := wsep d b
  let r := rOfW pre mid ah
  Qa0 ai aj af d ae sz ls pz ws a b sa sb ao r ah false ++
  Qa0 ai aj af d ae sz ls pz ws a b sa sb ao r ah true ++
  Qbi ai aj af d ae sz ls pz ws a sa pre ah (b :: mid) (Nat.lor ao sb)
def Qa2 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ag, pre, al =>
  let sa := wsep d a
  Qbi ai aj af d ae sz ls pz ws a sa pre ag [] al ++
  Qa2 ai aj af d ae sz ls pz ws ag (a :: pre) (Nat.lor al sa)
def Qb9 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (al : ℕ) (r ah : List W) : List St :=
  let tt := Nat.xor ai a.tt
  if !QdI ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbc ai tt ws then [] else
  let zlo := Nat.xor aj a.lo
  let zhi := Nat.xor aj a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let aF := Nat.lor (Nat.lor al (Qas d ah)) (if d then a.s1 else zs0)
  (if Nat.ble sz ae && Nat.beq aF aj
   then QbX aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pza af) af
   then QbX aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pza (nw :: a :: r) else [])
def Qen (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ah, pre, al =>
  Qb9 ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah ++
  Qen ai aj af d ae sz ls pz ws ah (a :: pre) (Nat.lor al (wsep d a))
def Qdm (ai aj af : ℕ) (nk : ℕ) (st0 : St) : List St :=
 let sz := lenW st0.ws
 let ae := Nat.succ nk
 if Nat.beq sz (Nat.succ ae) then
  if Nat.beq (Qas false st0.ws) aj then Qa2 ai aj af false ae sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  Qa2 ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  Qen ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma QcI {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
  (if c = true then l else []).any f = (c && l.any f) := by
 cases c <;> simp
theorem Qg5 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) :
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah ap =
   (Qa0 ai aj af d ae sz ls pz ws a b sa sb ao (rOfW pre mid ah) ah ap).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold bOne Qft Qfu Qg6 Qa0 rOfW
 simp only [Qcx, brec, QeS, QbE, Qec]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·cases Qc3 ls a.tt b.tt (Nat.land a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbc ai (Nat.land a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcI, hd, Bool.and_assoc]
 ·cases Qc3 ls a.tt b.tt (Nat.lor a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbc ai (Nat.lor a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcI, hd, Bool.and_assoc]
theorem Qeg {ls a b : ℕ} (h : QdH ls a b = false) :
  Qc3 ls a b (Nat.land a b) = false ∧ Qc3 ls a b (Nat.lor a b) = false := by
 unfold QdH at h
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
   unfold Qc3
   rw [bv, iE, h1, h2, h]
   exact ⟨rfl, rfl⟩
  ·rw [h1, h2] at h; exact absurd h (by simp)
 ·rw [h1] at h; exact absurd h (by simp)
theorem Qg7 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  ∀ rem mid ao,
   QdS ai aj af d ae sz ls pz next ws a sa pre rem mid ao =
    (Qbi ai aj af d ae sz ls pz ws a sa pre rem mid ao).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons b ah ih =>
  intro mid ao
  change Bool.rec (motive := fun _ => Bool)
   (QdS ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)))
   (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdS ai aj af d ae sz ls pz next ws a sa pre ah) mid ao)
   (QdH ls a.tt b.tt) = _
  cases hp : QdH ls a.tt b.tt
  ·show QdS ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)) = _
   rw [ih]
   obtain ⟨h1, h2⟩ := Qeg hp
   have k1 : Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false = [] := by
    unfold Qa0; simp only [Bool.false_eq_true, ↓reduceIte, h1, Bool.not_false]
   have k2 : Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true = [] := by
    unfold Qa0; simp only [↓reduceIte, h2, Bool.not_false]
   simp only [Qbi, k1, k2, List.nil_append]
  show bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdS ai aj af d ae sz ls pz next ws a sa pre ah) mid ao = _
  unfold bIn2
  rw [Qjy, Qjx, brec, brec, ih, Qg5, Qg5]
  simp only [Qbi, List.any_append]
  cases (Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false).any (fun s => next s.ls s.pz s.ws) <;>
  cases (Qa0 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qg4 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   Qff ai aj af d ae sz ls pz next ws rem pre al =
    (Qa2 ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ag ih =>
  intro pre al
  change st (wsep d a) (fun sa =>
   Bool.rec (motive := fun _ => Bool)
    (Qff ai aj af d ae sz ls pz next ws ag (a :: pre) (Nat.lor al sa)) true
    (QdS ai aj af d ae sz ls pz next ws a sa pre ag [] al)) = _
  rw [Qcx, brec, ih, Qg7]
  simp only [Qa2, List.any_append]
  cases (Qbi ai aj af d ae sz ls pz ws a (wsep d a) pre ag [] al).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qju (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (al : ℕ) (pre ah : List W) :
  uOne ai aj af d ae sz ls pz next ws a al pre ah =
   (Qb9 ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold uOne Qkm Qkn Qb9
 simp only [Qcx, brec, QeS, QbE, Qec]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases QdI ls a.tt (Nat.xor ai a.tt)
 ·simp
 ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  cases Nat.beq (Nat.land (Nat.sub pz a.c) af) af
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Qbc ai (Nat.xor ai a.tt) ws
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, QcI, hd, Bool.and_assoc]
theorem Qjv (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   uAux ai aj af d ae sz ls pz next ws rem pre al =
    (Qen ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ah ih =>
  intro pre al
  change Bool.rec (motive := fun _ => Bool)
   (uAux ai aj af d ae sz ls pz next ws ah (a :: pre) (Nat.lor al (wsep d a))) true
   (uOne ai aj af d ae sz ls pz next ws a al pre ah) = _
  rw [brec, ih, Qju]
  simp only [Qen, List.any_append]
  cases (Qb9 ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qe8 (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
  Qfw ai ac aj af nk next st0.ls st0.pz st0.ws =
   (Qcn ac st0.ws || (Qdm ai aj af nk st0).any (fun s => next s.ls s.pz s.ws)) := by
 unfold Qfw Qdm
 simp only [Qcx, QbE, brec, Qg4, Qjv]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 ·simp [List.any_append]
 ·cases Nat.beq (Qas false st0.ws) aj <;> simp
theorem Qac (ai ac aw aj af k : ℕ) (L : List St)
  (h1 : L.all (fun s => !Qcn ac s.ws) = true)
  (h2 : (L.flatMap (Qdm ai aj af (k + 2))).all
   (fun s => !Qch ai ac aw aj af (k + 2) s.ls s.pz s.ws) = true) :
  L.all (fun s => !Qch ai ac aw aj af (k + 3) s.ls s.pz s.ws) = true := by
 rw [List.all_eq_true]; intro s hs
 change !(Qek aj ai ac (k+3) s.ws && Qfw ai ac aj af (k + 2) (Qch ai ac aw aj af (k + 2)) s.ls s.pz s.ws) = true
 apply QgU
 rw [Qe8]
 have iF : Qcn ac s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
 rw [iF, Bool.false_or, Bool.not_eq_true']
 cases h : (Qdm ai aj af (k + 2) s).any (fun c => Qch ai ac aw aj af (k + 2) c.ls c.pz c.ws)
 ·rfl
 ·exfalso
  obtain ⟨c, hc, cA⟩ := List.any_eq_true.mp h
  have hm : c ∈ L.flatMap (Qdm ai aj af (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
  have := List.all_eq_true.mp h2 c hm
  simp [cA] at this
def sumC (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def QbF (aj af aq k : ℕ) (l : List W) : Bool :=
 !l.isEmpty && Nat.ble l.length (k + 1) &&
 Nat.beq (Nat.land (Nat.sub aq (sumC l)) af) af &&
 Nat.beq (Qas (!Nat.beq l.length (k + 1)) l) aj &&
 (if Nat.beq l.length k then Qcu aj l else true)
end FastEval
section Soundness
def QdO (x L : ℕ) (P : ℕ → Prop) : Prop :=
 x < 64 ^ L ∧ ∀ l < L, Qae x l ≤ 1 ∧ (Qae x l = 1 → P l)
structure WWF (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
 sub : w.tt &&& M = w.tt
 hlo : w.lo = loOf ad w.tt
 hhi : w.hi = hiOf ad w.tt
 hs1 : w.s1 = w.lo ^^^ w.hi
 hs0 : w.s0 = w.lo &&& w.s1
 ha : QdO w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
 hb : QdO w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
 hc : w.c = w.a ||| w.b
lemma QaO {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) :
  QdO w.c lanes.length (fun l => Qah (lanes.getD l (0, 0)).1 w.tt = true) := by
 refine ⟨hw.hc ▸ Qa5 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
 rw [hw.hc, QbN]
 have ⟨ha1, haP⟩ := hw.ha.2 l hl
 have ⟨hb1, hbP⟩ := hw.hb.2 l hl
 obtain ⟨h1, h2⟩ := Qet ha1 hb1
 refine ⟨h1, fun he => (QaE _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 ·exact Or.inl (haP ha)
 ·exact Or.inr (hbP hb)
lemma Qaz {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s0.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 && !w.tt.testBit ad[r].2) else false := by
 rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qaq, Qar]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma Qby {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  (w.hi &&& w.s1).testBit r = if h : r < ad.length then (!w.tt.testBit ad[r].1 && w.tt.testBit ad[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qaq, Qar]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma QaH {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s1.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 != w.tt.testBit ad[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, Qaq, Qar]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma Qkk {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [Qav, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, Qi6]
 ·rw [ha.hhi, hb.hhi, Qja]
 ·refine ⟨Qa5 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
  rw [QbN]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := Qet u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qav]
  rcases h2 he with h | h
  ·rw [uP h, Nat.zero_and]
  ·rw [vP h, Nat.and_zero]
 ·refine ⟨QaT ha.hb.1, fun l hl => ?_⟩
  rw [Qa4]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := QdQ u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qav, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma QkW {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [QaF, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, Qkg]
 ·rw [ha.hhi, hb.hhi, Qkh]
 ·refine ⟨QaT ha.ha.1, fun l hl => ?_⟩
  rw [Qa4]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := QdQ u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaF, uP (h2 he).1, vP (h2 he).2]; rfl
 ·refine ⟨Qa5 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
  rw [QbN]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := Qet u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaF]
  rcases h2 he with h | h
  ·rw [uP h, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]
  ·rw [vP h, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]
lemma Qkj {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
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
 ·rw [ha.hlo, Qi5 (fun pq h => (gJ pq h).1)]
 ·rw [ha.hhi, Qi9 (fun pq h => (gJ pq h).2)]
 ·rw [ha.hs1]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_xor]
  cases (2 ^ ad.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 ·rw [ha.hs1, ha.hlo, ha.hhi]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qaq, Qar]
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
lemma QcW {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M ad lanes a) (hb : WWF M ad lanes b) (ap : Bool) :
  ∀ l < lanes.length,
   let za := if ap then a.a &&& b.a else a.a ||| b.a
   let zb := if ap then a.b ||| b.b else a.b &&& b.b
   let zc := za ||| zb
   Qae (a.c &&& b.c) l ≤ Qae zc l := by
 intro l hl
 have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
 have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
 rw [ha.hc, hb.hc]
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa4, QbN]
 ·exact Qdn h1 h2 h3 h4
 ·exact QdP h1 h2 h3 h4
lemma Qjg (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qe6 (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
  (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 revert hd; simp only [Nat.testBit_xor, hp, hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma Qcw (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = true ∧ z.testBit q = false) :
  (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma QeN (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = false ∧ z.testBit q = true) :
  (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qbl {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {ws : List W} (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) :
  Qas true ws = 2 ^ ad.length - 1 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbG, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 ≠ ac.testBit ad[r].2 := by simp [cT.2.1, cT.2.2.2]
  obtain ⟨t, ht, hd⟩ := QcD (fun w => w.testBit ad[r].1 ≠ w.testBit ad[r].2)
   iG (Qjg M ad[r].1 ad[r].2) (Qe6 M ad[r].1 ad[r].2 cT.1 cT.2.2.1) h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s1.testBit r = true
  rw [QaH (bu w hw)]; simp [hr, hd]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep true w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s1.testBit r = true at d0
   rw [QaH (bu w hw)] at d0; simp [hr] at d0
lemma Qbm {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bv : zs.length ≤ k) (hc : ws.length = k + 1) :
  Qas false ws = 2 ^ ad.length - 1 := by
 have cd := Qay h
 rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
 have bJ : zs.length = k := by omega
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbG, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 = true ∧ ac.testBit ad[r].2 = false := ⟨cT.2.1, cT.2.2.2⟩
  obtain ⟨t, ht, hd⟩ := Qbr (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
   iG (Qcw M ad[r].1 ad[r].2) h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s0.testBit r = true
  rw [Qaz (bu w hw)]; simp [hr, hd.1, hd.2]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep false w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s0.testBit r = true at d0
   rw [Qaz (bu w hw)] at d0; simp [hr] at d0
theorem Qbu {M ac : ℕ} {ad : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false) :
  ∀ (zs : List ℕ) (s : Finset ℕ), Qam (bopM M) (uopM M) ac zs s → s.card = zs.length →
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
  have fF := Qay bC; rw [Finset.card_insert_of_notMem bN] at fF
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
     ⟨cT.2.1, cT.2.2.2⟩ (Qcw M ad[r].1 ad[r].2) bC bq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    ·rcases Qcw M ad[r].1 ad[r].2 a b w hz hd with h1 | h2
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
        rcases Qcw M ad[r].1 ad[r].2 a b w hz dt with h1 | h2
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
         rcases QeN M ad[r].1 ad[r].2 a b w hz io with h1 | h2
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
    ⟨cT.2.1, cT.2.2.2⟩ (Qcw M ad[r].1 ad[r].2) bC bq
   rcases Finset.mem_insert.mp hw with rfl | hw'
   ·right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
    rw [bJ, Nat.testBit_xor, Nat.testBit_xor, cT.1, cT.2.2.1] at hd
    cases ha1 : a.testBit ad[r].1 <;> cases ha2 : a.testBit ad[r].2 <;> simp_all
   ·exact Or.inl ⟨w, hw', hd⟩
lemma Qcq {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (ag : List W) (bu : ∀ w ∈ ag, WWF M ad lanes w)
  (R S : Finset ℕ) (r0 sA : ℕ)
  (hR : R ⊆ (ag.map W.tt).toFinset) (hS : S ⊆ (ag.map W.tt).toFinset)
  (bK : ∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
   (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
   (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true))
  (hhi : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (Qas true ag)) (2 ^ ad.length - 1) = true := by
 rw [Nat.beq_eq, QaN, QaN]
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
   change w.s1.testBit r = true; rw [QaH (bu w hw)]; simp [hr, hu1, hu2]
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaH (bu w hw)]; simp [hr, hu1, hu2]
 ·simp only [hr, decide_false]
  have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
  have h3 : ag.any (fun w => (wsep true w).testBit r) = false := by
   cases hq : ag.any (fun w => (wsep true w).testBit r)
   ·rfl
   ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp hq
    change w.s1.testBit r = true at d0
    rw [QaH (bu w hw)] at d0; simp [hr] at d0
  simp [h1, h2, h3]
lemma QcJ {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
  ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
  ∀ (R S : Finset ℕ) (r0 sA : ℕ),
   R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
   (∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
    (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
    (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true)) →
   (∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
   QbK (2 ^ ad.length - 1) ws r0 sA = true := by
 intro ws; induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ bK hhi
  have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
  have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1) = true
  rw [Nat.beq_eq, QaN]; apply Nat.eq_of_testBit_eq; intro r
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
  change (stT (Nat.land w.hi w.s1) (fun wA => stT (Qas true ag) (fun suf =>
   fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (orB
     (Bool.rec false (QbK (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Bool.rec false (QbK (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1))))
     (Bool.rec false (QbK (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (QbK (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1))))) r0 sA = true
  simp only [QaY, Qcx, brec]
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
    rw [QaN, Nat.testBit_lor, Qaz bs]; simp [h1, h2, hlt]
   have c0 : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < ad.length := by omega
    rw [QaN, Nat.testBit_lor, Qa6, Qby bs]; simp [h1, h2, hlt]
   have dF : w.tt ∉ S → ∀ r (hr : r < ad.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
     (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro fG r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; rw [QaN, Nat.testBit_lor, h1]; rfl
    ·right; left; exact h2
    ·by_cases huw : u = w.tt
     ·subst huw; left; rw [QaN, Nat.testBit_lor, Qaz bs]; simp [hr, hu1, hu2]
     ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    ·right; right; right; exact ⟨u, hu, hu1, hu2⟩
   have dG : w.tt ∉ R → ∀ r (hr : r < ad.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
     (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro ip r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; exact h1
    ·right; left; rw [QaN, Nat.testBit_lor, h2]; rfl
    ·right; right; left; exact ⟨u, hu, hu1, hu2⟩
    ·by_cases huw : u = w.tt
     ·subst huw; right; left; rw [QaN, Nat.testBit_lor, Qa6, Qby bs]; simp [hr, hu1, hu2]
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
     ·right; left; rw [QaN, Nat.testBit_lor, h2]; rfl
     ·by_cases huw : u = w.tt
      ·subst huw; left; rw [← gM, QaN, Nat.testBit_lor, Qaz bs]; simp [hr, hu1, hu2]
      ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     ·by_cases huw : u = w.tt
      ·subst huw; right; left; rw [QaN, Nat.testBit_lor, Qa6, Qby bs]; simp [hr, hu1, hu2]
      ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    have cW := Qcq ag aG (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
      ·left; rw [QaN, Nat.testBit_lor, h1]; rfl
      ·right; left; exact h2
      ·by_cases huw : u = w.tt
       ·subst huw; left; rw [QaN, Nat.testBit_lor, Qaz bs]; simp [hr, hu1, hu2]
       ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      ·by_cases huw : u = w.tt
       ·subst huw; right; left; rw [← gN, QaN, Nat.testBit_lor, Qa6, Qby bs]; simp [hr, hu1, hu2]
       ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     have cW := Qcq ag aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) cB cz
     simp only [cW, ↓reduceIte]
     exact ih cV.2 aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) (br.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) cB cz
    ·simp only [hs1, Bool.false_eq_true, ↓reduceIte, QbE, Bool.or_eq_true]
     by_cases fG : w.tt ∈ S
     ·right
      have ip : w.tt ∉ R := Finset.disjoint_right.mp br fG
      have b3 : R ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => ip (he ▸ hu)))
      have cW := Qcq ag aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) b3 (aA S hS) (dG ip) c0
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       b3 (aA S hS) (br.mono_right (Finset.erase_subset _ _)) (dG ip) c0
     ·left
      have bz : S ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => fG (he ▸ hu)))
      have cW := Qcq ag aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA (aA R hR) bz (dF fG) cz
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA
       (aA R hR) bz (br.mono_left (Finset.erase_subset _ _)) (dF fG) cz
lemma Qcg {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bv : zs.length ≤ k) (hc : ws.length = k) :
  Qcu (2 ^ ad.length - 1) ws = true := by
 unfold Qcu; rw [brec]
 by_cases h0 : Nat.beq (Qas false ws) (2 ^ ad.length - 1) = true
 ·simp only [h0, ↓reduceIte]
 ·simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have cd := Qay h
  rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
  by_cases htight : zs.length + 1 = k
  ·exfalso
   have dH := Qbm hp aR bu h (Nat.le_refl _) (by omega)
   simp [dH] at h0
  ·have bJ : zs.length = k := by omega
   obtain ⟨R, S, hR, hS, br, bK⟩ :=
    Qbu hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
   exact QcJ ws aR bu R S 0 0 hR hS br
    (fun r hr => Or.inr (Or.inr (bK r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma Qcd {M ac : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ 1) :
  QbL ac (M ^^^ ac) ws = true := by
 cases zs with
 | nil =>
  obtain ⟨a, rfl, ha⟩ := Qbb aR h
  simp [QbL, QbE, ha]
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
    ·rcases hz.1 with he | he <;> simp [QbL, QbE, h1, h2, ← he]
    ·rcases hz.1 with he | he
     ·simp only [QbL, QbE, Bool.or_eq_true, Nat.beq_eq, Qa6]; left; rw [h1, h2, Nat.and_comm, ← he]
     ·simp only [QbL, QbE, Bool.or_eq_true, Nat.beq_eq, QaN]; right; rw [h1, h2, Nat.or_comm, ← he]
  ·have bP : (ws.map W.tt).toFinset = {a} := by simpa using hs
   obtain ⟨x, rfl, hx⟩ := Qbb aR bP
   simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
   have hae : a = M ^^^ z := by
    have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
   simp [QbL, QbE, hx, hae]
lemma Qdh {M ac : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (a7 : ∀ w ∈ ws, w.tt &&& M = w.tt) (dj : ac ≠ 0) (dk : ac ≠ M)
    (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ 2) :
    QcC M ac (M ^^^ ac) ws = true := by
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
  · have eB := Qcd aR h h1
    cases ws with
    | nil => simp [QbL] at eB
    | cons a t =>
      cases t with
      | nil => simpa [QcC, QbL] using eB
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [QbL, QbE, Bool.or_eq_true, Nat.beq_eq] at eB
          simp only [QcC, Qcx, QbE, Bool.or_eq_true, Nat.beq_eq]
          rcases eB with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [QbL] at eB
  · have eY : zs.length = 2 := by omega
    have cD := Qay h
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
            simp [QcC, QbE, hxt]
      | [x, y], _, _ =>
        have jv : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp aR).1
        have gQ : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ a6 := by simpa using hs0
        simp only [QcC, Qcx, QbE, Bool.or_eq_true, Nat.beq_eq, Qa6, QaN, Qd7]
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
            simp only [QcC, Qcx, QbE, Bool.or_eq_true, Nat.beq_eq, Qa6, QaN]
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
def Qal (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => Qae w.c l).sum
lemma QcM {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
  {l : ℕ} (hl : l < lanes.length) :
  Qal ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => Qah (lanes.getD l (0, 0)).1 t = true)).card := by
 induction ws with
 | nil => simp [Qal]
 | cons w ag ih =>
  have cV := List.nodup_cons.mp aR
  have bs := bu w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bu x (List.mem_cons_of_mem _ hx)
  have iht := ih cV.2 aG
  have ⟨ir, hcP⟩ := (QaO bs).2 l hl
  simp only [Qal, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
  have hnm : w.tt ∉ (ag.map W.tt).toFinset.filter (fun t => Qah (lanes.getD l (0, 0)).1 t = true) :=
   fun hm => cV.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf : Qah (lanes.getD l (0, 0)).1 w.tt = true
  ·simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold Qal at iht; omega
  ·have hc0 : Qae w.c l = 0 := by
    by_contra bD; exact hf (hcP (by omega))
   simp only [hf, hc0, Nat.zero_add]; exact iht
def QbO (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
 pz < 64 ^ lanes.length ∧
 ∀ l < lanes.length,
  let M_l := (lanes.getD l (0, 0)).1
  let lb_l := (lanes.getD l (0, 0)).2
  Qae pz l ≤ 62 ∧
  ∃ u : ℕ, ∃ av : Finset ℕ,
   QaV (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
   (∀ w ∈ ws, Qau M_l av (w.tt &&& M_l)) ∧
   Qae pz l + lb_l + Qal ws l = 32 + u + k
lemma QbH {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
  {k pz : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (ax : QbO avM_fn lanes k pz ws)
  (bB : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ k) :
  pz &&& Qao lanes.length = Qao lanes.length := by
 rw [QaP lanes.length pz ax.1]
 intro l hl
 have hmem : lanes.getD l (0, 0) ∈ lanes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
 obtain ⟨fM, gV, gW, hlb1, iQ⟩ := bL _ hmem
 obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
 have fN : ∀ t ∈ (ws.map W.tt).toFinset, Qau (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
  intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact ay w hw
 obtain ⟨m, jx, iR⟩ := Qcm fM gV gW zs (ws.map W.tt).toFinset av bB fN
 have cO := QcO bw iR
 have iS : (lanes.getD l (0, 0)).2 ≤ u + m := by
  by_contra hlt
  exact iQ (Qdb cO (by omega))
 have bO := QcM aR bu hl
 omega
lemma QcS {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
      (c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qas d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah false ∨
       c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qas d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah true) →
      c ∈ Qbi ai aj af d ae sz ls pz ws a (wsep d a) pre (l1 ++ (b :: ah)) acc a5 := by
  intro l1; induction l1 with
  | nil =>
    intro acc a5 ah c hc
    simp only [List.nil_append, Qbi, List.mem_append, List.reverse_nil, Qb4, QaN, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc a5 ah c hc
    simp only [List.cons_append, Qbi, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
    simpa [List.reverse_cons, List.append_assoc, Qa1, QaN, Nat.or_assoc] using hc
lemma QcR {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (a5 : ℕ) (l1 ah : List W) (c : St),
      (c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qas d l0)) (Qas d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah false ∨
       c ∈ Qa0 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qas d l0)) (Qas d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah true) →
      c ∈ Qa2 ai aj af d ae sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) acc a5 := by
  intro l0; induction l0 with
  | nil =>
    intro acc a5 l1 ah c hc
    simp only [List.nil_append, Qa2, List.mem_append, List.reverse_nil, Qb4, QaN, Nat.or_zero] at hc ⊢
    left; exact QcS l1 [] a5 ah c (by simpa using hc)
  | cons y ys ih =>
    intro acc a5 l1 ah c hc
    simp only [List.cons_append, Qa2, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) l1 ah c
    simpa [List.reverse_cons, List.append_assoc, Qa1, QaN, Nat.or_assoc] using hc
lemma Qeh {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a : W} :
  ∀ (l0 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
   c ∈ Qb9 ai aj af d ae sz ls pz ws a (Nat.lor a5 (Qas d l0)) ((l0.reverse ++ acc).reverse ++ ah) ah →
   c ∈ Qen ai aj af d ae sz ls pz ws (l0 ++ (a :: ah)) acc a5 := by
 intro l0; induction l0 with
 | nil =>
  intro acc a5 ah c hc
  simp only [List.nil_append, Qen, List.mem_append, List.reverse_nil, Qb4, QaN, Nat.or_zero] at hc ⊢
  left; exact hc
 | cons y ys ih =>
  intro acc a5 ah c hc
  simp only [List.cons_append, Qen, List.mem_append]; right
  apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
  simpa [List.reverse_cons, List.append_assoc, Qa1, QaN, Nat.or_assoc] using hc
lemma QcL {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : Qal l1 l = Qal l2 l :=
 (hp.map _).sum_eq
lemma QcG {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {k pz : ℕ} {ws r : List W} {a b nw : W} (ap : Bool)
  (a8 : WWF M ad lanes a) (bg : WWF M ad lanes b)
  (bT : nw.tt = if ap then a.tt ||| b.tt else a.tt &&& b.tt)
  (cE : nw.c = (if ap then a.a &&& b.a else a.a ||| b.a) ||| (if ap then a.b ||| b.b else a.b &&& b.b))
  (fO : nw.tt ∈ bopM M a.tt b.tt)
  (a9 : ws.Perm (a :: b :: r))
  (ax : QbO avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qae pz l)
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
  QbO avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qae pz0 l ≤ 62 ∧
   Qae pz0 l + Qae nw.c l = Qae pz l + Qae (a.c &&& b.c) l) := by
 have au := QaO a8
 have aH := QaO bg
 have eF : a.c &&& b.c < 64 ^ lanes.length := QaT au.1
 have fP : nw.c < 64 ^ lanes.length := by
  rw [cE]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
  ·exact Qa5 (Qa5 a8.ha.1 bg.ha.1) (QaT a8.hb.1)
  ·exact Qa5 (QaT a8.ha.1) (Qa5 a8.hb.1 bg.hb.1)
 have dm : ∀ l < lanes.length, Qae nw.c l ≤ 1 := by
  intro l hl; rw [cE]
  have h1 := (a8.ha.2 l hl).1; have h2 := (a8.hb.2 l hl).1
  have h3 := (bg.ha.2 l hl).1; have h4 := (bg.hb.2 l hl).1
  cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa4, QbN]
  ·exact Qeu h1 h2 h3 h4
  ·exact QeO h1 h2 h3 h4
 have dM : ∀ l < lanes.length, Qae (a.c &&& b.c) l ≤ 1 := by
  intro l hl; rw [Qa4]
  have h1 := (au.2 l hl).1; have h2 := (aH.2 l hl).1
  exact (QdQ h1 h2).1
 have du := QbS lanes.length pz (a.c &&& b.c) ax.1 eF (fun l hl => by
  have := (ax.2 l hl).1; have := dM l hl; omega)
 have aM := Qaj lanes.length (pz + (a.c &&& b.c)) nw.c du.1 fP (fun l hl => by
  rw [du.2 l hl]; have := bt l hl; have := dm l hl; omega)
 have hcl := QcW a8 bg ap
 have ar : ∀ l < lanes.length, Qae ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
   31 ≤ Qae ((pz + (a.c &&& b.c)) - nw.c) l ∧
   Qae ((pz + (a.c &&& b.c)) - nw.c) l + Qae nw.c l = Qae pz l + Qae (a.c &&& b.c) l := by
  intro l hl
  rw [aM.2 l hl, du.2 l hl]
  have iu := (ax.2 l hl).1
  have jy := bt l hl
  have hcz := dm l hl
  have iT : Qae (a.c &&& b.c) l ≤ Qae nw.c l := by rw [cE]; exact hcl l hl
  omega
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaV (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: b :: r), Qau M_l av' (w.tt &&& M_l)) ∧
    Qae ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + Qal (nw :: r) l = 32 + u' + k := by
  intro l hl
  obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have cu : b ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qal ws l = Qae a.c l + Qae b.c l + Qal r l := by
   rw [QcL a9 l]; simp only [Qal, List.map_cons, List.sum_cons]; omega
  have dN : Qal (nw :: r) l = Qae nw.c l + Qal r l := by
   simp only [Qal, List.map_cons, List.sum_cons]
  have ⟨_, _, eH⟩ := ar l hl
  have gX := (au.2 l hl).1; have iU := (aH.2 l hl).1
  by_cases hboth0 : Qae a.c l = 0 ∧ Qae b.c l = 0
  ·rcases Qb2 av (ay a aX) (ay b cu) fO with aS | ⟨a', ha', b', hb', dE, cH⟩
   ·refine ⟨u + 1, av, Qb3 bw, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact aS
     ·rw [hwa]; exact ay a aX
     ·rw [hwb]; exact ay b cu
     ·exact ay w (ch w hrw)
    ·have iV : Qae (a.c &&& b.c) l = 0 := by rw [Qa4, hboth0.1, hboth0.2]; rfl
     omega
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qcc bw ha' hb' dE cH, ?_, ?_⟩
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
    ·have iV : Qae (a.c &&& b.c) l = 0 := by rw [Qa4, hboth0.1, hboth0.2]; rfl
     omega
  ·have gY : Qae a.c l = 1 ∨ Qae b.c l = 1 := by omega
   have aS : Qau (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rcases gY with iv | hcb
    ·rcases (QaE _ _).mp ((au.2 l hl).2 iv) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qav, h0]; left; simp
      ·rw [QaF, h0, Nat.zero_or]; exact ay b cu
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qav, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact ay b cu
      ·rw [QaF, h1, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
    ·rcases (QaE _ _).mp ((aH.2 l hl).2 hcb) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qav, h0]; left; simp
      ·rw [QaF, h0, Nat.or_zero]; exact ay a aX
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qav, h1, Nat.and_assoc, Nat.and_self]; exact ay a aX
      ·rw [QaF, h1, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
   refine ⟨u, av, bw, ?_, ?_⟩
   ·intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hwb | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·rw [hwb]; exact ay b cu
    ·exact ay w (ch w hrw)
   ·have hrel := (Qev gX iU).2 gY
    rw [Qa4] at eH
    omega
 refine ⟨?_, aM.1, fun l hl => ⟨(ar l hl).1, (ar l hl).2.2⟩⟩
 cases a4 <;> cases keepB
 ·refine ⟨aM.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  exact ⟨(ar l hl).1, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), bQ⟩
 ·have jz := Qaj lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c aM.1 aH.1
   (fun l hl => by have := (ar l hl).2.1; have := (aH.2 l hl).1; omega)
  refine ⟨jz.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fQ := (ar l hl).2.1; have hcb := (aH.2 l hl).1
  rw [jz.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have dl : Qal (nw :: b :: r) l = Qae b.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
 ·have cZ := Qaj lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c aM.1 au.1
   (fun l hl => by have := (ar l hl).2.1; have := (au.2 l hl).1; omega)
  refine ⟨cZ.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fQ := (ar l hl).2.1; have iv := (au.2 l hl).1
  rw [cZ.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have dl : Qal (nw :: a :: r) l = Qae a.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
 ·have cZ := Qaj lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c aM.1 au.1
   (fun l hl => by have := (ar l hl).2.1; have := (au.2 l hl).1; omega)
  have eI := Qaj lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c cZ.1 aH.1
   (fun l hl => by rw [cZ.2 l hl]; have := (ar l hl).2.1; have := (au.2 l hl).1; have := (aH.2 l hl).1; omega)
  refine ⟨eI.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fQ := (ar l hl).2.1
  have iv := (au.2 l hl).1; have hcb := (aH.2 l hl).1
  rw [eI.2 l hl, cZ.2 l hl]
  refine ⟨by omega, u', av', hr', ci, ?_⟩
  have dl : Qal (nw :: a :: b :: r) l = Qae a.c l + Qae b.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
lemma QcT {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (cb : ∀ p ∈ lanes, p.1 &&& M = p.1)
  {k pz : ℕ} {ws r : List W} {a nw : W}
  (a8 : WWF M ad lanes a)
  (bT : nw.tt = M ^^^ a.tt) (cE : nw.c = a.c)
  (fR : nw.tt ∈ uopM M a.tt)
  (a9 : ws.Perm (a :: r))
  (ax : QbO avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qae pz l)
  (a4 : Bool) :
  let pz0 := pz - a.c
  let pz' := if a4 then pz0 - a.c else pz0
  let cws := if a4 then nw :: a :: r else nw :: r
  QbO avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qae pz0 l ≤ 62 ∧ Qae pz0 l = Qae pz l - Qae a.c l) := by
 have au := QaO a8
 have aM := Qaj lanes.length pz a.c ax.1 au.1 (fun l hl => by
  have := bt l hl; have := (au.2 l hl).1; omega)
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaV (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: r), Qau M_l av' (w.tt &&& M_l)) ∧
    Qae (pz - a.c) l + lb_l + Qal (nw :: r) l = 32 + u' + k := by
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qal ws l = Qae a.c l + Qal r l := by
   rw [QcL a9 l]; simp only [Qal, List.map_cons, List.sum_cons]
  have dN : Qal (nw :: r) l = Qae a.c l + Qal r l := by
   simp only [Qal, List.map_cons, List.sum_cons, cE]
  have gX := (au.2 l hl).1; have jy := bt l hl
  rw [aM.2 l hl]
  by_cases hca0 : Qae a.c l = 0
  ·rcases Qb1 (cb _ hmem) av (ay a aX) fR with aS | ⟨a', ha', cH⟩
   ·refine ⟨u + 1, av, Qb3 bw, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·exact ay w (ch w hrw)
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qcb bw ha' cH, ?_, by omega⟩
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
  ·have gZ : Qae a.c l = 1 := by omega
   have aS : Qau (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rw [bT, QbA (cb _ hmem)]
    rcases (QaE _ _).mp ((au.2 l hl).2 gZ) with h0 | h1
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
 ·have cZ := Qaj lanes.length (pz - a.c) a.c aM.1 au.1
   (fun l hl => by rw [aM.2 l hl]; have := bt l hl; have := (au.2 l hl).1; omega)
  refine ⟨cZ.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ax.2 l hl).1; have jy := bt l hl; have iv := (au.2 l hl).1
  rw [cZ.2 l hl, aM.2 l hl]
  refine ⟨by omega, u', av', hr', ci, ?_⟩
  have dl : Qal (nw :: a :: r) l = Qae a.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  rw [aM.2 l hl] at bQ
  omega
lemma Qfi {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
    (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
    (ax : QbO avM_fn lanes (k + 3) pz ws)
    (aO : QbW (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset)
    (bv : zs.length ≤ k + 3) (iF : ws.map W.tt ≠ [ac]) :
    ∃ c ∈ Qdm M (2 ^ ad.length - 1) (Qao lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
        QbO avM_fn lanes (k + 2) c.pz c.ws ∧
        QbW (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
  have bB := QaD aO
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := Qbb aR aO
    exact absurd (by simp [hx]) iF
  | cons z zs' =>
    rcases aO with ⟨s', ⟨A, ag, bA, da, aU, hs, rfl⟩, b7⟩
    have bl := QaD b7
    have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
    have c4 : zs'.length ≤ k + 2 := by simp only [List.length_cons] at bv; omega
    have dO := Qay bl
    rw [Finset.card_insert_of_notMem bN] at dO
    have bt : ∀ l < lanes.length, 32 ≤ Qae pz l :=
      (QaP lanes.length pz ax.1).mp (QbH bL aR bu ax bB bv)
    let aj := 2 ^ ad.length - 1
    let gd := Qao lanes.length
    have bh : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
        (cws.map W.tt).toFinset = insert z ag →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ QbX aj chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws cA aP bO hT hS
      unfold QbX; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := Qcg hp cA aP (bO ▸ bl) c4 (hS rfl)
          simp [hd, aj]
      · have h0 := Qbm hp cA aP (bO ▸ bl) c4 (hT rfl)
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
            (cws.map W.tt).toFinset = insert z ag → Qas d cws = aj) →
          ∃ c ∈ Qa2 M aj gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
              QbO avM_fn lanes (k + 2) c.pz c.ws ∧
              QbW (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have iW : Qbc M z ws = true :=
          QcU aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
        have fV : Qc3 ls a.tt b.tt z = true := Qhf ls a.tt b.tt z eJ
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
          · subst bE; exact Qkk a8 bg
          · subst bE; exact QkW a8 bg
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
        have fW := QcG (nw := nw) ap a8 bg bE rfl cH a9 ax bt a4 keepB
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
        have bG : QbO avM_fn lanes (k + 2) cpz cws := by rw [b9, bo]; exact bi
        have aY : cpz &&& gd = gd := QbH bL cA aP bG (bO ▸ bl) c4
        have bY : pz0 &&& gd = gd := by
          rw [QaP lanes.length pz0 bn]
          intro l hl
          have eK := (QaP lanes.length cpz bG.1).mp aY l hl
          have iw : Qae cpz l ≤ Qae pz0 l := by
            rw [bo]
            have au := QaO a8; have aH := QaO bg
            have fQ : ∀ j < lanes.length, 31 ≤ Qae pz0 j := by
              intro j hj
              have hq : Qae pz0 j + Qae nw.c j = Qae pz j + Qae (a.c &&& b.c) j := (fW.2.2 j hj).2
              have := bt j hj
              have := (QaO b4).2 j hj |>.1
              omega
            cases a4 <;> cases keepB
            · exact le_refl _
            · rw [(Qaj lanes.length pz0 b.c bn aH.1 (fun j hj => by
                have := fQ j hj; have := (aH.2 j hj).1; omega)).2 l hl]; omega
            · rw [(Qaj lanes.length pz0 a.c bn au.1 (fun j hj => by
                have := fQ j hj; have := (au.2 j hj).1; omega)).2 l hl]; omega
            · have cZ := Qaj lanes.length pz0 a.c bn au.1 (fun j hj => by
                have := fQ j hj; have := (au.2 j hj).1; omega)
              have eI := Qaj lanes.length (pz0 - a.c) b.c cZ.1 aH.1 (fun j hj => by
                rw [cZ.2 j hj]; have := fQ j hj; have := (au.2 j hj).1; have := (aH.2 j hj).1; omega)
              rw [eI.2 l hl, cZ.2 l hl]; omega
          omega
        have dw : Qas d cws = aj := fT cws cA aP bO
        have bU : Nat.lor (Nat.lor (Nat.lor 0 (Qas d l0)) (Qas d l1)) (Qas d ah) = Qas d r := by
          simp [r, Qdd, Nat.or_assoc]
        have h9 : ⟨z, cpz, cws⟩ ∈ Qa0 M aj gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (Qas d l0)) (Qas d l1)) r ah ap := by
          unfold Qa0
          have cv : Qc3 ls a.tt b.tt (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qa6, QaN, ← bE] using fV
          have fe : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if ap then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if ap then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, Qa6, QaN, pz0, nw, zc, za, zb] using bY
          have fX : Qbc M (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qa6, QaN, ← bE] using iW
          simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fX]
          have dx : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr bY
          have cl : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qas d l0)) (Qas d l1)) (Qas d ah)) (if d then zs1 else zs0) =
              wsep d nw ||| Qas d r := by
            rw [bU, QaN, Nat.or_comm]; cases d <;> rfl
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
          have dS : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qas d l0)) (Qas d l1)) (Qas d ah))
              (if d then Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| Qas d r := by
            cases ap <;> simpa [zlo, zhi, zs1, zs0, Qa6, QaN, Qd7] using cl
          rw [db, hG, dS]
          simp only [List.mem_append]
          cases hka : a4 <;> cases hkb : keepB <;> simp only [hka, hkb] at b9 bo
          · subst b9; subst bo
            left; left; left
            have b6 : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at aE; omega)
            have bH : Nat.beq (wsep d nw ||| Qas d r) aj = true := by simpa [Nat.beq_eq, Qa1] using dw
            simp only [b6, bH, Bool.and_self, ↓reduceIte]
            exact bh false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) cA aP bO (by simp)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst b9; subst bo
            left; right
            have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qas d r) (wsep d b)) aj = true := by
              rw [Nat.beq_eq, QaN, ← dw, Qa1, Qa1]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qas d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [b6, cn, bH, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst b9; subst bo
            left; left; right
            have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qas d r) (wsep d a)) aj = true := by
              rw [Nat.beq_eq, QaN, ← dw, Qa1, Qa1]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qas d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have dT : ⟨z, cpz, cws⟩ ∈ Qa2 M aj gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have fY : ⟨z, cpz, cws⟩ ∈ Qa2 M aj gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) [] 0 := by
            apply QcR l0 [] 0 l1 ah ⟨z, cpz, cws⟩
            have iX : rOfW (l0.reverse ++ []) l1.reverse ah = r := by simp [rOfW, r]
            rw [iX]
            cases ap
            · exact Or.inl h9
            · exact Or.inr h9
          rwa [← hws] at fY
        exact ⟨⟨z, cpz, cws⟩, dT, zs', c4, cA, aP, bG, bO ▸ b7⟩
      unfold Qdm; simp only [QdM]
      split_ifs with htight dH
      · have iY : ws.length = k + 4 := Nat.beq_eq.mp htight
        have co : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
            (cws.map W.tt).toFinset = insert z ag → Qas false cws = aj := by
          intro cws cA aP bO
          have d0 : ws.length ≤ ag.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) ag
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hH : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup cA, bO, Finset.card_insert_of_notMem bN]; omega
          exact Qbm hp cA aP (bO ▸ bl) c4 hH
        have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := Qex dP dQ h7
        · exact go hws hs hz bV co
        · exact go hws (by rw [hs, Finset.pair_comm]) (QeM M wa.tt wb.tt ▸ hz) (by tauto) co
      · exfalso
        have h0 := Qbm hp aR bu bB bv (Nat.beq_eq.mp htight)
        simp [h0] at dH
      · have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := Qex dP dQ h7
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz bV (fun _ _ aP bO => Qbl hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (QeM M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ aP bO => Qbl hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have bF : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, aX, rfl⟩ := List.mem_map.mp bF
      have aN := Finset.mem_filter.mp hz
      have bJ : z = M ^^^ a.tt := Finset.mem_singleton.mp aN.1
      have fZ : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) ag; rw [Finset.card_singleton] at this; omega
      have iW : Qbc M z ws = true :=
        QcU aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
      have gf : QdI ls a.tt z = true := QfB ls a.tt z (by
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
        exact Qkj (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (bL p h).1) a8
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
      have fW := QcT (nw := nw) (fun p h => (bL p h).1) a8 bJ rfl hz a9 ax bt a4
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
        rw [QaP lanes.length (pz - a.c) bn]
        intro l hl
        have eK := (QaP lanes.length cpz bi.1).mp aY l hl
        cases hka : a4 <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at eK
        · exact eK
        · have au := QaO a8
          have cZ := Qaj lanes.length (pz - a.c) a.c bn au.1
            (fun j hj => by rw [(fW.2.2 j hj).2]; have := bt j hj; have := (au.2 j hj).1; omega)
          rw [cZ.2 l hl] at eK; omega
      have dw : Qas true cws = aj := Qbl hp aP (bO ▸ bl)
      have bU : Nat.lor (Nat.lor 0 (Qas true l0)) (Qas true ah) = Qas true r := by
        simp [r, Qdd]
      have hun : ⟨z, cpz, cws⟩ ∈ Qb9 M aj gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (Qas true l0)) r ah := by
        unfold Qb9
        have cv : QdI ls a.tt (Nat.xor M a.tt) = true := by simpa [Qd7, ← bJ] using gf
        have fe : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr bY
        have fX : Qbc M (Nat.xor M a.tt) ws = true := by simpa [Qd7, ← bJ] using iW
        simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fe, fX, List.mem_append]
        have db : (⟨Nat.xor M a.tt, Nat.xor aj a.lo, Nat.xor aj a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, bJ]
        have cl : Nat.lor (Nat.lor (Nat.lor 0 (Qas true l0)) (Qas true ah)) a.s1 = wsep true nw ||| Qas true r := by
          rw [bU, QaN, Nat.or_comm]; rfl
        rw [db, cl, show Nat.xor M a.tt = z from bJ.symm]
        cases hka : a4 <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at aJ aP bO aE aY dw ⊢
        · left
          have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr fZ
          have bH : Nat.beq (wsep true nw ||| Qas true r) aj = true := by simpa [Nat.beq_eq, Qa1] using dw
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
      have eN : ⟨z, cpz, cws⟩ ∈ Qen M aj gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have fY : ⟨z, cpz, cws⟩ ∈ Qen M aj gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: ah)) [] 0 := by
          apply Qeh l0 [] 0 ah ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at fY
      unfold Qdm; simp only [QdM]
      have eO : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [eO, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ eN, zs', c4, aJ, aP, bi, bO ▸ b7⟩
theorem Qfn (step source : ℕ) : Qbw step source 0 0 := by
 intro r
 simp
theorem QeH (step source : ℕ) : Qbw step source source 1 := by
 intro r
 simp
theorem QcH {step src a b n m : ℕ}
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
theorem Qb5 (s x n : ℕ) : Qbw s x (QbT s x n) n := by
 induction n with
 | zero => exact Qfn _ _
 | succ n ih => exact QcH ih (QeH _ _)
theorem QdN (s x f n : ℕ) : Qbw s x (Qcs s x f n) n := by
 induction f generalizing n with
 | zero => exact Qb5 _ _ _
 | succ f ih =>
  simp only [Qcs]
  split
  ·exact Qb5 _ _ _
  ·have h := QcH (ih (n/2)) (ih (n/2))
   split
   ·rename_i hn
    have iZ : n/2+n/2 = n := by omega
    rwa [iZ] at h
   ·rename_i hn
    have iZ : n/2+n/2+1 = n := by omega
    have hh := QcH h (QeH s x)
    rwa [iZ] at hh
theorem Qbx (step n x r : ℕ) :
  (QgT step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
 QdN step x 5 n r
theorem Qbs (d n r : ℕ) :
  (Qad d n).testBit r = true ↔ ∃ i < n, r=i*d := by
 induction n with
 | zero => simp [Qad]
 | succ n ih =>
  rw [Qad, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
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
theorem Qd1 {n d x y : ℕ}
  (h : QbC (Qad d n) d x &&& QbC (Qad d n) d y ≠ 0) :
  ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbC, Nat.testBit_land, Bool.and_eq_true, Qbs, Qbx, Nat.mul_one] at hr
 obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
 subst r
 exact ⟨i,hi,hx,hy⟩
theorem Qd2 {n d x y : ℕ}
  (h : QbD n d x &&& QbD n d y ≠ 0) :
  ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbD, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Qbx] at hr
 obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
 exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem QaG (ps ns : List ℕ) : (Qat ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [Qat]
  | cons p ps ih => change (ns.map _ ++ Qat ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Qcf {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  i * ns.length + j < (Qat ps ns).length := by
 rw [QaG]
 calc
  _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
  _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem Qb8 {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  (Qat ps ns)[i * ns.length + j]'(Qcf hi hj) = (ps[i],ns[j]) := by
 induction ps generalizing i with
 | nil => simp at hi
 | cons p ps ih =>
  cases i with
  | zero =>
   simp only [Qat, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
   rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
  | succ i =>
   have h' : i < ps.length := by simpa using hi
   have hh := ih h'
   simp only [Qat, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
   rw [List.getElem_append_right (by simp; omega)]
   simpa only [Qat,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh
def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d
structure Q2Fact (ad : List (ℕ × ℕ)) (s : Finset ℕ) where
 word : ℕ
 color : ℕ → Option Bool
 mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
 covers : ∀ i j, (i,j) ∈ ad → word.testBit i ≠ word.testBit j ∨
  ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QeQ (ad : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
 ∀ i j, (i,j) ∈ ad → ∃ w ∈ s, QDir (sg w) w i j
theorem QdD {ps s sg} (h : QeQ ps s sg) : Nonempty (Q2Fact ps s) := by
 refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
 ·intro i j hh; simp [QDir] at hh
 ·intro i j eP; obtain ⟨w,hw,hd⟩ := h i j eP; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem QdB {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
 obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem Qdo {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
  QDir d a i j ∨ QDir d b i j := by
 cases d
 ·exact QeN M i j a b z hz h
 ·exact Qcw M i j a b z hz h
theorem Qjw {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
  (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
  Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let color := fun w => if w = a ∨ w = b then old.color z else old.color w
 have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
   (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases Qdo hz hd with ha | hb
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
theorem Qhe {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
  (hz : z ∈ uopM M a) (old : QeQ ps (insert z r) sg) :
  Nonempty (Q2Fact ps (insert a r)) := by
 let c := fun v => if v = a then none else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·exact Or.inl (Qe6 M i j (hm _ eP).1 (hm _ eP).2 a v hz (QdB hd))
 ·by_cases eq : v = a
  ·exact Or.inl (eq ▸ QdB hd)
  ·exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem QdC {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (aT : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
  (old : QeQ ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·rcases Qdo hz hd with ha | hb'
  ·exact Or.inl (QdB ha)
  ·exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm aT],hb'⟩
 ·by_cases ea : v = a
  ·exact Or.inl (ea ▸ QdB hd)
  ·refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
   by_cases eb : v = b
   ·subst v; simp [c,Ne.symm aT,hb hv]
   ·simp [c,ea,eb]
theorem Qdc {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ p ∈ ps, ac.testBit p.1 = true ∧ ac.testBit p.2 = false)
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : s.card = zs.length+1) :
  QeQ ps s (fun _ => true) := by
 intro i j him
 exact Qbr (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => Qdo hz h) h hc
theorem QbB {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card) : ∃ sg, QeQ ps s sg := by
 have card := Qay h
 by_cases eq : s.card = zs.length+1
 ·exact ⟨_,Qdc (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
 ·obtain ⟨R,S,hR,hS,hd,fc⟩ := Qbu hp zs s h (by omega)
  refine ⟨fun w => decide (w ∈ R),?_⟩
  intro i j hm
  obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
  rcases fc idx hi with ⟨w,hw,hI⟩ | ⟨w,hw,hI⟩
  ·exact ⟨w,hR hw,by simpa [QDir,he,hw] using hI⟩
  ·have nr := Finset.disjoint_right.mp hd hw
   exact ⟨w,hS hw,by simpa [QDir,he,nr] using hI⟩
theorem QeW {M ac : ℕ} {ps : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {s : Finset ℕ}
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card+1) :
  Nonempty (Q2Fact ps s) := by
 induction zs generalizing s with
 | nil =>
  obtain ⟨sg,hs⟩ := QbB hp h (by simp); exact QdD hs
 | cons z zs ih =>
  by_cases small : (z::zs).length ≤ s.card
  ·obtain ⟨sg,hs⟩ := QbB hp h small; exact QdD hs
  have aK : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
  rcases h with ⟨s',⟨F,r,bA,aU,hs,rfl⟩,ht⟩
  have znot : z ∉ r := fun hz => aU (hs ▸ Finset.mem_union_right _ hz)
  have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
  rcases bA with ⟨a,b,aT,rfl,hz⟩ | ⟨a,rfl,hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   rw [aD] at aK ⊢
   by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
   ·have rc : r.card = zs.length := by simpa [ha,hb] using aK
    exact QdC aT hz (fun _ => rfl) (Qdc (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hJ⟩ := QbB hp ht (by omega)
    exact QdC aT hz (fun h => (hb h).elim) hJ
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hJ⟩ := QbB hp ht (by omega)
    have cH : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
    rw [Finset.insert_comm a b]
    exact QdC (Ne.symm aT) cH (fun h => (ha h).elim) hJ
   ·have rc : r.card+1+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨ft⟩ := ih ht (by omega)
    exact Qjw ha hb hz ft
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   rw [aD] at aK ⊢
   have rc : zs.length ≤ r.card+1 := by rw [← aK]; exact Finset.card_insert_le _ _
   obtain ⟨sg,hJ⟩ := QbB hp ht (by omega)
   exact Qhe (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hJ
def Qg9 (s : Finset ℕ) (w i j : ℕ) : Prop :=
 ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem QeT {ps s w i j} (q : Q2Fact ps s) (hu : Qg9 s w i j)
  (diff : q.word.testBit i ≠ q.word.testBit j) :
  q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
 cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
  have eq := hu v hv (by simp [v0,v1])
  subst w; exact ⟨vc,v0.symm,v1.symm⟩
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
  have eq := hu v hv (by simp [v1,v0])
  subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem QdA {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : Qg9 s w i j) :
  (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
  (∃ d, q.color w = some d ∧ QDir d w i j) := by
 rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
 ·exact Or.inl (QeT q hu hd)
 ·have eq := hu v hv (QdB vd)
  subst w; exact Or.inr ⟨d,vc,vd⟩
theorem QdU {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
  (hu : Qg9 s w i j) (et : Qg9 s w i' j') (opp : w.testBit i ≠ w.testBit i') :
  q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
 rcases QdA q hp hu with hh | ⟨d,hd,hi,_⟩
 ·exact hh.2
 ·rcases QdA q hp' et with hh | ⟨d',hI,gg,_⟩
  ·simp [hd] at hh
  ·have he : d = d' := Option.some.inj (hd.symm.trans hI)
   exact (opp (hi.trans (he.trans gg.symm))).elim
theorem Qd8 {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
  (Qan ws).1.testBit r = true := by
 induction ws with
 | nil => simp at hm
 | cons a t ih =>
  rw [Qan, Nat.testBit_lor, Bool.or_eq_true]
  rcases List.mem_cons.mp hm with he | ht
  ·subst w; exact Or.inl hw
  ·exact Or.inr (ih ht)
theorem QcP {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (bD : a ≠ b)
  (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (Qan ws).2.testBit r = true := by
 induction ws with
 | nil => simp at ha
 | cons w t ih =>
  rw [Qan, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
  rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
  ·exact False.elim (bD (e1.trans e2.symm))
  ·subst a; exact Or.inl ⟨h1,Qd8 t2 h2⟩
  ·subst b; exact Or.inl ⟨h2,Qd8 t1 h1⟩
  ·exact Or.inr (ih t1 t2)
theorem Qez {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (Qc2 d (Qbe dup w)).testBit r = true) :
  w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
 cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
  simp_all [Qc2,Qbe,Nat.testBit_xor]
theorem Qhc (d : Bool) (a b : ℕ × ℕ) :
  Qc2 d (QeV a b) = Qc2 d a ||| Qc2 d b := by cases d <;> rfl
theorem QdX {dup r : ℕ} {ws : List W} {d : Bool} :
  (Qc2 d (Qa8 dup ws)).testBit r = true →
  ∃ w ∈ ws, (Qc2 d (Qbe dup w)).testBit r = true ∧ Qc2 (!d) (Qbe dup w) ≠ 0 := by
 induction ws with
 | nil => cases d <;> simp [Qa8,Qc2]
 | cons w t ih =>
  intro h
  simp only [Qa8] at h
  split at h
  ·obtain ⟨u,ht,hb,hm⟩ := ih h
   exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
  ·rename_i hn
   rw [Qhc,Nat.testBit_lor,Bool.or_eq_true] at h
   rcases h with hw | ht
   ·refine ⟨w,List.mem_cons_self,hw,?_⟩
    cases d <;> simp_all [Qc2,Bool.or_eq_true]
   ·obtain ⟨u,hu,hb,hm⟩ := ih ht
    exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem Qcj {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
  (h : (Qc2 d (Qbe (Qan ws).2 w)).testBit r = true) : QbJ ws w r d := by
 obtain ⟨hw,hd,h0⟩ := Qez h
 refine ⟨hm,hw,h0,?_⟩
 intro u hu hb
 by_contra hn
 have hh := QcP hu hm hn hb hw
 simp_all
theorem QdV {ws : List W} {r : ℕ} {d : Bool}
  (h : (Qc2 d (Qbv ws)).testBit r = true) :
  ∃ w, QbJ ws w r d ∧ ∃ s, QbJ ws w s (!d) := by
 obtain ⟨w,hm,hw,hn⟩ := QdX h
 obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
 exact ⟨w,Qcj hm hw,s,Qcj hm hs⟩
theorem Qel {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
  (hp : ∀ i < n, ∀ j < d, (Qbv ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
  (hn : ∀ i < n, ∀ j < d, (Qbv ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
  Qc9 n d (Qad d n) ws = true := by
 simp only [Qc9,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·by_contra h
  obtain ⟨i,hi,⟨j,hj,h1⟩,j',hV,h2⟩ := Qd1 h
  have := (hp i hi j hj h1).1
  have := (hn i hi j' hV h2).1
  simp_all
 ·by_contra h
  obtain ⟨j,hj,⟨i,hi,h1⟩,i',gg,h2⟩ := Qd2 h
  have := (hp i hi j hj h1).2
  have := (hn i' gg j hj h2).2
  simp_all
theorem QbM {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
  (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QbJ ws w r d) :
  ∃ hr : r < ps.length,
   Qg9 (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
 obtain ⟨hm,h1,h0,hu⟩ := hp
 rw [QaH (hf w hm)] at h1
 by_cases hr : r < ps.length
 ·rw [dite_eq_left hr] at h1
  rw [Qaz (hf w hm),dite_eq_left hr] at h0
  refine ⟨hr,?_,?_⟩
  ·intro v hv bD
   obtain ⟨u,j0,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
   have hot : u.s1.testBit r = true := by
    rw [QaH (hf u j0),dite_eq_left hr]
    simpa using bD
   exact congrArg W.tt (hu u j0 hot)
  ·unfold QDir
   cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
 ·simp [hr] at h1
theorem Qce {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
  (q : Q2Fact (Qat ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (Qat ps ns) lanes v)
  {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
  (h : (Qc2 d (Qbv ws)).testBit (i*ns.length+j) = true) :
  q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
 obtain ⟨v,pv,r,pr⟩ := QdV h
 obtain ⟨_,u1,d1⟩ := QbM hf pv
 obtain ⟨hr,u2,d2⟩ := QbM hf pr
 rw [Qb8 hi hj] at u1 d1
 have hm : (ps[i],ns[j]) ∈ Qat ps ns := Qb8 hi hj ▸ List.getElem_mem (Qcf hi hj)
 have hm' := List.getElem_mem hr
 have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (Qat ps ns)[r].1 := by
  rw [d1.1, d2.1]; cases d <;> decide
 obtain ⟨dV,gh⟩ := QdU q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
 exact ⟨dV.trans d1.1,gh.trans d1.2⟩
theorem QdW {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaC M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaC M t ak) lanes v) :
  Qc9 (Qbh M t ak).length (QaW M t ak).length
   (Qad (QaW M t ak).length (Qbh M t ak).length) ws = true := by
 let ps := Qbh M t ak; let ns := QaW M t ak
 let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
 let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
 apply Qel rows cols
 ·intro i hi j hj h
  have hh := Qce (ps := ps) (ns := ns) (d := true) q hf hi hj h
  have gg : i < ps.length := hi
  have hV : j < ns.length := hj
  simpa [rows,cols,gg,hV] using hh
 ·intro i hi j hj h
  have hh := Qce (ps := ps) (ns := ns) (d := false) q hf hi hj h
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
theorem Qfc (ws : List W) : Qba ws = Qan ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qba (w :: ws) = stP (Qba ws)
   (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
  rw [e, Qci, ih]
  simp only [QaY, Qan]
  rfl
theorem QdY (dup : ℕ) (ws : List W) : Qbo dup ws = Qa8 dup ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbo dup (w :: ws) = stP (Qbo dup ws)
   (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := rfl
  rw [e, Qci, ih]
  simp only [QaY, Qa8, Qbe, QeV, nbeq0]
  generalize Qa8 dup ws = tail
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
theorem Qki {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
 have h' : (a ||| (a >>> s)).testBit r = true := h
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
 exact h'
theorem QeL {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
  ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
 intro r h
 rcases Qki h with h | h
 ·exact ha r h
 ·obtain ⟨t, ht⟩ := ha _ h
  refine ⟨c + t, ?_⟩
  have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
   show r + (c + t) * d = r + c * d + t * d
   rw [Nat.add_mul]; omega
  rw [e]; exact ht
theorem Qeq {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
 QeL (QeL (QeL (QeL (QeL (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem Qee {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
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
theorem kwTop_bit {n d r : ℕ} : (QaB n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
 have e : QaB n d = (Qad d n * 2 ^ d) >>> 1 := rfl
 rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, Qbs]
 constructor
 ·rintro ⟨h1, i, hi, h2⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  ·subst h0; simp at h2
  ·exact ⟨i, hi, h0, by omega⟩
 ·rintro ⟨i, hi, h0, h⟩
  exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (Qak n d).testBit r = true ↔ r < n * d := by
 have e : Qak n d = 2 ^ (n * d) - 1 := rfl
 rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem Qe3 {n d : ℕ} {ws : List W} (h : Qc9 n d (Qad d n) ws = true) :
  Qdr d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) ws = true := by
 unfold Qdr
 simp only [Qci, QaY, Qfc, QdY]
 unfold Qc9 Qbv at h
 dsimp only at h
 rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
 obtain ⟨hr, hc⟩ := h
 generalize (Qa8 (Qan ws).2 ws).1 = a1 at *
 generalize (Qa8 (Qan ws).2 ws).2 = a2 at *
 have cw : ∀ a q : ℕ, (Nat.land a (Qak n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
  intro a q hq
  have j3 : (a &&& Qak n d).testBit q = true := hq
  rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at j3
  exact j3
 have dW : Nat.land (QaB n d) (Nat.land (rowT (Nat.xor (Qak n d) (QaB n d)) (Nat.land a1 (Qak n d)))
   (rowT (Nat.xor (Qak n d) (QaB n d)) (Nat.land a2 (Qak n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : (QaB n d &&& (rowT (Nat.xor (Qak n d) (QaB n d)) (Nat.land a1 (Qak n d)) &&&
   rowT (Nat.xor (Qak n d) (QaB n d)) (Nat.land a2 (Qak n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at dX
  obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := dX
  have hL : ∀ i < n, (Nat.xor (Qak n d) (QaB n d)).testBit (i * d + (d - 1)) = false := by
   intro i hi
   have e : (Nat.xor (Qak n d) (QaB n d)) = Qak n d ^^^ QaB n d := rfl
   have hlt : i * d + (d - 1) < n * d := by
    have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at this; omega
   rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  obtain ⟨j1, hj1, hx⟩ := Qee hd hL hi h1
  obtain ⟨j2, hj2, hy⟩ := Qee hd hL hi h2
  have b : (QbC (Qad d n) d a1 &&& QbC (Qad d n) d a2).testBit (i * d) = true := by
   simp only [QbC, Nat.testBit_land, Bool.and_eq_true, Qbs, Qbx, Nat.mul_one]
   exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (cw _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (cw _ _ hy).1⟩
  rw [hr] at b; simp at b
 have dY : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (Qak n d))) (colT d (Nat.land a2 (Qak n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (Qak n d)) &&& colT d (Nat.land a2 (Qak n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at dX
  obtain ⟨iy, h1, h2⟩ := dX
  obtain ⟨t1, hx⟩ := Qeq h1
  obtain ⟨t2, hy⟩ := Qeq h2
  have tn : ∀ t, r + t * d < n * d → t < n := by
   intro t ht
   exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
  have b : (QbD n d a1 &&& QbD n d a2).testBit r = true := by
   simp only [QbD, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Qbx]
   exact ⟨⟨iy, t1, tn _ (cw _ _ hx).2, (cw _ _ hx).1⟩, iy, t2, tn _ (cw _ _ hy).2, (cw _ _ hy).1⟩
  rw [hc] at b; simp at b
 rw [dW, dY]
 cases Nat.beq (Nat.land a1 (Qak n d)) 0 <;> cases Nat.beq (Nat.land a2 (Qak n d)) 0 <;> rfl
theorem Qkq (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
  (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e, ih]; rfl
theorem QdG (M t : ℕ) (ak : List ℕ) :
  preD (Qbh M t ak).length (QaW M t ak).length = (QbV (QaC M t ak)).length := by
 have e : QaC M t ak = Qat (Qbh M t ak) (QaW M t ak) := rfl
 rw [QeF, e, QaG]
 unfold preD
 cases h : Nat.ble (Nat.mul (Qbh M t ak).length (QaW M t ak).length) 64
 ·have : ¬ (Qbh M t ak).length * (QaW M t ak).length ≤ 64 := fun hh => by
   rw [← Nat.ble_eq] at hh
   exact Bool.false_ne_true (h.symm.trans hh)
  rw [if_neg this]
 ·have hh : (Qbh M t ak).length * (QaW M t ak).length ≤ 64 := Nat.ble_eq.mp h
  rw [if_pos hh]
theorem Qfm (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qaq, Qaq]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qfo (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qar, Qar]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qcp {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
  WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
 sub := h.sub
 hlo := by show w.lo >>> A.length = _; rw [h.hlo, Qfm]
 hhi := by show w.hi >>> A.length = _; rw [h.hhi, Qfo]
 hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
 hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
 ha := h.ha
 hb := h.hb
 hc := h.hc
theorem QeA {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaM M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaM M t ak) lanes v) :
  Qc9 (Qbh M t ak).length (QaW M t ak).length
   (Qad (QaW M t ak).length (Qbh M t ak).length)
   (shW (preD (Qbh M t ak).length (QaW M t ak).length) ws) = true := by
 rw [QdG, Qkq]
 have e : (ws.map fun w => (⟨w.tt, w.lo >>> (QbV (QaC M t ak)).length, w.hi >>> (QbV (QaC M t ak)).length,
   w.s0 >>> (QbV (QaC M t ak)).length, w.s1 >>> (QbV (QaC M t ak)).length, w.a, w.b, w.c⟩ : W)).map W.tt
   = ws.map W.tt := by
  rw [List.map_map]; rfl
 refine QdW (lanes := lanes) ?_ ?_
 ·rw [e]
  exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
 ·intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact Qcp (hf u hu)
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
theorem Qhd (D : ℕ) (ws : List W) :
  Qba (shW D ws) = (Nat.shiftRight (Qba ws).1 D, Nat.shiftRight (Qba ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e1 : ∀ (v : W) (vs : List W), Qba (v :: vs) =
    (v.s1 ||| (Qba vs).1, (v.s1 &&& (Qba vs).1) ||| (Qba vs).2) := by
   intro v vs
   have h : Qba (v :: vs) = stP (Qba vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
   rw [h]; simp only [Qci, QaY]; rfl
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e2, e1, e1, ih]
  refine Prod.ext ?_ ?_
  ·exact (Nat.shiftRight_or_distrib).symm
  ·change ((w.s1 >>> D) &&& ((Qba ws).1 >>> D)) ||| ((Qba ws).2 >>> D) = ((w.s1 &&& (Qba ws).1) ||| (Qba ws).2) >>> D
   rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem Qfz (D dup : ℕ) (ws : List W) :
  Qbo (Nat.shiftRight dup D) (shW D ws) =
   (Nat.shiftRight (Qbt (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (Qbt (Nat.pow 2 D) dup ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), Qbo dp (v :: vs) =
    stP (Qbo dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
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
  simp only [Qci, QaY, bleS]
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
theorem Qe1 (d L H cm a3 D : ℕ) (ws : List W) :
  Qct d L H cm a3 D ws = Qdr d L H cm a3 (shW D ws) := by
 unfold Qct Qdr
 simp only [Qci, QaY]
 rw [Qhd]
 simp only [Qfz]
def Qkt (I : List W) : ℕ → List W :=
 List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
  (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def Qhb (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (Qkt I m)), Qkt I m⟩
theorem QcY {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
 subst e; exact h
theorem QbP (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
 have e : ndf x y = x ^^^ (x &&& y) := rfl
 rw [e, Nat.testBit_xor, Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> rfl
theorem QaX (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem QaI (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem Qe7 (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem QbZ (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
 apply Nat.exists_testBit_of_ne_zero
 intro e; subst e; exact Bool.noConfusion h
theorem QkL {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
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
theorem Qef {n d x r : ℕ} (hd : 0 < d)
  (h : (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
 have hL : ∀ i < n, (Nat.xor (Qak n d) (QaB n d)).testBit (i * d + (d - 1)) = false := by
  intro i hi
  have hlt : i * d + (d - 1) < n * d := by
   have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
   rw [Nat.add_mul] at this; omega
  rw [Qe7, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
 generalize hz : Nat.shiftRight (Nat.land (QaB n d) (rowT (Nat.xor (Qak n d) (QaB n d)) x)) (Nat.pred d) = z at *
 have j5 : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
  intro k hk
  rw [← hz, QbZ, QaI, Bool.and_eq_true, kwTop_bit] at hk
  obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
  have e' : d - 1 + k = i * d + (d - 1) := e
  refine ⟨i, hi, by omega, ?_⟩
  have ik : (rowT (Nat.xor (Qak n d) (QaB n d)) x).testBit (d - 1 + k) = true := h2
  rw [e'] at ik
  exact Qee hd hL hi ik
 have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
 have h1 := QkL hd z z Nat.lt_two_pow_self (fun k hk => by
  obtain ⟨i, _, e, _⟩ := j5 k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
 obtain ⟨i, hi, e, j, hj, hx⟩ := j5 _ h1
 have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
 refine ⟨?_, i * d + j, ?_, hx⟩
 ·rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
 ·rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem QkM {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * Qad d n < 2 ^ (n * d) ∧
  ∀ r, (c * Qad d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
 intro n
 induction n with
 | zero => exact ⟨by simp [Qad], fun r h => by simp [Qad] at h⟩
 | succ n ih =>
  have hlt : Qad d n < 2 ^ (n * d) := by
   apply Nat.lt_pow_two_of_testBit
   intro i hi
   cases hb : (Qad d n).testBit i
   ·rfl
   ·obtain ⟨j, hj, e⟩ := (Qbs d n i).mp hb
    have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
    omega
  have e0 : Qad d (n + 1) = 2 ^ (n * d) * 1 + Qad d n := by
   rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
  have e : c * Qad d (n + 1) = 2 ^ (n * d) * c + c * Qad d n := by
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
theorem Qer {n d x r : ℕ} (hd : 0 < d)
  (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
 have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [QaI]
  have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
   have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
   rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [this]; rfl
 obtain ⟨h1, h2⟩ := (QkM hd hc n).2 r h
 refine ⟨h1, ?_⟩
 rw [QaI, Bool.and_eq_true] at h2
 obtain ⟨t, ht⟩ := Qeq h2.2
 exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem Qjs (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
 induction ws with
 | nil => intro acc; rfl
 | cons w ws ih =>
  intro acc
  have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
  rw [e, ih]; simp
theorem Qjq (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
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
theorem Qjt (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
  vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
 induction vs with
 | nil => intros; rfl
 | cons v vs ih =>
  intro a b c e
  have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
  rw [h, ih]; rfl
theorem QeX (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
  (orF f vs a).testBit r = true := by
 induction vs with
 | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
 | cons v vs ih =>
  intro a h
  apply ih
  rw [QaX, Bool.or_eq_true]
  rcases h with h | ⟨u, hu, hb⟩
  ·exact Or.inl (Or.inl h)
  ·rcases List.mem_cons.mp hu with rfl | hu
   ·exact Or.inl (Or.inr hb)
   ·exact Or.inr ⟨u, hu, hb⟩
theorem Qjf {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
  e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
  ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
 induction L with
 | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
 | cons z L ih =>
  intro c e h
  obtain ⟨h1, h2, h3⟩ := ih _ _ h
  rw [QaX, QaI, Bool.or_eq_false_iff] at h1
  rw [QaX, Bool.or_eq_true] at h2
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
theorem Qjr {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
  (jc : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
   ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
  VOk q (vUp1 on v) t := by
 unfold vUp1
 cases hz : Nat.beq (Nat.land v.c on) 0
 ·show VOk q (vFix v (Nat.land v.c on)) t
  unfold vFix
  have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
   intro r hr
   rw [QaI, QaI, Bool.and_eq_true, Bool.and_eq_true] at hr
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
   rw [QaI, QaI, Bool.and_eq_true, Bool.and_eq_true] at hr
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
    rw [QaI, hv.2.1 hk r hr hs, b r hr, hs]; rfl
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
  ·obtain ⟨r, hr⟩ := bne0 hm
   obtain ⟨a, b⟩ := um r hr
   refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
   ·intro hk r hr hs
    show (Nat.land v.c v.m).testBit r = true
    rw [QaI, hv.2.2 hk r hr hs, b r hr, hs]; rfl
  ·exact hv
 ·exact hv
theorem Qew {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
  (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
  (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
  (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
  (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
  (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
  Qe5 d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)
   fuel (L.map Prod.fst) A B C E = true := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro L A B C E hL hT hA hB hC hE
  have e : Qe5 d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)
   (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)
   (Qe5 d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
  rw [e, Qjt]
  have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact QeX _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
   ·exact (he hk).elim
  have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact QeX _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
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
   exact QeX _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
  have gu := fun r => Qjf (r := r) L 0 0
  generalize orF V.p (L.map Prod.fst) 0 = a at *
  generalize orF V.m (L.map Prod.fst) 0 = b at *
  generalize orF V.c (L.map Prod.fst) 0 = c1 at *
  generalize dupF (L.map Prod.fst) 0 0 = c2 at *
  unfold vR0 vR1 vR2
  have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
   intro r hr h1 h2
   rw [QbP, QaX, ga r hr h1 h2]
   cases hb : B.testBit r
   ·cases hc : C.testBit r
    ·rfl
    ·rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
  have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
   intro r hr h1 h2
   rw [QbP, QaX, gb r hr h1 h2]
   cases hb : A.testBit r
   ·cases hc : E.testBit r
    ·rfl
    ·rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
  generalize ndf a (Nat.lor B C) = p at *
  generalize ndf b (Nat.lor A E) = m at *
  have cov : Nat.beq (ndf (Qak n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
   cases h : Nat.beq (ndf (Qak n d) (Nat.lor (Nat.lor p m) c1)) 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QbP, QaX, QaX, Bool.and_eq_true, kwFull_bit] at hr
    obtain ⟨hN, hr⟩ := hr
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rfl
  rw [cov]
  show vR3 d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qad d n) _ _ A B C E a b _ _ _ = true
  have ffp : ∀ r, (ndf (Qak n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
   intro r hr
   rw [QbP, QaX, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rw [gm r hN h1 h2] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have ffn : ∀ r, (ndf (Qak n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
   intro r hr
   rw [QbP, QaX, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gp r hN h1 h2] at hr; simp at hr
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have fon : ∀ r, (ndf (Qak n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
   intro r hr
   rw [QbP, QaX, QaX, Bool.and_eq_true, kwFull_bit] at hr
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
  generalize ndf (Qak n d) (Nat.lor m c1) = fp at *
  generalize ndf (Qak n d) (Nat.lor p c1) = fn at *
  generalize ndf (Qak n d) (Nat.lor (Nat.lor p m) c2) = on at *
  unfold vR3
  have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = true := by
   intro r hr
   rw [QaX, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hA r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qef hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaX, Bool.or_eq_true, QbP, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hC r' hx
     cases h1 : q.row (r' / d)
     ·rw [gb r' dZ h1 dY] at hb; exact Bool.noConfusion hb
     ·rfl
  have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = false := by
   intro r hr
   rw [QaX, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hB r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qef hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaX, Bool.or_eq_true, QbP, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hE r' hx
     cases h1 : q.row (r' / d)
     ·rfl
     ·rw [ga r' dZ h1 dY] at hb; exact Bool.noConfusion hb
  have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fn (ndf A a)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = true := by
   intro r hr
   rw [QaX, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hC r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qer hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaX, Bool.or_eq_true, QbP, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hA r' hx
     cases h1 : q.col (r' % d)
     ·rw [ga r' dZ dW h1] at hb; exact Bool.noConfusion hb
     ·rfl
  have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fp (ndf B b)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = false := by
   intro r hr
   rw [QaX, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hE r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qer hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaX, Bool.or_eq_true, QbP, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hB r' hx
     cases h1 : q.col (r' % d)
     ·rfl
     ·rw [gb r' dZ dW h1] at hb; exact Bool.noConfusion hb
  generalize Nat.lor A (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
  generalize Nat.lor B (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
  generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fn (ndf A a))) = C' at *
  generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fp (ndf B b))) = E' at *
  unfold vR4
  have z1 : Nat.beq (Nat.land A' B') 0 = true := by
   cases h : Nat.beq (Nat.land A' B') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaI, Bool.and_eq_true] at hr
    have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  have z2 : Nat.beq (Nat.land C' E') 0 = true := by
   cases h : Nat.beq (Nat.land C' E') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaI, Bool.and_eq_true] at hr
    have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  rw [z1, z2]
  cases jc : Nat.beq on 0
  ·show vUpd on _ (L.map Prod.fst) [] = true
   rw [Qjq, List.append_nil]
   have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map, List.map_map]; rfl
   rw [e2]
   apply ih
   ·intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply Qjr (hL x hx)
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
def qdOf {ps ns T : List ℕ} (q : Q2Fact (Qat ps ns) T.toFinset) : QD (ps.length * ns.length) ns.length T where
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
  have hm : (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∈ Qat ps ns := by
   rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
   unfold Qat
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
theorem QeU {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
  (q : Q2Fact (Qat ps ns) (ws.map W.tt).toFinset)
  (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (Qat ps ns).length then
   (w.tt.testBit (Qat ps ns)[r].1 != w.tt.testBit (Qat ps ns)[r].2) else false)
  (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (Qat ps ns).length then
   (w.tt.testBit (Qat ps ns)[r].1 && !w.tt.testBit (Qat ps ns)[r].2) else false) :
  Qfy fuel ns.length (Nat.xor (Qak ps.length ns.length) (QaB ps.length ns.length)) (QaB ps.length ns.length)
   (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length) D ws = true := by
 have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qat ps ns).length,
   (Qat ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
  intro r hr
  have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have b : r % ns.length < ns.length := Nat.mod_lt _ hd
  have e := Qb8 a b
  have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
  refine ⟨by rw [QaG]; exact hr, ?_⟩
  rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
  congr 1; exact er.symm
 have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [QbZ, h0 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaG]; exact hc)] at hr; exact Bool.noConfusion hr
 have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [QbZ, Qe7, h0 w hw, h1 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaG]; exact hc), dite_eq_right (by rw [QaG]; exact hc)] at hr; exact Bool.noConfusion hr
 have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [QbZ, h0 w hw, dite_eq_left h, e]; rfl
 have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [QbZ, Qe7, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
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
 unfold Qfy
 rw [Qci, Qjs, Qfc, List.append_nil]
 have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
   (Nat.shiftRight (ndf (Qan ws).1 (Qan ws).2) D).testBit r = true →
   (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
    ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
  intro w hw r hN hs hU
  rw [QbZ, QbP, Bool.and_eq_true] at hU
  have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
   intro t ht hb
   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
   by_contra bD
   have := QcP hu hw (fun e => bD (by rw [e])) (es u hu r hb hN) hs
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
 generalize Nat.shiftRight (ndf (Qan ws).1 (Qan ws).2) D = U at *
 have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
  rw [List.map_reverse, List.map_map]; rfl
 rw [eL]
 apply Qew hd (qdOf q)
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
     rw [QaI, Bool.and_eq_true] at hr'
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
    rw [QaX, hp]; rfl
  ·intro hk r hr hs
   show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
   have hp := (em w hw r hr).trans hs
   have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
    cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
    ·obtain ⟨r', hr'⟩ := bne0 h
     rw [QaI, Bool.and_eq_true] at hr'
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
    rw [QaX, hp, Bool.or_true]
 ·intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
 all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem Qe0 {M ac k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (hf : ∀ v ∈ ws, WWF M (QaM M ac (List.range 36)) lanes v)
  (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaM M ac (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdq M ac k ws = true := by
 unfold Qdq
 simp only [QaY]
 cases hb : Nat.beq k (Nat.succ (lenW ws))
 ·rfl
 ·obtain ⟨q⟩ := h hb
  have e1 : Qct (QaW M ac (List.range 36)).length
    (Nat.xor (Qak (Qbh M ac (List.range 36)).length (QaW M ac (List.range 36)).length) (QaB (Qbh M ac (List.range 36)).length (QaW M ac (List.range 36)).length))
    (QaB (Qbh M ac (List.range 36)).length (QaW M ac (List.range 36)).length) (Nat.sub (Nat.pow 2 (QaW M ac (List.range 36)).length) 1)
    (Qak (Qbh M ac (List.range 36)).length (QaW M ac (List.range 36)).length)
    (preD (Qbh M ac (List.range 36)).length (QaW M ac (List.range 36)).length) ws = true := by
   rw [Qe1]; exact Qe3 (QeA q hf)
  rw [e1]
  cases hd : Nat.ble 1 (QaW M ac (List.range 36)).length
  ·rfl
  replace hd := Nat.ble_eq.mp hd
  show Qfy 4 _ _ _ _ _ _ _ ws = true
  have e0 : QaC M ac (List.range 36) = Qat (Qbh M ac (List.range 36)) (QaW M ac (List.range 36)) := rfl
  have q' : Q2Fact (Qat (Qbh M ac (List.range 36)) (QaW M ac (List.range 36))) (ws.map W.tt).toFinset :=
   ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
  refine QeU (ps := Qbh M ac (List.range 36)) (ns := QaW M ac (List.range 36)) hd 4 q' ?_ ?_
  ·intro w hw r
   have := QaH (Qcp (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdG] at this
   exact this
  ·intro w hw r
   have := Qaz (Qcp (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdG] at this
   exact this
def PQ (M t p q : ℕ) : Prop := M.testBit p = true ∧ t.testBit p = true ∧ M.testBit q = true ∧ t.testBit q = false
structure Own (M t : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (pol : ℕ → Bool) : Prop where
 mem : ∀ p q, PQ M t p q → f p q ∈ s ∧ QDir (pol (f p q)) (f p q) p q
 rect : ∀ p q p' q', PQ M t p q → PQ M t p' q' → f p q = f p' q' → f p q' = f p q
theorem Qjz {M a b z : ℕ} (hz : z ∈ bopM M a b) (e : Bool) :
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
theorem QeC {M t a b z : ℕ} {r : Finset ℕ} {f' : ℕ → ℕ → ℕ} {pol' : ℕ → Bool}
  (na : a ∉ r) (nb : b ∉ r) (aT : a ≠ b) (hz : z ∈ bopM M a b) (old : Own M t (insert z r) f' pol') :
  ∃ f, Own M t (insert a (insert b r)) f (fun w => if w = a ∨ w = b then pol' z else pol' w) := by
 obtain ⟨D, hD, hc⟩ := Qjz hz (pol' z)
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
theorem own0 {M t : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : Qam (bopM M) (uopM M) t zs s)
  (hc : s.card = zs.length + 1) : ∃ f, Own M t s f (fun _ => true) := by
 induction zs generalizing s with
 | nil =>
  change s = {t} at h; subst h
  exact ⟨fun _ _ => t, fun p q hd => ⟨by simp, hd.2.1, hd.2.2.2⟩, fun _ _ _ _ _ _ _ => rfl⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, bA, aU, hs, rfl⟩, ht⟩
  have bN : z ∉ r := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have fc := Qay ht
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
   obtain ⟨f, hf⟩ := QeC na nb aT hz fg
   rw [aD]
   exact ⟨f, by simpa using hf⟩
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   have := Finset.card_insert_le a r
   rw [← aD] at this; omega
theorem own1 {M t p0 q0 : ℕ} (hd0 : PQ M t p0 q0) {zs : List ℕ} {s : Finset ℕ}
  (h : Qam (bopM M) (uopM M) t zs s) (hc : s.card = zs.length)
  (hm : ∀ w ∈ s, ¬ QDir true w p0 q0) : ∃ f pol, Own M t s f pol := by
 induction zs generalizing s with
 | nil => change s = {t} at h; subst h; simp at hc
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, bA, aU, hs, rfl⟩, ht⟩
  have bN : z ∉ r := fun hx => aU (hs ▸ Finset.mem_union_right _ hx)
  have fc := Qay ht
  have hi := Finset.card_insert_of_notMem bN
  rw [hi] at fc
  rw [List.length_cons] at hc
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hm' : ∀ w ∈ insert z r, ¬ QDir true w p0 q0 := by
    intro w hw hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    ·rcases Qdo hz hq with h | h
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
     obtain ⟨f, hf⟩ := QeC ha hb aT hz fg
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
theorem Qdt (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) : ∀ (ws : List W) (acc : List ℕ) (a b : ℕ), ∃ A B,
  covK g k ws acc a b = k ((ws.map g).reverse ++ acc) A B ∧
  (∀ r, A.testBit r = true ↔ a.testBit r = true ∨ ∃ w ∈ ws, (g w).testBit r = true) ∧
  (∀ r, B.testBit r = false → b.testBit r = false ∧ (a.testBit r = true → ∀ w ∈ ws, (g w).testBit r = false) ∧
   ∀ w ∈ ws, ∀ w' ∈ ws, (g w).testBit r = true → (g w').testBit r = true → w = w')
 | [], acc, a, b => ⟨a, b, rfl, by simp, by simp⟩
 | w :: ws, acc, a, b => by
  obtain ⟨A, B, h1, h2, h3⟩ := Qdt g k ws (g w :: acc) (Nat.lor a (g w)) (Nat.lor b (Nat.land a (g w)))
  refine ⟨A, B, ?_, ?_, ?_⟩
  ·have e : covK g k (w :: ws) acc a b = stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' =>
    stT (Nat.lor a x) fun a' => covK g k ws (x :: acc) a' b' := rfl
   rw [e, QaY, QaY, QaY, h1]; simp
  ·intro r
   rw [h2, QaX, Bool.or_eq_true]
   simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  ·intro r hr
   obtain ⟨g1, g2, g3⟩ := h3 r hr
   rw [QaX, Bool.or_eq_false_iff, QaI] at g1
   obtain ⟨g1, g4⟩ := g1
   have g5 : (g w).testBit r = true → ∀ w' ∈ ws, (g w').testBit r = false := fun h =>
    g2 (by rw [QaX, h, Bool.or_true])
   refine ⟨g1, fun ha => ?_, ?_⟩
   ·rw [ha, Bool.true_and] at g4
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    ·exact g4
    ·exact g2 (by rw [QaX, ha, Bool.true_or]) w' hw'
   ·intro u hu v hv h h'
    rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
    ·rfl
    ·exact absurd h' (by rw [g5 h v hv1]; exact Bool.false_ne_true)
    ·exact absurd h (by rw [g5 h' u hu1]; exact Bool.false_ne_true)
    ·exact g3 u hu1 v hv1 h h'
theorem Qda {n d U : ℕ} (hd : 0 < d) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r) :
  ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), (xs.map Prod.fst).Nodup →
   (∀ p ∈ xs, ∀ r, p.2.testBit r = true → U.testBit r = true → r < n * d ∧ F r = p.1) →
   (∀ p ∈ xs, ∀ r, acc.testBit r = true → F r ≠ p.1) →
   hDis d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qad d n) U (xs.map Prod.snd) acc = true
 | [], _, _, _, _ => rfl
 | p :: xs, acc, hn, h1, h2 => by
  rw [List.map_cons, List.nodup_cons] at hn
  have e : ∀ L H cm RS, hDis d L H cm RS U ((p :: xs).map Prod.snd) acc = stT (Nat.land p.2 U) fun f =>
   Bool.rec (motive := fun _ => Bool)
    (stT (Nat.land (rowS d L H cm f) (colS d cm RS f)) fun h =>
     Bool.rec (motive := fun _ => Bool) false (stT (Nat.lor acc h) (hDis d L H cm RS U (xs.map Prod.snd))) (Nat.beq (Nat.land acc h) 0))
    (hDis d L H cm RS U (xs.map Prod.snd) acc) (Nat.beq f 0) := fun _ _ _ _ => rfl
  rw [e, QaY]
  cases hf : Nat.beq (Nat.land p.2 U) 0
  ·show stT _ _ = true
   rw [QaY]
   have hh : ∀ r, (Nat.land (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.land p.2 U))).testBit r = true → F r = p.1 := by
    intro r h
    rw [QaI, Bool.and_eq_true] at h
    obtain ⟨_, r1, e1, b1⟩ := Qef hd h.1
    obtain ⟨_, r2, e2, b2⟩ := Qer hd h.2
    rw [QaI, Bool.and_eq_true] at b1 b2
    obtain ⟨l1, f1⟩ := h1 p List.mem_cons_self r1 b1.1 b1.2
    obtain ⟨l2, f2⟩ := h1 p List.mem_cons_self r2 b2.1 b2.2
    have := hr r1 r2 l1 l2 (f1.trans f2.symm)
    rw [e1, e2, Nat.mul_comm, Nat.div_add_mod] at this
    exact this.trans f1
   have hz : Nat.beq (Nat.land acc (Nat.land (rowS d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.land p.2 U)))) 0 = true := by
    by_contra hc
    obtain ⟨r, hr'⟩ := bne0 (Bool.eq_false_iff.mpr hc)
    rw [QaI, Bool.and_eq_true] at hr'
    exact h2 p List.mem_cons_self r hr'.1 (hh r hr'.2)
   rw [hz]
   show stT _ _ = true
   rw [QaY]
   refine Qda hd F hr xs _ hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
   intro q hq r h
   rw [QaX, Bool.or_eq_true] at h
   rcases h with h | h
   ·exact h2 q (List.mem_cons_of_mem _ hq) r h
   ·intro he
    exact hn.1 (List.mem_map.mpr ⟨q, hq, by rw [← he, hh r h]⟩)
  ·exact Qda hd F hr xs acc hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
theorem Qc1 {n d : ℕ} (hd : 0 < d) {ws : List W} {g : W → ℕ} (aR : (ws.map W.tt).Nodup) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r)
  (hB : ∀ w ∈ ws, ∀ r, (g w).testBit r = true → r < n * d)
  (hO : ∀ r < n * d, ∃ w ∈ ws, w.tt = F r ∧ (g w).testBit r = true) :
  covK g (rEnd d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)) ws [] 0 0 = true := by
 obtain ⟨A, B, h1, h2, h3⟩ := Qdt g (rEnd d (Nat.xor (Qak n d) (QaB n d)) (QaB n d) (Nat.sub (Nat.pow 2 d) 1)
  (Qak n d) (Qad d n)) ws [] 0 0
 rw [h1, List.append_nil]
 unfold rEnd
 have hA : Nat.beq A (Qak n d) = true := by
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
 rw [QaY]
 have e : (ws.map g).reverse = ((ws.map fun w => (w.tt, g w)).reverse).map Prod.snd := by simp [List.map_reverse, Function.comp_def]
 rw [e]
 apply Qda hd F hr
 ·rw [List.map_reverse, List.nodup_reverse]; simpa [Function.comp_def] using aR
 ·intro p hp r h hU
  rw [List.mem_reverse, List.mem_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hl := hB w hw r h
  rw [QbP, Bool.and_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨w0, dt, e0, b0⟩ := hO r hl
  have := (h3 r hU.2).2.2 w hw w0 dt h b0
  exact ⟨hl, by rw [← e0, this]⟩
 ·intro p _ r h; simp at h
theorem QkV {D U : ℕ} (w : W) (r : ℕ) : (gCol D U w).testBit r =
    (((gPos D w).testBit r && !((Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) != 0)) ||
     ((Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r && !((Nat.land (gPos D w) U) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gCol vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not]
  cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 <;> simp [QaX]
theorem QgZ {D V : ℕ} (g : W → ℕ) (w : W) (r : ℕ) : (gNx D V g w).testBit r =
    ((((g w).testBit r && (gPos D w).testBit r) && !((Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) != 0)) ||
     (((g w).testBit r && (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r) && !((Nat.land (Nat.land (g w) (gPos D w)) V) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gNx vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not, QaY, ← QaI, ← QaI]
  cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight w.s0 D)) V) 0 <;>
    cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) 0 <;> simp [QaX]
theorem rr_of {M t k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W} {zs : List ℕ} (aR : (ws.map W.tt).Nodup)
  (hf : ∀ v ∈ ws, WWF M (QaM M t (List.range 36)) lanes v)
  (hp : ∀ pq ∈ QaM M t (List.range 36), PQ M t pq.1 pq.2)
  (h : Qam (bopM M) (uopM M) t zs (ws.map W.tt).toFinset) (bv : zs.length ≤ k)
  (hQ : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaM M t (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdp (2 ^ (QaM M t (List.range 36)).length - 1) M t k ws = true := by
 have cF : (ws.map W.tt).toFinset.card = ws.length := by
  rw [List.toFinset_card_of_nodup aR, List.length_map]
 have hc := Qay h
 rw [cF] at hc
 have e0 : QaC M t (List.range 36) = Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36)) := rfl
 have b1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (preD (Qbh M t (List.range 36)).length (QaW M t (List.range 36)).length + r) =
   if h : r < (Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36))).length then
   (w.tt.testBit (Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36)))[r].1 !=
    w.tt.testBit (Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaH (Qcp (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdG] at this
  exact this
 have b0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (preD (Qbh M t (List.range 36)).length (QaW M t (List.range 36)).length + r) =
   if h : r < (Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36))).length then
   (w.tt.testBit (Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36)))[r].1 &&
    !w.tt.testBit (Qat (Qbh M t (List.range 36)) (QaW M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := Qaz (Qcp (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdG] at this
  exact this
 have pq : ∀ p ∈ Qbh M t (List.range 36), ∀ q ∈ QaW M t (List.range 36), PQ M t p q := by
  intro p hp q hq
  simp only [Qbh, QaW, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp hq
  exact ⟨hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩
 generalize hD : preD (Qbh M t (List.range 36)).length (QaW M t (List.range 36)).length = D at b1 b0
 have key : 0 < (QaW M t (List.range 36)).length → ∀ f pol, Own M t (ws.map W.tt).toFinset f pol →
   ((∀ w, pol w = true) → rrG Qfa M t ws = true) ∧ rrG Qe9 M t ws = true := by
  intro hd f pol ho
  have hb : Nat.ble 1 (QaW M t (List.range 36)).length = true := Nat.ble_eq.mpr hd
  unfold rrG Qfa Qe9
  simp only [QaY]
  rw [hb, hD]
  generalize hps : Qbh M t (List.range 36) = ps at b1 b0 pq hd
  generalize hns : QaW M t (List.range 36) = ns at b1 b0 pq hd
  have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qat ps ns).length,
    (Qat ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∧
    PQ M t (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
   have b : r % ns.length < ns.length := Nat.mod_lt _ hd
   have e := Qb8 a b
   have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
   rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
   exact ⟨by rw [QaG]; exact hr, by congr 1; exact er.symm, pq _ (List.getElem_mem a) _ (List.getElem_mem b)⟩
  have lt0 : ∀ w ∈ ws, ∀ r, (gPos D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gPos, QbZ, b0 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaG]; exact hc)] at hr; exact Bool.noConfusion hr
  have lt1 : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gAll, QbZ, b1 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaG]; exact hc)] at hr; exact Bool.noConfusion hr
  have e0 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gPos D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gPos, QbZ, b0 w hw, dite_eq_left h, e]
  have e1 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gAll D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) != w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gAll, QbZ, b1 w hw, dite_eq_left h, e]
  have em : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = ((gAll D w).testBit r ^^ (gPos D w).testBit r) := by
   intro w _ r; rw [QbZ, Qe7, gAll, gPos, QbZ, QbZ]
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
   refine Qc1 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec lt0 ?_
   intro r hr
   obtain ⟨w, hw, e, q⟩ := own r hr
   refine ⟨w, hw, e, ?_⟩
   rw [jf] at q
   rw [e0 w hw r hr, q.1, q.2]; rfl
  ·obtain ⟨A, B, c1, c2, c3⟩ := Qdt (gAll D) (fun _ a b => stT (ndf a b) fun U =>
    Bool.rec (motive := fun _ => Bool) false
     (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd ns.length (Nat.xor (Qak ps.length ns.length) (QaB ps.length ns.length)) (QaB ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length)) ws [] 0 0) ws [] 0 0)
     (covK (gCol D U) (rEnd ns.length (Nat.xor (Qak ps.length ns.length) (QaB ps.length ns.length)) (QaB ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length)) ws [] 0 0)) ws [] 0 0
   show covK (gAll D) _ ws [] 0 0 = true
   simp only [QaY] at c1 ⊢
   rw [c1]
   have un : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → (ndf A B).testBit r = true →
     r < ps.length * ns.length ∧ QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    have hl := lt1 w hw r h
    rw [QbP, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q⟩ := own r hl
    have b : (gAll D w0).testBit r = true := by
     rw [e1 w0 dt r hl, q.1, q.2]; cases pol w0.tt <;> rfl
    rw [(c3 r hU.2).2.2 w hw w0 dt h b]
    exact ⟨hl, q⟩
   have nz : ∀ x : ℕ, (x != 0) = true → ∃ r, x.testBit r = true := fun x hx =>
    Nat.exists_testBit_of_ne_zero (by simpa using hx)
   have hW : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → r < ps.length * ns.length := by
    intro w hw r h
    rw [QkV, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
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
    rw [QkV]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (gPos D w) (ndf A B) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaI, Bool.and_eq_true] at h1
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
      rw [QaI, Bool.and_eq_true, em w hw] at h1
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
   have g2 := Qc1 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec hW (fun r hr => by
    obtain ⟨w, hw, e, _, b⟩ := jg r hr; exact ⟨w, hw, e, b⟩)
   rw [g2]
   obtain ⟨A', B', c1', _, c3'⟩ := Qdt (gCol D (ndf A B)) (fun _ a b => stT (ndf a b) fun V =>
    covK (gNx D V (gCol D (ndf A B))) (rEnd ns.length (Nat.xor (Qak ps.length ns.length) (QaB ps.length ns.length)) (QaB ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length)) ws [] 0 0) ws [] 0 0
   show covK (gCol D (ndf A B)) _ ws [] 0 0 = true
   simp only [QaY] at c1' ⊢
   rw [c1']
   have un' : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → (ndf A' B').testBit r = true →
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    rw [QbP, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q, b⟩ := jg r (hW w hw r h)
    rw [(c3' r hU.2).2.2 w hw w0 dt h b]
    exact q
   refine Qc1 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec ?_ ?_
   ·intro w hw r h
    rw [QgZ, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact hW w hw r h.1.1
   ·intro r hr
    obtain ⟨w, hw, e, q, b⟩ := jg r hr
    refine ⟨w, hw, e, ?_⟩
    rw [QgZ, b, Bool.true_and, Bool.true_and]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (gPos D w)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaI, QaI, Bool.and_eq_true, Bool.and_eq_true] at h1
      have s0 := h1.1.2
      rw [e0 w hw r1 (hW w hw r1 h1.1.1), Bool.and_eq_true, Bool.not_eq_true'] at s0
      have := (un' w hw r1 h1.1.1 h1.2).1
      rw [hq, s0.1] at this; exact Bool.noConfusion this
     rw [z, em w hw, e1 w hw r hr, e0 w hw r hr, q.1, q.2]; simp
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaI, QaI, Bool.and_eq_true, Bool.and_eq_true, em w hw] at h1
      have l1 := hW w hw r1 h1.1.1
      have s1 := h1.1.2
      rw [e1 w hw r1 l1, e0 w hw r1 l1] at s1
      have := un' w hw r1 h1.1.1 h1.2
      rw [hq] at this
      rw [this.1, this.2] at s1; exact Bool.noConfusion s1
     rw [z, e0 w hw r hr, q.1, q.2]; simp
 have nd : ∀ T, (0 < (QaW M t (List.range 36)).length → rrG T M t ws = true) → rrG T M t ws = true := by
  intro T h
  by_cases hd : 0 < (QaW M t (List.range 36)).length
  ·exact h hd
  ·have hb : Nat.ble 1 (QaW M t (List.range 36)).length = false := by
    rw [Bool.eq_false_iff]; intro hh; exact hd (Nat.ble_eq.mp hh)
   unfold rrG; simp only [QaY]; rw [hb]
 unfold Qdp
 rw [QaY]
 cases h0 : Nat.beq (Nat.succ k) (lenW ws)
 ·cases h1 : Nat.beq k (lenW ws)
  ·exact Qe0 hf hQ
  ·cases h2 : Nat.beq (Qas false ws) (2 ^ (QaM M t (List.range 36)).length - 1)
   ·apply nd; intro hd
    rw [QdM, Nat.beq_eq] at h1
    have ex : ∃ pq ∈ QaM M t (List.range 36), ∀ w ∈ ws, ¬ QDir true w.tt pq.1 pq.2 := by
     by_contra hc
     push_neg at hc
     have : Qas false ws = 2 ^ (QaM M t (List.range 36)).length - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [QbG, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      ·rintro ⟨w, hw, h⟩
       have h' : w.s0.testBit r = true := h
       rw [Qaz (hf w hw)] at h'
       by_contra hr
       rw [dite_eq_right hr] at h'; exact Bool.noConfusion h'
      ·intro hr
       obtain ⟨w, hw, q⟩ := hc _ (List.getElem_mem hr)
       refine ⟨w, hw, ?_⟩
       show w.s0.testBit r = true
       rw [Qaz (hf w hw), dite_eq_left hr, q.1, q.2]; rfl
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
 ·rw [QdM, Nat.beq_eq] at h0
  apply nd; intro hd
  obtain ⟨f, ho⟩ := own0 h (by rw [cF]; omega)
  exact (key hd f _ ho).1 (fun _ => rfl)
theorem Qd0 {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (dj : ac ≠ 0) (dk : ac ≠ M)
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (ed : ad = QaM M ac (List.range 36))
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
   (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
   QbO avM_fn lanes k pz ws →
   QbW (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k →
   Qch M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) k ls pz ws = true := by
 intro k; induction k with
 | zero =>
  intro ls pz zs ws aR _ _ aO bv
  have cC : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cC
  obtain ⟨x, rfl, hx⟩ := Qbb aR aO
  simp [Qch, Qea, hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws aR _ _ aO bv
   exact Qcd aR (QaD aO) bv
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws aR bu _ aO bv
    exact Qdh aR (fun w hw => (bu w hw).sub) dj dk (QaD aO) bv
   | succ k =>
    intro ls pz zs ws aR bu ax aO bv
    change (Qek (2 ^ ad.length - 1) M ac (k + 3) ws && Qfw M ac (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)
     (Qch M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)) ls pz ws) = true
    rw [Bool.and_eq_true]
    constructor
    ·have cF : (ws.map W.tt).toFinset.card = ws.length := by
      rw [List.toFinset_card_of_nodup aR, List.length_map]
     subst ed
     refine (QeZ _ _ _ _ _).trans (rr_of aR bu hp (QaD aO) bv fun hq => ?_)
     rw [QdM, Nat.beq_eq] at hq
     exact QeW hp (QaD aO) (by omega)
    ·have i4 := Qe8 M ac (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)
      (Qch M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)) ⟨ls, pz, ws⟩
     rw [i4, Bool.or_eq_true]
     by_cases hg : ws.map W.tt = [ac]
     ·left; simp [Qea, hg]
     ·right; rw [List.any_eq_true]
      obtain ⟨c, hc, zs', c4, cA, aP, hX, hY⟩ := Qfi hp bL aR bu ax aO bv hg
      exact ⟨c, hc, ih c.ls c.pz zs' c.ws cA aP hX hY c4⟩
def QaR (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * QaR tt ag
def QaQ (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * QaQ tt ag
lemma Qc7 (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdO (QaR tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
 induction lanes with
 | nil => exact ⟨by simp [QaR], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaR
  have gi : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qaw]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaR tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
    rw [hm]; refine ⟨gi, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa6] using he
   | succ l =>
    rw [Qax]
    have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaR tt ag) / 64 =
      QaR tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qc6 (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdO (QaQ tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
 induction lanes with
 | nil => exact ⟨by simp [QaQ], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaQ
  have gi : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qaw]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaQ tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
    rw [hm]; refine ⟨gi, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa6] using he
   | succ l =>
    rw [Qax]
    have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaQ tt ag) / 64 =
      QaQ tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qfh {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (bu : ∀ w ∈ ws, WWF M ad lanes w) (aI : ws.length ≤ 63) :
  sumC ws < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qae (sumC ws) l = Qal ws l ∧ Qal ws l ≤ ws.length := by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, Qal, Qcr], by simp [Qal]⟩⟩
 | cons w ag ih =>
  have bs := bu w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bu x (List.mem_cons_of_mem _ hx)
  have ⟨hZ, eQ⟩ := ih aG (by simp only [List.length_cons] at aI; omega)
  have ef := QaO bs
  have du := QbS lanes.length w.c (sumC ag) ef.1 hZ (fun l hl => by
   have := (ef.2 l hl).1; have := (eQ l hl).1; have := (eQ l hl).2
   simp only [List.length_cons] at aI; omega)
  refine ⟨du.1, fun l hl => ?_⟩
  change Qae (w.c + sumC ag) l = Qae w.c l + Qal ag l ∧
   Qae w.c l + Qal ag l ≤ ag.length + 1
  rw [du.2 l hl, (eQ l hl).1]
  have := (ef.2 l hl).1; have := (eQ l hl).2
  exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def Qaf : ℕ := 17816494766
lemma QgY : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma Qbp (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
 rw [QgY, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qku (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map Qku
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def QeP (M k : ℕ) : Prop := ¬ QbI (bopM M) (uopM M) (Qaf &&& M) k (avM M)
def Qeb (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
 Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
 Nat.beq w.lo (loOf ad w.tt) && Nat.beq w.hi (hiOf ad w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (QaR w.tt lanes) && Nat.beq w.b (QaQ w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOf ad w
 let hi := hiOf ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaR w lanes
 let b := QaQ w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def Qbd : List ℕ → List ℕ → List ℕ
 | [], acc => acc.reverse
 | x :: xs, acc => if acc.contains x then Qbd xs acc else Qbd xs (x :: acc)
lemma Qfr {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (h : Qeb M ad lanes w = true) : WWF M ad lanes w := by
 unfold Qeb at h
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Qa6, QaN, Qd7] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a7, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
 refine ⟨a7, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
 ·rw [ha]; exact Qc7 w.tt lanes
 ·rw [hb]; exact Qc6 w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem QeK (W : List (List Bool)) (i r : ℕ) :
  (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem QaU (W : List (List Bool)) (i r : ℕ) :
  (beh W i).testBit r = (W.getD r []).getD i false := by
 rw [beh, QcA, QeK]
theorem Qdx {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
 exact List.getElem_mem h
theorem Qdy {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
 simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem QeI {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
  (step w g).getD i false = w.getD i false := by
 simp only [step, List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 ·rw [List.getElem?_append_left h]
 ·rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem QeJ {w : List Bool} {g : Gate} :
  (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
 simp [step, List.getD_eq_getElem?_getD]
theorem QdL (W : List (List Bool)) (g : Gate) (r : ℕ) :
  (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < W.length
 ·simp [h]
 ·simp [h]
theorem Qe4 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
  (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaU, QaU, QdL]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]; rw [QeI (by rw [hl _ (Qdx h)]; exact hi)]
 ·simp only [h, ↓reduceIte]; rw [Qdy (Nat.le_of_not_lt h)]
theorem Qfs {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
  (hi : L ≤ i) : beh W i = 0 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaU, Nat.zero_testBit]
 by_cases h : r < W.length
 ·exact List.getD_eq_default _ _ (by rw [hl _ (Qdx h)]; exact hi)
 ·rw [Qdy (Nat.le_of_not_lt h)]; rfl
theorem Qjh {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
  (beh W i).testBit r = false := by
 rw [QaU, Qdy (by omega)]; rfl
lemma QeG {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_land, Qbp]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma Qfe {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Qbp]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def QeY (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem Qca {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (g : Gate) (z : ℕ)
  (hz : ∀ r, (r < NM → z.testBit r =
    g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
   (NM ≤ r → z.testBit r = false)) :
  beh (W.map (fun w => step w g)) L = z := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaU, QdL]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]
  have := QeJ (w := W.getD r []) (g := g)
  rw [hl _ (Qdx h)] at this
  rw [this, (hz r).1 (hN ▸ h)]
 ·simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem Qfp {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (av : Finset ℕ) (ax : ∀ i, Qau CELL_FULL av (beh W i))
  (g : Gate) (hg : QeY g) :
  ∃ z, (Qau CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
    (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
   beh (W.map (fun w => step w g)) L = z := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨iz, aI⟩ := hg
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at iz
 simp only at aI
 have hi := Qjh hN
 have i0 : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [Qbp]; simp; omega
 have eR : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [Qbp]; simp; omega
 match inputs, aI with
 | [], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qca hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
  ·refine ⟨0, Or.inl (Or.inl rfl), Qca hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qca hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
 | [i], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i, Or.inl (ax i), Qca hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], hi i r⟩
  ·refine ⟨beh W i, Or.inl (ax i), Qca hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], hi i r⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qca hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaU, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | [i, j], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i &&& beh W j, ?_, Qca hl hN _ _ ?_⟩
   ·by_cases cC : beh W i &&& beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i &&& beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·simp [jh] at cC
      ·left; rw [hi1, Nat.and_comm, QeG (hi j)]; exact ax j
      ·rcases ax j with ji | hj1 | hjm
       ·simp [ji] at cC
       ·left; rw [hj1, QeG (hi i)]; exact ax i
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.and_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], fun hr => by simp [hi i r hr]⟩
  ·refine ⟨beh W i ||| beh W j, ?_, Qca hl hN _ _ ?_⟩
   ·by_cases cC : beh W i ||| beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i ||| beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·left; rw [jh, Nat.zero_or]; exact ax j
      ·rw [hi1, Nat.or_comm, Qfe (hi j)] at bR; exact absurd rfl bR
      ·rcases ax j with ji | hj1 | hjm
       ·left; rw [ji, Nat.or_zero]; exact ax i
       ·rw [hj1, Qfe (hi i)] at bR; exact absurd rfl bR
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.or_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qca hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaU, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | _ :: _ :: _ :: _, h => simp at h
def Qdw (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem Qfj (gs : List Gate) :
  ∀ W, Qdw gs W = W.map (fun w => gs.foldl step w) := by
 induction gs with
 | nil => intro W; simp [Qdw]
 | cons g gs ih => intro W; show Qdw gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem Qfv (gs : List Gate) (hg : ∀ g ∈ gs, QeY g)
  (dj : Qaf ≠ 0) (dk : Qaf ≠ CELL_FULL) :
  ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
   (∀ i, Qau CELL_FULL av (beh W i)) → ∀ o, beh (Qdw gs W) o = Qaf →
   QbI (bopM CELL_FULL) (uopM CELL_FULL) Qaf gs.length av := by
 induction gs with
 | nil =>
  intro L W av _ _ ax o ho
  rcases (ho ▸ ax o) with h0 | h1 | hmem
  ·exact absurd h0 dj
  ·exact absurd h1 dk
  ·exact hmem
 | cons g gs ih =>
  intro L W av hl hN ax o ho
  obtain ⟨z, hz, jj⟩ := Qfp hl hN av ax g (hg g (by simp))
  have jk : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
   intro w hw; obtain ⟨w0, dt, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 dt]
  have dZ : (W.map (fun w => step w g)).length = NM := by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a, ha, b, hb, aT, hz⟩ | ⟨a, ha, hz⟩
  ·have aL : ∀ i, Qau CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact hin
    ·rw [Qe4 hl g hi]; exact ax i
   exact Or.inl (ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ av jk dZ aL o ho)
  ·have aL : ∀ i, Qau CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe4 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
  ·have aL : ∀ i, Qau CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe4 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inr ⟨a, ha, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
lemma QkT : X_FULL.length = NM := by decide +kernel
lemma QgX : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma QbY : Qaf ≠ 0 ∧ Qaf ≠ CELL_FULL ∧ Qaf &&& CELL_FULL = Qaf := by decide +kernel
lemma Qjd : (List.range 12).all (fun i =>
  let x := beh X_FULL i
  Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma Qje : enc (allCells.map (fun p => (17816494766 : ℕ).testBit (6 * p.1.val + p.2.val))) = Qaf := by decide +kernel
def QaJ (i j w : Nat) : Nat :=
 if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem Qdf (i j w k : Nat) :
  (QaJ i j w).testBit k = w.testBit (Equiv.swap i j k) := by
 by_cases eqij : i = j
 ·subst j
  simp [QaJ]
 by_cases ki : k = i
 ·subst k
  simp only [Equiv.swap_apply_left]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaJ, if_pos h] using h
  ·simp only [QaJ, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.true_or]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 by_cases kj : k = j
 ·subst k
  simp only [Equiv.swap_apply_right]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaJ, if_pos h] using h.symm
  ·simp only [QaJ, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.or_true]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 ·rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  unfold QaJ
  split
  ·rfl
  ·simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
    Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def Qai : List (Nat × Nat) → Nat → Nat
 | [], w => w
 | (i,j)::xs, w => QaJ i j (Qai xs w)
def Qb7 : List (Nat × Nat) → Equiv.Perm Nat
 | [] => Equiv.refl _
 | (i,j)::xs => (Equiv.swap i j).trans (Qb7 xs)
theorem Qa7 (xs : List (Nat × Nat)) (w k : Nat) :
  (Qai xs w).testBit k = w.testBit (Qb7 xs k) := by
 induction xs generalizing k with
 | nil => rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Qdf i j _ k).trans (ih _)
theorem Qdj (xs : List (Nat × Nat)) : Function.Injective (Qai xs) := by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩ := (Qb7 xs).surjective k
 simpa only [Qa7] using congrArg (fun z : Nat => z.testBit j) eq
theorem Qdk (xs : List (Nat × Nat)) (a b : Nat) :
  Qai xs (a &&& b) = Qai xs a &&& Qai xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa7, Nat.testBit_land]
theorem QdJ (xs : List (Nat × Nat)) (a b : Nat) :
  Qai xs (a ||| b) = Qai xs a ||| Qai xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa7, Nat.testBit_lor]
theorem Qdi (xs : List (Nat × Nat)) (a b : Nat) :
  Qai xs (a ^^^ b) = Qai xs a ^^^ Qai xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa7, Nat.testBit_xor]
theorem Qc4 (xs : List (Nat × Nat)) : Qai xs 0 = 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [Qa7]
theorem QcQ (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
  QbI (bopM m) (uopM m) g k s →
  QbI (bopM (Qai xs m)) (uopM (Qai xs m))
   (Qai xs g) k (s.image (Qai xs)) := by
 let f := Qai xs
 have fi : Function.Injective f := Qdj xs
 have z0 : f 0 = 0 := Qc4 xs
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
    ·exact Finset.mem_insert.mpr (Or.inl (Qdk xs a b))
    ·rcases Finset.mem_singleton.mp h with rfl
     exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (QdJ xs a b)))
   ·simpa only [Finset.image_insert] using ih _ next
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
    ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_singleton.mp member with rfl
    exact Finset.mem_singleton.mpr (Qdi xs m a)
   ·simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Qap (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
 ¬ QbI (bopM M) (uopM M) (Qaf &&& M) k (avMA M A)
def Qei : List ℕ → ℕ → List ℕ
 | [], _ => []
 | x :: xs, am => if am % 2 = 1 then x :: Qei xs (am / 2) else Qei xs (am / 2)
def inpA (am : ℕ) : List ℕ := Qei INP_ALL am
theorem Qdg {M k : ℕ} (h : Qap M INP_ALL k) : QeP M k := h
theorem Qg8 {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
 intro x hx
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
 exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem QcB {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
  (h' : Qap M A' k) : Qap M A k :=
 fun hb => h' (Qbq hb (Qg8 h))
theorem QbQ {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
  (h' : Qap M A' k) : Qap M A k :=
 QcB (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def Qbz (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
 ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
  ¬ QbW (bopM M) (uopM M) (Qaf &&& M) 0 zs S
theorem Qbk {M K : ℕ} {A : List ℕ} (h : Qbz M A K []) :
  Qap M A K := by
 intro hb
 obtain ⟨zs, bv, S, hS, aO⟩ := Qd3 hb
 exact h zs S bv hS (fun _ hr => nomatch hr) aO
theorem QdT (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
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
def QcN (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def Qcl (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaM M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbd raw []).map (mkW ad lanes)
def Qcv (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) : Bool :=
 let ad := QaM M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land Qaf M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qao lanes.length) &&
 Nat.beq aq (QaL K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qaf p.1) 0 && !Nat.beq (Nat.land Qaf p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (Qeb M ad lanes) &&
 A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem QdZ {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
  {A req : List ℕ}
  (dc : Qcv M ac aw aj af aq K lanes inpw A = true)
  (hL : ∀ p ∈ lanes, Qap p.1 A (p.2 - 1))
  (cp : ((inpw.sublists.filter (fun l => QcN M req l && QbF aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qch M ac aw aj af K s.ls s.pz s.ws) = true) :
  Qbz M A K req := by
 unfold Qcv at dc
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, Qa6, Qd7,
  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at dc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eg, bq⟩, ib⟩, ic⟩, gj⟩, gk⟩, eh⟩, gl⟩, hK13⟩, ej⟩,
  hnd_inpw⟩, hwf_inpw⟩, dy⟩, hsub_inpw⟩ := dc
 have dj : ac ≠ 0 := fun he => by simp [he] at ib
 have dk : ac ≠ M := fun he => by simp [he] at ic
 let ad := QaM M ac (List.range NM)
 have cq : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := Qed M ac (List.range NM)
 have cr : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbI (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avMA p.1 A) := by
  intro p hp
  obtain ⟨⟨⟨⟨ek, jl⟩, jm⟩, jn⟩, _⟩ := ej p hp
  have de : ac &&& p.1 = Qaf &&& p.1 := by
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
  Qfr (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have cv : QbW (bopM M) (uopM M) ac 0 zs (l.map W.tt).toFinset := fh ▸ aO
 have dz := QaD cv
 have eT : l.length ≤ K + 1 := by
  have := Qay dz
  rw [List.toFinset_card_of_nodup cG, List.length_map] at this; omega
 have jo := Qc5 K lanes (by omega)
  (fun p hp => ⟨(c5 p hp).1, by have := (c5 p hp).2; omega⟩)
 have dl := Qfh cs (by omega)
 have dq := Qaj lanes.length (QaL K lanes) (sumC l) jo.1 dl.1 (fun idx bW => by
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bW]; exact List.getElem_mem bW
  have := c5 _ hmem
  rw [jo.2 idx bW, (dl.2 idx bW).1]; have := (dl.2 idx bW).2; omega)
 have en : QbO (fun M' => avMA M' A) lanes K (aq - sumC l) l := by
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
   have h1 := Qbl cq cs dz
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
       rw [Nat.testBit_land, Qbp] at this; simp [hb'] at this; exact this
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
       rw [Nat.testBit_land, Qbp] at this; simp [hb'] at this; exact this
      rw [bq, Nat.testBit_land, ez, Bool.and_false]
    obtain ⟨p, jn, hp2, hp3⟩ := dV
    obtain ⟨q, hq1, hq2, hq3⟩ := gh
    have hmem : (p, q) ∈ ad := by
     simp only [ad, QaM, List.mem_append]
     right
     simp only [QaC, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true']
     exact ⟨p, ⟨jn, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
    exact List.length_pos_of_mem hmem
   have hpow : 1 < 2 ^ ad.length := Nat.one_lt_pow (Nat.ne_of_gt gr) (by decide)
   omega
  ·rfl
 have bA : QbF aj af aq K l = true := by
  unfold QbF
  simp only [bD, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Qa6]
  refine ⟨⟨⟨eT, ii⟩, ?_⟩, ?_⟩
  ·rw [gk]
   cases aI : Nat.beq l.length (K + 1)
   ·simp only [Bool.not_false]; exact Qbl cq cs dz
   ·simp only [Bool.not_true]; exact Qbm cq cG cs dz c6 (Nat.beq_eq.mp aI)
  ·split_ifs with h
   ·rw [gk]; exact Qcg cq cG cs dz c6 h
   ·rfl
 have gv : QcN M req l = true := by
  simp only [QcN, List.all_eq_true, Qa6, List.contains_iff_mem]
  intro r hr
  have j8 := eS r hr
  rw [← fh] at j8
  exact List.mem_toFinset.mp j8
 have eV : l ∈ inpw.sublists.filter (fun l => QcN M req l && QbF aj af aq K l) :=
  List.mem_filter.mpr ⟨gq, by simp [gv, bA]⟩
 have h1 := Qd0 (avM_fn := fun M' => avMA M' A) dj dk cq rfl cr K 0
  (aq - sumC l) zs l cG cs en cv c6
 rw [← gj, ← gk, ← eh] at h1
 have h2 := List.all_eq_true.mp cp ⟨0, Nat.sub aq (sumC l), l⟩ (List.mem_map.mpr ⟨l, eV, rfl⟩)
 change !Qch M ac aw aj af K 0 (aq - sumC l) l = true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
 cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
  (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem Qkp (i j w : ℕ) : swF i j w = QaJ i j w := by
 have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
  intro a
  change 1 &&& (w >>> a) = _
  rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
 unfold swF QaJ
 rw [key i, key j]
 cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Qjl (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = Qai xs w := by
 induction xs with
 | nil => rfl
 | cons p xs ih =>
  obtain ⟨i, j⟩ := p
  change swF i j (pgF xs w) = QaJ i j (Qai xs w)
  rw [Qkp, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
 !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
 Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land Qaf M)) (Nat.land Qaf M') &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem Qfg (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
  (hc : tbC xs M M' A A' = true) (h : Qap M' A' k) : Qap M A k := by
 intro hb
 simp only [tbC, Bool.and_eq_true, Nat.beq_eq, Qjl, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := QcQ xs M (Qaf &&& M) k (avMA M A) hb
 have hT' : Qai xs (Qaf &&& M) = Qaf &&& M' := hT
 rw [hM, hT'] at hb'
 refine h (Qbq hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, Qjl] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (Qai xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (Qai xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def Qa9 (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
 let ad := QaM M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land Qaf M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qao lanes.length) &&
 Nat.beq aq (QaL K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qaf p.1) 0 && !Nat.beq (Nat.land Qaf p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem Qd6 (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) :
  Qcv M ac aw aj af aq K lanes inpw A =
   (Qa9 M ac aw aj af aq K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (Qeb M (QaM M ac (List.range NM)) lanes) &&
   A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
   inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem Qde : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ Qbd xs acc ↔ y ∈ xs ∨ y ∈ acc := by
 intro xs
 induction xs with
 | nil => intro acc y; simp [Qbd]
 | cons x xs ih =>
  intro acc y
  by_cases hc : acc.contains x = true
  ·have hx : x ∈ acc := List.contains_iff_mem.mp hc
   rw [Qbd, if_pos hc, ih, List.mem_cons]
   constructor
   ·rintro (h | h)
    ·exact Or.inl (Or.inr h)
    ·exact Or.inr h
   ·rintro ((rfl | h) | h)
    ·exact Or.inr hx
    ·exact Or.inl h
    ·exact Or.inr h
  ·rw [Qbd, if_neg hc, ih, List.mem_cons, List.mem_cons]
   tauto
theorem Qd5 : ∀ (xs acc : List ℕ), acc.Nodup → (Qbd xs acc).Nodup := by
 intro xs
 induction xs with
 | nil => intro acc h; rw [Qbd]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc : acc.contains x = true
  ·rw [Qbd, if_pos hc]; exact ih acc h
  ·rw [Qbd, if_neg hc]
   exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem QkN (ad lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW ad lanes w).tt = w := rfl
theorem Qfl (ad lanes : List (ℕ × ℕ)) :
  ∀ L : List ℕ, (L.map (mkW ad lanes)).map W.tt = L := by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons, ih, QkN]
theorem Qd9 (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  (Qcl M ac lanes A).map W.tt =
   Qbd ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
 Qfl _ _ _
theorem Qfq {M : ℕ} {ad lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
  (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
  Qeb M ad lanes (mkW ad lanes y) = true := by
 have e : Qeb M ad lanes (mkW ad lanes y) =
   (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
   Nat.beq (loOf ad y) (loOf ad y) && Nat.beq (hiOf ad y) (hiOf ad y) &&
   Nat.beq (Nat.xor (loOf ad y) (hiOf ad y)) (Nat.xor (loOf ad y) (hiOf ad y)) &&
   Nat.beq (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y)))
    (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y))) &&
   Nat.beq (QaR y lanes) (QaR y lanes) && Nat.beq (QaQ y lanes) (QaQ y lanes) &&
   Nat.beq (Nat.lor (QaR y lanes) (QaQ y lanes))
    (Nat.lor (QaR y lanes) (QaQ y lanes))) := rfl
 rw [e, hy, h0, h1]
 simp [Nat.beq_refl]
theorem QdK {M ac : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
  (hw : w ∈ Qcl M ac lanes A) :
  ∃ x ∈ A, w = mkW (QaM M ac (List.range NM)) lanes (Nat.land x M) ∧
   Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
 simp only [Qcl, List.mem_map] at hw
 obtain ⟨y, hy, rfl⟩ := hw
 have h := (Qde _ [] y).mp hy
 simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
 exact ⟨x, hx, rfl, h0, h1⟩
theorem Qes {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
  (h : Qa9 M ac aw aj af aq K lanes = true) :
  Qcv M ac aw aj af aq K lanes (Qcl M ac lanes A) A = true := by
 rw [Qd6, h, Bool.true_and]
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
 refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
 ·rw [Qd9]; exact Qd5 _ _ List.nodup_nil
 ·intro w hw
  obtain ⟨x, _, rfl, h0, h1⟩ := QdK hw
  exact Qfq (by rw [Qa6, Qa6, Nat.and_assoc, Nat.and_self]) h0 h1
 ·intro x hx
  show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
   ((Qcl M ac lanes A).map W.tt).contains (Nat.land x M)) = true
  rw [Qd9]
  cases h0 : Nat.beq (Nat.land x M) 0
  ·cases h1 : Nat.beq (Nat.land x M) M
   ·simp only [Bool.false_or]
    apply List.contains_iff_mem.mpr
    apply (Qde _ _ _).mpr
    left
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
   ·simp
  ·simp
 ·intro w hw
  obtain ⟨x, hx, rfl, _, _⟩ := QdK hw
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem QdE {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : Qa9 M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qap p.1 A (p.2 - 1))
  (cp : (((Qcl M ac lanes A).sublists.filter
   (fun l => QcN M req l && QbF aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qch M ac aw aj af K s.ls s.pz s.ws) = true) :
  Qbz M A K req :=
 QdZ (Qes dc) hL cp
lemma Qha (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
 show (w.testBit i).toNat = (w >>> i) &&& 1
 rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
 rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def Qi8 (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) ad
def Qjc (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) ad
theorem Qi7 (ad : List (ℕ × ℕ)) (w : ℕ) : Qi8 ad w = loOf ad w := by
 unfold loOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : Qi8 (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (Qi8 t w)) := rfl
  rw [e, ih, ← Qha]; rfl
theorem Qjb (ad : List (ℕ × ℕ)) (w : ℕ) : Qjc ad w = hiOf ad w := by
 unfold hiOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : Qjc (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (Qjc t w)) := rfl
  rw [e, ih, ← Qha]; rfl
def mkWS (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := Qi8 ad w
 let hi := Qjc ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaR w lanes
 let b := QaQ w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem QgR (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS ad lanes = mkW ad lanes := by
 funext w; unfold mkWS mkW; simp only [Qi7, Qjb]
def Qck (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaM M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbd raw []).map (mkWS ad lanes)
theorem Qfk (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  Qck M ac lanes A = Qcl M ac lanes A := by
 unfold Qck Qcl; simp only [QgR]
theorem Qbf {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : Qa9 M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qap p.1 A (p.2 - 1))
  (cp : (((Qck M ac lanes A).sublists.filter
   (fun l => QcN M req l && QbF aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qch M ac aw aj af K s.ls s.pz s.ws) = true) :
  Qbz M A K req :=
 QdE dc hL (by rw [← Qfk]; exact cp)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := Qg3 ha hl
theorem QbU {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : Qap M A K) :
  Qbz M A K req := by
 intro zs S bv hS _ aO
 exact h (Qbq (Qdb (QbR (QaD aO)) bv) hS)
abbrev X (m a k : ℕ) := Qap m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := Qbz m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (aj : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
 List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
  (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj))
  (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem Qjk (aj : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq aj [] acc X out =
  Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj) := rfl
theorem QeR (aj : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq aj (w :: rem) acc X out =
  rq aj rem acc X (rq aj rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
 have h : rq aj (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
  (fun Y => rq aj rem acc X (rq aj rem (w :: acc) Y out)) := rfl
 rw [h, QaY]
theorem Qfx (aj : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
  l ∈ out → l ∈ rq aj rem acc X out
 | [], acc, X, out, h => by
  rw [Qjk]
  cases Nat.beq (Nat.land X aj) aj
  ·exact h
  ·exact List.mem_cons_of_mem _ h
 | w :: rem, acc, X, out, h => by
  rw [QeR]
  exact Qfx aj l rem _ _ _ (Qfx aj l rem _ _ _ h)
theorem Qkr (aj : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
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
  rw [Qjk, Nat.beq_eq.mpr e]
  exact List.mem_cons_self
 | cons a _ ih =>
  intro acc X out cov
  rw [QeR]
  exact ih acc X _ cov
 | cons_cons a _ ih =>
  intro acc X out cov
  rw [QeR, List.reverse_cons, List.append_assoc]
  refine Qfx aj _ _ _ _ _ (ih (a :: acc) _ out ?_)
  intro b hb
  have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
   Nat.testBit_lor X (a.s0 ||| a.s1) b
  rw [e1]
  rcases cov b hb with h | ⟨w, hw, h⟩
  ·left; rw [h]; rfl
  ·rcases List.mem_cons.mp hw with rfl | hw
   ·left; rw [h, Bool.or_true]
   ·exact Or.inr ⟨w, hw, h⟩
theorem QeD (d : Bool) (b : ℕ) : ∀ l : List W, (Qas d l).testBit b = true →
  ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
 | [], h => by
  have e : Qas d [] = 0 := rfl
  rw [e, Nat.zero_testBit] at h
  exact Bool.noConfusion h
 | w :: l, h => by
  have e : Qas d (w :: l) = wsep d w ||| Qas d l := rfl
  rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
  rcases h with h | h
  ·refine ⟨w, List.mem_cons_self, ?_⟩
   rw [Nat.testBit_lor]
   cases d
   ·have h' : w.s0.testBit b = true := h
    rw [h']; rfl
   ·have h' : w.s1.testBit b = true := h
    rw [h', Bool.or_true]
  ·obtain ⟨v, hv, h2⟩ := QeD d b l h
   exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def Qdz (aj : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq aj I.reverse [] 0 []).filter p
theorem Qb0 {M aj af aq K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
  (h : ((Qdz aj I (fun l => QcN M req l && QbF aj af aq K l)).map g).all f = true) :
  ((I.sublists.filter (fun l => QcN M req l && QbF aj af aq K l)).map g).all f = true := by
 rw [List.all_eq_true] at h ⊢
 intro s hs
 obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
 obtain ⟨hl1, jp⟩ := List.mem_filter.mp hl
 refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, jp⟩, rfl⟩)
 have a7 : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
 have bA : QbF aj af aq K l = true := by
  rw [Bool.and_eq_true] at jp; exact jp.2
 have hc : ∃ d, Qas d l = aj := by
  unfold QbF at bA
  simp only [Bool.and_eq_true] at bA
  exact ⟨_, Nat.beq_eq.mp bA.1.2⟩
 obtain ⟨d, hd⟩ := hc
 have := Qkr aj a7 [] 0 [] (by
  intro b hb
  rw [← hd] at hb
  obtain ⟨w, hw, h2⟩ := QeD d b l hb
  exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
 rwa [List.reverse_reverse, List.append_nil] at this
def Qds (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 let ac := Qaf &&& M
 let aw := M ^^^ ac
 let aj := 2 ^ (QaM M ac (List.range NM)).length - 1
 let af := Qao lanes.length
 let aq := QaL K lanes
 let inpw := Qck M ac lanes A
 Qa9 M ac aw aj af aq K lanes &&
  (((Qdz aj inpw (fun l => QcN M req l && QbF aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qch M ac aw aj af K s.ls s.pz s.ws))
theorem Qey {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
  (hL : ∀ p ∈ lanes, Qap p.1 A (p.2 - 1)) (h : Qds M K lanes A req = true)
  : Qbz M A K req := by
 simp only [Qds, Bool.and_eq_true] at h
 exact Qbf h.1 hL (Qb0 h.2)
theorem Qep (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
 induction a with
 | nil => simp [enc]
 | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem Qg0 (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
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
theorem Qg1 (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
 induction L with
 | nil => rfl
 | cons c L ih =>
  have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
  rw [e, ih, ← Qha]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem QkO (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
   Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
  have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
   unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qep, Qg0, ih, ← Qha, List.length_map]; rfl
theorem QkQ (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
  have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
   unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qep, ih, Qg1, List.length_map]; rfl
theorem QdF (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
  (QbV P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
 unfold QbV; rw [List.map_map]
 apply List.map_congr_left; intro r hr
 simp only [Function.comp]
 rw [hx, dif_pos (QgV hr), List.getD_eq_getElem _ _ (QgV hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) k
  (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem QkR (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
 induction Z with
 | nil => intro s; rfl
 | cons q Z ih =>
  intro s
  have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
   (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
  rw [e, QaY, ih, List.map_cons, List.cons_append, hdL]
  cases hdP (p, q) <;> rfl
theorem QkS (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
 induction P with
 | nil => funext s; rfl
 | cons p P ih =>
  have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
  funext s; rw [e, ih, QkR]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (QbV P ++ P) w =
  cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
 rw [Qg1, ← QdF P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qaq P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbV P).map fun pq => w.testBit pq.1).length := by
  rw [QdF P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qaq P w r), List.length_map]
 rw [this]; show enc ((QbV P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qep]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (QbV P ++ P) w =
  cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
 rw [Qg1, ← QdF P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qar P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbV P).map fun pq => w.testBit pq.2).length := by
  rw [QdF P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qar P w r), List.length_map]
 rw [this]; show enc ((QbV P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qep]
def szK (M t : ℕ) (ak : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
  (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) ak k
theorem Qko (M t : ℕ) (ak : List ℕ) : ∀ k, szK M t ak k =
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
  rw [e, ih, Qcx]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
 st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
 st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
 st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (QaR x lanes) fun a => st (QaQ x lanes) fun b =>
 st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem Qks (M t : ℕ) (ak : List ℕ) : QaC M t ak =
  pr0 (ak.filter fun b => M.testBit b && t.testBit b) (ak.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem QfA (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
 unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
  wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
   k (mkW (QbV (pr0 P Z) ++ pr0 P Z) lanes x) := by
 unfold wK mkW
 simp only [Qcx, QkO, QkQ]
 rw [loPre, hiPre, QfA]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem Qkl (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
  wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
   k (xs.map (mkW (QbV (pr0 P Z) ++ pr0 P Z) lanes)) := by
 induction xs with
 | nil => intro k; rfl
 | cons x xs ih =>
  intro k
  have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
   wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
    fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
     fun w => k (w :: L) := rfl
  rw [e, ih, wK_eq]; rfl
def QcX (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 st (Nat.land Qaf M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
 lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
 st (2 ^ (IX.length + n) - 1) fun aj => st (Qao lanes.length) fun af => st (QaL K lanes) fun aq =>
 st (Nat.xor M t) fun ng =>
 lK (Qbd ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
 wsK P Z IX B F E lanes xs fun I =>
 (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land Qaf p.1) 0 && !Nat.beq (Nat.land Qaf p.1) p.1 &&
   Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
  (((Qdz aj I (fun l => QcN M req l && QbF aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qch M t ng aj af K s.ls s.pz s.ws))
theorem QfC (M t : ℕ) : (ixH (QaC M t (List.range NM)).length (hdL (QaC M t (List.range NM)) 0)).length + (QaC M t (List.range NM)).length =
  (QaM M t (List.range NM)).length := by
 have h := congrArg List.length (QdF (QaC M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (QaC M t (List.range NM)) 0)
  (fun r => Qaq _ 0 r))
 rw [List.length_map, List.length_map] at h
 unfold QaM; rw [List.length_append, h]
theorem QkU {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : QcX M K lanes A req = true) :
  Qds M K lanes A req = true := by
 unfold QcX at h
 simp only [Qcx, Qko, lK_eq, QkS, Qkl] at h
 rw [← QfA, ← Qks, QfC] at h
 have e : QbV (QaC M (Nat.land Qaf M) (List.range NM)) ++ QaC M (Nat.land Qaf M) (List.range NM) =
  QaM M (Nat.land Qaf M) (List.range NM) := rfl
 rw [e, ← QgR] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
 have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
 unfold Qds Qa9
 simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := Qji
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  D a ((m,k+1)::ls) := cc (QbQ hx h) t
theorem xx {m a k ls} (h : D a ls) (v : QcX m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
 Qbk (Qey h (QkU v))
theorem zz {m a k q ls} (h : D a ls) (v : QcX m k ls (inpA a) q = true := by decide +kernel) : E m a k q := Qey h (QkU v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
 QdT w hA (QbU _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := Qbk h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : Qap M' A' k)
  (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : Qap M A k := Qfg (uT n) hc h
def f0 : X 6923904 4095 5 := xx ee
def f1 : X 425985600 4095 5 := xx ee
def t0 : X 184595136 4095 5 := tP 0x18c1ca24d28f3123553d655665c6dc f1
def f2 : X 460175040 4095 8 := xx (sm f0 (sm t0 (sm f1 ee)))
def f3 : X 32212379550 4095 7 := xx ee
def f4 : X 443131520 4095 6 := xx ee
def f5 : X 238551950 4095 6 := xx ee
def f6 : X 187478720 4095 6 := xx ee
def f7 : X 671091200 2047 3 := xx ee
def f8 : X 17448304640 4063 0 := xx ee
def f9 : X 698616384 2039 6 := xx ee
def t1 : X 587204835 2046 6 := tP 0x90521551d725749755765b f9
def f10 : X 654473703 2046 8 := xx (sm t1 ee)
def t2 : X 147456 2047 0 := tP 0x39c462 f8
def t3 : X 570427520 2047 3 := tP 0x1c965b f7
def f11 : X 654473703 2047 8 := fin (sp 63 f10 (zz (sm t2 (sm t3 ee))))
def f12 : X 869010624 2047 7 := xx ee
def f13 : X 25769805312 3039 3 := xx ee
def t4 : X 8915072 2039 3 := tP 0x1c928b4e15e2 f13
def t5 : X 53448278016 2039 6 := tP 0x19e2622e355659e6dc7227a38a3 f9
def f14 : X 55629843648 2039 9 := xx (sm t4 (sm t5 ee))
def f15 : X 59978776055 2042 11 := xx ee
def t6 : X 55616474355 2046 9 := tP 0x1205311615719e1e229f2e34d665c f14
def t7 : X 59978776055 1790 11 := tP 0xb05d0911231d820c29e35a42071f f15
def f16 : X 59978776055 2046 11 := fin (sp 258048 f15 (sp 4363141380 t7 (zz (sm t6 ee))))
def f17 : X 54539062400 2015 8 := xx ee
def f18 : X 55629843648 1951 9 := xx ee
def f19 : X 55629843648 2015 9 := fin (sp 1090785345 f18 (zz (sm f17 ee)))
def f20 : X 58888252854 2044 10 := xx ee
def t8 : X 58888252800 2045 9 := tP 0x1a01e222029f2e33523934164574934d661a65c7a0 f19
def f21 : X 58888252854 2045 10 := fin (sp 63 f20 (zz (sm t8 ee)))
def f22 : X 59978776055 1981 11 := xx ee
def f23 : X 59978776055 2045 11 := fin (sp 1090785345 f22 (zz (sm f21 ee)))
def f24 : X 58888252854 2042 10 := xx ee
def t9 : X 58888252800 2043 9 := tP 0x1a01e222029f2e33523934164574934d661a65c7a0 f14
def f25 : X 58888252854 2043 10 := fin (sp 63 f24 (zz (sm t9 ee)))
def f26 : X 59978776055 1979 11 := xx ee
def f27 : X 59978776055 2043 11 := fin (sp 1090785345 f26 (zz (sm f25 ee)))
def f28 : X 715655808 2039 6 := xx ee
def t10 : X 570427520 2031 3 := tP 0x1c928b661762 f13
def t11 : X 637692288 2031 6 := tP 0x20924d2d93533954574d95575dd69b6dd f28
def f29 : X 654473703 2031 9 := xx (sm t10 (sm t11 ee))
def f30 : X 922975735 1007 10 := xx ee
def f31 : X 922975735 2031 10 := fin (sp 17452565520 f30 (zz (sm f29 ee)))
def f32 : X 59978776055 1999 11 := xx ee
def f33 : X 59978776055 2031 11 := fin (sp 67645734912 f32 (zz (sm f31 ee)))
def f34 : X 52344913920 2015 3 := xx ee
def f35 : X 58888249344 2015 8 := xx (sm f34 ee)
def f36 : X 58888249398 2014 9 := xx ee
def f37 : X 58888249398 2015 9 := fin (sp 63 f36 (zz (sm f35 ee)))
def f38 : X 63250345658 3054 10 := xx ee
def t12 : X 59978772535 1951 10 := tP 0x30450870d112315d1dd24d29f2d930d35d39f3df42045a61965a69f6dd71e75f79f7e3821 f38
def f39 : X 59978772535 2015 10 := fin (sp 1090785345 t12 (zz (sm f37 ee)))
def f40 : X 59978776055 2013 11 := xx ee
def f41 : X 59978776055 2015 11 := fin (sp 4032 f40 (zz (sm f39 ee)))
def t13 : X 55616471091 2047 7 := tP 0x604710a14b19e1e229f2e349e4df5a25e365c f12
def t14 : X 55616679936 2047 7 := tP 0x19e1e229f2e331e36241f46349e4df5a25e365c f12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f42 : X 59978776055 2047 11 := fin (sp 67645734912 f41 (sp 1056964608 f33 (sp 258048 f27 (sp 4032 f23 (sp 63 f16 (zz (sm t13 (sm t14 (sm f11 ee)))))))))
def f43 : X 25088061440 4063 8 := xx ee
def f44 : X 25087967232 4063 6 := xx ee
def f45 : X 187433675 4087 6 := xx ee
def f46 : X 27924104832 4063 5 := xx ee
def f47 : X 7864350 3967 5 := xx ee
def f48 : X 61069069824 2015 7 := xx ee
def t15 : X 20719939584 3999 7 := tP 0x24d2902cc30d35061b65d6dd7a17e3863 f48
def f49 : X 25088061440 3999 9 := xx (sm t15 ee)
def f50 : X 460175067 3066 10 := xx ee
def t16 : X 460175040 3067 9 := tP 0x18e1d425a29e31c35839b3df41949e4db51a56059a61a65e6a06e27227e2822 f49
def f51 : X 460175067 3067 10 := fin (sp 63 f50 (zz (sm t16 ee)))
def f52 : X 59978776055 3773 11 := xx ee
def t17 : X 59978550775 4029 10 := tP 0x2005a0831081491a31dd20c28b2cd31e3583e042349f4d955a59d62265c6a06de72276379f7e28a3 f51
def t18 : X 59978776055 4025 11 := tP 0xb05d0911231d820c29e35a42071f f52
def f53 : X 59978776055 4029 11 := fin (sp 258048 t18 (zz (sm t17 ee)))
def t19 : X 2662400 3963 3 := tP 0x2552933553d34e1562 f13
def t20 : X 4792320 3963 3 := tP 0x2562933564134e15a2 f13
def f54 : X 7989150 3963 9 := xx (sm t19 (sm t20 ee))
def f55 : X 8255455 3899 10 := xx ee
def f56 : X 8255455 3963 10 := fin (sp 1090785345 f55 (zz (sm f54 ee)))
def f57 : X 59978776055 3933 11 := xx ee
def t21 : X 922975735 3965 10 := tP 0x40c51901cd20e25128c2d13d149c4d951a55d59861c71d f56
def f58 : X 59978776055 3965 11 := fin (sp 67645734912 f57 (zz (sm t21 ee)))
def f59 : X 63250345658 3566 10 := xx ee
def t22 : X 63250345600 3567 9 := tP 0x1cc24e2922d332136239f3d44234564944e352261f6626a16df72376179f7e38228638a3 f49
def f60 : X 63250345658 3567 10 := fin (sp 63 f59 (zz (sm t22 ee)))
def t23 : X 58888252854 3837 10 := tP 0x450831dd20925a29c2d935138f69b7e3821 f60
def f61 : X 59978776055 3837 11 := fin (sp 1090785345 f52 (zz (sm t23 ee)))
def f62 : X 62277267072 2015 8 := xx ee
def f63 : X 25082032151 3995 9 := xx ee
def t24 : X 25081937943 3999 8 := tP 0x704908a10b1ca28b35a3d941c45861a69c7a17e0823863 f62
def f64 : X 25082032151 3999 9 := fin (sp 258048 f63 (zz (sm t24 ee)))
def t25 : X 63250345600 3055 9 := tP 0x1904708d11f1d925928d2df31b35938f3db42145b61d65f69b6dd7237a3821863 f64
def f65 : X 63250345658 3055 10 := fin (sp 63 f38 (zz (sm t25 ee)))
def f66 : X 59978776055 3005 11 := xx ee
def t26 : X 58888252854 3069 10 := tP 0x450831dd20925a29c2d935138f69b7e3821 f65
def f67 : X 59978776055 3069 11 := fin (sp 1090785345 f66 (zz (sm t26 ee)))
def t27 : X 570566818 4093 5 := tP 0x470870cd1191471cd2d93534544d951955959d f47
def t28 : X 117440967 4093 5 := tP 0x904a0931951d821625a2994da55a59961f6616a27e2 f46
def t29 : X 906194304 4093 6 := tP 0x1d22132942d635839e41f46049e4df52059861a65c69d76279f7e0822 f44
def t30 : X 53687299250 4093 6 := tP 0x40450c51901d124d2902cd3524134554936226636df7e28a3 f45
def t31 : X 55616474355 4093 8 := tP 0xc04d10e1501921d32942d631e3623a341f49e4e351f5a265c69d8228a3 f43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f68 : X 59978776055 4093 11 := fin (sp 34905131040 f23 (sp 17452565520 f67 (sp 4363141380 f61 (sp 2181570690 f58 (sp 1090785345 f53 (zz (sm t27 (sm t28 (sm t29 (sm t30 (sm t31 ee)))))))))))
def f69 : X 443129882 3583 6 := xx ee
def f70 : X 28360417280 4063 6 := xx ee
def f71 : X 715655808 2031 6 := xx ee
def t32 : X 3728256 3965 6 := tP 0x1d420b2552d33573993db51d5dd f28
def t33 : X 5768598 3965 6 := tP 0x4908b1151d62172542992d34d551b59d5db f71
def f72 : X 7989150 3965 9 := xx (sm t32 (sm t33 ee))
def f73 : X 922975735 2799 10 := xx ee
def t34 : X 654473703 3823 9 := tP 0x305d0910c510b14b1891da20e25128e2ce30f35838f4114d951855d59a61969d f72
def f74 : X 922975735 3823 10 := fin (sp 17452565520 f73 (zz (sm t34 ee)))
def f75 : X 59978776055 3791 11 := xx ee
def f76 : X 59978776055 3823 11 := fin (sp 67645734912 f75 (zz (sm f74 ee)))
def f77 : X 63250345658 3578 10 := xx ee
def t35 : X 63250345600 3579 9 := tP 0x19c1e225c2d03523d34164574994df5a25d961d6636dd7227637a37e1863 f19
def f78 : X 63250345658 3579 10 := fin (sp 63 f77 (zz (sm t35 ee)))
def f79 : X 59978776055 3833 11 := xx ee
def t36 : X 59978772535 3835 10 := tP 0x30450870d112315d1dd24d29f2d930d35d39f3df42045a61965a69f6dd71e75f79f7e3821 f78
def f80 : X 59978776055 3835 11 := fin (sp 4032 f79 (zz (sm t36 ee)))
def f81 : X 59978772535 1019 10 := xx ee
def t37 : X 25082032151 3067 9 := tP 0xe05a12035841e71f f64
def f82 : X 59978772535 3067 10 := fin (sp 34905131040 f81 (zz (sm t37 ee)))
def f83 : X 59978776055 3065 11 := xx ee
def f84 : X 59978776055 3067 11 := fin (sp 4032 f83 (zz (sm f82 ee)))
def t38 : X 54526160000 4091 7 := tP 0x18a1e229c2d035c4124534e359d5e362265f71f75f8a3 f12
def t39 : X 906194304 4091 6 := tP 0x5d0d110b1dd21128b2cf35a3933d34114554d955a59d65c69d6dd f69
def t40 : X 55834791220 4091 6 := tP 0x8d10f1532152962d936239b3e042345c4e05625a06606e27207e38238628a3 f70
def t41 : X 25082032151 4091 8 := tP 0x1205309411631e3623a041f4d665c f43
def t42 : X 59978776055 4027 11 := tP 0xb05d0911231d820c29e35a42071f f61
def t43 : X 59978776055 3963 11 := tP 0xb05d0911231d820c29e35a42071f f76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f85 : X 59978776055 4091 11 := fin (sp 34905131040 f27 (sp 17452565520 f84 (sp 4363141380 f80 (sp 2181570690 t43 (sp 1090785345 t42 (zz (sm t38 (sm t39 (sm t40 (sm t41 ee))))))))))
def f86 : X 715655808 2047 6 := xx ee
def t44 : X 3728256 3967 6 := tP 0x1d420b2552d33573993db51d5dd f86
def t45 : X 5768598 3967 6 := tP 0x4908b1151d62172542992d34d551b59d5db f86
def t46 : X 6922266 3967 6 := tP 0x470c910b1d62552d33573d941b59d5dd65b f86
def f87 : X 7989150 3967 9 := xx (sm t44 (sm t45 (sm t46 ee)))
def f88 : X 42530404839 4047 10 := xx ee
def t47 : X 654473703 4079 9 := tP 0x305d0910c510b14b1891da20e25128e2ce30f35838f4114d951855d59a61969d f87
def f89 : X 42530404839 4079 10 := fin (sp 67645734912 f88 (zz (sm t47 ee)))
def f90 : X 63250345600 1999 9 := xx ee
def f91 : X 63250345600 2015 9 := fin (sp 1056964608 f90 (zz (sm f62 ee)))
def f92 : X 63250345658 2014 10 := xx ee
def f93 : X 63250345658 2015 10 := fin (sp 63 f92 (zz (sm f91 ee)))
def f94 : X 59978776055 3053 11 := xx ee
def t48 : X 59978772535 3055 10 := tP 0x30450870d112315d1dd24d29f2d930d35d39f3df42045a61965a69f6dd71e75f79f7e3821 f93
def f95 : X 59978776055 3055 11 := fin (sp 4032 f94 (zz (sm t48 ee)))
def f96 : X 59978776055 4079 11 := fin (sp 17452565520 f95 (zz (sm f89 ee)))
def f97 : X 27917395584 4063 6 := xx ee
def t49 : X 27917395584 3071 6 := tP 0x24d29f421 f97
def t50 : X 53687299200 3071 6 := tP 0x1cd24d29f2cd3513d14237e3863 f97
def t51 : X 60129545784 3071 6 := tP 0xc710d14f2a12d034f3d04237e3 f97
def t52 : X 60129771576 3071 6 := tP 0xc710914a1ca2512a33634214637e3 f97
def f98 : X 62277267130 3071 9 := xx (sm t49 (sm t50 (sm t51 (sm t52 ee))))
def f99 : X 63250345658 3071 10 := fin (sp 1056964608 f65 (zz (sm f98 ee)))
def f100 : X 59978776055 3007 11 := xx ee
def t53 : X 58888252854 3071 10 := tP 0x450831dd20925a29c2d935138f69b7e3821 f99
def f101 : X 59978776055 3071 11 := fin (sp 1090785345 f100 (zz (sm t53 ee)))
def t54 : X 117440967 4095 5 := tP 0x904a08d18f1ca21024d28d3d04d955a59861965a f0
def t55 : X 587348160 4095 5 := tP 0x1891cd25128c2cc30f4114d955d59861965d f0
def t56 : X 23622321558 4095 5 := tP 0x4608911218a1d52162552965566226df7207e2822 f1
def t57 : X 53435433009 4095 5 := tP 0x610914a18924a49c55d5986226e371e75e f1
def t58 : X 55834787892 4095 5 := tP 0x8610914a19025128e3924154564965566226e37208228a3 f1
def t59 : X 56707203072 4095 5 := tP 0x19025128e39041149c55d59a62269c6e3720 f1
def t60 : X 385970199 4095 6 := tP 0x704908a10f1da24a28e3133583953da4134d959865c69b f4
def t61 : X 637692326 4095 6 := tP 0x420c51da21925d2dd3533944554d46dd f5
def t62 : X 654471207 4095 6 := tP 0x305109d0c51471cd21925131935139345451a55d61d69d6dd f5
def t63 : X 855850176 4095 6 := tP 0x1891dd25128b2cf3133583d34114554d955859d61d65c6dd f4
def t64 : X 906194304 4095 6 := tP 0x1dd20925128b2cf35a3933d34114554d955a59d65c69d6dd f4
def t65 : X 7633633735 4095 6 := tP 0x904a08d18f1ca21024d28d3d04d955a59861965f6e071e79f7e0 f4
def t66 : X 7633661959 4095 6 := tP 0x704908a1c924a30f3903d04d955a59861965f6e071e79f7e0 f4
def t67 : X 23991509014 4095 6 := tP 0x460871091891c93103903d049c4d955a62265f69c6e071f822 f6
def t68 : X 38168312000 4095 6 := tP 0x1891cd25128c2cc30f4114d955d59861965f6e371e79f7e3 f4
def t69 : X 55616679936 4095 6 := tP 0x1a31d125d31f3d942349e4df5586226636dc71d763 f6
def t70 : X 25081939415 4095 8 := tP 0x904c08d10f18f1cc21024d28d30d3d049c4d955a59862265f69c6e071e79f822 f2
def t71 : X 25082032151 4095 8 := tP 0x604708910a18a31038f49c4d955a59862265f69c6e071e79f822 f2
def t72 : X 55616474355 4095 8 := tP 0x904c10d14f18d1cc24f28f2d030f34f3d049c4d955d59862265f6e371e75e79f f2
def t73 : X 55616683200 4095 8 := tP 0x1901cd25128c2d13d149c4d955d59862265f6e371e75e79f f2
def t74 : X 58888252800 4095 8 := tP 0x1901cd21025128e2d130e3d149c4d955d59a62265f69c6e372075f f2
def t75 : X 57797726261 4095 7 := tP 0x105d0980da11c15a1da21d25829c31a35139a3da45d69c71d79f7e3823863 f3
def t76 : X 57982283190 4095 7 := tP 0xc51cd20e2512902d13d1863 f3
def t77 : X 59978776055 4094 11 := tP 0xb05d0911231d820c29e35a42071f f42
def t78 : X 59978776055 4063 11 := tP 0xb05d0911231d820c29e35a42071f f101
abbrev QaK (k : ℕ) (s : St) : Bool := !Qch 59978776055 17800765606 42178010449 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev QeE := Qdm 59978776055 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820
abbrev Qjp : List St := ((Qdz 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff (Qck 59978776055 17800765606 [(117440967,6),(587348160,6),(23622321558,6),(53435433009,6),(55834787892,6),(56707203072,6),(385970199,7),(637692326,7),(654471207,7),(855850176,7),(906194304,7),(7633633735,7),(7633661959,7),(23991509014,7),(38168312000,7),(55616679936,7),(25081939415,9),(25082032151,9),(55616474355,9),(55616683200,9),(58888252800,9),(57797726261,8),(57982283190,8)] (inpA 4095)) (fun l => QcN 59978776055 [63,4032,258048,1056964608,67645734912,17452565520] l && QbF 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 0x238e28a28a2924924924924924965965965 11 l)).map (fun l => (⟨0, Nat.sub 0x238e28a28a2924924924924924965965965 (sumC l), l⟩ : St)))
abbrev QkK : List W := [⟨55, 0x1fffffffffff4091224489120409, 0x180030006000c00180030006000c00180030310220401020031, 0x1fff3ffe7ffc4081004088100408, 0x180030006000c00180030007fff3ffe7ffc4381004088100438, 0x1040000041000001040000040000040, 0, 0x1040000041000001040000040000040⟩, ⟨3520, 0xfffe000000000000408102040002040, 0x1e003c007800f001e003c007800f001e003c440e11010800a440, 0xff86000000000000000002040000000, 0x1e003c007800f001e003cff8600f001e003c4006012148008400, 0x40000040040041000001001041040000, 0, 0x40000040040041000001001041040000⟩, ⟨225280, 0x3fffffff0000000000000002040810204891204, 0xe001c0038007000e001c0038007000e001c030800c0204890308, 0x3f1ffe3f0000000000000000040810000001004, 0xe001c003800703f1ffe3f038007000e001c010c08d000000110c, 0x1001000000040000000000041001, 0, 0x1001000000040000000000041001⟩, ⟨922746880, 0x7ffffffffffc00000000000000000000009224489122448922, 0x30006000c00180030006000c00180030006000060407822040006, 0x79fff3ffe7fc00000000000000000000009204088100408920, 0x30079fff3ffe7fc30006000c0018003000600924408e900408924, 0x1000000000000000000000000001001000, 0, 0x1000000000000000000000000001001000⟩, ⟨59055800320, 0x3fff80000000000000000000000000000000000902040810204090, 0x3c007800f001e003c007800f001e003c00780088018080d0705880, 0x3ff80000000000000000000000000000000000102040800000010, 0x3fff800f001e003c007800f001e003c00780081038488c0501810, 0x1041041000000041, 0, 0x1041041000000041⟩, ⟨1090523201, 0x1fffc00000000000000000000000204081020400020, 0x4228845108a21144228845108a2114422884502140a0211c02021, 0x1dee800000000000000000000000000001020000000, 0x4228845108bdee84228845108a211442288450010021231802001, 0x1001000000000040001000040041001000, 0, 0x1001000000000040001000040041001000⟩, ⟨2181046402, 0x7ffffffe00000007fff2458b060c0812245, 0x900120024004800900120024004800900120000608070c2200006, 0x6dffdbfe00000006dff2418300000812241, 0x9001200240048009006dffdbfe48009006dff2438301002a12243, 0x40000000000000000000000041040000, 0, 0x40000000000000000000000041040000⟩, ⟨4362092804, 0xfffe0000000000000000003fff800050a140800102850a, 0x10442088411082210442088411082210442088548100800401c548, 0xbeee0000000000000000002fbb80000020400001020002, 0x10442088beee8221044208841108222fbba0880420400005034042, 0x41000041000000040000000040040, 0, 0x41000041000000040000000040040⟩, ⟨17448371216, 0x3fff80000000000000000000000000000000000902040810204090, 0x28905120a24144828905120a2414482890512210a640c200e0210, 0x3d7680000000000000000000000000000000000800000010204080, 0x3d7685120a24144828905120a241448289051228086004302e4280, 0x1001040001040000000041, 0, 0x1001040001040000000041⟩, ⟨34896742432, 0x7fff00000003fff80000001fffc0000000800003070e1c1800, 0x201040208041008201040208041008201040208800110108101880, 0x3fdf00000001fef80000000ff7c000000000000206060c0000, 0x20103fdf80410081fefc0208040ff7e010402008001206060c0080, 0x41000041040000001000001001, 0, 0x41000041040000001000001001⟩]
abbrev n102_R : List St := [511,895,959,991,1023].map (Qhb 0x238e28a28a2924924924924924965965965 QkK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QkI : Qjp = n102_R := by decide +kernel
abbrev n102_Y1 : List St := (n102_R.take 1).flatMap (QeE 10)
def Qkb : (n102_Y1.take 28).all (QaK 10) = true := by decide +kernel
def Qka : (n102_Y1.drop 28).all (QaK 10) = true := by decide +kernel
def Qkc : (n102_R.take 1).all (QaK 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n102_Y1 (QaK 10) 28 Qkb Qka)
abbrev n102_Y4 : List St := ((n102_R.drop 1).take 1).flatMap (QeE 10)
def Qj8 : (n102_Y4.take 18).all (QaK 10) = true := by decide +kernel
def Qj7 : (n102_Y4.drop 18).all (QaK 10) = true := by decide +kernel
def Qj9 : ((n102_R.drop 1).take 1).all (QaK 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n102_Y4 (QaK 10) 18 Qj8 Qj7)
abbrev Qke : List St := ((n102_R.drop 2).take 1).flatMap (QeE 10)
def Qj5 : (Qke).all (QaK 10) = true := by decide +kernel
def Qj6 : ((n102_R.drop 2).take 1).all (QaK 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) Qj5
abbrev n102_Y9 : List St := ((n102_R.drop 3).take 1).flatMap (QeE 10)
def Qi4 : (n102_Y9.take 20).all (QaK 10) = true := by decide +kernel
def Qi3 : (n102_Y9.drop 20).all (QaK 10) = true := by decide +kernel
def Qj4 : ((n102_R.drop 3).take 1).all (QaK 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n102_Y9 (QaK 10) 20 Qi4 Qi3)
abbrev n102_Y12 : List St := (n102_R.drop 4).flatMap (QeE 10)
def Qi1 : (n102_Y12.take 6).all (QaK 10) = true := by decide +kernel
def Qi0 : ((n102_Y12.drop 6).take 1).all (QaK 10) = true := by decide +kernel
def QiZ : ((n102_Y12.drop 7).take 1).all (QaK 10) = true := by decide +kernel
def QiY : ((n102_Y12.drop 8).take 6).all (QaK 10) = true := by decide +kernel
def QiX : ((n102_Y12.drop 14).take 3).all (QaK 10) = true := by decide +kernel
def QiW : ((n102_Y12.drop 17).take 9).all (QaK 10) = true := by decide +kernel
def QiV : ((n102_Y12.drop 26).take 9).all (QaK 10) = true := by decide +kernel
def QiU : (n102_Y12.drop 35).all (QaK 10) = true := by decide +kernel
def Qi2 : (n102_R.drop 4).all (QaK 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n102_Y12 (QaK 10) 6 Qi1 (Qab n102_Y12 (QaK 10) 6 1 Qi0 (Qab n102_Y12 (QaK 10) 7 1 QiZ (Qab n102_Y12 (QaK 10) 8 6 QiY (Qab n102_Y12 (QaK 10) 14 3 QiX (Qab n102_Y12 (QaK 10) 17 9 QiW (Qab n102_Y12 (QaK 10) 26 9 QiV QiU)))))))
def Qkd : (Qjp).all (QaK 11) = true := QcY QkI (Qag n102_R (QaK 11) 1 Qkc (Qab n102_R (QaK 11) 1 1 Qj9 (Qab n102_R (QaK 11) 2 1 Qj6 (Qab n102_R (QaK 11) 3 1 Qj4 Qi2))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QkJ : Qa9 59978776055 17800765606 42178010449 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820 0x238e28a28a2924924924924924965965965 11 [(117440967,6),(587348160,6),(23622321558,6),(53435433009,6),(55834787892,6),(56707203072,6),(385970199,7),(637692326,7),(654471207,7),(855850176,7),(906194304,7),(7633633735,7),(7633661959,7),(23991509014,7),(38168312000,7),(55616679936,7),(25081939415,9),(25082032151,9),(55616474355,9),(55616683200,9),(58888252800,9),(57797726261,8),(57982283190,8)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QkH : E 59978776055 4095 11 [63,4032,258048,1056964608,67645734912,17452565520] := Qbf QkJ (sm t54 (sm t55 (sm t56 (sm t57 (sm t58 (sm t59 (sm t60 (sm t61 (sm t62 (sm t63 (sm t64 (sm t65 (sm t66 (sm t67 (sm t68 (sm t69 (sm t70 (sm t71 (sm t72 (sm t73 (sm t74 (sm t75 (sm t76 ee))))))))))))))))))))))) (Qb0 Qkd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f102 : X 59978776055 4095 11 := fin (sp 17452565520 f101 (sp 67645734912 t78 (sp 1056964608 f96 (sp 258048 f85 (sp 4032 f68 (sp 63 t77 QkH))))))
def f103 : X 687865897 2046 4 := xx ee
def t79 : X 671091200 2031 3 := tP 0x28b6e1762 f13
def t80 : X 834928640 2031 4 := tP 0x1c0d815d49c5985dd6dc f103
def f104 : X 971247168 2031 8 := xx (sm t79 (sm t80 ee))
def f105 : X 62292467770 2042 9 := xx ee
def t81 : X 62292467712 2043 8 := tP 0x19f2622a12e335f3e242146349355661f6e1722763 f104
def f106 : X 62292467770 2043 9 := fin (sp 63 f105 (zz (sm t81 ee)))
def f107 : X 27917395584 3039 7 := xx ee
def f108 : X 23628088726 3031 8 := xx ee
def t82 : X 23622321558 3039 7 := tP 0x4908d10f1c921024d28f3d0821 f107
def f109 : X 23628088726 3039 8 := fin (sp 16515072 f108 (zz (sm t82 ee)))
def f110 : X 255591375 3964 9 := xx ee
def t83 : X 255591360 3965 8 := tP 0x5a09410819a1d821225429a4db51555a59a61a65f6a06e2822 f109
def f111 : X 255591375 3965 9 := fin (sp 63 f110 (zz (sm t83 ee)))
def f112 : X 53700406400 2015 8 := xx ee
def f113 : X 255591375 3958 9 := xx ee
def t84 : X 255591360 3959 8 := tP 0x18a1d820b24d2d235a4124544db55659a5da61a65f6a26e3 f112
def f114 : X 255591375 3959 9 := fin (sp 63 f113 (zz (sm t84 ee)))
def f115 : X 715655808 2045 7 := xx ee
def f116 : X 988286592 1021 8 := xx ee
def f117 : X 988286592 2045 8 := fin (sp 17452565520 f116 (zz (sm f115 ee)))
def f118 : X 255591375 3439 9 := xx ee
def t85 : X 119275975 3951 8 := tP 0x904a08b19521624a2932d94974d651b55959b5da61c69d71d f117
def f119 : X 255591375 3951 9 := fin (sp 8726282760 f118 (zz (sm t85 ee)))
def t86 : X 1573248 3967 3 := tP 0x1c920b2542d34db51d f7
def t87 : X 50331840 3967 3 := tP 0x1891cb2582d961b65d f7
def t88 : X 255591375 3966 9 := tP 0x40490850d511b15518d1cf21025134f3d34194964d951755759a61f6616a26e37e1862 f106
def f120 : X 255591375 3967 9 := fin (sp 1056964608 f119 (sp 16515072 f114 (sp 4032 f111 (sp 63 t88 (zz (sm t86 (sm t87 ee)))))))
def f121 : X 990101243 2559 10 := xx ee
def t89 : X 721599211 3583 9 := tP 0x430851c920b3123533d44554d451565b69d f120
def f122 : X 990101243 3583 10 := fin (sp 17452565520 f121 (zz (sm t89 ee)))
def f123 : X 1057226751 3327 11 := xx ee
def f124 : X 1057226751 3583 11 := fin (sp 4363141380 f123 (zz (sm f122 ee)))
def f125 : X 67612438400 3295 10 := xx ee
def t90 : X 63250345600 3551 9 := tP 0xf05108d1101cf25128d2d031b35d3993db41c45961965c69b6dc71d7a17e3823 f64
def f126 : X 67612438400 3551 10 := fin (sp 4363141380 f125 (zz (sm t90 ee)))
def f127 : X 68702961600 3487 11 := xx ee
def f128 : X 68702961600 3551 11 := fin (sp 1090785345 f127 (zz (sm f126 ee)))
def f129 : X 68702961663 3550 12 := xx ee
def f130 : X 68702961663 3551 12 := fin (sp 63 f129 (zz (sm f128 ee)))
def f131 : X 68702961663 3583 12 := fin (sp 67645734912 f130 (zz (sm f124 ee)))
def f132 : X 68702961663 4095 12 := fin (sp 8726282760 f131 (zz (sm f102 ee)))
def f133 : X 4792320 4095 2 := xx ee
def t91 : X 289669120 4095 2 := tP 0x3564124964dc598 f133
def t92 : X 5857302 4095 5 := tP 0x4708910a38f515 f0
def t93 : X 117469191 4095 5 := tP 0x704908a1c924a30f3903d04d955a59861965a f0
def t94 : X 119304192 4095 5 := tP 0x1932542923133543924994d551655a59865b69c f1
def f134 : X 391999511 4095 8 := xx (sm t91 (sm t92 (sm t93 (sm t94 ee))))
def t95 : X 201327360 4095 2 := tP 0x20d2503504db59a69b f133
def f135 : X 238609280 4095 7 := xx (sm t95 ee)
def t96 : X 19327426560 4063 3 := tP 0x24d2df41f6df762 f7
def t97 : X 21474836500 4063 3 := tP 0x8910b2e06e0762 f7
def f136 : X 23991509014 4063 8 := xx (sm t96 (sm t97 ee))
def f137 : X 25082032151 4063 9 := fin (sp 1090785345 f64 (zz (sm f136 ee)))
def f138 : X 64424759040 1759 8 := xx ee
def t98 : X 60129775104 2015 7 := tP 0x3db41c45d f48
def f139 : X 64424759040 2015 8 := fin (sp 4363141380 f138 (zz (sm t98 ee)))
def f140 : X 32715696000 3423 9 := xx ee
def t99 : X 30534649600 3551 8 := tP 0x20e25a28e2e03903dc4626a06e27238238628a3 f139
def f141 : X 32715696000 3551 9 := fin (sp 2181570690 f140 (zz (sm t99 ee)))
def f142 : X 33806217247 3295 10 := xx ee
def t100 : X 29444124699 3551 9 := tP 0x70480c910a1c830e61a7a0 f141
def f143 : X 33806217247 3551 10 := fin (sp 4363141380 f142 (zz (sm t100 ee)))
def f144 : X 33806217247 4063 10 := fin (sp 8726282760 f143 (zz (sm f137 ee)))
def f145 : X 33814343711 4055 11 := xx ee
def f146 : X 33814343711 4063 11 := fin (sp 16515072 f145 (zz (sm f144 ee)))
def t101 : X 63250345600 4063 9 := tP 0xf05108d1101cf25128d2d031b35d3993db41c45961965c69b6dc71d7a17e3823 f137
def t102 : X 64340868800 3999 10 := tP 0x1881dd21b25829c2d930e35138f61a7a07e3821 f126
def f147 : X 64340868800 4063 10 := fin (sp 1090785345 t102 (zz (sm t101 ee)))
def f148 : X 33814343711 3775 11 := xx ee
def t103 : X 29451202587 4031 10 := tP 0x60470c910a19f24d2992d332141b4554934d555d5a3622763 f147
def f149 : X 33814343711 4031 11 := fin (sp 4363141380 f148 (zz (sm t103 ee)))
def f150 : X 988286592 2031 8 := xx (sm t79 ee)
def f151 : X 32723437440 3023 9 := xx ee
def t104 : X 32220120960 3039 8 := tP 0x20b28b51759765f6e1720762821 f150
def f152 : X 32723437440 3039 9 := fin (sp 1056964608 f151 (zz (sm t104 ee)))
def f153 : X 64356093632 1967 10 := xx ee
def t105 : X 63265312384 2031 9 := tP 0x20a28b51659765f6a26e1723762823 f152
def f154 : X 64356093632 2031 10 := fin (sp 1090785345 f153 (zz (sm t105 ee)))
def t106 : X 29451093696 4079 9 := tP 0x130560951121931d625529231f3623a141e49f4e256159e61e65f6a16e172279f7e2821 f137
def t107 : X 33814218688 3823 10 := tP 0x20b51769d823 f154
def f155 : X 33814218688 4079 10 := fin (sp 4363141380 t107 (zz (sm t106 ee)))
def f156 : X 33814343711 2559 11 := xx ee
def t108 : X 25088061463 3071 10 := tP 0x604708810919f1cd21324d29931935539b4214a04db55b59a6226617e1 f155
def f157 : X 33814343711 3071 11 := fin (sp 8726282760 f156 (zz (sm t108 ee)))
def t109 : X 570425344 2047 0 := tP 0x65c762 f8
def t110 : X 805306368 2047 0 := tP 0x762 f8
def f158 : X 869216256 2047 7 := xx (sm t109 (sm t110 ee))
def f159 : X 55630049280 2007 9 := xx ee
def t111 : X 55616679936 2015 8 := tP 0x30e61a7a0 f35
def f160 : X 55630049280 2015 9 := fin (sp 16515072 f159 (zz (sm t111 ee)))
def t112 : X 13312000 2043 4 := tP 0x100cd1513504d859b5dd61b f103
def t113 : X 587345920 2043 4 := tP 0xc0cd15165b f103
def f161 : X 869216256 2043 8 := xx (sm t112 (sm t113 ee))
def t114 : X 869219520 2041 9 := tP 0x19e1df2a22e331235641345765c7e2 f159
def f162 : X 869219520 2043 9 := fin (sp 4032 t114 (zz (sm f161 ee)))
def t115 : X 8915072 2047 3 := tP 0x1c94db5dd f7
def t116 : X 869219520 2045 9 := tP 0x19e1df2a22e331235641345765c7e2 f160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f163 : X 869219520 2047 9 := fin (sp 258048 f162 (sp 4032 t116 (zz (sm t115 (sm t3 (sm f12 (sm f158 ee)))))))
def f164 : X 55630052544 2013 10 := xx ee
def f165 : X 55630052544 2015 10 := fin (sp 4032 f164 (zz (sm f160 ee)))
def t117 : X 32723437440 4087 9 := tP 0x19921924b29f2d331b35342145549c4df51b55f5a25e261a6a16df72075f7e0822 f163
def t118 : X 33814218688 4023 10 := tP 0x19f20b24c2992d332136141b4554a052155b59a5e162269b6e1761821863 f165
def f166 : X 33814218688 4087 10 := fin (sp 1090785345 t118 (zz (sm t117 ee)))
def f167 : X 33814343711 3327 11 := xx ee
def t119 : X 25088061463 3839 10 := tP 0x60470881091901e220925629c31c35539b42149b4e051655659a61a65f6a26e071f79f821 f166
def f168 : X 33814343711 3839 11 := fin (sp 8726282760 f167 (zz (sm t119 ee)))
def f169 : X 26172458496 4063 4 := xx ee
def f170 : X 67612438400 1531 10 := xx ee
def f171 : X 67612438400 2043 10 := fin (sp 8726282760 f170 (zz (sm t9 ee)))
def f172 : X 29451204288 3547 10 := xx ee
def t120 : X 29451093696 3551 9 := tP 0x1991d824b29c2db4935576dd79f863 f19
def f173 : X 29451204288 3551 10 := fin (sp 258048 f172 (zz (sm t120 ee)))
def f174 : X 58888252800 2013 9 := xx ee
def f175 : X 58888252800 2015 9 := fin (sp 4032 f174 (zz (sm f35 ee)))
def f176 : X 67612438400 2811 10 := xx ee
def t121 : X 63250345600 3067 9 := tP 0x1c921b25b2a12cf35b3993d941f45b69d6dd7237e1823863 f175
def f177 : X 67612438400 3067 10 := fin (sp 4363141380 f176 (zz (sm t121 ee)))
def t122 : X 26843545625 3583 4 := tP 0x90ca11b26229b6de7227a2 f169
def t123 : X 29451202587 3582 10 := tP 0x70480c910a1d621026229c2dc31c35538f3e141b4624a14e255a59d6206626df72275f7a37e1822863 f171
def t124 : X 29451202587 3579 10 := tP 0x60470c910a1921d625529331e3623e141f65c f173
def t125 : X 29451202587 3575 10 := tP 0x70480c910a1c821f24d2992d33133a141b4554a14d555a59d6206a27a38238628a3 f171
def t126 : X 29451202587 3567 10 := tP 0x70480c910a1c821f24d2992d33133a141b4554a14d555a59d6206a27a38238628a3 f177
def t127 : X 29451202587 3551 10 := tP 0x60470c910a f173
def f178 : X 29451202587 3583 10 := fin (sp 67645734912 t127 (sp 1056964608 t126 (sp 16515072 t125 (sp 258048 t124 (sp 63 t123 (zz (sm t122 ee)))))))
def f179 : X 33814343711 3583 11 := fin (sp 4363141380 f167 (zz (sm f178 ee)))
def t128 : X 187432971 4095 5 := tP 0x60490ca1922552934d655665c f1
def t129 : X 238608384 4095 5 := tP 0x19925a29b35939a3db49351655661969c6dc f1
def t130 : X 425984025 4095 5 := tP 0x60c910a f1
def t131 : X 30534533148 4095 5 := tP 0x860c910a19c25a29b49b55c59a62269b6e0721821 f1
def t132 : X 27924209690 4095 7 := tP 0x470c810920939051665f6a26e1862 f135
def t133 : X 460173339 4095 8 := tP 0x60470c910a f2
def t134 : X 25088061440 4095 8 := tP 0x1931d625429231f3623933e041e4994dc51655a59862265e6a26dc71f7e0822 f2
def t135 : X 29451091995 4095 8 := tP 0x60470c910a1921d625529331e3623e141f65c7e2 f2
def t136 : X 33814343711 4091 11 := tP 0x120560940d511331e3623a03e141f65c f146
def t137 : X 33814343711 3967 11 := tP 0x120560940d511331e3623a03e141f65c f157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f180 : X 33814343711 4095 11 := fin (sp 17452565520 f157 (sp 8726282760 f179 (sp 4363141380 f168 (sp 2181570690 t137 (sp 1090785345 f149 (sp 67645734912 f146 (sp 258048 t136 (zz (sm t128 (sm t129 (sm t130 (sm t131 (sm t132 (sm f134 (sm t133 (sm t71 (sm t134 (sm t135 ee))))))))))))))))))
def f181 : X 64356331520 1535 10 := xx ee
def t138 : X 55630049280 2047 9 := tP 0x19e1e229f2e331235641345765c7e2 f163
def f182 : X 64356331520 2047 10 := fin (sp 8726282760 f181 (zz (sm t138 ee)))
def f183 : X 869219520 2037 9 := xx ee
def t139 : X 869216256 2039 8 := tP 0x31235641345765c f161
def f184 : X 869219520 2039 9 := fin (sp 4032 f183 (zz (sm t139 ee)))
def f185 : X 33814216735 3326 10 := xx ee
def t140 : X 25087967255 3838 9 := tP 0x604708a10b19e1e229f2e031235641345449e4e051e5a25df65c6a27627a07e0 f184
def f186 : X 33814216735 3838 10 := fin (sp 8726282760 f185 (zz (sm t140 ee)))
def f187 : X 64356331579 2042 11 := xx ee
def t141 : X 64356089915 2046 10 := tP 0x8551769d823 f186
def f188 : X 64356331579 2046 11 := fin (sp 258048 f187 (zz (sm t141 ee)))
def f189 : X 64356331579 2047 11 := fin (sp 63 f188 (zz (sm f182 ee)))
def f190 : X 68719472703 1791 12 := xx ee
def f191 : X 68719472703 2047 12 := fin (sp 4363141380 f190 (zz (sm f189 ee)))
def f192 : X 68719472703 4095 12 := fin (sp 34905131040 f191 (zz (sm f180 ee)))
def f193 : X 11451072 4095 6 := xx ee
def t142 : X 18538823680 4063 3 := tP 0x2582de6dc71e762 f7
def t143 : X 21810380800 4063 3 := tP 0x25a2e06dc720762 f7
def t144 : X 25769803800 4063 3 := tP 0xc910b2e16e1762 f7
def f194 : X 31625052189 4063 8 := xx (sm t142 (sm t97 (sm t143 (sm t144 ee))))
def f195 : X 732871360 1983 9 := xx ee
def t145 : X 187478720 4031 8 := tP 0xf0890d511b18f1c925531b35a3dc49e4e056161a6626a16e07227a0822862 f194
def f196 : X 732871360 4031 9 := fin (sp 34905131040 f195 (zz (sm t145 ee)))
def f197 : X 62292471424 1533 9 := xx ee
def t146 : X 53700406400 2045 8 := tP 0x1e229f2e3356413457 f112
def f198 : X 62292471424 2045 9 := fin (sp 8726282760 f197 (zz (sm t146 ee)))
def f199 : X 732695232 2039 8 := xx (sm t4 ee)
def t147 : X 53700406400 2043 8 := tP 0x18a1e22562d03564124554e355759862265f6e37628a3 f199
def t148 : X 62292471424 1531 9 := tP 0x1cd2512902cf557863 f197
def f200 : X 62292471424 2043 9 := fin (sp 8726282760 t148 (zz (sm t147 ee)))
def t149 : X 153354240 3583 3 := tP 0x2582db49855b61d6dd f7
def t150 : X 671091200 3583 3 := tP 0x25d2db f7
def t151 : X 698616384 3583 6 := tP 0x1871d825d2db493557619 f86
def t152 : X 732871360 3579 9 := tP 0x18a1c925529b2cf3103553d341945549655759d61f6616e27637e2863 f198
def t153 : X 732871360 3575 9 := tP 0x18a24d2992d331041b45549659d61f6616e27637e1862 f200
def f201 : X 732871360 3583 9 := fin (sp 16515072 t153 (sp 258048 t152 (zz (sm t149 (sm t150 (sm t151 ee))))))
def t154 : X 166400 2047 3 := tP 0x3db45d f7
def f202 : X 715827840 2047 8 := xx (sm t154 (sm t115 (sm t3 (sm f7 ee))))
def f203 : X 732871360 2047 9 := fin (sp 1090785345 f195 (zz (sm f202 ee)))
def t155 : X 187433664 4095 5 := tP 0x1921ca2552934d665c f1
def t156 : X 596379840 4095 5 := tP 0x1931c92572922d24994d555d5985d865b71d f1
def t157 : X 688036416 4095 5 := tP 0x18f25128c2cc3123d545649b55d59871d f1
def t158 : X 698616384 4095 5 := tP 0x1871d52572922d23573d24154974db55d59861d f0
def t159 : X 704817792 4095 5 := tP 0x1d124d28f2cf35d3d941b45b4d955b59d f0
def t160 : X 715655808 4095 5 := tP 0x1d72552932d335d3db4195975dd65b f0
def t161 : X 721599168 4095 7 := tP 0x18821924d2ce31339b4544db51d55d61d69d f135
def t162 : X 732695232 4095 7 := tP 0x1881c921b2552cd3553993d34994d551d55761d65b69d f135
def t163 : X 732871360 3967 9 := tP 0x1c93123553d345765b f201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f204 : X 732871360 4095 9 := fin (sp 34905131040 f203 (sp 8726282760 f201 (sp 2181570690 t163 (sp 1090785345 f196 (zz (sm t0 (sm t155 (sm t156 (sm t157 (sm t158 (sm t159 (sm t160 (sm t161 (sm t162 (sm f193 ee)))))))))))))))
def f205 : X 15445632 3071 7 := xx ee
def f206 : X 62174531136 1951 9 := xx ee
def t164 : X 25087967255 3991 9 := tP 0x604908a10b19f2992d34a04d551755959a62265b69d7e1823 f206
def f207 : X 25087967255 3999 9 := fin (sp 16515072 t164 (zz (sm t24 ee)))
def f208 : X 1005567680 2557 10 := xx ee
def t165 : X 869219520 3069 9 := tP 0x1c05809d11919c1d829d2d931435a41e45f49e4d451f59a5e061a65e6a071f7627a2822 f207
def f209 : X 1005567680 3069 10 := fin (sp 8726282760 f208 (zz (sm t165 ee)))
def f210 : X 61083749888 2015 8 := xx ee
def f211 : X 62174531136 2015 9 := fin (sp 1090785345 f206 (zz (sm f210 ee)))
def f212 : X 1005567680 2555 10 := xx ee
def t166 : X 869219520 3067 9 := tP 0x1c92582922cc31535b41e4614954e255d5975e16636e37227637a3862 f211
def f213 : X 1005567680 3067 10 := fin (sp 8726282760 f212 (zz (sm t166 ee)))
def f214 : X 63265549952 2027 10 := xx ee
def f215 : X 63265549952 2031 10 := fin (sp 258048 f214 (zz (sm t105 ee)))
def f216 : X 63265312384 1503 9 := xx ee
def f217 : X 63265312384 2015 9 := fin (sp 8726282760 f216 (zz (sm f17 ee)))
def f218 : X 63265549952 3051 10 := xx ee
def t167 : X 63265312384 3055 9 := tP 0x28b59765f6e1723762 f217
def f219 : X 63265549952 3055 10 := fin (sp 258048 f218 (zz (sm t167 ee)))
def t168 : X 289669120 3071 3 := tP 0x2582dc49859c61b71d f7
def t169 : X 1005567680 3063 10 := tP 0x19f24d2992d332141b4554a259d6238a3 f215
def t170 : X 1005567680 3055 10 := tP 0x19f24d2992d332141b4554a259d6238a3 f219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f220 : X 1005567680 3071 10 := fin (sp 1056964608 t170 (sp 16515072 t169 (sp 258048 f213 (sp 4032 f209 (zz (sm t168 (sm f205 ee)))))))
def f221 : X 1005567680 4095 10 := fin (sp 17452565520 f220 (zz (sm f204 ee)))
def t171 : X 150995520 3581 3 := tP 0x18a25829b6216e2862 f13
def t172 : X 238551936 3581 6 := tP 0x1da20b2544db51769d f28
def f222 : X 255591375 3581 9 := xx (sm t171 (sm t172 ee))
def f223 : X 62292471482 3964 10 := xx ee
def t173 : X 62292467770 3966 9 := tP 0x230510970c512315719f1cd21325135f3df4134a14df5155575a162265f6a16e37e2862 f222
def f224 : X 62292471482 3966 10 := fin (sp 4032 f223 (zz (sm t173 ee)))
def f225 : X 62292233914 1534 9 := xx ee
def t174 : X 53700201650 2046 8 := tP 0x4610915218a1e22562952d64964e35575985d862265f6e37628a3 f199
def f226 : X 62292233914 2046 9 := fin (sp 8726282760 f225 (zz (sm t174 ee)))
def f227 : X 62292471482 2042 10 := xx ee
def f228 : X 62292471482 2046 10 := fin (sp 258048 f227 (zz (sm f226 ee)))
def t175 : X 27924103194 4094 6 := tP 0x470c910b1e22564e159765f6e1762 f86
def t176 : X 53700198450 4094 6 := tP 0x4710914b1e22562d64e355759765f6e37628a3 f86
def t177 : X 60129775160 4094 7 := tP 0xc610715218a1e22532902e23d64174584a24e35985e26236617237628a3 f12
def t178 : X 62292471482 3582 10 := tP 0xc51cd2512902cf557863 f228
def f229 : X 62292471482 4094 10 := fin (sp 34905131040 f228 (sp 8726282760 t178 (sp 2181570690 f224 (zz (sm t175 (sm t176 (sm t177 ee)))))))
def t179 : X 62292471424 4095 9 := tP 0x19f24d29f2d33214214554a35a362265f6e17637e2862 f204
def f230 : X 62292471482 4095 10 := fin (sp 63 f229 (zz (sm t179 ee)))
def t180 : X 19327426560 4091 3 := tP 0x2622d03626df762 f7
def f231 : X 32715696030 4091 9 := xx (sm t180 ee)
def f232 : X 7635468295 3999 6 := xx ee
def f233 : X 43620764160 2015 3 := xx ee
def t181 : X 26843547200 4029 3 := tP 0x18b26229b2db6e17627a28628a3 f233
def t182 : X 187245 4029 6 := tP 0xb0510850d11521932142582d931a39e3df4604944de65f6a07e0 f232
def f234 : X 65498505085 4029 9 := xx (sm t181 (sm t182 ee))
def f235 : X 66521915261 4011 10 := xx ee
def t183 : X 65498505085 4027 9 := tP 0xc518c20e2512902cf863 f234
def f236 : X 66521915261 4027 10 := fin (sp 1056964608 f235 (zz (sm t183 ee)))
def t184 : X 65431392060 4091 9 := tP 0x450831dd21b25a29c2dd35138f65d7e3821 f231
def f237 : X 66521915261 4091 10 := fin (sp 1090785345 f236 (zz (sm t184 ee)))
def f238 : X 32723558400 3575 8 := xx ee
def t185 : X 23997276160 4087 7 := tP 0x1991cd29f2d335939941f49c4df51f5a25e261a69c72075f7e2 f12
def f239 : X 32723558400 4087 8 := fin (sp 8726282760 f238 (zz (sm t185 ee)))
def f240 : X 66521911357 1791 9 := xx ee
def t186 : X 62159818809 2047 8 := tP 0xd0ce1131543153623933d041c4564e355659d6196616a36dc76379f8228638a3 f239
def f241 : X 66521911357 2047 9 := fin (sp 4363141380 f240 (zz (sm t186 ee)))
def f242 : X 66521915261 2045 10 := xx ee
def f243 : X 66521915261 2047 10 := fin (sp 4032 f242 (zz (sm f241 ee)))
def t187 : X 31625054045 4095 8 := tP 0x708c0cd10f18f1cd21024c28d30d3d049c4db55a59862266169c6e071e7a0862 f2
def f244 : X 66521915261 4095 10 := fin (sp 258048 f237 (sp 34905131040 f243 (zz (sm t187 ee))))
def t188 : X 50331651 4094 3 := tP 0x904b2582d861b65d6dd f7
def f245 : X 255591375 4094 8 := xx (sm t188 ee)
def t189 : X 62292467770 2047 8 := tP 0x230510970c512315719f1cd21325135f3df4134a14df5155575a162265f6a16e37e2862 f245
def f246 : X 62292467770 4095 8 := fin (sp 34905131040 t189 (zz (sm t132 ee)))
def f247 : X 869219520 4031 8 := xx ee
def f248 : X 528222175 2559 9 := xx ee
def t190 : X 391906775 3071 8 := tP 0xb04c08d11018a2112d131035041149c4d95175985da69d f247
def f249 : X 528222175 3071 9 := fin (sp 8726282760 f248 (zz (sm t190 ee)))
def t191 : X 62292233914 4095 8 := tP 0xc51cd24f2902d13d1557863 f246
def t192 : X 63265312442 4079 9 := tP 0x2104909511b16119f2132992d54a34d551756159d5df62269d7617e3863 f249
def f250 : X 63265312442 4095 9 := fin (sp 1056964608 t192 (zz (sm t191 ee)))
def f251 : X 460175040 4093 8 := xx ee
def f252 : X 31632656221 4086 9 := xx ee
def t193 : X 31625054045 4094 8 := tP 0x708c0cd10f18f1cd21024c28d30d3d049c4db55a59862266169c6e071e7a0862 f251
def f253 : X 31632656221 4094 9 := fin (sp 16515072 f252 (zz (sm t193 ee)))
def t194 : X 528347167 3583 9 := tP 0xf0460830d511b19021b25629c31b35639c3de42049c4e151559a61a6626a06e17227a1821862 f253
def f254 : X 528347167 4095 9 := fin (sp 8726282760 t194 (zz (sm f134 ee)))
def f255 : X 869219520 2047 8 := xx ee
def t195 : X 55629840435 2047 9 := tP 0x604710a14b19e1e229f2e331235641345749e4df5a25e365c7e2 f163
def f256 : X 59992965175 1791 9 := xx (sm t195 ee)
def t196 : X 25087967255 3839 8 := tP 0x604708a10b19e1e229f2e031235641345449e4e051e5a25df65c6a27627a07e0 f255
def f257 : X 59992965175 3839 9 := fin (sp 34905131040 f256 (zz (sm t196 ee)))
def t197 : X 55629840435 4095 8 := tP 0x1205609711315731e3623a341f5175de65c69d7627a38a3 f134
def f258 : X 59992965175 4095 9 := fin (sp 4363141380 f257 (zz (sm t197 ee)))
def f259 : X 937390080 1791 8 := xx ee
def f260 : X 937390080 2047 8 := fin (sp 4363141380 f259 (zz (sm f158 ee)))
def f261 : X 1005563963 2043 9 := xx ee
def t198 : X 1005322299 2047 8 := tP 0xc04d0ce11015131c35839b41945d4994dc51b55b5985dd69b f260
def f262 : X 1005563963 2047 9 := fin (sp 258048 f261 (zz (sm t198 ee)))
def f263 : X 1005563963 4095 9 := fin (sp 34905131040 f262 (zz (sm t133 ee)))
def f264 : X 920346624 2047 6 := xx ee
def f265 : X 13312000 2047 3 := xx ee
def t199 : X 32776 4094 0 := tP 0xdc3e2722 f8
def t200 : X 570427554 4094 3 := tP 0x4d1501d12d335141959d5d965d f265
def t201 : X 234939278 4094 6 := tP 0x500910d31d421625735a3963dc4164d959a5da65b6dd f264
def t202 : X 738380588 4094 6 := tP 0x8d0d01532142562d735639b3d94194594d751d59965d6dc f264
def f266 : X 771943342 4094 8 := xx (sm t199 (sm t200 (sm t201 (sm t202 ee))))
def t203 : X 771943296 4095 7 := tP 0x21924d2d339b45451d55d f135
def f267 : X 771943342 4095 8 := fin (sp 63 f266 (zz (sm t203 ee)))
def f268 : X 7635468295 4063 6 := xx ee
def f269 : X 15270937472 4063 6 := xx ee
def f270 : X 10918464 4031 4 := xx ee
def t204 : X 838864050 3071 4 := tP 0x4610914c18a1cf24f29131c3d945d49955d5dc71d f270
def t205 : X 249660 3071 6 := tP 0xb0510850cb1111522132542982d939a3de41f4604934da51a61a65e69e f268
def t206 : X 503439390 3071 6 := tP 0xe05a0ce1123533943d841e4984db61b6df7207e0 f268
def t207 : X 973319808 3071 6 := tP 0x1dd20b25128b2d33543d541a45f4d951d55d65b69f6dd7207617e0821 f269
def f271 : X 1040445374 3071 9 := xx (sm t204 (sm t205 (sm t206 (sm t207 ee))))
def f272 : X 1040445374 4095 9 := fin (sp 17452565520 f271 (zz (sm f267 ee)))
def t208 : X 14176748365 4063 6 := tP 0x70930d41951d821b25a4d855861979f821 f269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f273 : X 16361718735 4063 9 := xx (sm f268 (sm t208 (sm f269 ee)))
def t209 : X 732695275 4095 8 := tP 0x40490d511b15518d1cf2502d134f3d34194594964d955759d61f6616e27637e18638a3 f246
def t210 : X 46903593707 4063 9 := tP 0x8520b51769d823 f273
def f274 : X 46903593707 4095 9 := fin (sp 67645734912 t210 (zz (sm t209 ee)))
def f275 : X 25088061463 4086 9 := xx ee
def t211 : X 25088061440 4087 8 := tP 0x1931d625429231f3623933e041e4994dc51655a59862265e6a26dc71f7e0822 f251
def f276 : X 25088061463 4087 9 := fin (sp 63 f275 (zz (sm t211 ee)))
def t212 : X 55629843648 4095 8 := tP 0x1931d62572922d731f3623e341e4994dc55d5985df6df7627a37e3 f2
def t213 : X 55630052544 4091 9 := tP 0x120560971131921d62972d331e3623a341f46349e4df5235a25e365c69d7e3823 f276
def f277 : X 55630052544 4095 9 := fin (sp 258048 t213 (zz (sm t212 ee)))
def t214 : X 21810380800 4079 3 := tP 0x2622dc6a26e0762 f7
def f278 : X 32723558430 4079 9 := xx (sm t214 ee)
def f279 : X 238609280 3583 7 := xx ee
def t215 : X 232960 3067 3 := tP 0x29b2cf3dd4214636dd763863 f233
def t216 : X 369188864 3067 3 := tP 0x25a2ce35a41b65d6a16dd723761863 f233
def f280 : X 1040445312 3067 8 := xx (sm t215 (sm t216 ee))
def t217 : X 771943296 4091 7 := tP 0x21924d2d339b45451d55d f279
def f281 : X 1040445312 4091 8 := fin (sp 17452565520 f280 (zz (sm t217 ee)))
def f282 : X 32723558430 3327 9 := xx ee
def t218 : X 28360417306 3583 8 := tP 0x470c810921f24d2992d335f3a141b4554d95595a165f6a2761862 f281
def f283 : X 32723558430 3583 9 := fin (sp 4363141380 f282 (zz (sm t218 ee)))
def t219 : X 23628177430 4095 7 := tP 0x470881092093903d051655665f6a26e0822 f135
def f284 : X 32723558430 4095 9 := fin (sp 1056964608 f278 (sp 8726282760 f283 (zz (sm t219 ee))))
def f285 : X 30534533120 4063 3 := xx ee
def t220 : X 9817030656 3583 3 := tP 0x49a55c6206a06de7207a2822 f285
def t221 : X 10740080640 3583 3 := tP 0x35a3db4dc5606df7e2822 f285
def f286 : X 46903767040 3583 8 := xx (sm t220 (sm t221 ee))
def f287 : X 64356331520 2559 9 := xx ee
def f288 : X 64356331520 3583 9 := fin (sp 17452565520 f287 (zz (sm f286 ee)))
def t222 : X 55630049280 4095 8 := tP 0x1205609711331e3623a341f45249e4df51e5a25e265c69d76279f7e38a3 f134
def f289 : X 64356331520 4095 9 := fin (sp 8726282760 f288 (zz (sm t222 ee)))
def f290 : X 920350080 2047 8 := xx (sm t110 ee)
def f291 : X 956305017 2046 7 := xx ee
def f292 : X 971247225 2038 8 := xx ee
def f293 : X 971247225 2046 8 := fin (sp 16515072 f292 (zz (sm f291 ee)))
def t223 : X 834928640 2047 3 := tP 0x3564124574964dc5985dd71d f265
def f294 : X 971247225 2047 8 := fin (sp 63 f293 (zz (sm t110 (sm f7 (sm t223 ee)))))
def f295 : X 54539264000 2015 8 := xx (sm f34 ee)
def f296 : X 920350080 1789 9 := xx ee
def t224 : X 852176000 2045 8 := tP 0x1df2a22e335641345765c7e2 f295
def f297 : X 920350080 2045 9 := fin (sp 4363141380 f296 (zz (sm t224 ee)))
def f298 : X 788724719 1982 10 := xx ee
def t225 : X 251720655 4030 9 := tP 0xa04b0900d11931d821325428c2cc31635a3933d74134534d951859a5da61c65b69c6dd f297
def f299 : X 788724719 4030 10 := fin (sp 34905131040 f298 (zz (sm t225 ee)))
def f300 : X 788724719 3454 10 := xx ee
def t226 : X 654473703 3966 9 := tP 0xb05d0911d820c35a f29
def f301 : X 788724719 3966 10 := fin (sp 8726282760 f300 (zz (sm t226 ee)))
def t227 : X 587202595 2031 4 := tP 0x190430d815d65b f103
def t228 : X 687865897 2031 4 := tP 0x1b0d815d f103
def t229 : X 698613760 2031 4 := tP 0x1b0d815d49b5585dd f103
def f302 : X 732692523 2031 8 := xx (sm t227 (sm t228 (sm t229 ee)))
def f303 : X 771943342 1790 9 := xx ee
def t230 : X 234939278 3838 8 := tP 0x1904d0990c714d1cd2122533553973d849b4d85585d861a65a69d f302
def f304 : X 771943342 3838 9 := fin (sp 34905131040 f303 (zz (sm t230 ee)))
def f305 : X 788724719 3774 10 := xx ee
def f306 : X 788724719 3838 10 := fin (sp 1090785345 f305 (zz (sm f304 ee)))
def f307 : X 788724719 3518 10 := xx ee
def t231 : X 771943342 3582 9 := tP 0x450831dd21b25a2d935138f f304
def f308 : X 788724719 3582 10 := fin (sp 1090785345 f307 (zz (sm t231 ee)))
def t232 : X 8915106 2046 4 := tP 0xb04b0d71d72d84db5dd61d f103
def t233 : X 687868521 2046 6 := tP 0x120d5157 f9
def f309 : X 732695275 2046 9 := xx (sm t232 (sm t233 ee))
def f310 : X 788724719 1790 10 := xx ee
def t234 : X 721599211 2046 9 := tP 0x431c93123533d54574d565b f309
def f311 : X 788724719 2046 10 := fin (sp 4363141380 f310 (zz (sm t234 ee)))
def t235 : X 150994953 4094 3 := tP 0x90cb2582d861d f7
def t236 : X 251720655 4094 8 := tP 0xa04b0900d11931d821325428c2cc31635a3933d74134534d951859a5da61c65b69c6dd f290
def t237 : X 654473703 4094 8 := tP 0xb05d0911d820c35a f11
def t238 : X 721599211 4094 8 := tP 0x430851c920b3123533d44554d451565b69d f245
def t239 : X 755161965 4094 8 := tP 0x80840da10e14e20a25828c2cc3123953d645755d5975dd69c71d f294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f312 : X 788724719 4094 10 := fin (sp 34905131040 f311 (sp 8726282760 f308 (sp 4363141380 f306 (sp 2181570690 f301 (sp 1090785345 f299 (zz (sm t235 (sm t236 (sm t237 (sm t238 (sm t239 (sm f266 ee))))))))))))
def f313 : X 32220243870 3834 10 := xx ee
def t240 : X 32220120990 3838 9 := tP 0x8520b517823 f226
def f314 : X 32220243870 3838 10 := fin (sp 258048 f313 (zz (sm t240 ee)))
def f315 : X 57996438966 2046 10 := xx (sm t174 ee)
def f316 : X 732695232 1981 8 := xx ee
def f317 : X 732695232 2045 8 := fin (sp 1090785345 f316 (zz (sm f115 ee)))
def f318 : X 255591375 3566 9 := xx ee
def t241 : X 255591360 3567 8 := tP 0x1991d820b25a2db49351755769d f317
def f319 : X 255591375 3567 9 := fin (sp 63 f318 (zz (sm t241 ee)))
def f320 : X 32220243870 3066 10 := xx ee
def t242 : X 32220120990 3070 9 := tP 0x2104909512119f21329f4a05a062265f6a06e17e2822862 f319
def f321 : X 32220243870 3070 10 := fin (sp 258048 f320 (zz (sm t242 ee)))
def t243 : X 23628087318 4094 6 := tP 0x4708910b1e22564e051559765f6e0762 f86
def t244 : X 7989150 4094 8 := tP 0xf0550890cf10514f1901d620a25028b2cf30e35438f4114d851955a59d61969d f11
def t245 : X 32220243870 3582 10 := tP 0xc51cd20e24b2902cf3d1557863 f315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f322 : X 32220243870 4094 10 := fin (sp 17452565520 f321 (sp 8726282760 t245 (sp 4363141380 f314 (zz (sm t243 (sm t175 (sm t244 ee)))))))
def f323 : X 732692523 2046 7 := xx ee
def f324 : X 42540625920 1999 8 := xx ee
def t246 : X 664694784 2031 7 := tP 0x190580da15d31935839a45d49351569b f323
def f325 : X 42540625920 2031 8 := fin (sp 67645734912 f324 (zz (sm t246 ee)))
def f326 : X 57797726261 2031 8 := xx ee
def f327 : X 869010624 2031 7 := xx ee
def t247 : X 55616471091 2046 7 := tP 0x604710a14b19f1e229e2e34994dc5985dd62265e71f763 f327
def t248 : X 62159585337 2046 7 := tP 0x60c710a14b1a11e229e2e349b4dc5985dd62265e7217637a18628a3 f327
def t249 : X 46892494891 2046 8 := tP 0xe0520d315431b3583993d745d4974db5185dd61b69d6dd7a17e1821 f325
def t250 : X 63250341946 2046 8 := tP 0xf04f08d0cd11015131b35b3993d941c45d61b65b69b7a17e1821 f326
def f328 : X 64340865083 2046 10 := xx (sm t247 (sm t248 (sm t249 (sm t250 ee))))
def f329 : X 596377600 2039 3 := xx ee
def t251 : X 229432 2043 3 := tP 0xd21131573d841945d4984d95dd f329
def f330 : X 990097467 2043 8 := xx (sm t113 (sm t251 ee))
def t252 : X 51539804160 2043 3 := tP 0x2622a34224638628a3 f13
def t253 : X 55616679936 2043 7 := tP 0x19f1e229e2e331f36241e4634994dc5985dd62265e71f763 f327
def t254 : X 62159818809 2043 8 := tP 0xd0ce1131543153623933d041c4564e355659d6196616a36dc76379f8228638a3 f238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f331 : X 64340865083 2043 10 := xx (sm t252 (sm t113 (sm t253 (sm f330 (sm t254 ee)))))
def f332 : X 46903590955 1999 9 := xx ee
def f333 : X 46903590955 2031 9 := fin (sp 67645734912 f332 (zz (sm f302 ee)))
def f334 : X 64340865083 1007 10 := xx ee
def t255 : X 46892494891 2031 9 := tP 0x433123533d54574d565b7e1 f333
def f335 : X 64340865083 2031 10 := fin (sp 17452565520 f334 (zz (sm t255 ee)))
def t256 : X 51539804160 2047 3 := tP 0x2622e34224636e2763 f7
def t257 : X 62159585337 2047 7 := tP 0x60c710a14b19e1e22a12e349e4e15a25e365c6de71e7a18628a3 f12
def t258 : X 721596459 2047 6 := tP 0xe0500d31543163583993d741b45d4d951b5995db61a6dc f264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f336 : X 64340865083 2047 10 := fin (sp 1056964608 f335 (sp 258048 f331 (sp 63 f328 (zz (sm t256 (sm t14 (sm t257 (sm t258 ee))))))))
def f337 : X 1005326016 1021 9 := xx ee
def f338 : X 1005326016 2045 9 := fin (sp 17452565520 f337 (zz (sm f317 ee)))
def f339 : X 1005326016 1015 9 := xx ee
def f340 : X 1005326016 2039 9 := fin (sp 17452565520 f339 (zz (sm f199 ee)))
def f341 : X 1005326016 2047 9 := fin (sp 16515072 f340 (sp 4032 f338 (zz (sm f7 (sm f86 (sm f12 ee))))))
def f342 : X 28360417306 3559 9 := xx ee
def t259 : X 27924209690 3575 8 := tP 0x460c710919f1cd25f2d33533d24174a14e15615985e16226616df7627e1 f199
def f343 : X 28360417306 3575 9 := fin (sp 1056964608 f342 (zz (sm t259 ee)))
def f344 : X 32723558430 3319 10 := xx ee
def f345 : X 32723558430 3575 10 := fin (sp 4363141380 f344 (zz (sm f343 ee)))
def t260 : X 23997276182 4087 9 := tP 0x4608710919f1cd25f2992d33593934124a051555959a5d96226606a06df7607e2822 f341
def f346 : X 32723558430 4087 10 := fin (sp 8726282760 f345 (zz (sm t260 ee)))
def f347 : X 62159822457 2042 10 := xx ee
def t261 : X 62159588985 2046 9 := tP 0x70d211315619e1e22572a12e34a25a25e265c6dc7e1 f14
def f348 : X 62159822457 2046 10 := fin (sp 258048 f347 (zz (sm t261 ee)))
def f349 : X 33814343680 3295 10 := xx ee
def t262 : X 25088061440 3807 9 := tP 0x18c1cd2902ce39051769d823 f19
def f350 : X 33814343680 3807 10 := fin (sp 8726282760 f349 (zz (sm t262 ee)))
def f351 : X 64356089856 1903 9 := xx ee
def t263 : X 62174527488 2031 8 := tP 0x19e2622a12e35566dc862 f104
def f352 : X 64356089856 2031 9 := fin (sp 2181570690 f351 (zz (sm t263 ee)))
def f353 : X 33814343680 3819 10 := xx ee
def t264 : X 33814216704 3823 9 := tP 0x51769d823 f352
def f354 : X 33814343680 3823 10 := fin (sp 258048 f353 (zz (sm t264 ee)))
def t265 : X 25082032151 3807 9 := tP 0x704808a10b1cd20c2902ce31135139141161d69d7a3823 f175
def f355 : X 33806217247 3807 10 := fin (sp 8726282760 f142 (zz (sm t265 ee)))
def t266 : X 100687872 3839 3 := tP 0x24d2ce65b69d f7
def t267 : X 25081937943 3839 7 := tP 0x604708a10b19e1e229f2e049e4e05a25df65c69e75e7a07e2822 f12
def t268 : X 31625052189 3839 7 := tP 0x60870ca10b19e1e22a12e049e4e05a15e265c69e6e072075e7a1822862 f12
def t269 : X 33806217247 3838 10 := tP 0xe0450860da12014618c25829e2ce30f35839e3db42145a65e6de71f75e7a17e1823 f348
def t270 : X 33806217247 3835 10 := tP 0x120530940d511631e3623a03e141f4d665c f350
def t271 : X 33806217247 3823 10 := tP 0x120530940d511631e3623a03e141f4d665c f354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f356 : X 33806217247 3839 10 := fin (sp 67645734912 f355 (sp 1056964608 t271 (sp 258048 t270 (sp 63 t269 (zz (sm t266 (sm t267 (sm t268 ee))))))))
def f357 : X 681576960 2047 4 := xx ee
def f358 : X 62174531136 2029 9 := xx ee
def f359 : X 62174531136 2031 9 := fin (sp 4032 f358 (zz (sm t263 ee)))
def t272 : X 4718610 4087 3 := tP 0x4910b2d34db59d f7
def t273 : X 357826560 4087 4 := tP 0x2582d249851855a59a5d869b6dc71d f357
def t274 : X 25087967232 4087 6 := tP 0x5a0d41203583d241e49a4dc5565a26206a06dc71f7a07e0822 f69
def t275 : X 25087967255 4023 9 := tP 0x604908a10b19f2992d34a04d551755959a62265b69d7e1823 f211
def t276 : X 25087967255 3959 9 := tP 0x604908a10b19e25829e2d24a04d551755a59e62265b69d6dc72075e79f7e1823863 f211
def t277 : X 25087967255 3831 9 := tP 0x604708a10b19e1e229f2e031235641345449e4e051e5a25df65c6a27627a07e0 f162
def t278 : X 25087967255 3063 9 := tP 0x604908a10b19f2992d34a04d551755959a62265b69d7e1823 f359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f360 : X 25087967255 4087 9 := fin (sp 17452565520 t278 (sp 4363141380 t277 (sp 2181570690 t276 (sp 1090785345 t275 (zz (sm t272 (sm t273 (sm t274 ee))))))))
def f361 : X 920350134 4078 9 := xx ee
def t279 : X 14380470 4094 8 := tP 0xb05709110b18a1d62103103544d851959a5dd61a65a f11
def f362 : X 920350134 4094 9 := fin (sp 1056964608 f361 (zz (sm t279 ee)))
def f363 : X 45812981760 2015 6 := xx ee
def f364 : X 45108338688 2015 4 := xx ee
def t280 : X 838864050 3070 4 := tP 0x4d10f1511d32952d73533d94534d755d65f7217637e3 f364
def t281 : X 249660 3070 6 := tP 0x8d0d311515721925b29d2df35b3a14234534df55f6e17617e1863 f363
def t282 : X 503439390 3070 6 := tP 0x510930d511739d3d941f4dd55a5dd6a1723761863 f363
def f365 : X 1040445374 3070 9 := xx (sm t280 (sm t281 (sm t282 ee)))
def f366 : X 1040445374 4094 9 := fin (sp 17452565520 f365 (zz (sm f266 ee)))
def f367 : X 755159085 2046 7 := xx (sm f103 ee)
def f368 : X 988520506 2042 8 := xx ee
def t283 : X 988282938 2046 7 := tP 0x40440830c431c39b3d945d4dc55b5995dd61969b6dc f367
def f369 : X 988520506 2046 8 := fin (sp 258048 f368 (zz (sm t283 ee)))
def f370 : X 1056694334 1790 9 := xx ee
def f371 : X 1056694334 2046 9 := fin (sp 4363141380 f370 (zz (sm f369 ee)))
def t284 : X 511303710 4094 8 := tP 0xf04f0850d511b15519025629c2db3503963dc41b4964d651755759a61b65b69d6dd71d f294
def f372 : X 1056694334 4094 9 := fin (sp 34905131040 f371 (zz (sm t284 ee)))
def f373 : X 16361718735 4062 9 := xx ee
def f374 : X 16361718735 4094 9 := fin (sp 67645734912 f373 (zz (sm f245 ee)))
def f375 : X 58902405120 2039 8 := xx ee
def t285 : X 187478027 4094 7 := tP 0x60470ca18c1d82922cc3563d74974db55c59c61c6dd71d f12
def t286 : X 255651855 3838 8 := tP 0x100510960d731c35839b3dd41945a49f4d951756059a5da62265f6a06e371f760 f375
def f376 : X 255651855 4094 8 := fin (sp 4363141380 t286 (zz (sm t285 ee)))
def f377 : X 16361779215 4062 9 := xx ee
def f378 : X 16361779215 4094 9 := fin (sp 67645734912 f377 (zz (sm f376 ee)))
def f379 : X 68719476735 4092 14 := xx ee
def f380 : X 68719476735 4090 14 := xx ee
def f381 : X 68719476735 4086 14 := xx ee
def f382 : X 68719476735 4078 14 := xx ee
def f383 : X 68719476735 4062 14 := xx ee
def f384 : X 56707203072 2015 6 := xx ee
def t287 : X 54525955200 2015 7 := tP 0x1c965b7e1 f48
def t288 : X 54526156800 2015 6 := tP 0x34e39941c45d65a7e0 f384
def f385 : X 63250345600 2015 10 := xx (sm t287 (sm t98 (sm t288 ee)))
def f386 : X 31632656221 3543 11 := xx ee
def t289 : X 31625054045 3551 10 := tP 0x708b0cd10f1901da21125829c2db35b3da41a45b61965b69d6dd79f7e0823863 f385
def f387 : X 31632656221 3551 11 := fin (sp 16515072 f386 (zz (sm t289 ee)))
def f388 : X 68719214655 3774 12 := xx ee
def t290 : X 64356089915 4030 11 := tP 0x2104209511b14619f2132552994a351755f59d5df62269d75f823 f387
def f389 : X 68719214655 4030 12 := fin (sp 4363141380 f388 (zz (sm t290 ee)))
def f390 : X 68719476735 4028 14 := xx ee
def f391 : X 68719476735 4026 14 := xx ee
def f392 : X 68719476735 4030 14 := fin (sp 4032 f390 (sp 258048 f391 (zz (sm f389 ee))))
def t291 : X 687868521 2031 6 := tP 0x70d31551971c92532db4db5dd61965d f28
def t292 : X 698616384 2031 6 := tP 0x1871c92552db4934db5575dd61965d f28
def t293 : X 971243577 2031 8 := tP 0x120560d51161574d665c f302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f393 : X 971247225 2031 10 := xx (sm t79 (sm t228 (sm t229 (sm t80 (sm t291 (sm t292 (sm t293 (sm f104 ee))))))))
def f394 : X 62174531193 1999 11 := xx ee
def f395 : X 62174531193 2031 11 := fin (sp 67645734912 f394 (zz (sm f393 ee)))
def f396 : X 1073737791 1918 12 := xx ee
def t294 : X 528347167 3966 11 := tP 0xf0450860d511b15519025629c2db31635c39b3d741d49b4de52156159a5dd61c6626a36de7227617a3863 f395
def f397 : X 1073737791 3966 12 := fin (sp 34905131040 f396 (zz (sm t294 ee)))
def f398 : X 68719476735 3964 14 := xx ee
def f399 : X 68719476735 3934 14 := xx ee
def f400 : X 68719476735 3966 14 := fin (sp 4032 f398 (sp 67645734912 f399 (zz (sm f397 ee))))
def t295 : X 52344913920 2031 3 := tP 0x2622a37227638628a3 f13
def t296 : X 53448278016 2031 6 := tP 0x1e22562dc4a24e35575dd61c65e6e27237637a38a3 f28
def t297 : X 903303168 2031 7 := tP 0x1c09a0d815d3103d041c49a51859d5dc61d69d6dd71d f367
def f401 : X 57811619840 2031 9 := xx (sm t295 (sm t296 (sm t297 ee)))
def t298 : X 570427554 2046 4 := tP 0xb04b0dd1dd2d861d65b f103
def t299 : X 671091240 2046 4 := tP 0xb0dd24b2d8 f103
def t300 : X 13110450 2046 6 := tP 0x4610915218a1d52552984954db55859d5d861d f9
def f402 : X 988286650 2046 9 := xx (sm t298 (sm t299 (sm t300 ee)))
def t301 : X 153354240 3575 3 := tP 0x25829b49855b6216e2 f13
def t302 : X 3670912 3575 4 := tP 0x130d41551d32142554d851b55d f103
def t303 : X 6815770 3575 4 := tP 0x130530d61051554d855b59d f103
def t304 : X 6817408 3575 4 := tP 0x130d61551d32562954d855b59d f103
def t305 : X 460062747 3575 7 := tP 0x60470ca10b19c1d82992db49b4dc5575985d965b6dd f327
def t306 : X 460064448 3575 7 := tP 0x19c1d824b2992db4994dc5575985db6dd f327
def t307 : X 528222144 3575 9 := tP 0x1991d820b25a29c2db49351755769d f340
def t308 : X 255591375 3575 9 := tP 0x404908511b15518a20b2992d349651759a61f6616a26e37e18638a3 f226
def t309 : X 494143325 3575 9 := tP 0xc08e0d011119721d25e2a032039141c45649d51656259a5da61e69c6e37237627a38a3 f401
def t310 : X 511182750 3575 9 := tP 0x4908511b15520b2992d351759a69d f402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f403 : X 528222175 3575 11 := xx (sm t301 (sm t302 (sm t303 (sm t304 (sm t305 (sm t306 (sm t307 (sm t308 (sm t309 (sm t310 ee))))))))))
def f404 : X 33814218719 3543 12 := xx ee
def f405 : X 33814218719 3575 12 := fin (sp 67645734912 f404 (zz (sm f403 ee)))
def f406 : X 68719476735 3834 14 := xx ee
def f407 : X 68719476735 1790 14 := xx ee
def t311 : X 33814218719 3838 12 := tP 0x2104909511b19f2132994a059a622 f405
def f408 : X 68719476735 3838 14 := fin (sp 258048 f406 (sp 34905131040 f407 (zz (sm t311 ee))))
def f409 : X 788724719 3454 11 := xx ee
def t312 : X 755161965 3582 10 := tP 0x80840da10e14e20a25828c2cc3123953d645755d5975dd69c71d f393
def f410 : X 788724719 3582 11 := fin (sp 2181570690 f409 (zz (sm t312 ee)))
def f411 : X 1057226751 2558 12 := xx ee
def f412 : X 1057226751 3582 12 := fin (sp 17452565520 f411 (zz (sm f410 ee)))
def f413 : X 68719476735 3574 14 := xx ee
def f414 : X 68719476735 3550 14 := xx ee
def f415 : X 68719476735 3582 14 := fin (sp 16515072 f413 (sp 67645734912 f414 (zz (sm f412 ee))))
def t313 : X 5768598 3959 7 := tP 0x4908b1151d62172542992d34d551b59d5db f115
def t314 : X 323747859 3959 7 := tP 0x904a10b25829c2d949b4dd5a16226636e2723763862 f48
def t315 : X 323749056 3959 7 := tP 0x1891cb25829c2d949b4dd5a16226636e2763862 f48
def f416 : X 391906775 3959 10 := xx (sm t313 (sm t314 (sm t315 ee)))
def f417 : X 25087968727 3927 11 := xx ee
def t316 : X 63265312384 2045 10 := tP 0x2104909511b19f2132612992e14a34e151759d5db62269d6df7617e3863 f416
def t317 : X 64356093632 1981 11 := tP 0x2104909511b19f2132612992e14a34e151759d5db62269d6e1761823 f417
def f418 : X 64356093632 2045 11 := fin (sp 1090785345 t317 (zz (sm t316 ee)))
def f419 : X 25088062935 3068 12 := xx ee
def t318 : X 25088061463 3070 11 := tP 0x604708910a1901e225629c2dc31c35539741b4974e051d55d59a5da61d65f6a16e071f76279f823 f418
def f420 : X 25088062935 3070 12 := fin (sp 4032 f419 (zz (sm t318 ee)))
def f421 : X 68719476735 2558 14 := xx ee
def f422 : X 68719476735 1022 14 := xx ee
def f423 : X 68719476735 3070 14 := fin (sp 8726282760 f421 (sp 34905131040 f422 (zz (sm f420 ee))))
def f424 : X 68719476735 2042 14 := xx ee
def t319 : X 64356093691 2046 12 := tP 0x2104909511b15519f2132992d34a351759d62269d823 f405
def f425 : X 68719476735 2046 14 := fin (sp 258048 f424 (sp 4363141380 f407 (zz (sm t319 ee))))
def t320 : X 23997187478 4094 9 := tP 0x4608910b18a1e221225629c4e051559a5da62265f6e071f75f7e2 f341
def t321 : X 391999511 4094 9 := tP 0x1205609411331e35f3a042265c7e2 f360
def t322 : X 32715696030 4094 10 := tP 0x190470990cd11f14720c25129831b35139d42161a65b69e6dd7207a07e0823 f336
def t323 : X 32723558430 4094 10 := tP 0x560940d51133623a03e141f65c f346
def t324 : X 62159822457 4094 10 := tP 0xb05d0850d112315d19d24d28e2d931d3583993dd41e45a65b6dd72175f79f7e1823 f356
def t325 : X 664697319 4094 9 := tP 0x418a3104964d951a5985dd61c f362
abbrev QaS (k : ℕ) (s : St) : Bool := !Qch 68719476735 17816494766 50902981969 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 k s.ls s.pz s.ws
abbrev QgP := Qdm 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820
abbrev Qjo : List St := ((Qdz 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qck 68719476735 17816494766 [(23997187478,10),(391999511,10),(788724719,11),(32220243870,11),(32715696030,11),(32723558430,11),(62159822457,11),(62292471482,11),(664697319,10),(920350134,10),(1040445374,10),(1056694334,10),(16361718735,10),(16361779215,10),(31632656221,10),(59978776055,12)] (inpA 4094)) (fun l => QcN 68719476735 [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] l && QbF 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 0x8a49249249248e38e38e3924 14 l)).map (fun l => (⟨0, Nat.sub 0x8a49249249248e38e38e3924 (sumC l), l⟩ : St)))
abbrev QkG : List W := [⟨4032, 0xffffffffff000000000000000000000842100084210800, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c080a20008441000c, 0xfffc3fffc3000000000000000000000040100000200800, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003cfffc3fffc30003c0003c0003c0003c004830000060080c, 0x40040000000040000040, 0, 0x40040000000040000040⟩, ⟨258048, 0xffffffffff0000000000000000000000000000004210008421080042, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c09210988401041240, 0xffc3fffc3f0000000000000000000000000000004000000020080002, 0x3c0003c0003c0003c0003c0003c0003c0003c0ffc3fffc3f003c0003c0003c0003c0003c0003c0d0009800200c1202, 0x1001000000000000000001, 0, 0x1001000000000000000001⟩, ⟨16515072, 0xffffffffffffffffffff00000000000000000000000000000000000000001084842108424210, 0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c000004002018004002, 0xff3ffff3ffff3ffff3ff00000000000000000000000000000000000000001080840100420210, 0xc0000c0000c0000c00ff3ffff3ffff3ffff3ff00c0000c0000c0000c0000c0000c0000c0000c001080840110420212, 0x40000001000001001001000, 0, 0x40000001000001001001000⟩, ⟨1056964608, 0xfffffffffffffff0000000000000000000000000000000000000000000000000000000000008421210842101084, 0x700007000070000700007000070000700007000070000700007000070000700007000070000700044e0030040100c90, 0xf8ffff8ffff8fff0000000000000000000000000000000000000000000000000000000000008001200802001004, 0x7000f8ffff8ffff8fff070000700007000070000700007000070000700007000070000700007000c0c1220802001c14, 4398046773248, 0, 4398046773248⟩, ⟨67645734912, 0xfffff0000000000000000000000000000000000000000000000000000000000000000000000000000000084200008420, 0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f80000101044a222a0120, 0x7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000080000008400, 0x7ffff8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f800001010c08222a8500, 0x41041000000001040, 0, 0x41041000000001040⟩, ⟨1090785345, 0xfffff0000000000000000000000000000000000000000000000000000000000000000210800001080, 0x84450844508445084450844508445084450844508445084450844508445084450844508445084450200608888805001, 0xf7bba0000000000000000000000000000000000000000000000000000000000000000010000000080, 0x84450844508445f7bba0844508445084450844508445084450844508445084450844508445084450200418088804081, 0x41040040041040001, 0, 0x41040040041040001⟩, ⟨2181570690, 0xfffff00000fffff000000000000000fffff69400084b4200043, 0x118001180011800118001180011800118001180011800118001180011800118001180011800118004164016070200002, 0xee7ff00000ee7ff000000000000000ee7ff2800008484000041, 0x118001180011800118001180011800118001180011800ee7ff11800ee7ff118001180011800ee7ff282401e4c4000041, 0x1000000000001000000000, 0, 0x1000000000001000000000⟩, ⟨4363141380, 0xfffff00000000000000000000fffff000000000000000000000000000000fffff000008408840042844004, 0x20088200882008820088200882008820088200882008820088200882008820088200882008820088800a840003040064, 0xdff7700000000000000000000dff77000000000000000000000000000000dff77000000400000040804000, 0x2008820088dff7720088200882008820088dff77200882008820088200882008820088dff77200880402000041804060, 4466765987840, 0, 4466765987840⟩, ⟨8726282760, 0xfffff000000000000000fffff0000000000fffff00000000000002522000012b10, 0x421004210042100421004210042100421004210042100421004210042100421004210042100421000000120000100b90, 0xbdeff000000000000000bdeff0000000000bdeff00000000000002402000012000, 0x421004210042100421004210042100bdeff421004210042100bdeff4210042100bdeff42100421000002402000112080, 0x40000000041000000000041, 0, 0x40000000041000000000041⟩, ⟨17452565520, 0xfffff00000000000000000000fffff000000000000000000000000000000000000000000000000001080084308008420, 0x42120421204212042120421204212042120421204212042120421204212042120421204212042123c9008150001a400, 0xfbded00000000000000000000fbded000000000000000000000000000000000000000000000000000000004208000020, 0xfbded04212042120421204212fbded042120421204212042120421204212042120421204212042122c10005608012020, 0x41000001000000001000, 0, 0x41000001000000001000⟩, ⟨34905131040, 0xfffff0000000000fffff000000000000000fffff000000000000000fffff00000000000000002350010015a0008, 0x8002080020800208002080020800208002080020800208002080020800208002080020800208002000010002044a0008, 0x7ffdf00000000007ffdf0000000000000007ffdf0000000000000007ffdf0000000000000000234001001100000, 0x800207ffdf80020800207ffdf8002080020800207ffdf8002080020800207ffdf8002080020800200234001205100000, 0x1041000000000041040041, 0, 0x1041000000000041040041⟩]
abbrev QgQ : List St := [2047].map (Qhb 0x8a49249249248e38e38e3924 QkG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QkE : Qjo = QgQ := by decide +kernel
abbrev n426_Y1 : List St := (QgQ).flatMap (QgP 13)
def Qj1 : (n426_Y1.take 1).all (QaS 13) = true := by decide +kernel
abbrev n426_Y3 : List St := ((n426_Y1.drop 1).take 1).flatMap (QgP 12)
def QjZ : (n426_Y3.take 5).all (QaS 12) = true := by decide +kernel
def QjY : ((n426_Y3.drop 5).take 2).all (QaS 12) = true := by decide +kernel
def QjX : (n426_Y3.drop 7).all (QaS 12) = true := by decide +kernel
def Qj0 : ((n426_Y1.drop 1).take 1).all (QaS 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n426_Y3 (QaS 12) 5 QjZ (Qab n426_Y3 (QaS 12) 5 2 QjY QjX))
def QjW : ((n426_Y1.drop 2).take 1).all (QaS 13) = true := by decide +kernel
def QjV : ((n426_Y1.drop 3).take 2).all (QaS 13) = true := by decide +kernel
def QjU : ((n426_Y1.drop 5).take 1).all (QaS 13) = true := by decide +kernel
def QiT : ((n426_Y1.drop 6).take 2).all (QaS 13) = true := by decide +kernel
def QiS : ((n426_Y1.drop 8).take 1).all (QaS 13) = true := by decide +kernel
def QiR : ((n426_Y1.drop 9).take 1).all (QaS 13) = true := by decide +kernel
def QiQ : ((n426_Y1.drop 10).take 3).all (QaS 13) = true := by decide +kernel
abbrev n426_Y14 : List St := ((n426_Y1.drop 13).take 1).flatMap (QgP 12)
def QiO : (n426_Y14.take 5).all (QaS 12) = true := by decide +kernel
def QiN : (n426_Y14.drop 5).all (QaS 12) = true := by decide +kernel
def QiP : ((n426_Y1.drop 13).take 1).all (QaS 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n426_Y14 (QaS 12) 5 QiO QiN)
def QiM : (n426_Y1.drop 14).all (QaS 13) = true := by decide +kernel
def Qj2 : (QgQ).all (QaS 14) = true := Qac _ _ _ _ _ 11 _ (by decide +kernel) (Qag n426_Y1 (QaS 13) 1 Qj1 (Qab n426_Y1 (QaS 13) 1 1 Qj0 (Qab n426_Y1 (QaS 13) 2 1 QjW (Qab n426_Y1 (QaS 13) 3 2 QjV (Qab n426_Y1 (QaS 13) 5 1 QjU (Qab n426_Y1 (QaS 13) 6 2 QiT (Qab n426_Y1 (QaS 13) 8 1 QiS (Qab n426_Y1 (QaS 13) 9 1 QiR (Qab n426_Y1 (QaS 13) 10 3 QiQ (Qab n426_Y1 (QaS 13) 13 1 QiP QiM))))))))))
def Qj3 : (Qjo).all (QaS 14) = true := QcY QkE Qj2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QkF : Qa9 68719476735 17816494766 50902981969 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 0x8a49249249248e38e38e3924 14 [(23997187478,10),(391999511,10),(788724719,11),(32220243870,11),(32715696030,11),(32723558430,11),(62159822457,11),(62292471482,11),(664697319,10),(920350134,10),(1040445374,10),(1056694334,10),(16361718735,10),(16361779215,10),(31632656221,10),(59978776055,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QkD : E 68719476735 4094 14 [4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := Qbf QkF (sm t320 (sm t321 (sm f312 (sm f322 (sm t322 (sm t323 (sm t324 (sm f229 (sm t325 (sm f362 (sm f366 (sm f372 (sm f374 (sm f378 (sm f253 (sm t77 ee)))))))))))))))) (Qb0 Qj3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f426 : X 68719476735 4094 14 := fin (sp 34905131040 f425 (sp 17452565520 f423 (sp 8726282760 f415 (sp 4363141380 f408 (sp 2181570690 f400 (sp 1090785345 f392 (sp 67645734912 f383 (sp 1056964608 f382 (sp 16515072 f381 (sp 258048 f380 (sp 4032 f379 QkD)))))))))))
def f427 : X 32220243870 4089 10 := xx ee
def t326 : X 32220120990 4093 9 := tP 0x2104909512119f21329f4a05a062265f6a06e17e2822862 f120
def f428 : X 32220243870 4093 10 := fin (sp 258048 f427 (zz (sm t326 ee)))
def t327 : X 391906752 3967 8 := tP 0x5409a1081941da28d35639c41649c4d651f5a062265c6a271f7e0 f136
def t328 : X 391906775 3966 9 := tP 0x904b09511718a1db21d25629c2d749d4de52156159a5e161b6626a36de7227617a2 f359
def f429 : X 391906775 3967 9 := fin (sp 63 t328 (zz (sm t327 ee)))
def f430 : X 528222175 3455 10 := xx ee
def f431 : X 528222175 3967 10 := fin (sp 8726282760 f430 (zz (sm f429 ee)))
def f432 : X 25088061463 4055 10 := xx ee
def f433 : X 25088061463 4063 10 := fin (sp 16515072 f432 (zz (sm f137 ee)))
def f434 : X 732695275 2044 9 := xx ee
def f435 : X 732695275 2045 9 := fin (sp 63 f434 (zz (sm f317 ee)))
def t329 : X 19327352850 3967 3 := tP 0x4910b2622df6df762 f7
def t330 : X 27924209664 3967 6 := tP 0x1d62622903553e14214d65625a17e1 f97
def t331 : X 62292467770 3963 9 := tP 0x230510970c512315719f1cd21325135f3df4134a14df5155575a162265f6a16e37e2862 f111
def t332 : X 62292467770 3959 9 := tP 0x230510c512315719f1cd2512d335f3df4114534a14df5575a162265f6e37617e28628a3 f435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f436 : X 62292467770 3967 9 := fin (sp 16515072 t332 (sp 258048 t331 (zz (sm t329 (sm t46 (sm t330 ee))))))
def f437 : X 63250108032 2015 8 := xx ee
def f438 : X 32715696000 3803 9 := xx ee
def t333 : X 32715573120 3807 8 := tP 0x20b69d823 f437
def f439 : X 32715696000 3807 9 := fin (sp 258048 f438 (zz (sm t333 ee)))
def f440 : X 32212379520 2783 8 := xx ee
def f441 : X 32212379520 3039 8 := fin (sp 4363141380 f440 (zz (sm f107 ee)))
def f442 : X 32715696000 3023 9 := xx ee
def f443 : X 32715696000 3039 9 := fin (sp 1056964608 f442 (zz (sm f441 ee)))
def f444 : X 32715696000 4063 9 := fin (sp 17452565520 f443 (sp 8726282760 f141 (sp 4363141380 f439 (zz (sm t96 (sm f97 ee))))))
def t334 : X 2662400 3967 3 := tP 0x2552d33553d34db55d f7
def t335 : X 8915072 3967 3 := tP 0x1c92572d34db5dd f7
def f445 : X 12249984 3967 8 := xx (sm t334 (sm t335 ee))
def f446 : X 68719476735 4089 14 := xx ee
def f447 : X 68719476735 4085 14 := xx ee
def f448 : X 68719476735 4077 14 := xx ee
def f449 : X 68719476735 4061 14 := xx ee
def f450 : X 67612438400 1759 11 := xx ee
def f451 : X 67612438400 2015 11 := fin (sp 4363141380 f450 (zz (sm f385 ee)))
def f452 : X 64356335296 1981 12 := xx ee
def t336 : X 64340868800 3935 11 := tP 0x1881dd21b25829c2d930e35138f61a7a07e3821 f451
def t337 : X 64356335296 3927 12 := tP 0x19f24d2992d332141b4554a359d622 f452
def f453 : X 64356335296 3935 12 := fin (sp 16515072 t337 (zz (sm t336 ee)))
def f454 : X 68719476735 3773 14 := xx ee
def t338 : X 64356335296 4029 12 := tP 0x19f24d2992d332141b4554a359d622 f453
def f455 : X 68719476735 4029 14 := fin (sp 63 f390 (sp 4363141380 f454 (zz (sm t338 ee))))
def f456 : X 23997186070 3031 8 := xx ee
def t339 : X 23991418902 3039 7 := tP 0x4708910a1c935a3d941c65a7e0821 f107
def f457 : X 23997186070 3039 8 := fin (sp 16515072 f456 (zz (sm t339 ee)))
def t340 : X 184595136 4015 7 := tP 0x18a31061f6616e27e1862 f107
def t341 : X 117440967 4015 6 := tP 0x904b09319521724b2d94d75575da61b65a69d6dd f71
def t342 : X 218104653 4015 6 := tP 0x708b0d31951c92172532db4d755b5da61965b69d6dd f71
def t343 : X 251719695 4015 8 := tP 0x404d08d0d311931435639c3df4dc51659a62065f69c6e27227e2822 f457
def f458 : X 251720655 4015 10 := xx (sm t340 (sm t341 (sm t342 (sm t343 ee))))
def f459 : X 1056698240 3453 11 := xx ee
def t344 : X 920350080 3965 10 := tP 0xb0570910dd1881d420e25a28b2d73173563903dc41145d4dd51a5975dc61a65d69c6dd f458
def f460 : X 1056698240 3965 11 := fin (sp 8726282760 f459 (zz (sm t344 ee)))
def f461 : X 1073741760 3901 12 := xx ee
def f462 : X 1073741760 3965 12 := fin (sp 1090785345 f461 (zz (sm f460 ee)))
def f463 : X 68719476735 3933 14 := xx ee
def f464 : X 68719476735 3965 14 := fin (sp 63 f398 (sp 67645734912 f463 (zz (sm f462 ee))))
def f465 : X 54539267200 2015 10 := xx (sm t287 (sm f112 (sm f295 ee)))
def t345 : X 23997187478 3837 10 := tP 0x4b08d1101e221129f2e03564134545175a05e065c69d823 f465
def f466 : X 58902408630 3837 12 := xx (sm t345 ee)
def f467 : X 68719476735 3325 14 := xx ee
def f468 : X 68719476735 3837 14 := fin (sp 1090785345 f454 (sp 8726282760 f467 (zz (sm f466 ee))))
def f469 : X 30541873180 3031 8 := xx ee
def t346 : X 30534533148 3039 7 := tP 0x870c910a35a3db41c7e0 f107
def f470 : X 30541873180 3039 8 := fin (sp 16515072 f469 (zz (sm t346 ee)))
def f471 : X 11184768 2043 7 := xx ee
def t347 : X 11184768 3963 7 := tP 0x1d72552d3351 f471
def t348 : X 637692288 3963 6 := tP 0x1da20925d2d93533954574d555765d69b6dd f28
def t349 : X 238609280 3963 8 := tP 0x540951131da21b2542993553933d94db55659a65f6a06e27e2822 f109
def t350 : X 783998976 3963 8 := tP 0x940da10e35439a3da4564dc51755d5e066169d71d762822 f470
def f472 : X 784001920 3963 10 := xx (sm t347 (sm t348 (sm t349 (sm t350 ee))))
def f473 : X 801045440 3517 11 := xx ee
def t351 : X 784001920 3581 10 := tP 0x21924d2d339b45551d f472
def f474 : X 801045440 3581 11 := fin (sp 1090785345 f473 (zz (sm t351 ee)))
def f475 : X 51266911168 3549 12 := xx ee
def f476 : X 51266911168 3581 12 := fin (sp 67645734912 f475 (zz (sm f474 ee)))
def f477 : X 68719476735 3580 14 := xx ee
def f478 : X 68719476735 2557 14 := xx ee
def f479 : X 68719476735 3581 14 := fin (sp 63 f477 (sp 17452565520 f478 (zz (sm f476 ee))))
def f480 : X 55630052544 3053 11 := xx ee
def t352 : X 55630049280 3055 10 := tP 0x1305609711219f1e222329e3133564174524994dc51d5985df65f69f7627a37e3 f416
def f481 : X 55630052544 3055 11 := fin (sp 4032 f480 (zz (sm t352 ee)))
def f482 : X 55630052595 3054 12 := xx ee
def f483 : X 55630052595 3055 12 := fin (sp 63 f482 (zz (sm f481 ee)))
def f484 : X 68719476735 3068 14 := xx ee
def f485 : X 68719476735 3065 14 := xx ee
def t353 : X 68719218624 3069 12 := tP 0x2005a10815419e1d822025a29e2d232335d4124574a14db52056059a5e062265c6a36dd71e76379f821 f483
def f486 : X 68719476735 3069 14 := fin (sp 63 f484 (sp 258048 f485 (zz (sm t353 ee))))
def f487 : X 63265549952 2041 11 := xx ee
def f488 : X 63265549952 2045 11 := fin (sp 258048 f487 (zz (sm t316 ee)))
def f489 : X 67628691328 1789 12 := xx ee
def f490 : X 67628691328 2045 12 := fin (sp 4363141380 f489 (zz (sm f488 ee)))
def f491 : X 68719476735 2044 14 := xx ee
def f492 : X 68719476735 1981 14 := xx ee
def f493 : X 68719476735 2045 14 := fin (sp 63 f491 (sp 1090785345 f492 (zz (sm f490 ee))))
def t354 : X 715827840 4093 8 := tP 0x21924d2d339b45551d f445
def t355 : X 255591375 4093 9 := tP 0x40490850d511b15518d1cf21025134f3d34194964d951755759a61f6616a26e37e1862 f436
def t356 : X 732695275 4093 9 := tP 0x40490d511b15518d1cf2502d134f3d34194594964d955759d61f6616e27637e18638a3 f436
def t357 : X 65431392000 4093 9 := tP 0x1dd21c25a29b2dd3513903d06636a26e07217637e3 f444
def t358 : X 32723437470 4093 10 := tP 0x2104909511b19f2132994a059a6227e1821 f431
def t359 : X 55630052544 4093 10 := tP 0x120560971131921d62972d331e3623a341f46349e4df5235a25e365c69d7e3823 f433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f494 : X 68719476735 4093 14 := fin (sp 34905131040 f493 (sp 17452565520 f486 (sp 8726282760 f479 (sp 4363141380 f468 (sp 2181570690 f464 (sp 1090785345 f455 (sp 67645734912 f449 (sp 1056964608 f448 (sp 16515072 f447 (sp 258048 f446 (sp 63 f379 (zz (sm t354 (sm t355 (sm t356 (sm t357 (sm f428 (sm t358 (sm t359 (sm f68 ee))))))))))))))))))))
def f495 : X 784001920 3571 9 := xx ee
def t360 : X 771943296 3579 8 := tP 0x1da20a2502ce35d3933d64134d959a5dd65d69f6e27637e28a3 f112
def f496 : X 784001920 3579 9 := fin (sp 16515072 f495 (zz (sm t360 ee)))
def t361 : X 166400 4091 3 := tP 0x2cf3db45d f7
def t362 : X 1597440 4091 3 := tP 0x2542ce3544db51d f7
def t363 : X 238608384 4091 6 := tP 0x1d425529335a3943db4194d551555965f6a16e2862 f97
def f497 : X 784001920 4091 9 := fin (sp 8726282760 f496 (zz (sm t361 (sm t362 (sm t363 (sm t217 ee))))))
def f498 : X 1056698240 2939 11 := xx ee
def f499 : X 1056698240 3963 11 := fin (sp 17452565520 f498 (zz (sm f472 ee)))
def f500 : X 67628691328 3931 12 := xx ee
def f501 : X 67628691328 3963 12 := fin (sp 67645734912 f500 (zz (sm f499 ee)))
def f502 : X 53687299200 2015 6 := xx ee
def t364 : X 234939264 3835 6 := tP 0x1c920a24b29b2cf34f3903d141965f6a26e37e3 f502
def t365 : X 374956032 3835 6 := tP 0x35139c41945a4dd5205a26636a271d760823 f384
def f503 : X 511305600 3835 9 := xx (sm t364 (sm t365 ee))
def t366 : X 4792320 3067 3 := tP 0x35c41d4e25a3722763 f34
def t367 : X 23991508992 3067 7 := tP 0x25a2992dc35a39941c65b69d6e071f7627e1823863 f48
def t368 : X 374956032 3067 6 := tP 0x1da2992dc35439a4134564d951c65f6a27237e28a3 f502
def t369 : X 23628177408 3067 6 := tP 0x3513a041f4624da51c59d69c7e3 f384
def t370 : X 27924209664 3067 6 := tP 0x34e3a13d141f4624da55c59d69c7e08228638a3 f384
def t371 : X 32220243840 3067 9 := tP 0x20a39051665f6a26e1720822 f503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f504 : X 32723560320 3067 11 := xx (sm t366 (sm t367 (sm t368 (sm t369 (sm t370 (sm t371 ee))))))
def f505 : X 67628691328 1787 12 := xx ee
def t372 : X 32723560320 3835 11 := tP 0x20a39051665f6a26e1720 f504
def f506 : X 67628691328 3835 12 := fin (sp 34905131040 f505 (zz (sm t372 ee)))
def f507 : X 990101184 3003 9 := xx ee
def t373 : X 721599168 4027 8 := tP 0x18a1c925029b2cf3133503d64194594d659d5d961965f6e27637e2 f112
def f508 : X 990101184 4027 9 := fin (sp 17452565520 f507 (zz (sm t373 ee)))
def f509 : X 57996438912 1789 9 := xx ee
def f510 : X 57996438912 2045 9 := fin (sp 4363141380 f509 (zz (sm t146 ee)))
def t374 : X 27917393946 3551 6 := tP 0x470ca10b1cd2902cf3d1411863 f502
def t375 : X 30534533148 3551 6 := tP 0x870ca10b1da29c2db35a41b45c7e0863 f502
def f511 : X 32715694110 3551 9 := xx (sm t374 (sm t375 ee))
def f512 : X 53448281152 2015 6 := xx ee
def f513 : X 956538432 4027 6 := xx ee
def t376 : X 443131520 3579 6 := tP 0x19c1dc24b2992db3523d74184994dd55e59c5db61c6626e371d75e f512
def t377 : X 15036113792 3579 6 := tP 0x1a01e020a24b29f2e13523963d749f4d851c55d5a05e161c7a07e0822863 f512
def t378 : X 15267324800 3579 6 := tP 0x18e1ce20a25a2a02e030f36038f3db42145a6206616e171f7617e0 f513
def t379 : X 28353603200 3579 6 := tP 0x1901d026229c2dc30f35c3e141b46261c6616df72175f7e2 f513
def t380 : X 28360418944 3579 9 := tP 0x1901d626229c2dc30f3553e141b4624db55c5a161c65b6df71f7617e2862 f508
def t381 : X 32220243840 3579 9 := tP 0x1cd20e24b2902cf3d1557863 f510
def t382 : X 32723558400 3579 9 := tP 0x540960d511335a39c3db4194d45166606a26e171f f511
def t383 : X 65431392000 3579 9 := tP 0x1dd22325128b2dd35a3a03e042345a65c6a26e371d7e3821 f141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f514 : X 67628691328 3579 12 := xx (sm t376 (sm t377 (sm t378 (sm t379 (sm t380 (sm f496 (sm t381 (sm t382 (sm t383 ee)))))))))
def t384 : X 60129775104 3067 7 := tP 0x28b3db41c45d6e1723762 f48
def t385 : X 53687299200 3067 6 := tP 0x1ce29a2dc35d39c42369c71f7e0 f384
def t386 : X 54526156800 3067 6 := tP 0x34e39941f45965a69d7237e0823 f384
def f515 : X 67612438400 3067 11 := xx (sm t367 (sm t384 (sm t385 (sm t386 ee))))
def f516 : X 67628691328 3059 12 := xx ee
def f517 : X 67628691328 3067 12 := fin (sp 16515072 f516 (zz (sm f515 ee)))
def t387 : X 10119552 2043 6 := tP 0x1881c82093523954584954db51d5d861d f9
def t388 : X 771943296 2043 8 := tP 0x1881c93523933d54574934d561a65b f199
def t389 : X 783998976 2043 8 := tP 0x130550d41573533953d44574994db51955a5dd61b69b f302
def f518 : X 784001920 2043 10 := xx (sm f471 (sm t387 (sm t388 (sm t389 ee))))
def f519 : X 1056698240 1019 11 := xx ee
def f520 : X 1056698240 2043 11 := fin (sp 17452565520 f519 (zz (sm f518 ee)))
def f521 : X 67628691328 2011 12 := xx ee
def f522 : X 67628691328 2043 12 := fin (sp 67645734912 f521 (zz (sm f520 ee)))
def t390 : X 374956032 4091 6 := tP 0x1d425629335a3943dc4194d651659c65f6a17227e2862 f97
def t391 : X 27924209664 4091 6 := tP 0x1d62552933623e141f4d6 f97
def t392 : X 53700403200 4091 6 := tP 0x1e22562d03624164564e355759765f6e37628a3 f86
def t393 : X 23997276160 4091 8 := tP 0x5409611335a39c4194d45166606a271f f136
def t394 : X 973319808 4091 6 := tP 0x470cd11924d2992d341b45559d f69
def t395 : X 28353603200 4091 6 := tP 0x1d32552963623e141f4d665c f70
def t396 : X 62292471424 4091 9 := tP 0x19f24d29f2d33214214554a35a362265f6e17637e2862 f201
def t397 : X 67612438400 4091 10 := tP 0x1f0470cd1191df21f24d2992cc32139241b4534a34e156159d6226a17a08228638a3 f178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f523 : X 67628691328 4091 12 := fin (sp 34905131040 f522 (sp 17452565520 f517 (sp 8726282760 f514 (sp 4363141380 f506 (sp 2181570690 f501 (zz (sm t363 (sm t390 (sm t391 (sm t392 (sm t393 (sm t394 (sm t395 (sm f497 (sm t396 (sm t397 ee))))))))))))))))
def t398 : X 23991420288 3807 7 := tP 0x1c920b65b69d7e1823 f48
def t399 : X 23991508992 3807 7 := tP 0x24d2902ce39065b69d7e1823 f48
def t400 : X 30534534912 3807 7 := tP 0x20b69d823 f48
def f524 : X 32715696000 3807 10 := xx (sm t398 (sm t399 (sm t400 ee)))
def t401 : X 65431392000 3551 10 := tP 0x1dd21b25a29c2dd35138f65d7e3821 f524
def t402 : X 67612438400 3423 11 := tP 0x1dd21b25a29c2d935138f7e3821 f450
def f525 : X 67612438400 3551 11 := fin (sp 2181570690 t402 (zz (sm t401 ee)))
def f526 : X 64356335296 1979 12 := xx ee
def t403 : X 64340868800 3551 11 := tP 0x18830e61a7a0 f525
def t404 : X 64356335296 3543 12 := tP 0x19f24d2992d332141b4554a359d622 f526
def f527 : X 64356335296 3551 12 := fin (sp 16515072 t404 (zz (sm t403 ee)))
def f528 : X 68719476735 3771 14 := xx ee
def t405 : X 64356335296 4027 12 := tP 0x19f24d2992d332141b4554a359d622 f527
def f529 : X 68719476735 4027 14 := fin (sp 63 f391 (sp 4363141380 f528 (zz (sm t405 ee))))
def f530 : X 68719476735 4091 14 := fin (sp 63 f380 (sp 1090785345 f529 (zz (sm f523 ee))))
def f531 : X 255652800 3571 9 := xx ee
def t406 : X 255591360 3575 8 := tP 0x1991d820b25a2db49351755769d f199
def f532 : X 255652800 3575 9 := fin (sp 258048 f531 (zz (sm t406 ee)))
def t407 : X 1597440 4087 3 := tP 0x24d2d33934db51d f7
def t408 : X 153354240 4087 3 := tP 0x2582d249855861d f7
def t409 : X 3728256 4087 6 := tP 0x1cd20b24d2d33573993db4db51d557 f86
def t410 : X 255591360 4087 7 := tP 0x18d1c921b2553553993d34994db51a55a61b65a69b f279
def f533 : X 255652800 4087 9 := fin (sp 8726282760 f532 (zz (sm t407 (sm t408 (sm t409 (sm t410 ee))))))
def f534 : X 255652815 4086 10 := xx ee
def f535 : X 255652815 4087 10 := fin (sp 63 f534 (zz (sm f533 ee)))
def f536 : X 31632656221 4086 10 := xx ee
def t411 : X 31632656192 4087 9 := tP 0x1d821824b29e2d231835a42045449e4dc51855a5a25e261e65b6a06de7217607a1822 f163
def f537 : X 31632656221 4087 10 := fin (sp 63 f536 (zz (sm t411 ee)))
def f538 : X 59993190400 1783 10 := xx ee
def t412 : X 29451091995 3575 9 := tP 0x60470ca10b1991d829c2db4935576dd71d79f863 f14
def t413 : X 33814216735 3319 10 := tP 0xc04d08e0d011131935839b41c45a49351555769c6dd79f821863 f538
def f539 : X 33814216735 3575 10 := fin (sp 4363141380 t413 (zz (sm t412 ee)))
def f540 : X 33814216735 4087 10 := fin (sp 8726282760 f539 (zz (sm f360 ee)))
def f541 : X 988524160 1023 9 := xx ee
def f542 : X 988524160 2047 9 := fin (sp 17452565520 f541 (zz (sm f202 ee)))
def f543 : X 732695275 2038 9 := xx ee
def f544 : X 732695275 2039 9 := fin (sp 63 f543 (zz (sm f199 ee)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f545 : X 732695275 2047 9 := fin (sp 16515072 f544 (sp 4032 f435 (sp 63 f309 (zz (sm t115 (sm f7 (sm f86 ee)))))))
def f546 : X 68719476735 4083 14 := xx ee
def f547 : X 68719476735 4071 14 := xx ee
def f548 : X 68719476735 4055 14 := xx ee
def f549 : X 63265549952 2007 11 := xx ee
def f550 : X 63265549952 2015 11 := fin (sp 16515072 f549 (zz (sm f385 ee)))
def f551 : X 64356335296 1951 12 := xx ee
def f552 : X 64356335296 2015 12 := fin (sp 1090785345 f551 (zz (sm f550 ee)))
def f553 : X 68719476735 4022 14 := xx ee
def f554 : X 68719476735 3767 14 := xx ee
def t414 : X 64356335296 4023 12 := tP 0x19f24d2992d332141b4554a359d622 f552
def f555 : X 68719476735 4023 14 := fin (sp 63 f553 (sp 4363141380 f554 (zz (sm t414 ee))))
def f556 : X 64356335296 2045 12 := fin (sp 1090785345 f452 (zz (sm f488 ee)))
def f557 : X 68719476735 3958 14 := xx ee
def f558 : X 68719476735 3703 14 := xx ee
def t415 : X 64356335296 3959 12 := tP 0x19f24d2992d332141b4554a359d622 f556
def f559 : X 68719476735 3959 14 := fin (sp 63 f557 (sp 4363141380 f558 (zz (sm t415 ee))))
def t416 : X 10119552 3831 6 := tP 0x20924d2d335539945b51d55b65b f71
def t417 : X 23628088726 3831 8 := tP 0x4608910b19f21225f2952d34a04e051755f59862265f6e0762 f199
def t418 : X 55848422708 3831 8 := tP 0x230450a30d110b1572172912cc3203633a33e34174545235985d96226606e07237628a3 f330
def t419 : X 14380470 3831 9 := tP 0x570910c510b1d420e25128e2d13563903d1516557 f72
def t420 : X 57996435510 3831 9 := tP 0x230510a30c510515719f1cd2512d335f39f4114534a04df5205635a35e062265f6e07637e2822 f544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f560 : X 57996438966 3831 11 := xx (sm t416 (sm t417 (sm t418 (sm t419 (sm t420 ee)))))
def f561 : X 66588503998 1783 12 := xx ee
def t421 : X 66588503998 3319 12 := tP 0xc51cd20e2512902cf557863 f561
def f562 : X 66588503998 3831 12 := fin (sp 8726282760 t421 (zz (sm f560 ee)))
def f563 : X 68719476735 3815 14 := xx ee
def f564 : X 68719476735 3831 14 := fin (sp 1056964608 f563 (sp 1090785345 f554 (zz (sm f562 ee))))
def f565 : X 68719476735 3571 14 := xx ee
def f566 : X 68719476735 3319 14 := xx ee
def t422 : X 64356093691 3575 12 := tP 0x8520b51769d823 f405
def f567 : X 68719476735 3575 14 := fin (sp 258048 f565 (sp 4363141380 f566 (zz (sm t422 ee))))
def t423 : X 587348160 2031 6 := tP 0x18924d2d93133554574d95575dd61b65d6dd f28
def t424 : X 704817792 2031 6 := tP 0x1c93533d54574d565b f71
def t425 : X 732868608 2031 8 := tP 0x31b3583d041945d4994db5565985dd6dc f161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f568 : X 732871360 2031 10 := xx (sm t423 (sm t292 (sm t424 (sm f71 (sm t425 ee)))))
def f569 : X 1005567680 1007 11 := xx ee
def f570 : X 1005567680 2031 11 := fin (sp 17452565520 f569 (zz (sm f568 ee)))
def f571 : X 67628691328 2807 12 := xx ee
def t426 : X 63265549952 3063 11 := tP 0x19f24d2992d332141b4554a359d6228a3 f570
def f572 : X 67628691328 3063 12 := fin (sp 4363141380 f571 (zz (sm t426 ee)))
def f573 : X 68719476735 3062 14 := xx ee
def f574 : X 68719476735 2999 14 := xx ee
def f575 : X 68719476735 3063 14 := fin (sp 63 f573 (sp 1090785345 f574 (zz (sm f572 ee))))
def t427 : X 587348160 2043 6 := tP 0x1c931235545765b f9
def t428 : X 721599168 2043 8 := tP 0x1c93123533d54574d565b f199
def t429 : X 732868608 2043 8 := tP 0x3d05566dc f161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f576 : X 732871360 2043 10 := xx (sm f471 (sm t427 (sm t428 (sm t429 ee))))
def f577 : X 63265549952 2023 11 := xx ee
def t430 : X 62292471424 2039 10 := tP 0x19f1cd24d29f2d33233513d34234574a15575a16226636df7617e2863 f576
def f578 : X 63265549952 2039 11 := fin (sp 1056964608 f577 (zz (sm t430 ee)))
def f579 : X 1073741760 1783 12 := xx ee
def t431 : X 1005567680 2039 11 := tP 0x19f24d2992d332141b4554a259d6238a3 f578
def f580 : X 1073741760 2039 12 := fin (sp 4363141380 f579 (zz (sm t431 ee)))
def f581 : X 68719476735 2038 14 := xx ee
def f582 : X 68719476735 2007 14 := xx ee
def f583 : X 68719476735 2039 14 := fin (sp 63 f581 (sp 67645734912 f582 (zz (sm f580 ee))))
def t432 : X 7989150 4087 9 := tP 0x5508910f1d428e356 f87
def t433 : X 988524160 4087 9 := tP 0x24d2992d341b45559d f542
def t434 : X 62292233914 4087 9 := tP 0x2104912115519f29f2d34a35a362265f6e17637e2862 f545
def t435 : X 59993190400 4087 10 := tP 0x1905809d0da11c31935839d41a45c49351755769c6dd79f823863 f540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f584 : X 68719476735 4087 14 := fin (sp 34905131040 f583 (sp 17452565520 f575 (sp 8726282760 f567 (sp 4363141380 f564 (sp 2181570690 f559 (sp 1090785345 f555 (sp 67645734912 f548 (sp 1056964608 f547 (sp 258048 f546 (sp 4032 f447 (sp 63 f381 (zz (sm t432 (sm t433 (sm t434 (sm f535 (sm f537 (sm f346 (sm f166 (sm t435 ee))))))))))))))))))))
def t436 : X 289669120 4079 3 := tP 0x2562dc49659c61b6dc71d f7
def t437 : X 218104653 4079 6 := tP 0x708b0d31951c92172532db4d755b5da61965b69d6dd f86
def t438 : X 221512512 4079 6 := tP 0x1871c920b2552db4934db5175575da61965a69d f86
def t439 : X 425984025 4079 6 := tP 0x70c910a1d52562923563d241549655661f6e17227e1862 f97
def f585 : X 494143325 4079 9 := xx (sm t436 (sm t437 (sm t438 (sm t439 ee))))
def f586 : X 494262109 4075 10 := xx ee
def f587 : X 494262109 4079 10 := fin (sp 258048 f586 (zz (sm f585 ee)))
def f588 : X 664697319 4071 10 := xx ee
def f589 : X 664697319 4079 10 := fin (sp 16515072 f588 (zz (sm t47 ee)))
def t440 : X 100663680 4079 3 := tP 0x1c920b2d965b69d f7
def t441 : X 187432971 4079 6 := tP 0x70490ca1ca3553d341249561f6616e27e2 f97
def f590 : X 255591375 4079 9 := xx (sm t440 (sm t441 (sm t437 (sm t438 ee))))
def f591 : X 16361718735 4047 10 := xx ee
def f592 : X 16361718735 4079 10 := fin (sp 67645734912 f591 (zz (sm f590 ee)))
def t442 : X 117440519 4079 4 := tP 0x904b09524b2d95da61a65b69d f357
def t443 : X 22906404864 4079 6 := tP 0x1e22562dc4a24e051655659c5da62065e69c6e2760822 f86
def t444 : X 25087967255 4015 9 := tP 0x704808910a1e220a25629c4954e051655659a61b65f69c6e071f7a17e1822 f152
def t445 : X 25087967255 3951 9 := tP 0x704908a10b1e225628b2dc4954e051755759c5da61b65e69d6dd7227a1823863 f217
def f593 : X 25087967255 4079 9 := fin (sp 2181570690 t445 (sp 1090785345 t444 (zz (sm t214 (sm t442 (sm t443 ee))))))
def f594 : X 25088061463 4075 10 := xx ee
def f595 : X 25088061463 4079 10 := fin (sp 258048 f594 (zz (sm f593 ee)))
def t446 : X 29451202560 4079 9 := tP 0x1d621325529231636239f3e141e4934d559f61a65e6a26e171f7a0 f444
def f596 : X 33814343680 4079 10 := fin (sp 4363141380 f354 (zz (sm t446 ee)))
def t447 : X 65431392000 3583 9 := tP 0x1dd22325128b2dd35a3a03e042345a65c6a26e371d7e3821 f444
def t448 : X 65431392060 3582 10 := tP 0xb05d08b0d112321d24c28d2d831d35a3993d942045861d65b69e7217e1821 f335
def f597 : X 65431392060 3583 10 := fin (sp 63 t448 (zz (sm t447 ee)))
def f598 : X 68719476735 4075 14 := xx ee
def f599 : X 68719476735 4047 14 := xx ee
def f600 : X 939527680 2031 4 := xx ee
def t449 : X 21810380800 3039 3 := tP 0x25a29c821 f13
def t450 : X 27917393920 3039 4 := tP 0x24d28f2d06df721762 f600
def t451 : X 53687094400 3039 4 := tP 0x1c928b6df7237628a3 f600
def t452 : X 54525952000 3039 4 := tP 0x25d2992dc65d6e371f7627e2 f600
def t453 : X 55834787840 3039 4 := tP 0x25128e2d03914116e37207628238a3 f600
def t454 : X 60129545728 3039 4 := tP 0x28b6e17237628a3 f600
def t455 : X 57982283136 3039 8 := tP 0x1cd20e2512902d13d1863 f441
def t456 : X 63250341888 3039 8 := tP 0x1d120f24d29035d39b3d941c6dd7e3821863 f441
def t457 : X 65431392000 3039 9 := tP 0x1dd21b25a29c2dd35138f65d7e3821 f443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f601 : X 67612438400 3039 11 := xx (sm t449 (sm t450 (sm t451 (sm t452 (sm t453 (sm t454 (sm t455 (sm t456 (sm f443 (sm t457 ee))))))))))
def f602 : X 33814345664 3759 12 := xx ee
def t458 : X 29451204288 4015 11 := tP 0x18821f24d2992d33133a141b4554a14d555a59d6206a27a38238628a3 f601
def f603 : X 33814345664 4015 12 := fin (sp 4363141380 f602 (zz (sm t458 ee)))
def f604 : X 68719476735 4014 14 := xx ee
def f605 : X 68719476735 1967 14 := xx ee
def f606 : X 68719476735 4015 14 := fin (sp 63 f604 (sp 34905131040 f605 (zz (sm f603 ee))))
def f607 : X 62174764665 3547 12 := xx ee
def t459 : X 62174531193 3551 11 := tP 0x8520b51769d823 f387
def f608 : X 62174764665 3551 12 := fin (sp 258048 f607 (zz (sm t459 ee)))
def f609 : X 68719476735 3950 14 := xx ee
def f610 : X 68719476735 3949 14 := xx ee
def t460 : X 68719472640 3951 12 := tP 0x200da10e15419e25828c2d232136039a3db41b4554a34da55d59d62265e6a26dc79f7e18238a3 f608
def f611 : X 68719476735 3951 14 := fin (sp 63 f609 (sp 4032 f610 (zz (sm t460 ee))))
def f612 : X 1023663997 2558 11 := xx ee
def f613 : X 1023663997 3582 11 := fin (sp 17452565520 f612 (zz (sm t312 ee)))
def f614 : X 1039654781 1775 12 := xx ee
def t461 : X 1039654781 3574 12 := tP 0x80da10e15425828c2d23dc45655d f614
def f615 : X 1039654781 3582 12 := fin (sp 16515072 t461 (zz (sm f613 ee)))
def f616 : X 68719476735 3791 14 := xx ee
def f617 : X 68719476735 3695 14 := xx ee
def t462 : X 1039654781 3823 12 := tP 0x80da10e15425828c2d23dc45655d f615
def f618 : X 68719476735 3823 14 := fin (sp 67645734912 f616 (sp 2181570690 f617 (zz (sm t462 ee))))
def t463 : X 3728256 3959 7 := tP 0x1d420b2552d33573993db51d5dd f115
def t464 : X 187478016 3959 7 := tP 0x25829b2d931835b3d949c4dd5616226636e27237628638a3 f48
def t465 : X 119275968 3959 6 := tP 0x18a1d820b2d235a41245449a4da61f6626a37e2 f502
def f619 : X 255652800 3959 10 := xx (sm t463 (sm t464 (sm t465 ee)))
def f620 : X 801045440 1519 11 := xx ee
def t466 : X 255652800 3567 10 := tP 0x18e1da2543583d24db f619
def f621 : X 801045440 3567 11 := fin (sp 34905131040 f620 (zz (sm t466 ee)))
def f622 : X 1073741760 2543 12 := xx ee
def f623 : X 1073741760 3567 12 := fin (sp 17452565520 f622 (zz (sm f621 ee)))
def f624 : X 68719476735 3566 14 := xx ee
def f625 : X 68719476735 3535 14 := xx ee
def f626 : X 68719476735 3567 14 := fin (sp 63 f624 (sp 67645734912 f625 (zz (sm f623 ee))))
def f627 : X 68719476735 2799 14 := xx ee
def f628 : X 68719476735 2543 14 := xx ee
def f629 : X 68719476735 3055 14 := fin (sp 4363141380 f627 (sp 8726282760 f628 (zz (sm f483 ee))))
def f630 : X 1073741760 1775 12 := xx ee
def f631 : X 1073741760 2031 12 := fin (sp 4363141380 f630 (zz (sm f570 ee)))
def f632 : X 68719476735 2030 14 := xx ee
def f633 : X 68719476735 1999 14 := xx ee
def f634 : X 68719476735 2031 14 := fin (sp 63 f632 (sp 67645734912 f633 (zz (sm f631 ee))))
def t467 : X 187478027 4079 8 := tP 0x20830c430e38f3d049a4dc55f62065c69f6e271f822 f136
def t468 : X 187478720 4079 8 := tP 0x470891061871c930e38f3d049a4dc55f62065c69f6e271f822 f136
def t469 : X 25087968727 4079 10 := tP 0x18c1cd20e290 f595
def t470 : X 33806217247 4079 10 := tP 0x120530940d511631e3623a03e141f4d665c f596
def t471 : X 63265549952 4079 10 := tP 0x19f24d2992d332141b4554a359d6228a3 f220
def t472 : X 64340865083 4079 10 := tP 0x20480910dd12320c25829e2d131835e38f3db42145d61d65b69e71f7e0821 f597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f635 : X 68719476735 4079 14 := fin (sp 34905131040 f634 (sp 17452565520 f629 (sp 8726282760 f626 (sp 4363141380 f618 (sp 2181570690 f611 (sp 1090785345 f606 (sp 67645734912 f599 (sp 16515072 f547 (sp 258048 f598 (sp 4032 f448 (sp 63 f382 (zz (sm t467 (sm t468 (sm f587 (sm f589 (sm f592 (sm t469 (sm t470 (sm t471 (sm t472 ee)))))))))))))))))))))
def t473 : X 19327353984 4063 3 := tP 0x1c928b2df6df762 f7
def t474 : X 25769805312 4063 3 := tP 0x28b2e16e1762 f7
def t475 : X 53687299200 4063 6 := tP 0x1cd2512902d13d1863 f97
def t476 : X 54526156800 4063 6 := tP 0x1d124d29035d3d941c65d7e3863 f97
def t477 : X 55616679936 4063 8 := tP 0xc0910cd11035141165a69d6dd7e0823863 f194
def t478 : X 62277267072 4063 8 := tP 0xb0870c910a1cb24b28b3583da41b45c61c69c6dc7a37e3823 f194
def t479 : X 38168312000 4063 6 := tP 0x1881d821925d2dd31335445561a6dd7a07e0863 f269
def t480 : X 29444126400 4063 9 := tP 0x18830e61a7a0 f444
def t481 : X 62159822400 4063 9 := tP 0x1871dd21b25829c2db30d35138f3d161965b69b6dd79f7e3821863 f444
def t482 : X 64340868800 3999 11 := tP 0x1881dd21b25829c2d930e35138f61a7a07e3821 f525
def t483 : X 64340868800 3039 11 := tP 0x18830e61a7a0 f601
def t484 : X 64340868800 2015 11 := tP 0x18830e61a7a0 f451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f636 : X 64340868800 4063 11 := fin (sp 34905131040 t484 (sp 17452565520 t483 (sp 8726282760 t403 (sp 2181570690 t336 (sp 1090785345 t482 (zz (sm t142 (sm t473 (sm t474 (sm t475 (sm t476 (sm t477 (sm t478 (sm t479 (sm t480 (sm t481 ee))))))))))))))))
def f637 : X 64356335296 4055 12 := xx ee
def f638 : X 64356335296 4063 12 := fin (sp 16515072 f637 (zz (sm f636 ee)))
def f639 : X 32723558430 3295 11 := xx ee
def t485 : X 23997276182 3807 10 := tP 0x4708a10b1cd2902ce39141151769d823 f465
def f640 : X 32723558430 3807 11 := fin (sp 8726282760 f639 (zz (sm t485 ee)))
def f641 : X 67628687422 1759 12 := xx ee
def f642 : X 67628687422 3807 12 := fin (sp 34905131040 f641 (zz (sm f640 ee)))
def f643 : X 68719476735 3805 14 := xx ee
def f644 : X 68719476735 3743 14 := xx ee
def f645 : X 68719476735 3807 14 := fin (sp 4032 f643 (sp 1090785345 f644 (zz (sm f642 ee))))
def f646 : X 68719476735 4063 14 := fin (sp 63 f383 (sp 4363141380 f645 (zz (sm f638 ee))))
def f647 : X 68719476735 3775 14 := xx ee
def t486 : X 64356335296 4031 12 := tP 0x19f24d2992d332141b4554a359d622 f638
def f648 : X 68719476735 4031 14 := fin (sp 63 f392 (sp 4363141380 f647 (zz (sm t486 ee))))
def f649 : X 45812984448 4061 9 := xx ee
def f650 : X 45812984448 4093 9 := fin (sp 67645734912 f649 (zz (sm t354 ee)))
def f651 : X 23997276182 4055 9 := xx ee
def f652 : X 23997276182 4063 9 := fin (sp 16515072 f651 (zz (sm f136 ee)))
def f653 : X 68719476735 3962 14 := xx ee
def f654 : X 68719476735 3899 14 := xx ee
def f655 : X 68719476735 3963 14 := fin (sp 63 f653 (sp 1090785345 f654 (zz (sm f501 ee))))
def f656 : X 58902408576 3927 11 := xx ee
def t487 : X 58888252800 3935 10 := tP 0x1dd20925a29c2d935138f69b7e3821 f385
def f657 : X 58902408576 3935 11 := fin (sp 16515072 f656 (zz (sm t487 ee)))
def f658 : X 59993193920 3871 12 := xx ee
def f659 : X 59993193920 3935 12 := fin (sp 1090785345 f658 (zz (sm f657 ee)))
def f660 : X 68719476735 3423 14 := xx ee
def f661 : X 68719476735 3935 14 := fin (sp 63 f399 (sp 8726282760 f660 (zz (sm f659 ee))))
def f662 : X 68719476735 3903 14 := xx ee
def f663 : X 68719476735 3711 14 := xx ee
def f664 : X 68719476735 3455 14 := xx ee
def f665 : X 68719476735 2943 14 := xx ee
def f666 : X 68719476735 1919 14 := xx ee
def t488 : X 12516288 3967 9 := tP 0x19921b24d2d331d39f4554a152365b6df763863 f650
def t489 : X 528222144 3967 9 := tP 0x5a09410819a1d424d28e35839241a49a4db51555f59862065c6a06e27207e0822 f652
def t490 : X 14646775 3967 10 := tP 0xb05709111818a1d62102992d831035441a49d4de51f5a05e362065e69f7637e3823 f89
def t491 : X 1005326075 3967 10 := tP 0x8520b51769d f431
def t492 : X 25088061463 3967 10 := tP 0x60470881091901e220925629c31c35539b42149b4e051655659a61a65f6a26e071f79f821 f155
def t493 : X 55630052544 3967 10 := tP 0x18a1e221025629c2d031635441545a4954e351a55759d5db62265f6e371f76079f863 f155
def t494 : X 59978776055 3967 11 := tP 0xb05d0911231d820c29e35a42071f f96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f667 : X 68719476735 3967 14 := fin (sp 34905131040 f666 (sp 17452565520 f665 (sp 8726282760 f664 (sp 4363141380 f663 (sp 1090785345 f662 (sp 67645734912 f661 (sp 1056964608 f611 (sp 16515072 f559 (sp 258048 f655 (sp 4032 f464 (sp 63 f400 (zz (sm t488 (sm t489 (sm f87 (sm t490 (sm t491 (sm t492 (sm t493 (sm t494 ee))))))))))))))))))))
def f668 : X 937390135 1791 10 := xx ee
def t495 : X 391999511 3839 9 := tP 0x604708a10b18c1cd2902ce39141151769d f163
def f669 : X 937390135 3839 10 := fin (sp 34905131040 f668 (zz (sm t495 ee)))
def f670 : X 32220243870 3833 10 := xx ee
def f671 : X 57996438966 1789 10 := xx ee
def t496 : X 23628088726 3837 8 := tP 0x4b08d1101e221129f2e03564134545175a05e0823 f112
def t497 : X 57996438966 3833 10 := tP 0xc51cd20e2512902d13d1557863 f670
def f672 : X 57996438966 3837 10 := fin (sp 258048 t497 (sp 34905131040 f671 (zz (sm t496 ee))))
def t498 : X 32220120990 3837 9 := tP 0x2104909512119f21329f4a05a062265f6a06e17e2822862 f114
def f673 : X 32220243870 3837 10 := fin (sp 258048 f670 (zz (sm t498 ee)))
def f674 : X 57996438966 3829 10 := xx ee
def f675 : X 57996438966 3831 10 := fin (sp 4032 f674 (zz (sm t420 ee)))
def f676 : X 62292233914 1503 9 := xx ee
def t499 : X 53700201650 2015 8 := tP 0x4d110151 f112
def f677 : X 62292233914 2015 9 := fin (sp 8726282760 f676 (zz (sm t499 ee)))
def f678 : X 57996438966 3805 10 := xx ee
def t500 : X 57996435510 3807 9 := tP 0x830c51cd2512902ce391515557821863 f677
def f679 : X 57996438966 3807 10 := fin (sp 4032 f678 (zz (sm t500 ee)))
def t501 : X 1597440 3839 3 := tP 0x24d2ce4db51d f7
def t502 : X 21474836500 3839 3 := tP 0x8910b2622e06e0762 f7
def t503 : X 1573254 3839 4 := tP 0x4908b1d52172552d74db51d f357
def t504 : X 23628177430 3839 7 := tP 0x470881092093903d051655665f6a26e0822 f279
def t505 : X 57996438966 3838 10 := tP 0xc51cd20e2512902d13d1557863 f314
def t506 : X 57996438966 3835 10 := tP 0xc51cd20e2512902d13d1557863 f673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f680 : X 57996438966 3839 10 := fin (sp 67645734912 f679 (sp 16515072 f675 (sp 258048 t506 (sp 4032 f672 (sp 63 t505 (zz (sm t501 (sm t502 (sm t503 (sm t504 ee))))))))))
def f681 : X 32220243840 2813 9 := xx ee
def t507 : X 27924211328 3069 8 := tP 0x1901e22562902d03503d24174e15985d865f6e1762 f317
def f682 : X 32220243840 3069 9 := fin (sp 4363141380 f681 (zz (sm t507 ee)))
def f683 : X 511305600 2799 9 := xx ee
def t508 : X 238609280 3823 8 := tP 0x470891081cd20f24d28e38f51555665f6a06e2822 f109
def f684 : X 511305600 3823 9 := fin (sp 17452565520 f683 (zz (sm t508 ee)))
def t509 : X 234939264 3839 6 := tP 0x20a24d29939041b65f6a16e2862 f97
def t510 : X 238551936 3839 6 := tP 0x20b51769d f86
def t511 : X 511305600 3837 9 := tP 0x20a39051665f6a06e1722822 f682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f685 : X 511305600 3839 9 := fin (sp 1056964608 f684 (sp 4032 t511 (zz (sm t501 (sm t509 (sm t510 ee))))))
def f686 : X 68719476735 3835 14 := fin (sp 63 f406 (sp 1090785345 f528 (zz (sm f506 ee))))
def f687 : X 68719476735 3327 14 := xx ee
def f688 : X 68719476735 2815 14 := xx ee
def f689 : X 68719476735 1791 14 := xx ee
def t512 : X 255591375 3839 9 := tP 0x8520b51769d f545
def t513 : X 31632656192 3839 9 := tP 0xa06209611c18a22225629c4a24e056059a61a6616a06e17217a17e1822 f360
def t514 : X 32723437440 3839 9 := tP 0x1c06209610a1dc22225649b4e151555b61a66069b7227a0821 f593
def t515 : X 528347167 3839 10 := tP 0xf0460830d511b19021b25629c31b35639c3de42049c4e151559a61a6626a06e17227a1821862 f537
def t516 : X 25087968727 3839 10 := tP 0x905509b12118a1e222125629c4a14e051b55b59a62265f69b6e071f79f f166
def t517 : X 32220243870 3839 10 := tP 0xc51cd20e24b2902cf3d1557863 f680
def t518 : X 32715696030 3839 10 := tP 0x450831cb21b25a29c2d935138f65d7e3821 f597
def t519 : X 59978776055 3839 11 := tP 0xb05d0911231d820c29e35a42071f f85
abbrev Qbg (k : ℕ) (s : St) : Bool := !Qch 68719476735 17816494766 50902981969 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev QgN := Qdm 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev Qjn : List St := ((Qdz 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qck 68719476735 17816494766 [(255591375,10),(511305600,10),(31632656192,10),(32723437440,10),(528347167,11),(937390135,11),(25087968727,11),(32220243870,11),(32715696030,11),(59978776055,12)] (inpA 3839)) (fun l => QcN 68719476735 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040] l && QbF 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 622497548494588196 14 l)).map (fun l => (⟨0, Nat.sub 622497548494588196 (sumC l), l⟩ : St)))
abbrev QkC : List W := [⟨63, 0xffffffffffffffffffff2108421010842109, 0x3000030000300003000030000300003000030000300003000030000300003000030000300003200040110080a001, 0xffffcffffcffffcffffc0108020010040108, 0x30000300003000030000300003000030000300003000030000300003ffffcffffcffffcffffc0108020110048108, 266304, 0, 266304⟩, ⟨4032, 0xffffffffff000000000000000000000842100084210800, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c080a20008441000c, 0xfffc3fffc3000000000000000000000040100000200800, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003cfffc3fffc30003c0003c0003c0003c004830000060080c, 1090519040, 0, 1090519040⟩, ⟨258048, 0xffffffffff0000000000000000000000000000004210008421080042, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c09210988401041240, 0xffc3fffc3f0000000000000000000000000000004000000020080002, 0x3c0003c0003c0003c0003c0003c0003c0003c0ffc3fffc3f003c0003c0003c0003c0003c0003c0d0009800200c1202, 68719742977, 0, 68719742977⟩, ⟨16515072, 0xffffffffffffffffffff00000000000000000000000000000000000000001084842108424210, 0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c000004002018004002, 0xff3ffff3ffff3ffff3ff00000000000000000000000000000000000000001080840100420210, 0xc0000c0000c0000c00ff3ffff3ffff3ffff3ff00c0000c0000c0000c0000c0000c0000c0000c001080840110420212, 18295873486192640, 0, 18295873486192640⟩, ⟨1056964608, 0xfffffffffffffff0000000000000000000000000000000000000000000000000000000000008421210842101084, 0x700007000070000700007000070000700007000070000700007000070000700007000070000700044e0030040100c90, 0xf8ffff8ffff8fff0000000000000000000000000000000000000000000000000000000000008001200802001004, 0x7000f8ffff8ffff8fff070000700007000070000700007000070000700007000070000700007000c0c1220802001c14, 4398046511104, 0, 4398046511104⟩, ⟨67645734912, 0xfffff0000000000000000000000000000000000000000000000000000000000000000000000000000000084200008420, 0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f80000101044a222a0120, 0x7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000080000008400, 0x7ffff8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f800001010c08222a8500, 1090519105, 0, 1090519105⟩, ⟨1090785345, 0xfffff0000000000000000000000000000000000000000000000000000000000000000210800001080, 0x84450844508445084450844508445084450844508445084450844508445084450844508445084450200608888805001, 0xf7bba0000000000000000000000000000000000000000000000000000000000000000010000000080, 0x84450844508445f7bba0844508445084450844508445084450844508445084450844508445084450200418088804081, 285873023483968, 0, 285873023483968⟩, ⟨2181570690, 0xfffff00000fffff000000000000000fffff69400084b4200043, 0x118001180011800118001180011800118001180011800118001180011800118001180011800118004164016070200002, 0xee7ff00000ee7ff000000000000000ee7ff2800008484000041, 0x118001180011800118001180011800118001180011800ee7ff11800ee7ff118001180011800ee7ff282401e4c4000041, 4096, 0, 4096⟩, ⟨8726282760, 0xfffff000000000000000fffff0000000000fffff00000000000002522000012b10, 0x421004210042100421004210042100421004210042100421004210042100421004210042100421000000120000100b90, 0xbdeff000000000000000bdeff0000000000bdeff00000000000002402000012000, 0x421004210042100421004210042100bdeff421004210042100bdeff4210042100bdeff42100421000002402000112080, 18014468302700544, 0, 18014468302700544⟩, ⟨17452565520, 0xfffff00000000000000000000fffff000000000000000000000000000000000000000000000000001080084308008420, 0x42120421204212042120421204212042120421204212042120421204212042120421204212042123c9008150001a400, 0xfbded00000000000000000000fbded000000000000000000000000000000000000000000000000000000004208000020, 0xfbded04212042120421204212fbded042120421204212042120421204212042120421204212042122c10005608012020, 1, 0, 1⟩, ⟨34905131040, 0xfffff0000000000fffff000000000000000fffff000000000000000fffff00000000000000002350010015a0008, 0x8002080020800208002080020800208002080020800208002080020800208002080020800208002000010002044a0008, 0x7ffdf00000000007ffdf0000000000000007ffdf0000000000000007ffdf0000000000000000234001001100000, 0x800207ffdf80020800207ffdf8002080020800207ffdf8002080020800207ffdf8002080020800200234001205100000, 285941759742017, 0, 285941759742017⟩]
abbrev QgO : List St := [2047].map (Qhb 622497548494588196 QkC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QkA : Qjn = QgO := by decide +kernel
abbrev n690_Y1 : List St := (QgO).flatMap (QgN 13)
def QjR : (n690_Y1.take 3).all (Qbg 13) = true := by decide +kernel
abbrev n690_Y3 : List St := ((n690_Y1.drop 3).take 1).flatMap (QgN 12)
def QjP : (n690_Y3.take 5).all (Qbg 12) = true := by decide +kernel
def QjO : (n690_Y3.drop 5).all (Qbg 12) = true := by decide +kernel
def QjQ : ((n690_Y1.drop 3).take 1).all (Qbg 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n690_Y3 (Qbg 12) 5 QjP QjO)
abbrev n690_Y6 : List St := ((n690_Y1.drop 4).take 1).flatMap (QgN 12)
def QjM : (n690_Y6.take 6).all (Qbg 12) = true := by decide +kernel
def QjL : (n690_Y6.drop 6).all (Qbg 12) = true := by decide +kernel
def QjN : ((n690_Y1.drop 4).take 1).all (Qbg 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n690_Y6 (Qbg 12) 6 QjM QjL)
def QjK : ((n690_Y1.drop 5).take 4).all (Qbg 13) = true := by decide +kernel
def QiL : ((n690_Y1.drop 9).take 2).all (Qbg 13) = true := by decide +kernel
def QiK : ((n690_Y1.drop 11).take 1).all (Qbg 13) = true := by decide +kernel
def QiJ : ((n690_Y1.drop 12).take 1).all (Qbg 13) = true := by decide +kernel
def QiI : (n690_Y1.drop 13).all (Qbg 13) = true := by decide +kernel
def QjS : (QgO).all (Qbg 14) = true := Qac _ _ _ _ _ 11 _ (by decide +kernel) (Qag n690_Y1 (Qbg 13) 3 QjR (Qab n690_Y1 (Qbg 13) 3 1 QjQ (Qab n690_Y1 (Qbg 13) 4 1 QjN (Qab n690_Y1 (Qbg 13) 5 4 QjK (Qab n690_Y1 (Qbg 13) 9 2 QiL (Qab n690_Y1 (Qbg 13) 11 1 QiK (Qab n690_Y1 (Qbg 13) 12 1 QiJ QiI)))))))
def QjT : (Qjn).all (Qbg 14) = true := QcY QkA QjS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QkB : Qa9 68719476735 17816494766 50902981969 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 622497548494588196 14 [(255591375,10),(511305600,10),(31632656192,10),(32723437440,10),(528347167,11),(937390135,11),(25087968727,11),(32220243870,11),(32715696030,11),(59978776055,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qkz : E 68719476735 3839 14 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520,34905131040] := Qbf QkB (sm t512 (sm f685 (sm t513 (sm t514 (sm t515 (sm f669 (sm t516 (sm t517 (sm t518 (sm t519 ee)))))))))) (Qb0 QjT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f690 : X 68719476735 3839 14 := fin (sp 34905131040 f689 (sp 17452565520 f688 (sp 8726282760 f687 (sp 2181570690 f663 (sp 1090785345 f647 (sp 67645734912 f645 (sp 1056964608 f618 (sp 16515072 f564 (sp 258048 f686 (sp 4032 f468 (sp 63 f408 Qkz)))))))))))
def f691 : X 45812812416 2015 7 := xx ee
def t520 : X 187478016 4023 7 := tP 0x24d28f2cc30d34f49c4dd5616226636e3723762862 f48
def t521 : X 255591360 4023 8 := tP 0x18a20b24d2992d341b45549b51555659a5da61a65f6a26e3 f112
def t522 : X 3994560 4023 7 := tP 0x18b1cd21724d2d331935b39d3df4a14df52355b5db65d7637e3863 f691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f692 : X 255652800 4023 10 := xx (sm t520 (sm t521 (sm t522 ee)))
def f693 : X 801045440 1531 11 := xx ee
def t523 : X 255652800 3579 10 := tP 0x18e1da2543583d24db f692
def f694 : X 801045440 3579 11 := fin (sp 34905131040 f693 (zz (sm t523 ee)))
def f695 : X 801045440 3511 11 := xx ee
def t524 : X 784001920 3575 10 := tP 0x21924d2d339b45551d f518
def f696 : X 801045440 3575 11 := fin (sp 1090785345 f695 (zz (sm t524 ee)))
def t525 : X 166400 3583 3 := tP 0x2512cf3db45d f7
def t526 : X 150995520 3583 3 := tP 0x18b2582db61d f7
def t527 : X 201327360 3583 3 := tP 0x20b25a2db69d f7
def t528 : X 688036416 3583 6 := tP 0x1871dd25128b30d3583d841d45d61f6e17627e1 f97
def t529 : X 255652800 3583 9 := tP 0x18e1da2543583d24db f533
def t530 : X 766958400 3583 9 := tP 0x80940da10e21225828c2d231439a3da45451755d59769d71d f585
def t531 : X 784001920 3583 9 := tP 0x21924d2d339b45551d f497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f697 : X 801045440 3583 11 := fin (sp 1056964608 f621 (sp 16515072 f696 (sp 258048 f694 (sp 4032 f474 (zz (sm t525 (sm t526 (sm t149 (sm t527 (sm t528 (sm t151 (sm t529 (sm f201 (sm t530 (sm t531 ee)))))))))))))))
def f698 : X 1073741760 2559 12 := xx ee
def f699 : X 1073741760 3583 12 := fin (sp 17452565520 f698 (zz (sm f697 ee)))
def f700 : X 68702961600 3487 12 := xx ee
def f701 : X 68702961600 3551 12 := fin (sp 1090785345 f700 (zz (sm f525 ee)))
def f702 : X 68719476735 3543 14 := xx ee
def f703 : X 68719476735 3551 14 := fin (sp 63 f414 (sp 16515072 f702 (zz (sm f701 ee))))
def f704 : X 68719476735 3583 14 := fin (sp 63 f415 (sp 67645734912 f703 (zz (sm f699 ee))))
def t532 : X 23622410262 4063 6 := tP 0x4708910a38f821 f97
def t533 : X 30064772892 4063 6 := tP 0x870cd10f1cd21024d28f3d07e1821 f97
def f705 : X 32212379550 4063 9 := xx (sm t532 (sm f97 (sm t533 ee)))
def t534 : X 54525952050 3071 6 := tP 0x4710914a1ca25d2a33633d941f66372375f863 f97
def t535 : X 55834787892 3071 6 := tP 0x8710914a1ca2512a33633a33e34204637e3823863 f97
def t536 : X 56707203072 3071 6 := tP 0x1dd2512a335a39d3dd4206a37237e3823863 f97
def t537 : X 55616471091 3071 8 := tP 0x204509d12314d39941f61965d69d71e75f79f7e3823 f136
def t538 : X 55616679936 3071 8 := tP 0x5109d12331139941f45d62365d6a371e7a3823 f136
def t539 : X 25082032151 3071 9 := tP 0xe05a12035841e71f f137
def t540 : X 57797726261 3071 9 := tP 0x105d0910c51231da20e2512a031a35839a3dd41e45a61a6a072079f7e0863 f705
def t541 : X 58888249398 3071 9 := tP 0x450830c51d124d2902ce35d3913d941c45a65d69c7e3821863 f98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f706 : X 59978772535 3071 11 := xx (sm t534 (sm t535 (sm t536 (sm t537 (sm t538 (sm t539 (sm t540 (sm t541 ee))))))))
def f707 : X 68702957631 2559 12 := xx ee
def f708 : X 68702957631 3071 12 := fin (sp 8726282760 f707 (zz (sm f706 ee)))
def f709 : X 68719476735 3071 14 := fin (sp 4032 f486 (sp 16515072 f575 (zz (sm f708 ee))))
def f710 : X 988524218 2042 10 := xx ee
def f711 : X 988524218 2046 10 := fin (sp 258048 f710 (zz (sm f402 ee)))
def f712 : X 988524218 2047 10 := fin (sp 63 f711 (zz (sm f542 ee)))
def f713 : X 732871360 2035 9 := xx ee
def f714 : X 732871360 2043 9 := fin (sp 16515072 f713 (zz (sm t428 ee)))
def f715 : X 62292471424 1503 9 := xx ee
def f716 : X 62292471424 2015 9 := fin (sp 8726282760 f715 (zz (sm f112 ee)))
def t542 : X 62292471424 2039 9 := tP 0x19f1cd24d29f2d33233513d34234574a15575a16226636df7617e2863 f714
def f717 : X 62292471424 2047 9 := fin (sp 67645734912 f716 (sp 16515072 t542 (sp 258048 f200 (sp 4032 f198 (zz ee)))))
def f718 : X 62292471482 2047 10 := fin (sp 63 f228 (zz (sm f717 ee)))
def f719 : X 788721711 1790 8 := xx ee
def t543 : X 721596459 2046 7 := tP 0x433123533d54574d565b f323
def f720 : X 788721711 2046 8 := fin (sp 4363141380 f719 (zz (sm t543 ee)))
def f721 : X 801042479 2038 9 := xx ee
def f722 : X 801042479 2046 9 := fin (sp 16515072 f721 (zz (sm f720 ee)))
def t544 : X 801042432 2047 8 := tP 0x3d05566dc f260
def f723 : X 801042479 2047 9 := fin (sp 63 f722 (zz (sm t544 ee)))
def f724 : X 68719476735 1979 14 := xx ee
def f725 : X 68719476735 2043 14 := fin (sp 63 f424 (sp 1090785345 f724 (zz (sm f522 ee))))
def f726 : X 67628691328 1759 12 := xx ee
def f727 : X 67628691328 2015 12 := fin (sp 4363141380 f726 (zz (sm f550 ee)))
def f728 : X 68719476735 2014 14 := xx ee
def f729 : X 68719476735 1951 14 := xx ee
def f730 : X 68719476735 2015 14 := fin (sp 63 f728 (sp 1090785345 f729 (zz (sm f727 ee))))
def f731 : X 68719476735 1983 14 := xx ee
def f732 : X 68719476735 1535 14 := xx ee
def f733 : X 68719476735 1023 14 := xx ee
def t545 : X 721599211 2047 9 := tP 0x431c93123533d54574d565b f545
def t546 : X 869010675 2047 9 := tP 0xc04d110151 f163
def t547 : X 62174531136 2047 9 := tP 0xa06209611c18a2622962dc49c4e351756359d6226616a36e17217637a37e3821863 f360
def t548 : X 55630052544 2047 10 := tP 0x18a1e221025629c2d031635441545a4954e351a55759d5db62265f6e371f76079f863 f166
def t549 : X 62174531193 2047 10 := tP 0x2104909511b1491952532942d94a34d951755959d5da62265a69d75f823 f540
def t550 : X 64356089915 2047 10 := tP 0x2104209511b14619f2132552994a351755f59d5df62269d75f823 f537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f734 : X 68719476735 2047 14 := fin (sp 17452565520 f733 (sp 8726282760 f732 (sp 4363141380 f689 (sp 2181570690 f666 (sp 1090785345 f731 (sp 67645734912 f730 (sp 1056964608 f634 (sp 16515072 f583 (sp 258048 f725 (sp 4032 f493 (sp 63 f425 (zz (sm t545 (sm t546 (sm t547 (sm f712 (sm t548 (sm t549 (sm f718 (sm t550 (sm f723 (sm f42 ee))))))))))))))))))))))
def t551 : X 63265549952 4095 10 := tP 0x19f24d2992d332141b4554a359d6228a3 f221
def t552 : X 528222175 4095 9 := tP 0x504908b11b15519721d2992d349f4dd52155d59a5e16226a37637e1863 f250
def t553 : X 937168375 4095 9 := tP 0x1205609411315719e1df2202a22e365c7e2 f258
def t554 : X 1005326075 4095 9 := tP 0x1f04911b1551a12992d34a259d6237e18a3 f250
def t555 : X 16361718735 4095 9 := tP 0x8520b51769d823 f274
def t556 : X 25087968727 4095 9 := tP 0xb04c08d1102112d131135151769d823 f277
def t557 : X 31632656221 4095 9 := tP 0x2005a0940d410819a20c24d28e31e3583923e041a4a14db51559862265c6a26de7217a0822862 f254
def t558 : X 32723437470 4095 9 := tP 0x8520b51769d823 f250
def t559 : X 33294125023 4095 9 := tP 0x2104908510b15519f2172982d34a04d751959b5d96226626e27628228a3 f274
def t560 : X 33814218688 4095 9 := tP 0x19f20b24c2992d332136141b4554a052155b59a5e162269b6e1761821863 f277
def t561 : X 46892497643 4095 9 := tP 0x431c93123533d54574d565b7e1 f274
def t562 : X 55629843699 4095 9 := tP 0xc04d110151 f277
def t563 : X 59070443575 4095 9 := tP 0x230510830c510615719f1cd2512d330d3513934154584a051955759b5d96226df75f7e28228638a3 f274
def t564 : X 59993190400 4095 9 := tP 0x130560970d411231f3623a33e041e4534994dc51d55a5985d862265e69c6e371f7627a27e2 f254
def t565 : X 62174531193 4095 9 := tP 0x2305d0970c510b15d19724c28d2ce31e3583923e34174a14db51555d59e5e362265c69e6e17227637a1863 f254
def t566 : X 62174764608 4095 9 := tP 0x18d2532992df3193623d041c45649f4e355659d6236616dc7a27e28a3 f289
abbrev Qaa (k : ℕ) (s : St) : Bool := !Qch 68719476735 17816494766 50902981969 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev QaZ := Qdm 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820
abbrev Qjm : List St := ((Qdz 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qck 68719476735 17816494766 [(732871360,10),(62292471424,10),(1005567680,11),(62292471482,11),(63265549952,11),(528222175,10),(528347167,10),(937168375,10),(1005326075,10),(1005563963,10),(1040445374,10),(16361718735,10),(25087968727,10),(31632656221,10),(32723437470,10),(32723558430,10),(33294125023,10),(33814218688,10),(46892497643,10),(46903593707,10),(55629843699,10),(55630052544,10),(59070443575,10),(59992965175,10),(59993190400,10),(62174531193,10),(62174764608,10),(33814343711,12),(59978776055,12),(66521915261,11),(68702961663,13),(68719472703,13)] (inpA 4095)) (fun l => QcN 68719476735 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] l && QbF 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 0x8618e28a49249249249249249249249249249249238e3924 14 l)).map (fun l => (⟨0, Nat.sub 0x8618e28a49249249249249249249249249249249238e3924 (sumC l), l⟩ : St)))
abbrev Qky : List W := [⟨63, 0xffffffffffffffffffff2108421010842109, 0x3000030000300003000030000300003000030000300003000030000300003000030000300003200040110080a001, 0xffffcffffcffffcffffc0108020010040108, 0x30000300003000030000300003000030000300003000030000300003ffffcffffcffffcffffc0108020110048108, 0x1001000040000040000000000000000001001041, 0, 0x1001000040000040000000000000000001001041⟩, ⟨4032, 0xffffffffff000000000000000000000842100084210800, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c080a20008441000c, 0xfffc3fffc3000000000000000000000040100000200800, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003cfffc3fffc30003c0003c0003c0003c004830000060080c, 0x40000040001041000000000040000000040001000000000, 0, 0x40000040001041000000000040000000040001000000000⟩, ⟨258048, 0xffffffffff0000000000000000000000000000004210008421080042, 0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c09210988401041240, 0xffc3fffc3f0000000000000000000000000000004000000020080002, 0x3c0003c0003c0003c0003c0003c0003c0003c0ffc3fffc3f003c0003c0003c0003c0003c0003c0d0009800200c1202, 0x40040001040041001041040001040040000000, 0, 0x40040001040041001041040001040040000000⟩, ⟨16515072, 0xffffffffffffffffffff00000000000000000000000000000000000000001084842108424210, 0xc0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c000004002018004002, 0xff3ffff3ffff3ffff3ff00000000000000000000000000000000000000001080840100420210, 0xc0000c0000c0000c00ff3ffff3ffff3ffff3ff00c0000c0000c0000c0000c0000c0000c0000c001080840110420212, 0x1041000000000000001000000000001000000000000000, 0, 0x1041000000000000001000000000001000000000000000⟩, ⟨1056964608, 0xfffffffffffffff0000000000000000000000000000000000000000000000000000000000008421210842101084, 0x700007000070000700007000070000700007000070000700007000070000700007000070000700044e0030040100c90, 0xf8ffff8ffff8fff0000000000000000000000000000000000000000000000000000000000008001200802001004, 0x7000f8ffff8ffff8fff070000700007000070000700007000070000700007000070000700007000c0c1220802001c14, 0x1000000001000000000000000000040040, 0, 0x1000000001000000000000000000040040⟩, ⟨67645734912, 0xfffff0000000000000000000000000000000000000000000000000000000000000000000000000000000084200008420, 0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f80000101044a222a0120, 0x7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000080000008400, 0x7ffff8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f800001010c08222a8500, 0x1041041040001001, 0, 0x1041041040001001⟩, ⟨1090785345, 0xfffff0000000000000000000000000000000000000000000000000000000000000000210800001080, 0x84450844508445084450844508445084450844508445084450844508445084450844508445084450200608888805001, 0xf7bba0000000000000000000000000000000000000000000000000000000000000000010000000080, 0x84450844508445f7bba0844508445084450844508445084450844508445084450844508445084450200418088804081, 0x41000001000000001040040, 0, 0x41000001000000001040040⟩, ⟨2181570690, 0xfffff00000fffff000000000000000fffff69400084b4200043, 0x118001180011800118001180011800118001180011800118001180011800118001180011800118004164016070200002, 0xee7ff00000ee7ff000000000000000ee7ff2800008484000041, 0x118001180011800118001180011800118001180011800ee7ff11800ee7ff118001180011800ee7ff282401e4c4000041, 0x40001040000000000000000040000000000000000000, 0, 0x40001040000000000000000040000000000000000000⟩, ⟨4363141380, 0xfffff00000000000000000000fffff000000000000000000000000000000fffff000008408840042844004, 0x20088200882008820088200882008820088200882008820088200882008820088200882008820088800a840003040064, 0xdff7700000000000000000000dff77000000000000000000000000000000dff77000000400000040804000, 0x2008820088dff7720088200882008820088dff77200882008820088200882008820088dff77200880402000041804060, 0x1040000041041000000000000041000001041041, 0, 0x1040000041041000000000000041000001041041⟩, ⟨8726282760, 0xfffff000000000000000fffff0000000000fffff00000000000002522000012b10, 0x421004210042100421004210042100421004210042100421004210042100421004210042100421000000120000100b90, 0xbdeff000000000000000bdeff0000000000bdeff00000000000002402000012000, 0x421004210042100421004210042100bdeff421004210042100bdeff4210042100bdeff42100421000002402000112080, 0x1000001041041000000000001000000040000000000, 0, 0x1000001041041000000000001000000040000000000⟩, ⟨17452565520, 0xfffff00000000000000000000fffff000000000000000000000000000000000000000000000000001080084308008420, 0x42120421204212042120421204212042120421204212042120421204212042120421204212042123c9008150001a400, 0xfbded00000000000000000000fbded000000000000000000000000000000000000000000000000000000004208000020, 0xfbded04212042120421204212fbded042120421204212042120421204212042120421204212042122c10005608012020, 0x41000000000040000000000000001, 0, 0x41000000000040000000000000001⟩, ⟨34905131040, 0xfffff0000000000fffff000000000000000fffff000000000000000fffff00000000000000002350010015a0008, 0x8002080020800208002080020800208002080020800208002080020800208002080020800208002000010002044a0008, 0x7ffdf00000000007ffdf0000000000000007ffdf0000000000000007ffdf0000000000000000234001001100000, 0x800207ffdf80020800207ffdf8002080020800207ffdf8002080020800207ffdf8002080020800200234001205100000, 0x40000000000000041041041040000001040000000, 0, 0x40000000000000041041041040000001040000000⟩]
abbrev QgM : List St := [4095].map (Qhb 0x8618e28a49249249249249249249249249249249238e3924 Qky)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkw : Qjm = QgM := by decide +kernel
abbrev n735_Y1 : List St := (QgM).flatMap (QaZ 13)
abbrev n735_Y2 : List St := (n735_Y1.take 1).flatMap (QaZ 12)
def QjG : (n735_Y2.take 7).all (Qaa 12) = true := by decide +kernel
def QjF : ((n735_Y2.drop 7).take 3).all (Qaa 12) = true := by decide +kernel
def QjE : ((n735_Y2.drop 10).take 4).all (Qaa 12) = true := by decide +kernel
def QjD : ((n735_Y2.drop 14).take 4).all (Qaa 12) = true := by decide +kernel
def QjC : ((n735_Y2.drop 18).take 8).all (Qaa 12) = true := by decide +kernel
def QjB : ((n735_Y2.drop 26).take 5).all (Qaa 12) = true := by decide +kernel
def QjA : (n735_Y2.drop 31).all (Qaa 12) = true := by decide +kernel
def QjH : (n735_Y1.take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y2 (Qaa 12) 7 QjG (Qab n735_Y2 (Qaa 12) 7 3 QjF (Qab n735_Y2 (Qaa 12) 10 4 QjE (Qab n735_Y2 (Qaa 12) 14 4 QjD (Qab n735_Y2 (Qaa 12) 18 8 QjC (Qab n735_Y2 (Qaa 12) 26 5 QjB QjA))))))
abbrev n735_Y10 : List St := ((n735_Y1.drop 1).take 1).flatMap (QaZ 12)
def QiG : (n735_Y10.take 9).all (Qaa 12) = true := by decide +kernel
def QiF : ((n735_Y10.drop 9).take 6).all (Qaa 12) = true := by decide +kernel
def QiE : ((n735_Y10.drop 15).take 3).all (Qaa 12) = true := by decide +kernel
def QiD : (n735_Y10.drop 18).all (Qaa 12) = true := by decide +kernel
def QiH : ((n735_Y1.drop 1).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y10 (Qaa 12) 9 QiG (Qab n735_Y10 (Qaa 12) 9 6 QiF (Qab n735_Y10 (Qaa 12) 15 3 QiE QiD)))
abbrev n735_Y15 : List St := ((n735_Y1.drop 2).take 1).flatMap (QaZ 12)
def QiB : (n735_Y15.take 8).all (Qaa 12) = true := by decide +kernel
def QiA : ((n735_Y15.drop 8).take 10).all (Qaa 12) = true := by decide +kernel
def Qiz : (n735_Y15.drop 18).all (Qaa 12) = true := by decide +kernel
def QiC : ((n735_Y1.drop 2).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y15 (Qaa 12) 8 QiB (Qab n735_Y15 (Qaa 12) 8 10 QiA Qiz))
abbrev n735_Y19 : List St := ((n735_Y1.drop 3).take 1).flatMap (QaZ 12)
def Qix : (n735_Y19.take 7).all (Qaa 12) = true := by decide +kernel
def Qiw : ((n735_Y19.drop 7).take 14).all (Qaa 12) = true := by decide +kernel
def Qiv : (n735_Y19.drop 21).all (Qaa 12) = true := by decide +kernel
def Qiy : ((n735_Y1.drop 3).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y19 (Qaa 12) 7 Qix (Qab n735_Y19 (Qaa 12) 7 14 Qiw Qiv))
def Qiu : ((n735_Y1.drop 4).take 1).all (Qaa 13) = true := by decide +kernel
def Qit : ((n735_Y1.drop 5).take 1).all (Qaa 13) = true := by decide +kernel
def Qis : ((n735_Y1.drop 6).take 1).all (Qaa 13) = true := by decide +kernel
def Qir : ((n735_Y1.drop 7).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y27 : List St := ((n735_Y1.drop 8).take 1).flatMap (QaZ 12)
def Qip : (n735_Y27.take 10).all (Qaa 12) = true := by decide +kernel
def Qio : ((n735_Y27.drop 10).take 9).all (Qaa 12) = true := by decide +kernel
def Qin : ((n735_Y27.drop 19).take 10).all (Qaa 12) = true := by decide +kernel
def Qim : (n735_Y27.drop 29).all (Qaa 12) = true := by decide +kernel
def Qiq : ((n735_Y1.drop 8).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y27 (Qaa 12) 10 Qip (Qab n735_Y27 (Qaa 12) 10 9 Qio (Qab n735_Y27 (Qaa 12) 19 10 Qin Qim)))
abbrev n735_Y32 : List St := ((n735_Y1.drop 9).take 1).flatMap (QaZ 12)
def Qik : (n735_Y32.take 2).all (Qaa 12) = true := by decide +kernel
def Qij : ((n735_Y32.drop 2).take 6).all (Qaa 12) = true := by decide +kernel
def Qii : ((n735_Y32.drop 8).take 4).all (Qaa 12) = true := by decide +kernel
def Qih : ((n735_Y32.drop 12).take 2).all (Qaa 12) = true := by decide +kernel
def Qig : ((n735_Y32.drop 14).take 6).all (Qaa 12) = true := by decide +kernel
def Qif : ((n735_Y32.drop 20).take 5).all (Qaa 12) = true := by decide +kernel
def Qie : ((n735_Y32.drop 25).take 4).all (Qaa 12) = true := by decide +kernel
def Qid : ((n735_Y32.drop 29).take 1).all (Qaa 12) = true := by decide +kernel
def Qic : ((n735_Y32.drop 30).take 1).all (Qaa 12) = true := by decide +kernel
def Qib : ((n735_Y32.drop 31).take 1).all (Qaa 12) = true := by decide +kernel
def Qia : (n735_Y32.drop 32).all (Qaa 12) = true := by decide +kernel
def Qil : ((n735_Y1.drop 9).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y32 (Qaa 12) 2 Qik (Qab n735_Y32 (Qaa 12) 2 6 Qij (Qab n735_Y32 (Qaa 12) 8 4 Qii (Qab n735_Y32 (Qaa 12) 12 2 Qih (Qab n735_Y32 (Qaa 12) 14 6 Qig (Qab n735_Y32 (Qaa 12) 20 5 Qif (Qab n735_Y32 (Qaa 12) 25 4 Qie (Qab n735_Y32 (Qaa 12) 29 1 Qid (Qab n735_Y32 (Qaa 12) 30 1 Qic (Qab n735_Y32 (Qaa 12) 31 1 Qib Qia))))))))))
abbrev n735_Y44 : List St := ((n735_Y1.drop 10).take 1).flatMap (QaZ 12)
def Qh8 : (n735_Y44.take 3).all (Qaa 12) = true := by decide +kernel
def Qh7 : ((n735_Y44.drop 3).take 3).all (Qaa 12) = true := by decide +kernel
def Qh6 : ((n735_Y44.drop 6).take 7).all (Qaa 12) = true := by decide +kernel
def Qh5 : ((n735_Y44.drop 13).take 1).all (Qaa 12) = true := by decide +kernel
def Qh4 : ((n735_Y44.drop 14).take 4).all (Qaa 12) = true := by decide +kernel
def Qh3 : (n735_Y44.drop 18).all (Qaa 12) = true := by decide +kernel
def Qh9 : ((n735_Y1.drop 10).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y44 (Qaa 12) 3 Qh8 (Qab n735_Y44 (Qaa 12) 3 3 Qh7 (Qab n735_Y44 (Qaa 12) 6 7 Qh6 (Qab n735_Y44 (Qaa 12) 13 1 Qh5 (Qab n735_Y44 (Qaa 12) 14 4 Qh4 Qh3)))))
abbrev n735_Y51 : List St := ((n735_Y1.drop 11).take 1).flatMap (QaZ 12)
def Qh1 : (n735_Y51.take 17).all (Qaa 12) = true := by decide +kernel
def Qh0 : (n735_Y51.drop 17).all (Qaa 12) = true := by decide +kernel
def Qh2 : ((n735_Y1.drop 11).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y51 (Qaa 12) 17 Qh1 Qh0)
abbrev n735_Y54 : List St := ((n735_Y1.drop 12).take 1).flatMap (QaZ 12)
def QhY : (n735_Y54.take 4).all (Qaa 12) = true := by decide +kernel
def QhX : ((n735_Y54.drop 4).take 3).all (Qaa 12) = true := by decide +kernel
def QhW : ((n735_Y54.drop 7).take 5).all (Qaa 12) = true := by decide +kernel
def QhV : ((n735_Y54.drop 12).take 5).all (Qaa 12) = true := by decide +kernel
def QhU : ((n735_Y54.drop 17).take 1).all (Qaa 12) = true := by decide +kernel
def QhT : (n735_Y54.drop 18).all (Qaa 12) = true := by decide +kernel
def QhZ : ((n735_Y1.drop 12).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y54 (Qaa 12) 4 QhY (Qab n735_Y54 (Qaa 12) 4 3 QhX (Qab n735_Y54 (Qaa 12) 7 5 QhW (Qab n735_Y54 (Qaa 12) 12 5 QhV (Qab n735_Y54 (Qaa 12) 17 1 QhU QhT)))))
def QhS : ((n735_Y1.drop 13).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y62 : List St := ((n735_Y1.drop 14).take 1).flatMap (QaZ 12)
def QhQ : (n735_Y62.take 16).all (Qaa 12) = true := by decide +kernel
def QhP : ((n735_Y62.drop 16).take 4).all (Qaa 12) = true := by decide +kernel
def QhO : (n735_Y62.drop 20).all (Qaa 12) = true := by decide +kernel
def QhR : ((n735_Y1.drop 14).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y62 (Qaa 12) 16 QhQ (Qab n735_Y62 (Qaa 12) 16 4 QhP QhO))
def QhN : ((n735_Y1.drop 15).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y67 : List St := ((n735_Y1.drop 16).take 1).flatMap (QaZ 12)
def QhL : (n735_Y67.take 16).all (Qaa 12) = true := by decide +kernel
def QhK : ((n735_Y67.drop 16).take 9).all (Qaa 12) = true := by decide +kernel
def QhJ : (n735_Y67.drop 25).all (Qaa 12) = true := by decide +kernel
def QhM : ((n735_Y1.drop 16).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y67 (Qaa 12) 16 QhL (Qab n735_Y67 (Qaa 12) 16 9 QhK QhJ))
abbrev n735_Y71 : List St := ((n735_Y1.drop 17).take 1).flatMap (QaZ 12)
def QhH : (n735_Y71.take 17).all (Qaa 12) = true := by decide +kernel
def QhG : (n735_Y71.drop 17).all (Qaa 12) = true := by decide +kernel
def QhI : ((n735_Y1.drop 17).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y71 (Qaa 12) 17 QhH QhG)
def QhF : ((n735_Y1.drop 18).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y75 : List St := ((n735_Y1.drop 19).take 1).flatMap (QaZ 12)
def QhD : (n735_Y75.take 6).all (Qaa 12) = true := by decide +kernel
def QhC : ((n735_Y75.drop 6).take 6).all (Qaa 12) = true := by decide +kernel
def QhB : ((n735_Y75.drop 12).take 3).all (Qaa 12) = true := by decide +kernel
def QhA : ((n735_Y75.drop 15).take 2).all (Qaa 12) = true := by decide +kernel
def Qhz : ((n735_Y75.drop 17).take 4).all (Qaa 12) = true := by decide +kernel
def Qhy : ((n735_Y75.drop 21).take 1).all (Qaa 12) = true := by decide +kernel
def Qhx : ((n735_Y75.drop 22).take 4).all (Qaa 12) = true := by decide +kernel
def Qhw : (n735_Y75.drop 26).all (Qaa 12) = true := by decide +kernel
def QhE : ((n735_Y1.drop 19).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y75 (Qaa 12) 6 QhD (Qab n735_Y75 (Qaa 12) 6 6 QhC (Qab n735_Y75 (Qaa 12) 12 3 QhB (Qab n735_Y75 (Qaa 12) 15 2 QhA (Qab n735_Y75 (Qaa 12) 17 4 Qhz (Qab n735_Y75 (Qaa 12) 21 1 Qhy (Qab n735_Y75 (Qaa 12) 22 4 Qhx Qhw)))))))
abbrev n735_Y84 : List St := ((n735_Y1.drop 20).take 1).flatMap (QaZ 12)
def Qhu : (n735_Y84.take 7).all (Qaa 12) = true := by decide +kernel
def Qht : ((n735_Y84.drop 7).take 8).all (Qaa 12) = true := by decide +kernel
def Qhs : ((n735_Y84.drop 15).take 4).all (Qaa 12) = true := by decide +kernel
def Qhr : ((n735_Y84.drop 19).take 5).all (Qaa 12) = true := by decide +kernel
def Qhq : (n735_Y84.drop 24).all (Qaa 12) = true := by decide +kernel
def Qhv : ((n735_Y1.drop 20).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y84 (Qaa 12) 7 Qhu (Qab n735_Y84 (Qaa 12) 7 8 Qht (Qab n735_Y84 (Qaa 12) 15 4 Qhs (Qab n735_Y84 (Qaa 12) 19 5 Qhr Qhq))))
def Qhp : ((n735_Y1.drop 21).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y91 : List St := ((n735_Y1.drop 22).take 1).flatMap (QaZ 12)
def Qhn : (n735_Y91.take 5).all (Qaa 12) = true := by decide +kernel
def Qhm : ((n735_Y91.drop 5).take 4).all (Qaa 12) = true := by decide +kernel
def Qhl : (n735_Y91.drop 9).all (Qaa 12) = true := by decide +kernel
def Qho : ((n735_Y1.drop 22).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y91 (Qaa 12) 5 Qhn (Qab n735_Y91 (Qaa 12) 5 4 Qhm Qhl))
def Qhk : ((n735_Y1.drop 23).take 1).all (Qaa 13) = true := by decide +kernel
def Qhj : ((n735_Y1.drop 24).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y97 : List St := ((n735_Y1.drop 25).take 1).flatMap (QaZ 12)
def Qhh : (n735_Y97.take 8).all (Qaa 12) = true := by decide +kernel
def Qhg : ((n735_Y97.drop 8).take 3).all (Qaa 12) = true := by decide +kernel
def QgL : (n735_Y97.drop 11).all (Qaa 12) = true := by decide +kernel
def Qhi : ((n735_Y1.drop 25).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y97 (Qaa 12) 8 Qhh (Qab n735_Y97 (Qaa 12) 8 3 Qhg QgL))
def QgK : ((n735_Y1.drop 26).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y102 : List St := ((n735_Y1.drop 27).take 1).flatMap (QaZ 12)
def QgI : (n735_Y102.take 10).all (Qaa 12) = true := by decide +kernel
def QgH : ((n735_Y102.drop 10).take 1).all (Qaa 12) = true := by decide +kernel
def QgG : (n735_Y102.drop 11).all (Qaa 12) = true := by decide +kernel
def QgJ : ((n735_Y1.drop 27).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y102 (Qaa 12) 10 QgI (Qab n735_Y102 (Qaa 12) 10 1 QgH QgG))
def QgF : ((n735_Y1.drop 28).take 1).all (Qaa 13) = true := by decide +kernel
def QgE : ((n735_Y1.drop 29).take 1).all (Qaa 13) = true := by decide +kernel
def QgD : ((n735_Y1.drop 30).take 3).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y109 : List St := ((n735_Y1.drop 33).take 1).flatMap (QaZ 12)
def QgB : (n735_Y109.take 10).all (Qaa 12) = true := by decide +kernel
def QgA : ((n735_Y109.drop 10).take 13).all (Qaa 12) = true := by decide +kernel
def Qgz : ((n735_Y109.drop 23).take 1).all (Qaa 12) = true := by decide +kernel
def Qgy : ((n735_Y109.drop 24).take 5).all (Qaa 12) = true := by decide +kernel
def Qgx : (n735_Y109.drop 29).all (Qaa 12) = true := by decide +kernel
def QgC : ((n735_Y1.drop 33).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y109 (Qaa 12) 10 QgB (Qab n735_Y109 (Qaa 12) 10 13 QgA (Qab n735_Y109 (Qaa 12) 23 1 Qgz (Qab n735_Y109 (Qaa 12) 24 5 Qgy Qgx))))
abbrev n735_Y115 : List St := ((n735_Y1.drop 34).take 1).flatMap (QaZ 12)
def Qgv : (n735_Y115.take 4).all (Qaa 12) = true := by decide +kernel
def Qgu : ((n735_Y115.drop 4).take 5).all (Qaa 12) = true := by decide +kernel
def Qgt : ((n735_Y115.drop 9).take 1).all (Qaa 12) = true := by decide +kernel
def Qgs : ((n735_Y115.drop 10).take 4).all (Qaa 12) = true := by decide +kernel
def Qgr : ((n735_Y115.drop 14).take 1).all (Qaa 12) = true := by decide +kernel
def Qgq : ((n735_Y115.drop 15).take 1).all (Qaa 12) = true := by decide +kernel
def Qgp : ((n735_Y115.drop 16).take 2).all (Qaa 12) = true := by decide +kernel
def Qgo : (n735_Y115.drop 18).all (Qaa 12) = true := by decide +kernel
def Qgw : ((n735_Y1.drop 34).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y115 (Qaa 12) 4 Qgv (Qab n735_Y115 (Qaa 12) 4 5 Qgu (Qab n735_Y115 (Qaa 12) 9 1 Qgt (Qab n735_Y115 (Qaa 12) 10 4 Qgs (Qab n735_Y115 (Qaa 12) 14 1 Qgr (Qab n735_Y115 (Qaa 12) 15 1 Qgq (Qab n735_Y115 (Qaa 12) 16 2 Qgp Qgo)))))))
abbrev n735_Y124 : List St := ((n735_Y1.drop 35).take 1).flatMap (QaZ 12)
def Qgm : (n735_Y124.take 10).all (Qaa 12) = true := by decide +kernel
def Qgl : ((n735_Y124.drop 10).take 7).all (Qaa 12) = true := by decide +kernel
def Qgk : (n735_Y124.drop 17).all (Qaa 12) = true := by decide +kernel
def Qgn : ((n735_Y1.drop 35).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y124 (Qaa 12) 10 Qgm (Qab n735_Y124 (Qaa 12) 10 7 Qgl Qgk))
abbrev n735_Y128 : List St := ((n735_Y1.drop 36).take 1).flatMap (QaZ 12)
def Qgi : (n735_Y128.take 9).all (Qaa 12) = true := by decide +kernel
def Qgh : ((n735_Y128.drop 9).take 7).all (Qaa 12) = true := by decide +kernel
def Qgg : (n735_Y128.drop 16).all (Qaa 12) = true := by decide +kernel
def Qgj : ((n735_Y1.drop 36).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y128 (Qaa 12) 9 Qgi (Qab n735_Y128 (Qaa 12) 9 7 Qgh Qgg))
def Qgf : ((n735_Y1.drop 37).take 2).all (Qaa 13) = true := by decide +kernel
def Qge : ((n735_Y1.drop 39).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y134 : List St := ((n735_Y1.drop 40).take 1).flatMap (QaZ 12)
def Qgc : (n735_Y134.take 3).all (Qaa 12) = true := by decide +kernel
def Qgb : ((n735_Y134.drop 3).take 3).all (Qaa 12) = true := by decide +kernel
def Qga : ((n735_Y134.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def Qf9 : ((n735_Y134.drop 7).take 4).all (Qaa 12) = true := by decide +kernel
def Qf8 : ((n735_Y134.drop 11).take 5).all (Qaa 12) = true := by decide +kernel
def Qf7 : ((n735_Y134.drop 16).take 15).all (Qaa 12) = true := by decide +kernel
def Qf6 : (n735_Y134.drop 31).all (Qaa 12) = true := by decide +kernel
def Qgd : ((n735_Y1.drop 40).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y134 (Qaa 12) 3 Qgc (Qab n735_Y134 (Qaa 12) 3 3 Qgb (Qab n735_Y134 (Qaa 12) 6 1 Qga (Qab n735_Y134 (Qaa 12) 7 4 Qf9 (Qab n735_Y134 (Qaa 12) 11 5 Qf8 (Qab n735_Y134 (Qaa 12) 16 15 Qf7 Qf6))))))
abbrev n735_Y142 : List St := ((n735_Y1.drop 41).take 1).flatMap (QaZ 12)
def Qf4 : (n735_Y142.take 9).all (Qaa 12) = true := by decide +kernel
def Qf3 : ((n735_Y142.drop 9).take 3).all (Qaa 12) = true := by decide +kernel
def Qf2 : ((n735_Y142.drop 12).take 1).all (Qaa 12) = true := by decide +kernel
def Qf1 : (n735_Y142.drop 13).all (Qaa 12) = true := by decide +kernel
def Qf5 : ((n735_Y1.drop 41).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y142 (Qaa 12) 9 Qf4 (Qab n735_Y142 (Qaa 12) 9 3 Qf3 (Qab n735_Y142 (Qaa 12) 12 1 Qf2 Qf1)))
abbrev n735_Y147 : List St := ((n735_Y1.drop 42).take 1).flatMap (QaZ 12)
def QfZ : (n735_Y147.take 17).all (Qaa 12) = true := by decide +kernel
def QfY : ((n735_Y147.drop 17).take 5).all (Qaa 12) = true := by decide +kernel
def QfX : (n735_Y147.drop 22).all (Qaa 12) = true := by decide +kernel
def Qf0 : ((n735_Y1.drop 42).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y147 (Qaa 12) 17 QfZ (Qab n735_Y147 (Qaa 12) 17 5 QfY QfX))
def QfW : ((n735_Y1.drop 43).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y152 : List St := ((n735_Y1.drop 44).take 1).flatMap (QaZ 12)
def QfU : (n735_Y152.take 11).all (Qaa 12) = true := by decide +kernel
def QfT : ((n735_Y152.drop 11).take 4).all (Qaa 12) = true := by decide +kernel
def QfS : (n735_Y152.drop 15).all (Qaa 12) = true := by decide +kernel
def QfV : ((n735_Y1.drop 44).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y152 (Qaa 12) 11 QfU (Qab n735_Y152 (Qaa 12) 11 4 QfT QfS))
abbrev n735_Y156 : List St := ((n735_Y1.drop 45).take 1).flatMap (QaZ 12)
def QfQ : (n735_Y156.take 14).all (Qaa 12) = true := by decide +kernel
def QfP : ((n735_Y156.drop 14).take 3).all (Qaa 12) = true := by decide +kernel
def QfO : (n735_Y156.drop 17).all (Qaa 12) = true := by decide +kernel
def QfR : ((n735_Y1.drop 45).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y156 (Qaa 12) 14 QfQ (Qab n735_Y156 (Qaa 12) 14 3 QfP QfO))
def QfN : ((n735_Y1.drop 46).take 1).all (Qaa 13) = true := by decide +kernel
def QfM : ((n735_Y1.drop 47).take 1).all (Qaa 13) = true := by decide +kernel
def QfL : ((n735_Y1.drop 48).take 1).all (Qaa 13) = true := by decide +kernel
def QfK : ((n735_Y1.drop 49).take 4).all (Qaa 13) = true := by decide +kernel
def QfJ : ((n735_Y1.drop 53).take 1).all (Qaa 13) = true := by decide +kernel
abbrev n735_Y165 : List St := ((n735_Y1.drop 54).take 1).flatMap (QaZ 12)
def QfH : (n735_Y165.take 20).all (Qaa 12) = true := by decide +kernel
def QfG : (n735_Y165.drop 20).all (Qaa 12) = true := by decide +kernel
def QfI : ((n735_Y1.drop 54).take 1).all (Qaa 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n735_Y165 (Qaa 12) 20 QfH QfG)
def QfF : ((n735_Y1.drop 55).take 1).all (Qaa 13) = true := by decide +kernel
def QfE : ((n735_Y1.drop 56).take 2).all (Qaa 13) = true := by decide +kernel
def QfD : (n735_Y1.drop 58).all (Qaa 13) = true := by decide +kernel
def QjI : (QgM).all (Qaa 14) = true := Qac _ _ _ _ _ 11 _ (by decide +kernel) (Qag n735_Y1 (Qaa 13) 1 QjH (Qab n735_Y1 (Qaa 13) 1 1 QiH (Qab n735_Y1 (Qaa 13) 2 1 QiC (Qab n735_Y1 (Qaa 13) 3 1 Qiy (Qab n735_Y1 (Qaa 13) 4 1 Qiu (Qab n735_Y1 (Qaa 13) 5 1 Qit (Qab n735_Y1 (Qaa 13) 6 1 Qis (Qab n735_Y1 (Qaa 13) 7 1 Qir (Qab n735_Y1 (Qaa 13) 8 1 Qiq (Qab n735_Y1 (Qaa 13) 9 1 Qil (Qab n735_Y1 (Qaa 13) 10 1 Qh9 (Qab n735_Y1 (Qaa 13) 11 1 Qh2 (Qab n735_Y1 (Qaa 13) 12 1 QhZ (Qab n735_Y1 (Qaa 13) 13 1 QhS (Qab n735_Y1 (Qaa 13) 14 1 QhR (Qab n735_Y1 (Qaa 13) 15 1 QhN (Qab n735_Y1 (Qaa 13) 16 1 QhM (Qab n735_Y1 (Qaa 13) 17 1 QhI (Qab n735_Y1 (Qaa 13) 18 1 QhF (Qab n735_Y1 (Qaa 13) 19 1 QhE (Qab n735_Y1 (Qaa 13) 20 1 Qhv (Qab n735_Y1 (Qaa 13) 21 1 Qhp (Qab n735_Y1 (Qaa 13) 22 1 Qho (Qab n735_Y1 (Qaa 13) 23 1 Qhk (Qab n735_Y1 (Qaa 13) 24 1 Qhj (Qab n735_Y1 (Qaa 13) 25 1 Qhi (Qab n735_Y1 (Qaa 13) 26 1 QgK (Qab n735_Y1 (Qaa 13) 27 1 QgJ (Qab n735_Y1 (Qaa 13) 28 1 QgF (Qab n735_Y1 (Qaa 13) 29 1 QgE (Qab n735_Y1 (Qaa 13) 30 3 QgD (Qab n735_Y1 (Qaa 13) 33 1 QgC (Qab n735_Y1 (Qaa 13) 34 1 Qgw (Qab n735_Y1 (Qaa 13) 35 1 Qgn (Qab n735_Y1 (Qaa 13) 36 1 Qgj (Qab n735_Y1 (Qaa 13) 37 2 Qgf (Qab n735_Y1 (Qaa 13) 39 1 Qge (Qab n735_Y1 (Qaa 13) 40 1 Qgd (Qab n735_Y1 (Qaa 13) 41 1 Qf5 (Qab n735_Y1 (Qaa 13) 42 1 Qf0 (Qab n735_Y1 (Qaa 13) 43 1 QfW (Qab n735_Y1 (Qaa 13) 44 1 QfV (Qab n735_Y1 (Qaa 13) 45 1 QfR (Qab n735_Y1 (Qaa 13) 46 1 QfN (Qab n735_Y1 (Qaa 13) 47 1 QfM (Qab n735_Y1 (Qaa 13) 48 1 QfL (Qab n735_Y1 (Qaa 13) 49 4 QfK (Qab n735_Y1 (Qaa 13) 53 1 QfJ (Qab n735_Y1 (Qaa 13) 54 1 QfI (Qab n735_Y1 (Qaa 13) 55 1 QfF (Qab n735_Y1 (Qaa 13) 56 2 QfE QfD)))))))))))))))))))))))))))))))))))))))))))))))))))
def QjJ : (Qjm).all (Qaa 14) = true := QcY Qkw QjI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qkx : Qa9 68719476735 17816494766 50902981969 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 0x8618e28a49249249249249249249249249249249238e3924 14 [(732871360,10),(62292471424,10),(1005567680,11),(62292471482,11),(63265549952,11),(528222175,10),(528347167,10),(937168375,10),(1005326075,10),(1005563963,10),(1040445374,10),(16361718735,10),(25087968727,10),(31632656221,10),(32723437470,10),(32723558430,10),(33294125023,10),(33814218688,10),(46892497643,10),(46903593707,10),(55629843699,10),(55630052544,10),(59070443575,10),(59992965175,10),(59993190400,10),(62174531193,10),(62174764608,10),(33814343711,12),(59978776055,12),(66521915261,11),(68702961663,13),(68719472703,13)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qkv : E 68719476735 4095 14 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := Qbf Qkx (sm f204 (sm t179 (sm f221 (sm f230 (sm t551 (sm t552 (sm f254 (sm t553 (sm t554 (sm f263 (sm f272 (sm t555 (sm t556 (sm t557 (sm t558 (sm f284 (sm t559 (sm t560 (sm t561 (sm f274 (sm t562 (sm f277 (sm t563 (sm f258 (sm t564 (sm t565 (sm t566 (sm f180 (sm f102 (sm f244 (sm f132 (sm f192 ee)))))))))))))))))))))))))))))))) (Qb0 QjJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f735 : X 68719476735 4095 14 := fin (sp 34905131040 f734 (sp 17452565520 f709 (sp 8726282760 f704 (sp 4363141380 f690 (sp 2181570690 f667 (sp 1090785345 f648 (sp 67645734912 f646 (sp 1056964608 f635 (sp 16515072 f584 (sp 258048 f530 (sp 4032 f494 (sp 63 f426 Qkv))))))))))))
lemma main_refute : QeP CELL_FULL 14 := Qdg (QbQ (by decide +kernel) f735)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, QeY g) (hs : C.size ≤ 14)
    (jq : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (17816494766 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have ax : ∀ i, Qau CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp Qjd i (List.mem_range.mpr h)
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
    · exact Or.inl (Qfs QgX (Nat.le_of_not_lt h))
  have jr : beh (Qdw C.gates X_FULL) C.output = Qaf := by
    rw [← Qje, beh, Qfj, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact jq p.1 p.2
  have hb := Qdb (Qfv C.gates hF QbY.1 QbY.2.1 12 X_FULL (avM CELL_FULL) QgX QkT ax C.output jr) hs
  rw [← QbY.2.2] at hb
  exact main_refute hb
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.or, [3, 11]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.and, [2, 12]⟩,
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [8, 14]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.or, [16, 17]⟩,
      ⟨GateOp.and, [13, 18]⟩,
      ⟨GateOp.or, [15, 20]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.not, [23]⟩,
      ⟨GateOp.and, [15, 19]⟩,
      ⟨GateOp.or, [24, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125477__k15_aux
theorem PEqualNP.Outside.V_meta_125477__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17816494766 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17816494766 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125477__k15_aux.wit, PEqualNP.Outside.V_meta_125477__k15_aux.legal, PEqualNP.Outside.V_meta_125477__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125477__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
