import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125300__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (az : α)
def QbL : ℕ → Finset α → Prop
 | 0, av => az ∈ av
 | k + 1, av => QbL k av ∨
   (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, QbL k (insert z av)) ∨
   (∃ a ∈ av, ∃ z ∈ uop a, QbL k (insert z av))
def QaX : ℕ → Finset α → Finset α → Prop
 | 0, av0, av => av ⊆ av0
 | u + 1, av0, av => QaX u av0 av ∨
   (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, QaX u (insert z av0) av) ∨
   (∃ a ∈ av0, ∃ z ∈ uop a, QaX u (insert z av0) av)
def Qjn (A : Finset α) (z : α) : Prop :=
 (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def Qbo (s : Finset α) (z : α) (s' : Finset α) : Prop :=
 ∃ A ag : Finset α, Qjn bop uop A z ∧ z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def Qam : List α → Finset α → Prop
 | [], s => s = {az}
 | z :: zs, s => ∃ s', Qbo bop uop s z s' ∧ Qam zs s'
variable {bop uop az}
theorem Qdg {k n : ℕ} {av : Finset α} (h : QbL bop uop az k av) (bv : k ≤ n) :
  QbL bop uop az n av := by
 induction bv with
 | refl => exact h
 | step _ ih => exact Or.inl ih
theorem Qbr {k : ℕ} {av1 av2 : Finset α} (h : QbL bop uop az k av1) (a7 : av1 ⊆ av2) :
  QbL bop uop az k av2 := by
 induction k generalizing av1 av2 with
 | zero => exact a7 h
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip a7)
  ·exact Or.inr (Or.inl ⟨a, a7 ha, b, a7 hb, aT, z, hz, ih tail (Finset.insert_subset_insert z a7)⟩)
  ·exact Or.inr (Or.inr ⟨a, a7 ha, z, hz, ih tail (Finset.insert_subset_insert z a7)⟩)
theorem Qbk {u : ℕ} {av0 av1 av2 : Finset α}
  (h : QaX bop uop u av0 av1) (a7 : av2 ⊆ av1) : QaX bop uop u av0 av2 := by
 induction u generalizing av0 with
 | zero => exact a7.trans h
 | succ u ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem QcT {u m : ℕ} {av0 av : Finset α}
  (hr : QaX bop uop u av0 av) (hb : QbL bop uop az m av) :
  QbL bop uop az (u + m) av0 := by
 induction u generalizing av0 with
 | zero => simpa using Qbr hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a, ha, b, hb', aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb', aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem Qb6 {u : ℕ} {av0 av : Finset α} (h : QaX bop uop u av0 av) :
  QaX bop uop (u + 1) av0 av := Or.inl h
theorem Qch {u : ℕ} {av0 av : Finset α} (h : QaX bop uop u av0 av)
  {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (aT : a ≠ b) (hz : z ∈ bop a b) :
  QaX bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a, h ha, b, h hb, aT, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qcg {u : ℕ} {av0 av : Finset α} (h : QaX bop uop u av0 av)
  {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
  QaX bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qdq {u : ℕ} {av0 s s' : Finset α} {z : α}
  (hr : QaX bop uop u av0 s) (hs : Qbo bop uop s z s') :
  QaX bop uop (u + 1) av0 s' := by
 rcases hs with ⟨A, ag, bA, _, cx, rfl⟩
 have a7 : ag ⊆ s := cx ▸ Finset.subset_union_right
 rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbk (Qch hr ha hb aT hz) (Finset.insert_subset_insert z a7)
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbk (Qcg hr ha hz) (Finset.insert_subset_insert z a7)
theorem QcE {k : ℕ} {av : Finset α} (h : QbL bop uop az k av) :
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
theorem QbU {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) :
  QbL bop uop az zs.length s := by
 induction zs generalizing s with
 | nil => change s = {az} at h; rw [h]; exact Finset.mem_singleton_self az
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, cx, rfl⟩, bC⟩
  have hb := ih bC
  have a7 : insert z ag ⊆ insert z s := Finset.insert_subset_insert z (cx ▸ Finset.subset_union_right)
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·exact Or.inr (Or.inl ⟨a, cx ▸ Finset.mem_union_left _ (by simp),
    b, cx ▸ Finset.mem_union_left _ (by simp), aT, z, hz, Qbr hb a7⟩)
  ·exact Or.inr (Or.inr ⟨a, cx ▸ Finset.mem_union_left _ (by simp), z, hz, Qbr hb a7⟩)
theorem QaB {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) :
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
theorem QcI (D : α → Prop) (hd : D az)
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
theorem Qbs (D : α → Prop) (hd : D az)
  (fl : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) (hc : s.card = zs.length + 1) :
  ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {az} at h; exact ⟨az, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, aU, rfl, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (Finset.mem_union_right _ hm)
  have ht := QaB bC; rw [Finset.card_insert_of_notMem bN] at ht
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
def QcJ (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
 ∃ A ag : Finset ℕ, Qjn bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
  z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def Qb0 : ℕ → List ℕ → Finset ℕ → Prop
 | _, [], s => s = {az}
 | ls, z :: zs, s => ∃ s', QcJ bop uop ls s z s' ∧ Qb0 z zs s'
variable {bop uop az}
theorem QaG {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : Qb0 bop uop az ls zs s) :
  Qam bop uop az zs s := by
 induction zs generalizing ls s with
 | nil => exact h
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bA, _, hz, hs, bP⟩, bC⟩
  exact ⟨s', ⟨A, ag, bA, hz, hs, bP⟩, ih bC⟩
lemma Qdz {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
  (h1 : Qbo bop uop s0 z1 s1) (h2 : Qbo bop uop s1 z2 s2)
  (fo : ¬ QcJ bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0, Qbo bop uop s' z1 s2) ∨
  (z2 < z1 ∧ ∃ sm, Qbo bop uop s0 z2 sm ∧ Qbo bop uop sm z1 s2) := by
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
def Qdd : List ℕ → List ℕ → Prop
 | [], [] => False
 | a :: xs, b :: ys => a < b ∨ (a = b ∧ Qdd xs ys)
 | _, _ => False
lemma QcK (pfx : List ℕ) {xs ys : List ℕ} (h : Qdd xs ys) :
  Qdd (pfx ++ xs) (pfx ++ ys) := by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma Qd8 : ∀ (t : ℕ) (P : List ℕ → Prop),
  (∃ xs, xs.length = t ∧ P xs) →
  ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ Qdd ys xs := by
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
 | z :: zs, s0, s => ∃ sm, Qbo bop uop s0 z sm ∧ QaD bop uop zs sm s
lemma Qc4 {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : QaD bop uop q s1 s2) :
  QaD bop uop (p ++ q) s0 s2 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bB⟩
  exact ⟨sm, hs, ih bB⟩
lemma Qdy {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : Qbo bop uop s1 z s2) :
  QaD bop uop (p ++ [z]) s0 s2 :=
 Qc4 h1 ⟨s2, h2, rfl⟩
lemma Qcb {p q : List ℕ} {s0 s1 : Finset ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : Qam bop uop az q s1) :
  Qam bop uop az (p ++ q) s0 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bB⟩
  exact ⟨sm, hs, ih bB⟩
lemma QcP {p : List ℕ} {av0 s0 s : Finset ℕ}
  (a7 : s0 ⊆ av0) (h : QaD bop uop p s0 s) :
  QaX bop uop p.length av0 s := by
 have h0 : QaX bop uop 0 av0 s0 := a7
 have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
   QaX bop uop u av0 s1 → QaD bop uop p s1 s2 → QaX bop uop (u + p.length) av0 s2 := by
  intro p; induction p with
  | nil => intro u s1 s2 hr aZ; subst aZ; simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm, i4, bB⟩
   have hr' := Qdq hr i4
   have res := ih (u + 1) sm s2 hr' bB
   simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Qc5 {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
  (bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qam bop uop az zs s)
  (d9 : ∀ ys, ys.length = t → (∃ s' ⊆ av0, Qam bop uop az ys s') → ¬ Qdd ys full_zs) :
  ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
   pfx ++ sfx = full_zs →
   full_zs.length = t →
   QaD bop uop pfx s0 s →
   Qam bop uop az sfx s →
   Qb0 bop uop az (pfx.getLastD 0) sfx s := by
 intro sfx; induction sfx with
 | nil => intro pfx s _ _ _ bB; exact bB
 | cons z2 sfx ih =>
  intro pfx s bI aI cL bB
  rcases bB with ⟨s_next, fw, cM⟩
  have g7 : QcJ bop uop (pfx.getLastD 0) s z2 s_next := by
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
    have cN : ∃ s_prev, QaD bop uop prev_rev.reverse s0 s_prev ∧ Qbo bop uop s_prev z1 s := by
     rw [hp] at cL
     have go : ∀ L s_cur, QaD bop uop (L ++ [z1]) s_cur s →
       ∃ s_prev, QaD bop uop L s_cur s_prev ∧ Qbo bop uop s_prev z1 s := by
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
       change ∃ sm, Qbo bop uop s_cur u sm ∧ QaD bop uop (us ++ [z1]) sm s at hr
       rcases hr with ⟨sm, hsu, g9⟩
       obtain ⟨s_prev, gA, fx⟩ := ihp sm g9
       exact ⟨s_prev, ⟨sm, hsu, gA⟩, fx⟩
     exact go prev_rev.reverse s0 cL
    obtain ⟨s_prev, dg, fx⟩ := cN
    rcases Qdz fx fw fo with ⟨s', fy, dr⟩ | ⟨hlt, sm, gB, gC⟩
    ·have bw : QaX bop uop prev_rev.reverse.length av0 s' :=
      Qbk (QcP hs0 dg) fy
     have ds : Qam bop uop az (z1 :: sfx) s' := ⟨s_next, dr, cM⟩
     have gD : QbL bop uop az (1 + sfx.length) s' := by
      simpa [Nat.add_comm] using QbU ds
     have cO : QbL bop uop az (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
      QcT bw gD
     obtain ⟨zs', ij, s_w, i5, gE⟩ := QcE cO
     have gF : zs'.length < t := by
      rw [← bI, hp] at aI; simp only [List.length_append, List.length_cons, List.length_nil] at aI; omega
     exact bZ zs' gF s_w i5 gE
    ·let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
     have fz : Qam bop uop az ys s0 :=
      Qcb dg ⟨sm, gB, ⟨s_next, gC, cM⟩⟩
     have e8 : ys.length = t := by
      rw [← bI, hp] at aI; simp only [ys, List.length_append, List.length_cons, List.length_nil] at aI ⊢; omega
     have fv : Qdd ys full_zs := by
      have aZ : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← bI, hp]; simp
      rw [aZ]; exact QcK prev_rev.reverse (Or.inl hlt)
     exact d9 ys e8 ⟨s0, hs0, fz⟩ fv
  have e9 : QaD bop uop (pfx ++ [z2]) s0 s_next := Qdy cL fw
  have bQ : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using bI
  have fA : (pfx ++ [z2]).getLastD 0 = z2 := by simp
  have b7 := ih (pfx ++ [z2]) s_next bQ aI e9 cM
  rw [fA] at b7
  exact ⟨s_next, g7, b7⟩
theorem Qd7 {k : ℕ} {av0 : Finset ℕ} (h : QbL bop uop az k av0) :
  ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, Qb0 bop uop az 0 zs s := by
 classical
 obtain ⟨zs0, i6, s0, hs0, gG⟩ := QcE h
 have gw : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qam bop uop az zs s :=
  ⟨zs0.length, zs0, rfl, s0, hs0, gG⟩
 let t := Nat.find gw
 have gH : t ≤ k := le_trans (Nat.find_min' gw ⟨zs0, rfl, s0, hs0, gG⟩) i6
 have eA : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qam bop uop az zs s := Nat.find_spec gw
 have bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qam bop uop az zs s := by
  intro zs hlt s hs bB
  exact Nat.find_min gw hlt ⟨zs, rfl, s, hs, bB⟩
 obtain ⟨zs, dh, ⟨s, hs, bB⟩, dA⟩ :=
  Qd8 t (fun xs => ∃ s ⊆ av0, Qam bop uop az xs s) eA
 refine ⟨zs, dh ▸ gH, s, hs, ?_⟩
 have aO := Qc5 hs bZ dA zs [] s rfl dh rfl bB
 simpa using aO
end Por
section Lists
theorem Qag {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
  (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
 rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem Qaa {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
  (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
  (L.drop s).all f = true := by
 have ik : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s), List.all_append, h1, ik]; rfl
theorem Qjm {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem Qgm {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem Qbd {α : Type} {f : α → ℕ} {az : ℕ} {ws : List α}
  (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {az}) :
  ∃ a, ws = [a] ∧ f a = az := by
 have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
  cases ws with
  | nil => exact ⟨w, rfl, by simpa using hs⟩
  | cons => simp at hc
lemma QeB {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (aT : a ≠ b) :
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
lemma Qa9 (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma QaP (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma Qeb (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
  (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
 cases c <;> rfl
def Qae (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma Qcu (x l : ℕ) : Qae x l = (x / 64 ^ l) % 64 := by
 unfold Qae
 have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
 have dB : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, dB]
lemma Qaz (x : ℕ) : Qae x 0 = x % 64 := by rw [Qcu]; simp
lemma QaA (x l : ℕ) : Qae x (l + 1) = Qae (x / 64) l := by
 rw [Qcu, Qcu, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma Qa7 (x y l : ℕ) : Qae (x &&& y) l = Qae x l &&& Qae y l := by
 unfold Qae
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbQ (x y l : ℕ) : Qae (x ||| y) l = Qae x l ||| Qae y l := by
 unfold Qae
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbV : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
  have h0 : x % 64 + y % 64 < 64 := by simpa [Qaz] using gI 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qae (x / 64) l + Qae (y / 64) l < 64 := fun l hl => by
   simpa [QaA] using gI (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gx il di
  have dC : (x + y) / 64 = x / 64 + y / 64 := by omega
  have fB : (x + y) % 64 = x % 64 + y % 64 := by omega
  refine ⟨?_, fun l hl => ?_⟩
  ·have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
   omega
  ·cases l with
   | zero => rw [Qaz, Qaz, Qaz, fB]
   | succ l => rw [QaA, QaA, QaA, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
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
  have h0 : y % 64 ≤ x % 64 := by simpa [Qaz] using bv 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qae (y / 64) l ≤ Qae (x / 64) l := fun l hl => by
   simpa [QaA] using bv (l + 1) (Nat.succ_lt_succ hl)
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
     have hhd : b % 64 ≤ a % 64 := by simpa [Qaz] using h 0 (Nat.zero_lt_succ k)
     have bC := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [QaA] using h (l + 1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x / 64) (y / 64) gx il di) (Nat.not_le_of_gt hgt)
  have dC : (x - y) / 64 = x / 64 - y / 64 := by omega
  have fB : (x - y) % 64 = x % 64 - y % 64 := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
  cases l with
  | zero => rw [Qaz, Qaz, Qaz, fB]
  | succ l => rw [QaA, QaA, QaA, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
def Qao : ℕ → ℕ
 | 0 => 0
 | L + 1 => 32 + 64 * Qao L
def QaN (K : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (_, lb) :: ag => (32 + K - lb) + 64 * QaN K ag
lemma QaR : ∀ (L x : ℕ), x < 64 ^ L →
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
   | zero => rw [Qaz]; exact h0
   | succ l => rw [QaA]; exact bC l (Nat.lt_of_succ_lt_succ hl)
  ·intro h; exact ⟨by simpa [Qaz] using h 0 (Nat.zero_lt_succ L),
    fun l hl => by simpa [QaA] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma Qda (K : ℕ) (lanes : List (ℕ × ℕ))
  (hK : K ≤ 30) (jt : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
  QaN K lanes < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qae (QaN K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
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
   | zero => rw [Qaz]; simp only [List.getD_cons_zero]; omega
   | succ l =>
    rw [QaA]
    have dC : ((32 + K - p.2) + 64 * QaN K ag) / 64 = QaN K ag := by omega
    rw [dC]; simpa [List.getD_cons_succ] using c8 l (Nat.lt_of_succ_lt_succ hl)
lemma QaV {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Qex {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma QdU {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma Qez {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
  (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
  (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qdr {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma QdT {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma Qey {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u ||| x) ||| (v &&& y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma QeR {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u &&& x) ||| (v ||| y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qa8 {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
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
lemma QeP (M a b : ℕ) : bopM M a b = bopM M b a := by
 simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma Qax (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QaI (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QbE {M M' : ℕ} (a7 : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) a7
 simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma Qa6 {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) h
 simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma Qb5 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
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
    ·rw [ha1, Nat.or_comm, Qa6 (by rw [Nat.and_assoc, Nat.and_self])] at h1
     exact absurd rfl h1
    ·rcases hb with i9 | hb1 | hbm
     ·left; rw [i9, Nat.or_zero]; exact Or.inr (Or.inr ham)
     ·rw [hb1, Qa6 (by rw [Nat.and_assoc, Nat.and_self])] at h1
      exact absurd rfl h1
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma Qb4 {M M' : ℕ} (a7 : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
  (ha : Qaw M' av (a &&& M')) (hz : z ∈ uopM M a) :
  Qaw M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 rw [QbE a7]
 rcases ha with fu | ha1 | ham
 ·left; right; left; simp [fu]
 ·left; left; simp [ha1]
 ·by_cases h0 : M' ^^^ (a &&& M') = 0
  ·exact Or.inl (Or.inl h0)
  ·by_cases h1 : M' ^^^ (a &&& M') = M'
   ·exact Or.inl (Or.inr (Or.inl h1))
   ·exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def Qah (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma QaH (M' w : ℕ) : Qah M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
 unfold Qah; simp
theorem Qcp {M M' ac : ℕ} (a7 : M' &&& M = M')
  (dj : ac &&& M' ≠ 0) (dk : ac &&& M' ≠ M') :
  ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
   Qam (bopM M) (uopM M) ac zs s →
   (∀ w ∈ s, Qaw M' av (w &&& M')) →
   ∃ m, m + (s.filter (fun w => Qah M' w = true)).card ≤ zs.length ∧
    QbL (bopM M') (uopM M') (ac &&& M') m av := by
 intro zs; induction zs with
 | nil =>
  intro s av bB ax
  change s = {ac} at bB; subst bB
  have hnf : Qah M' ac = false := by
   cases h : Qah M' ac
   ·rfl
   ·rcases (QaH M' ac).mp h with h0 | h1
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
  have aQ : ∀ w ∈ ag, Qaw M' av (w &&& M') := fun w hw =>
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
    rw [QaH] at cS hfb ⊢
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    ·rw [Qax]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
    ·rw [QaI]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
   by_cases dD : Qah M' a = true ∨ Qah M' b = true ∨ Qah M' z = true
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
       ·rw [QaI, h1, Nat.or_comm, Qa6 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaH M' b).mp hfb with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaI, h0, Nat.or_zero]; exact ca
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ca
       ·rw [QaI, h1, Qa6 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaH M' z).mp hfz with h0 | h1
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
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
    rcases Qb5 av ca cQ hz with aS | ⟨a', ha', b', hb', dE, cH⟩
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
   have c9 : Qah M' z = Qah M' a := by
    rw [bJ, Bool.eq_iff_iff, QaH, QaH, QbE a7]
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
   ·have aS : Qaw M' av (z &&& M') := by
     rcases (QaH M' z).mp (c9 ▸ cS) with h0 | h1
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
   ·rcases Qb4 a7 av ca hz with aS | ⟨a', ha', cH⟩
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
theorem QcF (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma Qc1 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
  (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < l.length
 ·simp [h]
 ·simp [h]
lemma Qas (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (loOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].1 else false := by
 rw [loOf, QcF, Qc1]
lemma Qat (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (hiOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].2 else false := by
 rw [hiOf, QcF, Qc1]
lemma Qja (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a &&& b) = loOf ad a &&& loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qas, Qas, Qas]
 split_ifs <;> simp
lemma QkO (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a ||| b) = loOf ad a ||| loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qas, Qas, Qas]
 split_ifs <;> simp
lemma Qje (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a &&& b) = hiOf ad a &&& hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qat, Qat, Qat]
 split_ifs <;> simp
lemma QkP (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a ||| b) = hiOf ad a ||| hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qat, Qat, Qat]
 split_ifs <;> simp
lemma Qi9 {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.1 = true) (a : ℕ) :
  loOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ loOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qas, Qas]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
lemma Qjd {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.2 = true) (a : ℕ) :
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
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * 37) % h.length) 0
def QbY (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def QaO (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 QbY (QaF M ac ak) ++ QaF M ac ak
lemma Qgf (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
 | [], s, h => by simp [hdL] at h
 | x :: l, s, h => by
  simp only [hdL, List.length_cons] at h ⊢
  cases hx : hdP x
  ·rw [hx] at h; have := Qgf r l (s + 1) h; omega
  ·rw [hx] at h
   rcases List.mem_cons.mp h with rfl | h
   ·omega
   ·have := Qgf r l (s + 1) h; omega
lemma Qge {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
 unfold ixH at h
 split_ifs at h with hl
 ·simp at h
 ·obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  by_cases hb : t * 37 % (hdL P 0).length < (hdL P 0).length
  ·rw [List.getD_eq_getElem _ _ hb]
   have := Qgf _ P 0 (List.getElem_mem hb); omega
  ·rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma QeI (P : List (ℕ × ℕ)) : (QbY P).length = if P.length ≤ 64 then 0 else 64 := by
 unfold QbY ixH; split_ifs <;> simp
lemma Qgb {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ QbY P) : x ∈ P := by
 unfold QbY at h
 obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
 rw [List.getD_eq_getElem _ _ (Qge hr)]
 exact List.getElem_mem _
lemma QcC (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaF M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fE
 simp only [QaF, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at fE
 rcases fE with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
 exact ⟨hMp, htp, hMq, htq⟩
lemma Qeh (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaO M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fE
 rcases List.mem_append.mp fE with h | h
 ·exact QcC M ac ak pq (Qgb h)
 ·exact QcC M ac ak pq h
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
theorem QcA (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem Qa1 {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem QbI (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def Qc8 (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def QdL (ls a s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Qgx (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : Qc8 ls a b s = true := by
 unfold Qc8; simp only [brec]
 rcases h with rfl | h | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·subst h; simp [Nat.beq_eq]
 ·have iD : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
theorem QfG (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : QdL ls a s = true := by
 unfold QdL; simp only [brec]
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
theorem Qb8 (d : Bool) : Qau d [] = 0 := rfl
theorem Qa3 (d : Bool) (w : W) (ws : List W) : Qau d (w :: ws) = (wsep d w) ||| Qau d ws := rfl
theorem Qdi (d : Bool) (l1 l2 : List W) : Qau d (l1 ++ l2) = Qau d l1 ||| Qau d l2 := by
 induction l1 with
 | nil => simp [Qb8]
 | cons x xs ih => simp [Qa3, ih, Nat.or_assoc]
theorem QbJ (d : Bool) (ws : List W) (r : ℕ) :
  (Qau d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
 induction ws with
 | nil => simp [Qb8]
 | cons w ws ih => simp [Qa3, ih]
def QbN (aj : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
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
def Qcx (aj : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) (QbN aj ws 0 0) true (Nat.beq (Qau false ws) aj)
def memW (z : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
  ws
theorem QkN (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
  change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
  rw [brec, ih, List.map_cons, List.contains_cons]
  have hq : Nat.beq z x.tt = (z == x.tt) := rfl
  rw [hq]; cases z == x.tt <;> simp
def Qbe (ai z : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
   false (Nat.beq z ai))
  false (Nat.beq z 0)
theorem Qc0 {ai z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ ai) (hm : z ∉ ws.map W.tt) :
  Qbe ai z ws = true := by
 unfold Qbe; simp only [brec, QkN]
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
theorem QeV (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def Qcq (ac : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt ac) (fun _ _ _ => false) t) ws
theorem Qee (ac : ℕ) (ws : List W) : Qcq ac ws = (ws.map W.tt == [ac]) := by
 cases ws with
 | nil => rfl
 | cons a t =>
  cases t with
  | nil => simp [Qcq]; rfl
  | cons _ _ => simp [Qcq]
def QbO (ac aw : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool)
   (orB (Nat.beq a.tt ac) (Nat.beq a.tt aw))
   (fun b t2 _ => List.rec (motive := fun _ => Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) ac) (Nat.beq (Nat.lor a.tt b.tt) ac))
    (fun _ _ _ => false) t2)
   t)
  ws
def QcH (ai ac aw : ℕ) (ws : List W) : Bool :=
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
theorem QdQ (ws : List W) : lenW ws = ws.length := by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def Qcr (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Qcx aj c)) chkS)
  (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (Qau false c) aj))
  chkT
def Qgp (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (a b : W) (sa sb : ℕ) (pre mid ah : List W) (tt pz0 : ℕ) (z : W) (aF : ℕ) : Bool :=
  revK mid ah fun m => revK pre m fun r =>
   orB
    (Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
      (Qcr aj false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) next tt pz0 (z :: r))
      (Nat.beq aF aj))
     (Nat.ble (Nat.sub sz 1) ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qcr aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pza (z :: a :: r))
        (Nat.beq (Nat.lor aF sa) aj))
       (Nat.beq (Nat.land pza af) af))
     (Nat.ble sz ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qcr aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pzb (z :: b :: r))
        (Nat.beq (Nat.lor aF sb) aj))
       (Nat.beq (Nat.land pzb af) af))
     (Nat.ble sz ae))
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive := fun _ => Bool) false
       (Qcr aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pzab (z :: a :: b :: r))
       (Nat.beq (Nat.land pzab af) af))
     (Nat.ble (Nat.succ sz) ae))))
def Qfz (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) ap) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) ap) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor ao (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun aF =>
    Qgp aj af d ae sz next a b sa sb pre mid ah tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ aF)
def Qfy (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt : ℕ) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) ap) fun x =>
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) ap) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (Qfz aj af d ae sz next a b sa sb ao pre mid ah ap tt x y zc pz0)
    (Qbe ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def bOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) ap) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (Qfy ai aj af d ae sz pz next ws a b sa sb ao pre mid ah ap tt)
   (Qc8 ls a.tt b.tt tt)

def QdK (ls a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) true
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) (Nat.beq ls 0) true (Nat.beq a ls)) true (Nat.beq b ls))
  (Nat.ble (Nat.lor a b) ls)

def Qfe (aj af ae sz : ℕ) (a b : W) (sa sb pz0 aF : ℕ) : Bool :=
 orB (Nat.beq (Nat.lor aF sa) aj) (orB (Nat.beq (Nat.lor aF sb) aj) (orB (Nat.beq aF aj)
  (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) af) af)
   (Nat.ble (Nat.succ sz) ae))))
theorem QdV {aj af : ℕ} {d : Bool} {ae sz : ℕ} {next : ℕ → ℕ → List W → Bool}
  {a b : W} {sa sb : ℕ} {pre mid ah : List W} {tt pz0 : ℕ} {z : W} {aF : ℕ}
  (h : Qfe aj af ae sz a b sa sb pz0 aF = false) :
  Qgp aj af d ae sz next a b sa sb pre mid ah tt pz0 z aF = false := by
 unfold Qfe at h
 simp only [QbI, brec, Bool.or_eq_false_iff] at h
 obtain ⟨h1, h2, h3, h4⟩ := h
 unfold Qgp
 simp only [QcA, brec, QeV, QbI, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_or]
 cases h5 : Nat.ble (Nat.succ sz) ae
 ·rfl
 ·rw [h5] at h4; simp only [↓reduceIte] at h4; rw [h4]; rfl

def preA (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfe aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b)))
    (Nat.lor (Nat.lor ao (Qau d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af))
  (Qc8 ls a.tt b.tt (Nat.land a.tt b.tt))

def preO (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfe aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b)))
    (Nat.lor (Nat.lor ao (Qau d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af))
  (Qc8 ls a.tt b.tt (Nat.lor a.tt b.tt))
theorem Qfg {p g f k q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = false)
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
  (Qgp aj af d ae sz next a b sa sb pre mid ah tt (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor x y))
   ⟨tt, lo, hi, Nat.land lo (Nat.xor lo hi), Nat.xor lo hi, x, y, Nat.lor x y⟩
   (Nat.lor (Nat.lor ao (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) (Nat.land lo (Nat.xor lo hi)) (Nat.xor lo hi) d)))
  (Qbe ai tt ws)
theorem QeF {p g x q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = true) :
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false x g) p) = x := by
 cases p
 ·exact Bool.noConfusion h
 ·cases g
  ·exact Bool.noConfusion h
  ·rfl
theorem QjG (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah false := by
 cases h : preA aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preA at h
  unfold bOne Qfy Qfz
  simp only [QcA]
  exact (Qfg h fun hq => QdV hq).symm
 ·unfold preA at h
  unfold bOne Qfy Qfz bNew
  simp only [QcA]
  exact (QeF h).symm
theorem QjF (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
   (preO aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah true := by
 cases h : preO aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preO at h
  unfold bOne Qfy Qfz
  simp only [QcA]
  exact (Qfg h fun hq => QdV hq).symm
 ·unfold preO at h
  unfold bOne Qfy Qfz bNew
  simp only [QcA]
  exact (QeF h).symm
def bIn2 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (b : W) (ah : List W) (ih : List W → ℕ → Bool) (mid : List W) (ao : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b))) true
   (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
    (preO aj af d ae sz ls pz a b sa (wsep d b) ao ah)))
  true
  (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa (wsep d b) ao ah))
def QdW (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (ao : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun b ah ih mid ao =>
   Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b)))
    (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah ih mid ao) (QdK ls a.tt b.tt))
  rem mid ao
def Qfj (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ag ih pre al =>
   st (wsep d a) fun sa =>
    Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al sa)) true
     (QdW ai aj af d ae sz ls pz next ws a sa pre ag [] al))
  rem pre al
def QkV (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (al : ℕ) (pre ah : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor aj a.lo) fun zlo =>
   st (Nat.xor aj a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor al (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun aF =>
    revK pre ah fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Qcr aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq aF aj))
          (Nat.ble sz ae))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Qcr aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza af) af))
          (Nat.ble (Nat.succ sz) ae)))
def QkU (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) (tt : ℕ) : Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (QkV aj af d ae sz next a al pre ah tt pz0)
    (Qbe ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def uOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) : Bool :=
 st (Nat.xor ai a.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (QkU ai aj af d ae sz pz next ws a al pre ah tt)
   (QdL ls a.tt tt)
def uAux (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ah ih pre al =>
   Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al (wsep d a))) true
    (uOne ai aj af d ae sz ls pz next ws a al pre ah))
  rem pre al
def QfB (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun ae =>
      orB (Qcq ac ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (Qfj ai aj af true ae sz ls pz next ws ws [] 0)
               (uAux ai aj af true ae sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (Qfj ai aj af false ae sz ls pz next ws ws [] 0)
            (Nat.beq (Qau false ws) aj))
          (Nat.beq sz (Nat.succ ae)))
def QbA (step source packed n : ℕ) : Prop :=
 ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def QbW (s x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => QbW s x n ||| (x >>> (n*s))
def Qcv (s x : ℕ) : ℕ → ℕ → ℕ
 | 0, n => QbW s x n
 | f+1, n =>
  if n ≤ 1 then QbW s x n else
  let h := n/2
  let a := Qcv s x f h
  let b := a ||| (a >>> (h*s))
  if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def Qgc (step n x : ℕ) : ℕ := Qcv step x 5 n
def Qad (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => Qad d n ||| 2 ^ (n*d)
def QbG (rowStarts d x : ℕ) : ℕ := rowStarts &&& Qgc 1 d x
def QbH (n d x : ℕ) : ℕ := (2^d-1) &&& Qgc d n x
def Qav (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def Qbi (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && t.testBit b
def QaZ (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && !t.testBit b
def Qan : List W → ℕ × ℕ
 | [] => (0,0)
 | w :: ag =>
  let c := Qan ag
  (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def Qbg (dup : ℕ) (w : W) : ℕ × ℕ :=
 let u := w.s1 ^^^ (w.s1 &&& dup)
 let p := u &&& w.s0
 (p,u ^^^ p)
def Qc7 (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def QeY (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def Qbb (dup : ℕ) : List W → ℕ × ℕ
 | [] => (0,0)
 | w::ws =>
  let x := Qbg dup w
  let tail := Qbb dup ws
  if x.1 == 0 || x.2 == 0 then tail else QeY x tail
def Qbz (ws : List W) := Qbb (Qan ws).2 ws
def QbM (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
 w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def Qde (n d rowStarts : ℕ) (ws : List W) : Bool :=
 let a := Qbz ws
 (QbG rowStarts d a.1 &&& QbG rowStarts d a.2 == 0) &&
 (QbH n d a.1 &&& QbH n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem Qcm {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def Qbc (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def Qbp (dup : ℕ) (ws : List W) : ℕ × ℕ :=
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
def Qdv (d L H cm a3 : ℕ) (ws : List W) : Bool :=
 stP (Qbc ws) fun _ dp => stT dp fun dup =>
  stP (Qbp dup ws) fun a1 a2 => stT (Nat.land a1 a3) fun x => stT (Nat.land a2 a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)
def QaE (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (Qad d n) (Nat.pow 2 d)) 1
def Qak (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
 List.rec (motive := fun _ => List W) []
  (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def Qbu (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
      (Nat.ble B p)) ws
def Qcw (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 stP (Qbc ws) fun _ dp => stT dp fun dup =>
  stP (Qbu (Nat.pow 2 D) dup ws) fun a1 a2 =>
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
def Qe8 (d L H cm a3 RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
 Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
  (fun _ ih vs A B C E => vAcc (vR0 d L H cm a3 RS ih vs A B C E) vs 0 0 0 0)
def QfD (fuel d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 stP (Qbc ws) fun u1 u2 =>
   vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => Qe8 d L H cm a3 RS fuel vs 0 0 0 0) ws []
def Qdu (ai ac k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (Qbi ai ac (List.range 36)).length fun n =>
     stT (QaZ ai ac (List.range 36)).length fun d =>
     stT (QaE n d) fun H => stT (Qak n d) fun a3 =>
     stT (Nat.xor a3 H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (Qad d n) fun RS => QfD 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qcw d L H cm a3 D ws))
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
def Qfd (d L H cm a3 RS D : ℕ) (ws : List W) : Bool := covK (gPos D) (rEnd d L H cm a3 RS) ws [] 0 0

def gNx (D V : ℕ) (g : W → ℕ) (w : W) : ℕ :=
 stT (g w) fun x => vCol (Nat.land x (Nat.shiftRight w.s0 D)) (Nat.land x (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V
def Qfc (d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 covK (gAll D) (fun _ a b => stT (ndf a b) fun U =>
  Bool.rec (motive := fun _ => Bool) false
   (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd d L H cm a3 RS) ws [] 0 0) ws [] 0 0)
   (covK (gCol D U) (rEnd d L H cm a3 RS) ws [] 0 0)) ws [] 0 0
def rrG (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (ai ac : ℕ) (ws : List W) : Bool :=
 stT (Qbi ai ac (List.range 36)).length fun n =>
 stT (QaZ ai ac (List.range 36)).length fun d =>
 stT (QaE n d) fun H => stT (Qak n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qad d n) fun RS =>
 Bool.rec (motive := fun _ => Bool) true (T d L H cm a3 RS D ws) (Nat.ble 1 d)

def Qdt (aj ai ac k : ℕ) (ws : List W) : Bool :=
 stT (lenW ws) fun l =>
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (Qdu ai ac k ws)
   (Bool.rec (motive := fun _ => Bool) (rrG Qfc ai ac ws) true (Nat.beq (Qau false ws) aj))
   (Nat.beq k l))
  (rrG Qfd ai ac ws)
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
theorem Qgl (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (a b : ℕ), covL k ws a b =
  k (Nat.lor a (Qbc ws).1) (Nat.lor b (Nat.lor (Qbc ws).2 (Nat.land a (Qbc ws).1)))
 | [], a, b => by
  show k a b = k (a ||| 0) (b ||| (0 ||| (a &&& 0)))
  simp
 | w :: ws, a, b => by
  have e : Qbc (w :: ws) = (Nat.lor w.s1 (Qbc ws).1, Nat.lor (Nat.land w.s1 (Qbc ws).1) (Qbc ws).2) := by
   have h : Qbc (w :: ws) = stP (Qbc ws) fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd) := rfl
   rw [h, Qcm, Qa1, Qa1]
  show covL k ws (Nat.lor a w.s1) (Nat.lor b (Nat.land a w.s1)) = _
  rw [Qgl k ws, e]
  congr 1 <;> apply Nat.eq_of_testBit_eq <;> intro i
  ·show ((a ||| w.s1) ||| (Qbc ws).1).testBit i = (a ||| (w.s1 ||| (Qbc ws).1)).testBit i
   rw [Nat.or_assoc]
  ·show ((b ||| (a &&& w.s1)) ||| ((Qbc ws).2 ||| ((a ||| w.s1) &&& (Qbc ws).1))).testBit i =
    (b ||| (((w.s1 &&& (Qbc ws).1) ||| (Qbc ws).2) ||| (a &&& (w.s1 ||| (Qbc ws).1)))).testBit i
   simp only [Nat.testBit_lor, Nat.testBit_land]
   cases a.testBit i <;> cases b.testBit i <;> cases w.s1.testBit i <;> cases (Qbc ws).1.testBit i <;>
    cases (Qbc ws).2.testBit i <;> rfl
theorem Qes (B dup : ℕ) (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (x y : ℕ), frcL B dup k ws x y =
  k (Nat.lor x (Qbu B dup ws).1) (Nat.lor y (Qbu B dup ws).2)
 | [], x, y => by
  show k x y = k (x ||| 0) (y ||| 0)
  simp
 | w :: ws, x, y => by
  have e : Qbu B dup (w :: ws) = Bool.rec (motive := fun _ => ℕ × ℕ) ((Qbu B dup ws).1, (Qbu B dup ws).2)
    (Bool.rec (motive := fun _ => ℕ × ℕ) ((Qbu B dup ws).1, (Qbu B dup ws).2)
     (Nat.lor (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0) (Qbu B dup ws).1,
      Nat.lor (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) (Qbu B dup ws).2)
     (Nat.ble B (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
    (Nat.ble B (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) := by
   have h : Qbu B dup (w :: ws) = stP (Qbu B dup ws) fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u => stT (Nat.land u w.s0) fun p => stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q)) (Nat.ble B p) := rfl
   rw [h, Qcm]
   simp only [Qa1]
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
  ·exact Qes B dup k ws x y
  ·cases Nat.ble B q
   ·exact Qes B dup k ws x y
   ·show frcL B dup k ws (Nat.lor x p) (Nat.lor y q) = k (Nat.lor x (Nat.lor p (Qbu B dup ws).1)) (Nat.lor y (Nat.lor q (Qbu B dup ws).2))
    rw [Qes B dup k ws]
    have o : ∀ a b c : ℕ, Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc
    rw [o, o]
def Qeq (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 covL (fun _ b => stT b fun dup => frcL (Nat.pow 2 D) dup (fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) a3) fun x => stT (Nat.land (Nat.shiftRight a2 D) a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)) ws 0 0) ws 0 0
theorem Qe5 (d L H cm a3 D : ℕ) (ws : List W) : Qeq d L H cm a3 D ws = Qcw d L H cm a3 D ws := by
 have z : ∀ x : ℕ, Nat.lor 0 x = x := Nat.zero_or
 have z2 : ∀ x : ℕ, Nat.lor x 0 = x := Nat.or_zero
 have z3 : ∀ x : ℕ, Nat.land 0 x = 0 := Nat.zero_and
 unfold Qeq Qcw
 rw [Qgl, Qcm]
 simp only [Qa1, Qcm, Qes, z, z2, z3]

structure KC where
 d : ℕ
 L : ℕ
 H : ℕ
 cm : ℕ
 a3 : ℕ
 RS : ℕ
 D : ℕ
def Qlv (ai ac : ℕ) : KC :=
 stT (Qbi ai ac (List.range 36)).length fun n =>
 stT (QaZ ai ac (List.range 36)).length fun d =>
 stT (QaE n d) fun H => stT (Qak n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qad d n) fun RS => ⟨d, L, H, cm, a3, RS, D⟩
def Qen (aj ai ac k : ℕ) (ws : List W) : Bool :=
 match Qlv ai ac with
 | ⟨d, L, H, cm, a3, RS, D⟩ =>
  stT (lenW ws) fun l =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (QfD 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qeq d L H cm a3 D ws))
      (Nat.beq k (Nat.succ l)))
     (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true (Qfc d L H cm a3 RS D ws) (Nat.ble 1 d)) true (Nat.beq (Qau false ws) aj))
     (Nat.beq k l))
    (Bool.rec (motive := fun _ => Bool) true (Qfd d L H cm a3 RS D ws) (Nat.ble 1 d))
    (Nat.beq (Nat.succ k) l)
theorem Qe2 (aj ai ac k : ℕ) (ws : List W) : Qen aj ai ac k ws = Qdt aj ai ac k ws := by
 unfold Qen Qlv Qdt Qdu rrG
 simp only [Qa1, Qe5]
def Qeo (aj ai ac k : ℕ) (ws : List W) : Bool := Qen aj ai ac k ws
lemma Qgd (c w : Bool) (h : !w = true) : !(c && w) = true := by
 cases c <;> simp_all
def Qb7 (ai ac aw aj af : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
  (fun _ _ ws => Qcq ac ws)
  (fun k ih =>
   Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => QbO ac aw ws)
    (fun k1 _ =>
     Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
      (fun _ _ ws => QcH ai ac aw ws)
      (fun k2 _ ls pz ws => Qeo aj ai ac (k2+3) ws && QfB ai ac aj af (Nat.succ (Nat.succ k2)) ih ls pz ws)
      k1)
    k)
def rOfW (pre mid ah : List W) : List W := pre.reverse ++ (mid.reverse ++ ah)
def Qb1 (aj : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
 if chkT then (if Nat.beq (Qau false c) aj then [⟨ls, pz, c⟩] else [])
 else if chkS then (if Qcx aj c then [⟨ls, pz, c⟩] else [])
 else [⟨ls, pz, c⟩]
theorem Qeg (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
  Qcr aj chkT chkS next ls pz c = (Qb1 aj chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
 unfold Qcr Qb1; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (Qau false c) aj <;> cases Qcx aj c <;> simp
def Qa2 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb ao : ℕ) (r ah : List W) (ap : Bool) : List St :=
  let tt := if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !Qc8 ls a.tt b.tt tt then [] else
  let x := if ap then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if ap then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbe ai tt ws then [] else
  let zlo := if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let aF := Nat.lor (Nat.lor ao (Qau d ah)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) ae && Nat.beq aF aj then Qb1 aj false (d && Nat.beq sz ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz ae && Nat.beq (Nat.land pza af) af && Nat.beq (Nat.lor aF sa) aj
   then Qb1 aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz ae && Nat.beq (Nat.land pzb af) af && Nat.beq (Nat.lor aF sb) aj
   then Qb1 aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pzab af) af
   then Qb1 aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pzab (nw :: a :: b :: r) else [])
def Qbj (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  List W → List W → ℕ → List St
 | [], _, _ => []
 | b :: ah, mid, ao =>
  let sb := wsep d b
  let r := rOfW pre mid ah
  Qa2 ai aj af d ae sz ls pz ws a b sa sb ao r ah false ++
  Qa2 ai aj af d ae sz ls pz ws a b sa sb ao r ah true ++
  Qbj ai aj af d ae sz ls pz ws a sa pre ah (b :: mid) (Nat.lor ao sb)
def Qa4 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ag, pre, al =>
  let sa := wsep d a
  Qbj ai aj af d ae sz ls pz ws a sa pre ag [] al ++
  Qa4 ai aj af d ae sz ls pz ws ag (a :: pre) (Nat.lor al sa)
def Qce (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (al : ℕ) (r ah : List W) : List St :=
  let tt := Nat.xor ai a.tt
  if !QdL ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbe ai tt ws then [] else
  let zlo := Nat.xor aj a.lo
  let zhi := Nat.xor aj a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let aF := Nat.lor (Nat.lor al (Qau d ah)) (if d then a.s1 else zs0)
  (if Nat.ble sz ae && Nat.beq aF aj
   then Qb1 aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pza af) af
   then Qb1 aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pza (nw :: a :: r) else [])
def Qer (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ah, pre, al =>
  Qce ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah ++
  Qer ai aj af d ae sz ls pz ws ah (a :: pre) (Nat.lor al (wsep d a))
def QcZ (ai aj af : ℕ) (nk : ℕ) (st0 : St) : List St :=
 let sz := lenW st0.ws
 let ae := Nat.succ nk
 if Nat.beq sz (Nat.succ ae) then
  if Nat.beq (Qau false st0.ws) aj then Qa4 ai aj af false ae sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  Qa4 ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  Qer ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma QcN {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
  (if c = true then l else []).any f = (c && l.any f) := by
 cases c <;> simp
theorem Qgo (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) :
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah ap =
   (Qa2 ai aj af d ae sz ls pz ws a b sa sb ao (rOfW pre mid ah) ah ap).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold bOne Qfy Qfz Qgp Qa2 rOfW
 simp only [QcA, brec, QeV, QbI, Qeg]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·cases Qc8 ls a.tt b.tt (Nat.land a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbe ai (Nat.land a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcN, hd, Bool.and_assoc]
 ·cases Qc8 ls a.tt b.tt (Nat.lor a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbe ai (Nat.lor a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcN, hd, Bool.and_assoc]
theorem Qek {ls a b : ℕ} (h : QdK ls a b = false) :
  Qc8 ls a b (Nat.land a b) = false ∧ Qc8 ls a b (Nat.lor a b) = false := by
 unfold QdK at h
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
   unfold Qc8
   rw [bv, iE, h1, h2, h]
   exact ⟨rfl, rfl⟩
  ·rw [h1, h2] at h; exact absurd h (by simp)
 ·rw [h1] at h; exact absurd h (by simp)
theorem Qgq (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  ∀ rem mid ao,
   QdW ai aj af d ae sz ls pz next ws a sa pre rem mid ao =
    (Qbj ai aj af d ae sz ls pz ws a sa pre rem mid ao).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons b ah ih =>
  intro mid ao
  change Bool.rec (motive := fun _ => Bool)
   (QdW ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)))
   (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdW ai aj af d ae sz ls pz next ws a sa pre ah) mid ao)
   (QdK ls a.tt b.tt) = _
  cases hp : QdK ls a.tt b.tt
  ·show QdW ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)) = _
   rw [ih]
   obtain ⟨h1, h2⟩ := Qek hp
   have k1 : Qa2 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false = [] := by
    unfold Qa2; simp only [Bool.false_eq_true, ↓reduceIte, h1, Bool.not_false]
   have k2 : Qa2 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true = [] := by
    unfold Qa2; simp only [↓reduceIte, h2, Bool.not_false]
   simp only [Qbj, k1, k2, List.nil_append]
  show bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdW ai aj af d ae sz ls pz next ws a sa pre ah) mid ao = _
  unfold bIn2
  rw [QjG, QjF, brec, brec, ih, Qgo, Qgo]
  simp only [Qbj, List.any_append]
  cases (Qa2 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false).any (fun s => next s.ls s.pz s.ws) <;>
  cases (Qa2 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qgn (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   Qfj ai aj af d ae sz ls pz next ws rem pre al =
    (Qa4 ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ag ih =>
  intro pre al
  change st (wsep d a) (fun sa =>
   Bool.rec (motive := fun _ => Bool)
    (Qfj ai aj af d ae sz ls pz next ws ag (a :: pre) (Nat.lor al sa)) true
    (QdW ai aj af d ae sz ls pz next ws a sa pre ag [] al)) = _
  rw [QcA, brec, ih, Qgq]
  simp only [Qa4, List.any_append]
  cases (Qbj ai aj af d ae sz ls pz ws a (wsep d a) pre ag [] al).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem QjC (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (al : ℕ) (pre ah : List W) :
  uOne ai aj af d ae sz ls pz next ws a al pre ah =
   (Qce ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold uOne QkU QkV Qce
 simp only [QcA, brec, QeV, QbI, Qeg]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases QdL ls a.tt (Nat.xor ai a.tt)
 ·simp
 ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  cases Nat.beq (Nat.land (Nat.sub pz a.c) af) af
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Qbe ai (Nat.xor ai a.tt) ws
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, QcN, hd, Bool.and_assoc]
theorem QjD (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   uAux ai aj af d ae sz ls pz next ws rem pre al =
    (Qer ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ah ih =>
  intro pre al
  change Bool.rec (motive := fun _ => Bool)
   (uAux ai aj af d ae sz ls pz next ws ah (a :: pre) (Nat.lor al (wsep d a))) true
   (uOne ai aj af d ae sz ls pz next ws a al pre ah) = _
  rw [brec, ih, QjC]
  simp only [Qer, List.any_append]
  cases (Qce ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qfb (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
  QfB ai ac aj af nk next st0.ls st0.pz st0.ws =
   (Qcq ac st0.ws || (QcZ ai aj af nk st0).any (fun s => next s.ls s.pz s.ws)) := by
 unfold QfB QcZ
 simp only [QcA, QbI, brec, Qgn, QjD]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 ·simp [List.any_append]
 ·cases Nat.beq (Qau false st0.ws) aj <;> simp
theorem Qac (ai ac aw aj af k : ℕ) (L : List St)
  (h1 : L.all (fun s => !Qcq ac s.ws) = true)
  (h2 : (L.flatMap (QcZ ai aj af (k + 2))).all
   (fun s => !Qb7 ai ac aw aj af (k + 2) s.ls s.pz s.ws) = true) :
  L.all (fun s => !Qb7 ai ac aw aj af (k + 3) s.ls s.pz s.ws) = true := by
 rw [List.all_eq_true]; intro s hs
 change !(Qeo aj ai ac (k+3) s.ws && QfB ai ac aj af (k + 2) (Qb7 ai ac aw aj af (k + 2)) s.ls s.pz s.ws) = true
 apply Qgd
 rw [Qfb]
 have iF : Qcq ac s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
 rw [iF, Bool.false_or, Bool.not_eq_true']
 cases h : (QcZ ai aj af (k + 2) s).any (fun c => Qb7 ai ac aw aj af (k + 2) c.ls c.pz c.ws)
 ·rfl
 ·exfalso
  obtain ⟨c, hc, cA⟩ := List.any_eq_true.mp h
  have hm : c ∈ L.flatMap (QcZ ai aj af (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
  have := List.all_eq_true.mp h2 c hm
  simp [cA] at this
def sumC (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def Qbv (aj af aq k : ℕ) (l : List W) : Bool :=
 !l.isEmpty && Nat.ble l.length (k + 1) &&
 Nat.beq (Nat.land (Nat.sub aq (sumC l)) af) af &&
 Nat.beq (Qau (!Nat.beq l.length (k + 1)) l) aj &&
 (if Nat.beq l.length k then Qcx aj l else true)
end FastEval
section Soundness
def QdS (x L : ℕ) (P : ℕ → Prop) : Prop :=
 x < 64 ^ L ∧ ∀ l < L, Qae x l ≤ 1 ∧ (Qae x l = 1 → P l)
structure WWF (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
 sub : w.tt &&& M = w.tt
 hlo : w.lo = loOf ad w.tt
 hhi : w.hi = hiOf ad w.tt
 hs1 : w.s1 = w.lo ^^^ w.hi
 hs0 : w.s0 = w.lo &&& w.s1
 ha : QdS w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
 hb : QdS w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
 hc : w.c = w.a ||| w.b
lemma QaQ {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) :
  QdS w.c lanes.length (fun l => Qah (lanes.getD l (0, 0)).1 w.tt = true) := by
 refine ⟨hw.hc ▸ Qa8 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
 rw [hw.hc, QbQ]
 have ⟨ha1, haP⟩ := hw.ha.2 l hl
 have ⟨hb1, hbP⟩ := hw.hb.2 l hl
 obtain ⟨h1, h2⟩ := Qex ha1 hb1
 refine ⟨h1, fun he => (QaH _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 ·exact Or.inl (haP ha)
 ·exact Or.inr (hbP hb)
lemma QaC {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s0.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 && !w.tt.testBit ad[r].2) else false := by
 rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qas, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma QbC {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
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
lemma QkS {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [ha.hlo, hb.hlo, Qja]
 ·rw [ha.hhi, hb.hhi, Qje]
 ·refine ⟨Qa8 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
  rw [QbQ]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := Qex u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax]
  rcases h2 he with h | h
  ·rw [uP h, Nat.zero_and]
  ·rw [vP h, Nat.and_zero]
 ·refine ⟨QaV ha.hb.1, fun l hl => ?_⟩
  rw [Qa7]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := QdU u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma QlC {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [ha.hlo, hb.hlo, QkO]
 ·rw [ha.hhi, hb.hhi, QkP]
 ·refine ⟨QaV ha.ha.1, fun l hl => ?_⟩
  rw [Qa7]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := QdU u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaI, uP (h2 he).1, vP (h2 he).2]; rfl
 ·refine ⟨Qa8 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
  rw [QbQ]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := Qex u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaI]
  rcases h2 he with h | h
  ·rw [uP h, Nat.or_comm, Qa6 (by rw [Nat.and_assoc, Nat.and_self])]
  ·rw [vP h, Qa6 (by rw [Nat.and_assoc, Nat.and_self])]
lemma QkR {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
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
 ·rw [ha.hlo, Qi9 (fun pq h => (gJ pq h).1)]
 ·rw [ha.hhi, Qjd (fun pq h => (gJ pq h).2)]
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
  dsimp only; rw [QbE (cb _ hmem), hP he, Nat.xor_self]
 ·refine ⟨ha.ha.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.ha.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [QbE (cb _ hmem), hP he, Nat.xor_zero]
 ·rw [ha.hc, Nat.or_comm]
lemma Qc2 {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa7, QbQ]
 ·exact Qdr h1 h2 h3 h4
 ·exact QdT h1 h2 h3 h4
lemma Qjk (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qe9 (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
  (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 revert hd; simp only [Nat.testBit_xor, hp, hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma Qcz (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = true ∧ z.testBit q = false) :
  (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma QeQ (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = false ∧ z.testBit q = true) :
  (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qbm {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {ws : List W} (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) :
  Qau true ws = 2 ^ ad.length - 1 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbJ, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 ≠ ac.testBit ad[r].2 := by simp [cT.2.1, cT.2.2.2]
  obtain ⟨t, ht, hd⟩ := QcI (fun w => w.testBit ad[r].1 ≠ w.testBit ad[r].2)
   iG (Qjk M ad[r].1 ad[r].2) (Qe9 M ad[r].1 ad[r].2 cT.1 cT.2.2.1) h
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
lemma Qbn {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bv : zs.length ≤ k) (hc : ws.length = k + 1) :
  Qau false ws = 2 ^ ad.length - 1 := by
 have cd := QaB h
 rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
 have bJ : zs.length = k := by omega
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbJ, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 = true ∧ ac.testBit ad[r].2 = false := ⟨cT.2.1, cT.2.2.2⟩
  obtain ⟨t, ht, hd⟩ := Qbs (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
   iG (Qcz M ad[r].1 ad[r].2) h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s0.testBit r = true
  rw [QaC (bu w hw)]; simp [hr, hd.1, hd.2]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep false w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s0.testBit r = true at d0
   rw [QaC (bu w hw)] at d0; simp [hr] at d0
theorem Qbx {M ac : ℕ} {ad : List (ℕ × ℕ)}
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
  have fF := QaB bC; rw [Finset.card_insert_of_notMem bN] at fF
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
    obtain ⟨w, hw, hd⟩ := Qbs (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
     ⟨cT.2.1, cT.2.2.2⟩ (Qcz M ad[r].1 ad[r].2) bC bq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    ·rcases Qcz M ad[r].1 ad[r].2 a b w hz hd with h1 | h2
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
        rcases Qcz M ad[r].1 ad[r].2 a b w hz dt with h1 | h2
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
         rcases QeQ M ad[r].1 ad[r].2 a b w hz io with h1 | h2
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
   obtain ⟨w, hw, hd⟩ := Qbs (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
    ⟨cT.2.1, cT.2.2.2⟩ (Qcz M ad[r].1 ad[r].2) bC bq
   rcases Finset.mem_insert.mp hw with rfl | hw'
   ·right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
    rw [bJ, Nat.testBit_xor, Nat.testBit_xor, cT.1, cT.2.2.1] at hd
    cases ha1 : a.testBit ad[r].1 <;> cases ha2 : a.testBit ad[r].2 <;> simp_all
   ·exact Or.inl ⟨w, hw', hd⟩
lemma Qct {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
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
 rw [Nat.testBit_lor, Nat.testBit_lor, QbJ, Nat.testBit_two_pow_sub_one]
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
lemma QcO {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
  ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
  ∀ (R S : Finset ℕ) (r0 sA : ℕ),
   R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
   (∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
    (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
    (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true)) →
   (∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
   QbN (2 ^ ad.length - 1) ws r0 sA = true := by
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
     (Bool.rec false (QbN (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Bool.rec false (QbN (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1))))
     (Bool.rec false (QbN (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (QbN (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1))))) r0 sA = true
  simp only [Qa1, QcA, brec]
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
    rw [QaP, Nat.testBit_lor, QaC bs]; simp [h1, h2, hlt]
   have c0 : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < ad.length := by omega
    rw [QaP, Nat.testBit_lor, Qa9, QbC bs]; simp [h1, h2, hlt]
   have dF : w.tt ∉ S → ∀ r (hr : r < ad.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
     (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro fG r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; rw [QaP, Nat.testBit_lor, h1]; rfl
    ·right; left; exact h2
    ·by_cases huw : u = w.tt
     ·subst huw; left; rw [QaP, Nat.testBit_lor, QaC bs]; simp [hr, hu1, hu2]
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
     ·subst huw; right; left; rw [QaP, Nat.testBit_lor, Qa9, QbC bs]; simp [hr, hu1, hu2]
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
      ·subst huw; left; rw [← gM, QaP, Nat.testBit_lor, QaC bs]; simp [hr, hu1, hu2]
      ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     ·by_cases huw : u = w.tt
      ·subst huw; right; left; rw [QaP, Nat.testBit_lor, Qa9, QbC bs]; simp [hr, hu1, hu2]
      ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    have cW := Qct ag aG (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
       ·subst huw; left; rw [QaP, Nat.testBit_lor, QaC bs]; simp [hr, hu1, hu2]
       ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      ·by_cases huw : u = w.tt
       ·subst huw; right; left; rw [← gN, QaP, Nat.testBit_lor, Qa9, QbC bs]; simp [hr, hu1, hu2]
       ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     have cW := Qct ag aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) cB cz
     simp only [cW, ↓reduceIte]
     exact ih cV.2 aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) (br.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) cB cz
    ·simp only [hs1, Bool.false_eq_true, ↓reduceIte, QbI, Bool.or_eq_true]
     by_cases fG : w.tt ∈ S
     ·right
      have ip : w.tt ∉ R := Finset.disjoint_right.mp br fG
      have b3 : R ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => ip (he ▸ hu)))
      have cW := Qct ag aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) b3 (aA S hS) (dG ip) c0
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       b3 (aA S hS) (br.mono_right (Finset.erase_subset _ _)) (dG ip) c0
     ·left
      have bz : S ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => fG (he ▸ hu)))
      have cW := Qct ag aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA (aA R hR) bz (dF fG) cz
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA
       (aA R hR) bz (br.mono_left (Finset.erase_subset _ _)) (dF fG) cz
lemma Qcl {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bv : zs.length ≤ k) (hc : ws.length = k) :
  Qcx (2 ^ ad.length - 1) ws = true := by
 unfold Qcx; rw [brec]
 by_cases h0 : Nat.beq (Qau false ws) (2 ^ ad.length - 1) = true
 ·simp only [h0, ↓reduceIte]
 ·simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have cd := QaB h
  rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
  by_cases htight : zs.length + 1 = k
  ·exfalso
   have dH := Qbn hp aR bu h (Nat.le_refl _) (by omega)
   simp [dH] at h0
  ·have bJ : zs.length = k := by omega
   obtain ⟨R, S, hR, hS, br, bK⟩ :=
    Qbx hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
   exact QcO ws aR bu R S 0 0 hR hS br
    (fun r hr => Or.inr (Or.inr (bK r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma Qci {M ac : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ 1) :
  QbO ac (M ^^^ ac) ws = true := by
 cases zs with
 | nil =>
  obtain ⟨a, rfl, ha⟩ := Qbd aR h
  simp [QbO, QbI, ha]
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
    ·rcases hz.1 with he | he <;> simp [QbO, QbI, h1, h2, ← he]
    ·rcases hz.1 with he | he
     ·simp only [QbO, QbI, Bool.or_eq_true, Nat.beq_eq, Qa9]; left; rw [h1, h2, Nat.and_comm, ← he]
     ·simp only [QbO, QbI, Bool.or_eq_true, Nat.beq_eq, QaP]; right; rw [h1, h2, Nat.or_comm, ← he]
  ·have bP : (ws.map W.tt).toFinset = {a} := by simpa using hs
   obtain ⟨x, rfl, hx⟩ := Qbd aR bP
   simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
   have hae : a = M ^^^ z := by
    have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
   simp [QbO, QbI, hx, hae]
lemma Qdm {M ac : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (a7 : ∀ w ∈ ws, w.tt &&& M = w.tt) (dj : ac ≠ 0) (dk : ac ≠ M)
    (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ 2) :
    QcH M ac (M ^^^ ac) ws = true := by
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
  · have eB := Qci aR h h1
    cases ws with
    | nil => simp [QbO] at eB
    | cons a t =>
      cases t with
      | nil => simpa [QcH, QbO] using eB
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [QbO, QbI, Bool.or_eq_true, Nat.beq_eq] at eB
          simp only [QcH, QcA, QbI, Bool.or_eq_true, Nat.beq_eq]
          rcases eB with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [QbO] at eB
  · have eY : zs.length = 2 := by omega
    have cD := QaB h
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
            simp [QcH, QbI, hxt]
      | [x, y], _, _ =>
        have jv : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp aR).1
        have gQ : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ a6 := by simpa using hs0
        simp only [QcH, QcA, QbI, Bool.or_eq_true, Nat.beq_eq, Qa9, QaP, Qeb]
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
            simp only [QcH, QcA, QbI, Bool.or_eq_true, Nat.beq_eq, Qa9, QaP]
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
lemma QcR {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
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
  have ⟨ir, hcP⟩ := (QaQ bs).2 l hl
  simp only [Qal, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
  have hnm : w.tt ∉ (ag.map W.tt).toFinset.filter (fun t => Qah (lanes.getD l (0, 0)).1 t = true) :=
   fun hm => cV.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf : Qah (lanes.getD l (0, 0)).1 w.tt = true
  ·simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold Qal at iht; omega
  ·have hc0 : Qae w.c l = 0 := by
    by_contra bD; exact hf (hcP (by omega))
   simp only [hf, hc0, Nat.zero_add]; exact iht
def QbR (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
 pz < 64 ^ lanes.length ∧
 ∀ l < lanes.length,
  let M_l := (lanes.getD l (0, 0)).1
  let lb_l := (lanes.getD l (0, 0)).2
  Qae pz l ≤ 62 ∧
  ∃ u : ℕ, ∃ av : Finset ℕ,
   QaX (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
   (∀ w ∈ ws, Qaw M_l av (w.tt &&& M_l)) ∧
   Qae pz l + lb_l + Qal ws l = 32 + u + k
lemma QbK {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbL (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
  {k pz : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
  (ax : QbR avM_fn lanes k pz ws)
  (bB : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bv : zs.length ≤ k) :
  pz &&& Qao lanes.length = Qao lanes.length := by
 rw [QaR lanes.length pz ax.1]
 intro l hl
 have hmem : lanes.getD l (0, 0) ∈ lanes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
 obtain ⟨fM, gV, gW, hlb1, iQ⟩ := bL _ hmem
 obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
 have fN : ∀ t ∈ (ws.map W.tt).toFinset, Qaw (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
  intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact ay w hw
 obtain ⟨m, jx, iR⟩ := Qcp fM gV gW zs (ws.map W.tt).toFinset av bB fN
 have cO := QcT bw iR
 have iS : (lanes.getD l (0, 0)).2 ≤ u + m := by
  by_contra hlt
  exact iQ (Qdg cO (by omega))
 have bO := QcR aR bu hl
 omega
lemma QcX {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
      (c ∈ Qa2 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qau d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah false ∨
       c ∈ Qa2 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qau d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah true) →
      c ∈ Qbj ai aj af d ae sz ls pz ws a (wsep d a) pre (l1 ++ (b :: ah)) acc a5 := by
  intro l1; induction l1 with
  | nil =>
    intro acc a5 ah c hc
    simp only [List.nil_append, Qbj, List.mem_append, List.reverse_nil, Qb8, QaP, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc a5 ah c hc
    simp only [List.cons_append, Qbj, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
    simpa [List.reverse_cons, List.append_assoc, Qa3, QaP, Nat.or_assoc] using hc
lemma QcW {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (a5 : ℕ) (l1 ah : List W) (c : St),
      (c ∈ Qa2 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah false ∨
       c ∈ Qa2 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah true) →
      c ∈ Qa4 ai aj af d ae sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) acc a5 := by
  intro l0; induction l0 with
  | nil =>
    intro acc a5 l1 ah c hc
    simp only [List.nil_append, Qa4, List.mem_append, List.reverse_nil, Qb8, QaP, Nat.or_zero] at hc ⊢
    left; exact QcX l1 [] a5 ah c (by simpa using hc)
  | cons y ys ih =>
    intro acc a5 l1 ah c hc
    simp only [List.cons_append, Qa4, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) l1 ah c
    simpa [List.reverse_cons, List.append_assoc, Qa3, QaP, Nat.or_assoc] using hc
lemma Qel {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a : W} :
  ∀ (l0 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
   c ∈ Qce ai aj af d ae sz ls pz ws a (Nat.lor a5 (Qau d l0)) ((l0.reverse ++ acc).reverse ++ ah) ah →
   c ∈ Qer ai aj af d ae sz ls pz ws (l0 ++ (a :: ah)) acc a5 := by
 intro l0; induction l0 with
 | nil =>
  intro acc a5 ah c hc
  simp only [List.nil_append, Qer, List.mem_append, List.reverse_nil, Qb8, QaP, Nat.or_zero] at hc ⊢
  left; exact hc
 | cons y ys ih =>
  intro acc a5 ah c hc
  simp only [List.cons_append, Qer, List.mem_append]; right
  apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
  simpa [List.reverse_cons, List.append_assoc, Qa3, QaP, Nat.or_assoc] using hc
lemma QcQ {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : Qal l1 l = Qal l2 l :=
 (hp.map _).sum_eq
lemma QcL {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {k pz : ℕ} {ws r : List W} {a b nw : W} (ap : Bool)
  (a8 : WWF M ad lanes a) (bg : WWF M ad lanes b)
  (bT : nw.tt = if ap then a.tt ||| b.tt else a.tt &&& b.tt)
  (cE : nw.c = (if ap then a.a &&& b.a else a.a ||| b.a) ||| (if ap then a.b ||| b.b else a.b &&& b.b))
  (fO : nw.tt ∈ bopM M a.tt b.tt)
  (a9 : ws.Perm (a :: b :: r))
  (ax : QbR avM_fn lanes (k + 1) pz ws)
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
  QbR avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qae pz0 l ≤ 62 ∧
   Qae pz0 l + Qae nw.c l = Qae pz l + Qae (a.c &&& b.c) l) := by
 have au := QaQ a8
 have aH := QaQ bg
 have eF : a.c &&& b.c < 64 ^ lanes.length := QaV au.1
 have fP : nw.c < 64 ^ lanes.length := by
  rw [cE]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
  ·exact Qa8 (Qa8 a8.ha.1 bg.ha.1) (QaV a8.hb.1)
  ·exact Qa8 (QaV a8.ha.1) (Qa8 a8.hb.1 bg.hb.1)
 have dm : ∀ l < lanes.length, Qae nw.c l ≤ 1 := by
  intro l hl; rw [cE]
  have h1 := (a8.ha.2 l hl).1; have h2 := (a8.hb.2 l hl).1
  have h3 := (bg.ha.2 l hl).1; have h4 := (bg.hb.2 l hl).1
  cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa7, QbQ]
  ·exact Qey h1 h2 h3 h4
  ·exact QeR h1 h2 h3 h4
 have dM : ∀ l < lanes.length, Qae (a.c &&& b.c) l ≤ 1 := by
  intro l hl; rw [Qa7]
  have h1 := (au.2 l hl).1; have h2 := (aH.2 l hl).1
  exact (QdU h1 h2).1
 have du := QbV lanes.length pz (a.c &&& b.c) ax.1 eF (fun l hl => by
  have := (ax.2 l hl).1; have := dM l hl; omega)
 have aM := Qaj lanes.length (pz + (a.c &&& b.c)) nw.c du.1 fP (fun l hl => by
  rw [du.2 l hl]; have := bt l hl; have := dm l hl; omega)
 have hcl := Qc2 a8 bg ap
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
    QaX (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: b :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qae ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + Qal (nw :: r) l = 32 + u' + k := by
  intro l hl
  obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have cu : b ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qal ws l = Qae a.c l + Qae b.c l + Qal r l := by
   rw [QcQ a9 l]; simp only [Qal, List.map_cons, List.sum_cons]; omega
  have dN : Qal (nw :: r) l = Qae nw.c l + Qal r l := by
   simp only [Qal, List.map_cons, List.sum_cons]
  have ⟨_, _, eH⟩ := ar l hl
  have gX := (au.2 l hl).1; have iU := (aH.2 l hl).1
  by_cases hboth0 : Qae a.c l = 0 ∧ Qae b.c l = 0
  ·rcases Qb5 av (ay a aX) (ay b cu) fO with aS | ⟨a', ha', b', hb', dE, cH⟩
   ·refine ⟨u + 1, av, Qb6 bw, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact aS
     ·rw [hwa]; exact ay a aX
     ·rw [hwb]; exact ay b cu
     ·exact ay w (ch w hrw)
    ·have iV : Qae (a.c &&& b.c) l = 0 := by rw [Qa7, hboth0.1, hboth0.2]; rfl
     omega
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qch bw ha' hb' dE cH, ?_, ?_⟩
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
    ·have iV : Qae (a.c &&& b.c) l = 0 := by rw [Qa7, hboth0.1, hboth0.2]; rfl
     omega
  ·have gY : Qae a.c l = 1 ∨ Qae b.c l = 1 := by omega
   have aS : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rcases gY with iv | hcb
    ·rcases (QaH _ _).mp ((au.2 l hl).2 iv) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaI, h0, Nat.zero_or]; exact ay b cu
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact ay b cu
      ·rw [QaI, h1, Nat.or_comm, Qa6 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
    ·rcases (QaH _ _).mp ((aH.2 l hl).2 hcb) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaI, h0, Nat.or_zero]; exact ay a aX
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ay a aX
      ·rw [QaI, h1, Qa6 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
   refine ⟨u, av, bw, ?_, ?_⟩
   ·intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hwb | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·rw [hwb]; exact ay b cu
    ·exact ay w (ch w hrw)
   ·have hrel := (Qez gX iU).2 gY
    rw [Qa7] at eH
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
lemma QcY {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (cb : ∀ p ∈ lanes, p.1 &&& M = p.1)
  {k pz : ℕ} {ws r : List W} {a nw : W}
  (a8 : WWF M ad lanes a)
  (bT : nw.tt = M ^^^ a.tt) (cE : nw.c = a.c)
  (fR : nw.tt ∈ uopM M a.tt)
  (a9 : ws.Perm (a :: r))
  (ax : QbR avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qae pz l)
  (a4 : Bool) :
  let pz0 := pz - a.c
  let pz' := if a4 then pz0 - a.c else pz0
  let cws := if a4 then nw :: a :: r else nw :: r
  QbR avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qae pz0 l ≤ 62 ∧ Qae pz0 l = Qae pz l - Qae a.c l) := by
 have au := QaQ a8
 have aM := Qaj lanes.length pz a.c ax.1 au.1 (fun l hl => by
  have := bt l hl; have := (au.2 l hl).1; omega)
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaX (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qae (pz - a.c) l + lb_l + Qal (nw :: r) l = 32 + u' + k := by
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨_, u, av, bw, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qal ws l = Qae a.c l + Qal r l := by
   rw [QcQ a9 l]; simp only [Qal, List.map_cons, List.sum_cons]
  have dN : Qal (nw :: r) l = Qae a.c l + Qal r l := by
   simp only [Qal, List.map_cons, List.sum_cons, cE]
  have gX := (au.2 l hl).1; have jy := bt l hl
  rw [aM.2 l hl]
  by_cases hca0 : Qae a.c l = 0
  ·rcases Qb4 (cb _ hmem) av (ay a aX) fR with aS | ⟨a', ha', cH⟩
   ·refine ⟨u + 1, av, Qb6 bw, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·exact ay w (ch w hrw)
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qcg bw ha' cH, ?_, by omega⟩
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
   have aS : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rw [bT, QbE (cb _ hmem)]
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
lemma Qfm {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
    (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ QbL (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (bu : ∀ w ∈ ws, WWF M ad lanes w)
    (ax : QbR avM_fn lanes (k + 3) pz ws)
    (aO : Qb0 (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset)
    (bv : zs.length ≤ k + 3) (iF : ws.map W.tt ≠ [ac]) :
    ∃ c ∈ QcZ M (2 ^ ad.length - 1) (Qao lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
        QbR avM_fn lanes (k + 2) c.pz c.ws ∧
        Qb0 (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
  have bB := QaG aO
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := Qbd aR aO
    exact absurd (by simp [hx]) iF
  | cons z zs' =>
    rcases aO with ⟨s', ⟨A, ag, bA, da, aU, hs, rfl⟩, b7⟩
    have bl := QaG b7
    have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
    have c4 : zs'.length ≤ k + 2 := by simp only [List.length_cons] at bv; omega
    have dO := QaB bl
    rw [Finset.card_insert_of_notMem bN] at dO
    have bt : ∀ l < lanes.length, 32 ≤ Qae pz l :=
      (QaR lanes.length pz ax.1).mp (QbK bL aR bu ax bB bv)
    let aj := 2 ^ ad.length - 1
    let gd := Qao lanes.length
    have bh : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
        (cws.map W.tt).toFinset = insert z ag →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ Qb1 aj chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws cA aP bO hT hS
      unfold Qb1; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := Qcl hp cA aP (bO ▸ bl) c4 (hS rfl)
          simp [hd, aj]
      · have h0 := Qbn hp cA aP (bO ▸ bl) c4 (hT rfl)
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
          ∃ c ∈ Qa4 M aj gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
              QbR avM_fn lanes (k + 2) c.pz c.ws ∧
              Qb0 (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have iW : Qbe M z ws = true :=
          Qc0 aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
        have fV : Qc8 ls a.tt b.tt z = true := Qgx ls a.tt b.tt z eJ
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
          · subst bE; exact QkS a8 bg
          · subst bE; exact QlC a8 bg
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
        have fW := QcL (nw := nw) ap a8 bg bE rfl cH a9 ax bt a4 keepB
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
        have bG : QbR avM_fn lanes (k + 2) cpz cws := by rw [b9, bo]; exact bi
        have aY : cpz &&& gd = gd := QbK bL cA aP bG (bO ▸ bl) c4
        have bY : pz0 &&& gd = gd := by
          rw [QaR lanes.length pz0 bn]
          intro l hl
          have eK := (QaR lanes.length cpz bG.1).mp aY l hl
          have iw : Qae cpz l ≤ Qae pz0 l := by
            rw [bo]
            have au := QaQ a8; have aH := QaQ bg
            have fQ : ∀ j < lanes.length, 31 ≤ Qae pz0 j := by
              intro j hj
              have hq : Qae pz0 j + Qae nw.c j = Qae pz j + Qae (a.c &&& b.c) j := (fW.2.2 j hj).2
              have := bt j hj
              have := (QaQ b4).2 j hj |>.1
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
        have dw : Qau d cws = aj := fT cws cA aP bO
        have bU : Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah) = Qau d r := by
          simp [r, Qdi, Nat.or_assoc]
        have h9 : ⟨z, cpz, cws⟩ ∈ Qa2 M aj gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) r ah ap := by
          unfold Qa2
          have cv : Qc8 ls a.tt b.tt (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qa9, QaP, ← bE] using fV
          have fe : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if ap then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if ap then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, Qa9, QaP, pz0, nw, zc, za, zb] using bY
          have fX : Qbe M (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qa9, QaP, ← bE] using iW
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
            cases ap <;> simpa [zlo, zhi, zs1, zs0, Qa9, QaP, Qeb] using cl
          rw [db, hG, dS]
          simp only [List.mem_append]
          cases hka : a4 <;> cases hkb : keepB <;> simp only [hka, hkb] at b9 bo
          · subst b9; subst bo
            left; left; left
            have b6 : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at aE; omega)
            have bH : Nat.beq (wsep d nw ||| Qau d r) aj = true := by simpa [Nat.beq_eq, Qa3] using dw
            simp only [b6, bH, Bool.and_self, ↓reduceIte]
            exact bh false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) cA aP bO (by simp)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst b9; subst bo
            left; right
            have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d b)) aj = true := by
              rw [Nat.beq_eq, QaP, ← dw, Qa3, Qa3]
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
              rw [Nat.beq_eq, QaP, ← dw, Qa3, Qa3]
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
        have dT : ⟨z, cpz, cws⟩ ∈ Qa4 M aj gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have fY : ⟨z, cpz, cws⟩ ∈ Qa4 M aj gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) [] 0 := by
            apply QcW l0 [] 0 l1 ah ⟨z, cpz, cws⟩
            have iX : rOfW (l0.reverse ++ []) l1.reverse ah = r := by simp [rOfW, r]
            rw [iX]
            cases ap
            · exact Or.inl h9
            · exact Or.inr h9
          rwa [← hws] at fY
        exact ⟨⟨z, cpz, cws⟩, dT, zs', c4, cA, aP, bG, bO ▸ b7⟩
      unfold QcZ; simp only [QdQ]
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
          exact Qbn hp cA aP (bO ▸ bl) c4 hH
        have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := QeB dP dQ h7
        · exact go hws hs hz bV co
        · exact go hws (by rw [hs, Finset.pair_comm]) (QeP M wa.tt wb.tt ▸ hz) (by tauto) co
      · exfalso
        have h0 := Qbn hp aR bu bB bv (Nat.beq_eq.mp htight)
        simp [h0] at dH
      · have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := QeB dP dQ h7
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz bV (fun _ _ aP bO => Qbm hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (QeP M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ aP bO => Qbm hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have bF : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, aX, rfl⟩ := List.mem_map.mp bF
      have aN := Finset.mem_filter.mp hz
      have bJ : z = M ^^^ a.tt := Finset.mem_singleton.mp aN.1
      have fZ : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) ag; rw [Finset.card_singleton] at this; omega
      have iW : Qbe M z ws = true :=
        Qc0 aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
      have gf : QdL ls a.tt z = true := QfG ls a.tt z (by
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
        exact QkR (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (bL p h).1) a8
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
      have fW := QcY (nw := nw) (fun p h => (bL p h).1) a8 bJ rfl hz a9 ax bt a4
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
      have aY : cpz &&& gd = gd := QbK bL aJ aP bi (bO ▸ bl) c4
      have bY : (pz - a.c) &&& gd = gd := by
        rw [QaR lanes.length (pz - a.c) bn]
        intro l hl
        have eK := (QaR lanes.length cpz bi.1).mp aY l hl
        cases hka : a4 <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at eK
        · exact eK
        · have au := QaQ a8
          have cZ := Qaj lanes.length (pz - a.c) a.c bn au.1
            (fun j hj => by rw [(fW.2.2 j hj).2]; have := bt j hj; have := (au.2 j hj).1; omega)
          rw [cZ.2 l hl] at eK; omega
      have dw : Qau true cws = aj := Qbm hp aP (bO ▸ bl)
      have bU : Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true ah) = Qau true r := by
        simp [r, Qdi]
      have hun : ⟨z, cpz, cws⟩ ∈ Qce M aj gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (Qau true l0)) r ah := by
        unfold Qce
        have cv : QdL ls a.tt (Nat.xor M a.tt) = true := by simpa [Qeb, ← bJ] using gf
        have fe : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr bY
        have fX : Qbe M (Nat.xor M a.tt) ws = true := by simpa [Qeb, ← bJ] using iW
        simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fe, fX, List.mem_append]
        have db : (⟨Nat.xor M a.tt, Nat.xor aj a.lo, Nat.xor aj a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, bJ]
        have cl : Nat.lor (Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true ah)) a.s1 = wsep true nw ||| Qau true r := by
          rw [bU, QaP, Nat.or_comm]; rfl
        rw [db, cl, show Nat.xor M a.tt = z from bJ.symm]
        cases hka : a4 <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at aJ aP bO aE aY dw ⊢
        · left
          have b6 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr fZ
          have bH : Nat.beq (wsep true nw ||| Qau true r) aj = true := by simpa [Nat.beq_eq, Qa3] using dw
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
      have eN : ⟨z, cpz, cws⟩ ∈ Qer M aj gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have fY : ⟨z, cpz, cws⟩ ∈ Qer M aj gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: ah)) [] 0 := by
          apply Qel l0 [] 0 ah ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at fY
      unfold QcZ; simp only [QdQ]
      have eO : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [eO, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ eN, zs', c4, aJ, aP, bi, bO ▸ b7⟩
theorem Qfs (step source : ℕ) : QbA step source 0 0 := by
 intro r
 simp
theorem QeK (step source : ℕ) : QbA step source source 1 := by
 intro r
 simp
theorem QcM {step src a b n m : ℕ}
  (ha : QbA step src a n) (hb : QbA step src b m) :
  QbA step src (a ||| (b >>> (n * step))) (n + m) := by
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
theorem Qb9 (s x n : ℕ) : QbA s x (QbW s x n) n := by
 induction n with
 | zero => exact Qfs _ _
 | succ n ih => exact QcM ih (QeK _ _)
theorem QdR (s x f n : ℕ) : QbA s x (Qcv s x f n) n := by
 induction f generalizing n with
 | zero => exact Qb9 _ _ _
 | succ f ih =>
  simp only [Qcv]
  split
  ·exact Qb9 _ _ _
  ·have h := QcM (ih (n/2)) (ih (n/2))
   split
   ·rename_i hn
    have iZ : n/2+n/2 = n := by omega
    rwa [iZ] at h
   ·rename_i hn
    have iZ : n/2+n/2+1 = n := by omega
    have hh := QcM h (QeK s x)
    rwa [iZ] at hh
theorem QbB (step n x r : ℕ) :
  (Qgc step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
 QdR step x 5 n r
theorem Qbt (d n r : ℕ) :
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
theorem Qd5 {n d x y : ℕ}
  (h : QbG (Qad d n) d x &&& QbG (Qad d n) d y ≠ 0) :
  ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbG, Nat.testBit_land, Bool.and_eq_true, Qbt, QbB, Nat.mul_one] at hr
 obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
 subst r
 exact ⟨i,hi,hx,hy⟩
theorem Qd6 {n d x y : ℕ}
  (h : QbH n d x &&& QbH n d y ≠ 0) :
  ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbH, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, QbB] at hr
 obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
 exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem QaJ (ps ns : List ℕ) : (Qav ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [Qav]
  | cons p ps ih => change (ns.map _ ++ Qav ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Qck {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  i * ns.length + j < (Qav ps ns).length := by
 rw [QaJ]
 calc
  _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
  _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem Qcd {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  (Qav ps ns)[i * ns.length + j]'(Qck hi hj) = (ps[i],ns[j]) := by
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
def QeT (ad : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
 ∀ i j, (i,j) ∈ ad → ∃ w ∈ s, QDir (sg w) w i j
theorem QdG {ps s sg} (h : QeT ps s sg) : Nonempty (Q2Fact ps s) := by
 refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
 ·intro i j hh; simp [QDir] at hh
 ·intro i j eP; obtain ⟨w,hw,hd⟩ := h i j eP; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem QdE {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
 obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem Qds {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
  QDir d a i j ∨ QDir d b i j := by
 cases d
 ·exact QeQ M i j a b z hz h
 ·exact Qcz M i j a b z hz h
theorem QjE {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
  (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
  Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let color := fun w => if w = a ∨ w = b then old.color z else old.color w
 have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
   (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases Qds hz hd with ha | hb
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
theorem Qgw {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
  (hz : z ∈ uopM M a) (old : QeT ps (insert z r) sg) :
  Nonempty (Q2Fact ps (insert a r)) := by
 let c := fun v => if v = a then none else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·exact Or.inl (Qe9 M i j (hm _ eP).1 (hm _ eP).2 a v hz (QdE hd))
 ·by_cases eq : v = a
  ·exact Or.inl (eq ▸ QdE hd)
  ·exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem QdF {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (aT : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
  (old : QeT ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·rcases Qds hz hd with ha | hb'
  ·exact Or.inl (QdE ha)
  ·exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm aT],hb'⟩
 ·by_cases ea : v = a
  ·exact Or.inl (ea ▸ QdE hd)
  ·refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
   by_cases eb : v = b
   ·subst v; simp [c,Ne.symm aT,hb hv]
   ·simp [c,ea,eb]
theorem Qdh {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ p ∈ ps, ac.testBit p.1 = true ∧ ac.testBit p.2 = false)
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : s.card = zs.length+1) :
  QeT ps s (fun _ => true) := by
 intro i j him
 exact Qbs (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => Qds hz h) h hc
theorem QbF {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card) : ∃ sg, QeT ps s sg := by
 have card := QaB h
 by_cases eq : s.card = zs.length+1
 ·exact ⟨_,Qdh (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
 ·obtain ⟨R,S,hR,hS,hd,fc⟩ := Qbx hp zs s h (by omega)
  refine ⟨fun w => decide (w ∈ R),?_⟩
  intro i j hm
  obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
  rcases fc idx hi with ⟨w,hw,hI⟩ | ⟨w,hw,hI⟩
  ·exact ⟨w,hR hw,by simpa [QDir,he,hw] using hI⟩
  ·have nr := Finset.disjoint_right.mp hd hw
   exact ⟨w,hS hw,by simpa [QDir,he,nr] using hI⟩
theorem QeZ {M ac : ℕ} {ps : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {s : Finset ℕ}
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card+1) :
  Nonempty (Q2Fact ps s) := by
 induction zs generalizing s with
 | nil =>
  obtain ⟨sg,hs⟩ := QbF hp h (by simp); exact QdG hs
 | cons z zs ih =>
  by_cases small : (z::zs).length ≤ s.card
  ·obtain ⟨sg,hs⟩ := QbF hp h small; exact QdG hs
  have aK : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
  rcases h with ⟨s',⟨F,r,bA,aU,hs,rfl⟩,ht⟩
  have znot : z ∉ r := fun hz => aU (hs ▸ Finset.mem_union_right _ hz)
  have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
  rcases bA with ⟨a,b,aT,rfl,hz⟩ | ⟨a,rfl,hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   rw [aD] at aK ⊢
   by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
   ·have rc : r.card = zs.length := by simpa [ha,hb] using aK
    exact QdF aT hz (fun _ => rfl) (Qdh (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hJ⟩ := QbF hp ht (by omega)
    exact QdF aT hz (fun h => (hb h).elim) hJ
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hJ⟩ := QbF hp ht (by omega)
    have cH : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
    rw [Finset.insert_comm a b]
    exact QdF (Ne.symm aT) cH (fun h => (ha h).elim) hJ
   ·have rc : r.card+1+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨ft⟩ := ih ht (by omega)
    exact QjE ha hb hz ft
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   rw [aD] at aK ⊢
   have rc : zs.length ≤ r.card+1 := by rw [← aK]; exact Finset.card_insert_le _ _
   obtain ⟨sg,hJ⟩ := QbF hp ht (by omega)
   exact Qgw (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hJ
def Qgs (s : Finset ℕ) (w i j : ℕ) : Prop :=
 ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem QeW {ps s w i j} (q : Q2Fact ps s) (hu : Qgs s w i j)
  (diff : q.word.testBit i ≠ q.word.testBit j) :
  q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
 cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
  have eq := hu v hv (by simp [v0,v1])
  subst w; exact ⟨vc,v0.symm,v1.symm⟩
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
  have eq := hu v hv (by simp [v1,v0])
  subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem QdD {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : Qgs s w i j) :
  (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
  (∃ d, q.color w = some d ∧ QDir d w i j) := by
 rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
 ·exact Or.inl (QeW q hu hd)
 ·have eq := hu v hv (QdE vd)
  subst w; exact Or.inr ⟨d,vc,vd⟩
theorem QdY {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
  (hu : Qgs s w i j) (et : Qgs s w i' j') (opp : w.testBit i ≠ w.testBit i') :
  q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
 rcases QdD q hp hu with hh | ⟨d,hd,hi,_⟩
 ·exact hh.2
 ·rcases QdD q hp' et with hh | ⟨d',hI,gg,_⟩
  ·simp [hd] at hh
  ·have he : d = d' := Option.some.inj (hd.symm.trans hI)
   exact (opp (hi.trans (he.trans gg.symm))).elim
theorem Qec {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
  (Qan ws).1.testBit r = true := by
 induction ws with
 | nil => simp at hm
 | cons a t ih =>
  rw [Qan, Nat.testBit_lor, Bool.or_eq_true]
  rcases List.mem_cons.mp hm with he | ht
  ·subst w; exact Or.inl hw
  ·exact Or.inr (ih ht)
theorem QcU {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (bD : a ≠ b)
  (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (Qan ws).2.testBit r = true := by
 induction ws with
 | nil => simp at ha
 | cons w t ih =>
  rw [Qan, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
  rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
  ·exact False.elim (bD (e1.trans e2.symm))
  ·subst a; exact Or.inl ⟨h1,Qec t2 h2⟩
  ·subst b; exact Or.inl ⟨h2,Qec t1 h1⟩
  ·exact Or.inr (ih t1 t2)
theorem QeD {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (Qc7 d (Qbg dup w)).testBit r = true) :
  w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
 cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
  simp_all [Qc7,Qbg,Nat.testBit_xor]
theorem Qgu (d : Bool) (a b : ℕ × ℕ) :
  Qc7 d (QeY a b) = Qc7 d a ||| Qc7 d b := by cases d <;> rfl
theorem Qd1 {dup r : ℕ} {ws : List W} {d : Bool} :
  (Qc7 d (Qbb dup ws)).testBit r = true →
  ∃ w ∈ ws, (Qc7 d (Qbg dup w)).testBit r = true ∧ Qc7 (!d) (Qbg dup w) ≠ 0 := by
 induction ws with
 | nil => cases d <;> simp [Qbb,Qc7]
 | cons w t ih =>
  intro h
  simp only [Qbb] at h
  split at h
  ·obtain ⟨u,ht,hb,hm⟩ := ih h
   exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
  ·rename_i hn
   rw [Qgu,Nat.testBit_lor,Bool.or_eq_true] at h
   rcases h with hw | ht
   ·refine ⟨w,List.mem_cons_self,hw,?_⟩
    cases d <;> simp_all [Qc7,Bool.or_eq_true]
   ·obtain ⟨u,hu,hb,hm⟩ := ih ht
    exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem Qcn {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
  (h : (Qc7 d (Qbg (Qan ws).2 w)).testBit r = true) : QbM ws w r d := by
 obtain ⟨hw,hd,h0⟩ := QeD h
 refine ⟨hm,hw,h0,?_⟩
 intro u hu hb
 by_contra hn
 have hh := QcU hu hm hn hb hw
 simp_all
theorem QdZ {ws : List W} {r : ℕ} {d : Bool}
  (h : (Qc7 d (Qbz ws)).testBit r = true) :
  ∃ w, QbM ws w r d ∧ ∃ s, QbM ws w s (!d) := by
 obtain ⟨w,hm,hw,hn⟩ := Qd1 h
 obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
 exact ⟨w,Qcn hm hw,s,Qcn hm hs⟩
theorem Qep {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
  (hp : ∀ i < n, ∀ j < d, (Qbz ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
  (hn : ∀ i < n, ∀ j < d, (Qbz ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
  Qde n d (Qad d n) ws = true := by
 simp only [Qde,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·by_contra h
  obtain ⟨i,hi,⟨j,hj,h1⟩,j',hV,h2⟩ := Qd5 h
  have := (hp i hi j hj h1).1
  have := (hn i hi j' hV h2).1
  simp_all
 ·by_contra h
  obtain ⟨j,hj,⟨i,hi,h1⟩,i',gg,h2⟩ := Qd6 h
  have := (hp i hi j hj h1).2
  have := (hn i' gg j hj h2).2
  simp_all
theorem QbP {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
  (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QbM ws w r d) :
  ∃ hr : r < ps.length,
   Qgs (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
 obtain ⟨hm,h1,h0,hu⟩ := hp
 rw [QaK (hf w hm)] at h1
 by_cases hr : r < ps.length
 ·rw [dite_eq_left hr] at h1
  rw [QaC (hf w hm),dite_eq_left hr] at h0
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
theorem Qcj {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (Qav ps ns) lanes v)
  {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
  (h : (Qc7 d (Qbz ws)).testBit (i*ns.length+j) = true) :
  q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
 obtain ⟨v,pv,r,pr⟩ := QdZ h
 obtain ⟨_,u1,d1⟩ := QbP hf pv
 obtain ⟨hr,u2,d2⟩ := QbP hf pr
 rw [Qcd hi hj] at u1 d1
 have hm : (ps[i],ns[j]) ∈ Qav ps ns := Qcd hi hj ▸ List.getElem_mem (Qck hi hj)
 have hm' := List.getElem_mem hr
 have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (Qav ps ns)[r].1 := by
  rw [d1.1, d2.1]; cases d <;> decide
 obtain ⟨dV,gh⟩ := QdY q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
 exact ⟨dV.trans d1.1,gh.trans d1.2⟩
theorem Qd0 {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaF M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaF M t ak) lanes v) :
  Qde (Qbi M t ak).length (QaZ M t ak).length
   (Qad (QaZ M t ak).length (Qbi M t ak).length) ws = true := by
 let ps := Qbi M t ak; let ns := QaZ M t ak
 let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
 let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
 apply Qep rows cols
 ·intro i hi j hj h
  have hh := Qcj (ps := ps) (ns := ns) (d := true) q hf hi hj h
  have gg : i < ps.length := hi
  have hV : j < ns.length := hj
  simpa [rows,cols,gg,hV] using hh
 ·intro i hi j hj h
  have hh := Qcj (ps := ps) (ns := ns) (d := false) q hf hi hj h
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
theorem Qff (ws : List W) : Qbc ws = Qan ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbc (w :: ws) = stP (Qbc ws)
   (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
  rw [e, Qcm, ih]
  simp only [Qa1, Qan]
  rfl
theorem Qd2 (dup : ℕ) (ws : List W) : Qbp dup ws = Qbb dup ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbp dup (w :: ws) = stP (Qbp dup ws)
   (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := rfl
  rw [e, Qcm, ih]
  simp only [Qa1, Qbb, Qbg, QeY, nbeq0]
  generalize Qbb dup ws = tail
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
theorem QkQ {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
 have h' : (a ||| (a >>> s)).testBit r = true := h
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
 exact h'
theorem QeO {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
  ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
 intro r h
 rcases QkQ h with h | h
 ·exact ha r h
 ·obtain ⟨t, ht⟩ := ha _ h
  refine ⟨c + t, ?_⟩
  have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
   show r + (c + t) * d = r + c * d + t * d
   rw [Nat.add_mul]; omega
  rw [e]; exact ht
theorem Qeu {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
 QeO (QeO (QeO (QeO (QeO (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem Qei {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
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
 have e : QaE n d = (Qad d n * 2 ^ d) >>> 1 := rfl
 rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, Qbt]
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
theorem Qe6 {n d : ℕ} {ws : List W} (h : Qde n d (Qad d n) ws = true) :
  Qdv d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) ws = true := by
 unfold Qdv
 simp only [Qcm, Qa1, Qff, Qd2]
 unfold Qde Qbz at h
 dsimp only at h
 rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
 obtain ⟨hr, hc⟩ := h
 generalize (Qbb (Qan ws).2 ws).1 = a1 at *
 generalize (Qbb (Qan ws).2 ws).2 = a2 at *
 have cw : ∀ a q : ℕ, (Nat.land a (Qak n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
  intro a q hq
  have j3 : (a &&& Qak n d).testBit q = true := hq
  rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at j3
  exact j3
 have dW : Nat.land (QaE n d) (Nat.land (rowT (Nat.xor (Qak n d) (QaE n d)) (Nat.land a1 (Qak n d)))
   (rowT (Nat.xor (Qak n d) (QaE n d)) (Nat.land a2 (Qak n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : (QaE n d &&& (rowT (Nat.xor (Qak n d) (QaE n d)) (Nat.land a1 (Qak n d)) &&&
   rowT (Nat.xor (Qak n d) (QaE n d)) (Nat.land a2 (Qak n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at dX
  obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := dX
  have hL : ∀ i < n, (Nat.xor (Qak n d) (QaE n d)).testBit (i * d + (d - 1)) = false := by
   intro i hi
   have e : (Nat.xor (Qak n d) (QaE n d)) = Qak n d ^^^ QaE n d := rfl
   have hlt : i * d + (d - 1) < n * d := by
    have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at this; omega
   rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  obtain ⟨j1, hj1, hx⟩ := Qei hd hL hi h1
  obtain ⟨j2, hj2, hy⟩ := Qei hd hL hi h2
  have b : (QbG (Qad d n) d a1 &&& QbG (Qad d n) d a2).testBit (i * d) = true := by
   simp only [QbG, Nat.testBit_land, Bool.and_eq_true, Qbt, QbB, Nat.mul_one]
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
  obtain ⟨t1, hx⟩ := Qeu h1
  obtain ⟨t2, hy⟩ := Qeu h2
  have tn : ∀ t, r + t * d < n * d → t < n := by
   intro t ht
   exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
  have b : (QbH n d a1 &&& QbH n d a2).testBit r = true := by
   simp only [QbH, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, QbB]
   exact ⟨⟨iy, t1, tn _ (cw _ _ hx).2, (cw _ _ hx).1⟩, iy, t2, tn _ (cw _ _ hy).2, (cw _ _ hy).1⟩
  rw [hc] at b; simp at b
 rw [dW, dY]
 cases Nat.beq (Nat.land a1 (Qak n d)) 0 <;> cases Nat.beq (Nat.land a2 (Qak n d)) 0 <;> rfl
theorem QkY (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
  (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e, ih]; rfl
theorem QdJ (M t : ℕ) (ak : List ℕ) :
  preD (Qbi M t ak).length (QaZ M t ak).length = (QbY (QaF M t ak)).length := by
 have e : QaF M t ak = Qav (Qbi M t ak) (QaZ M t ak) := rfl
 rw [QeI, e, QaJ]
 unfold preD
 cases h : Nat.ble (Nat.mul (Qbi M t ak).length (QaZ M t ak).length) 64
 ·have : ¬ (Qbi M t ak).length * (QaZ M t ak).length ≤ 64 := fun hh => by
   rw [← Nat.ble_eq] at hh
   exact Bool.false_ne_true (h.symm.trans hh)
  rw [if_neg this]
 ·have hh : (Qbi M t ak).length * (QaZ M t ak).length ≤ 64 := Nat.ble_eq.mp h
  rw [if_pos hh]
theorem Qfr (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qas, Qas]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qft (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qat, Qat]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qcs {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
  WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
 sub := h.sub
 hlo := by show w.lo >>> A.length = _; rw [h.hlo, Qfr]
 hhi := by show w.hi >>> A.length = _; rw [h.hhi, Qft]
 hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
 hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
 ha := h.ha
 hb := h.hb
 hc := h.hc
theorem QeE {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaO M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaO M t ak) lanes v) :
  Qde (Qbi M t ak).length (QaZ M t ak).length
   (Qad (QaZ M t ak).length (Qbi M t ak).length)
   (shW (preD (Qbi M t ak).length (QaZ M t ak).length) ws) = true := by
 rw [QdJ, QkY]
 have e : (ws.map fun w => (⟨w.tt, w.lo >>> (QbY (QaF M t ak)).length, w.hi >>> (QbY (QaF M t ak)).length,
   w.s0 >>> (QbY (QaF M t ak)).length, w.s1 >>> (QbY (QaF M t ak)).length, w.a, w.b, w.c⟩ : W)).map W.tt
   = ws.map W.tt := by
  rw [List.map_map]; rfl
 refine Qd0 (lanes := lanes) ?_ ?_
 ·rw [e]
  exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
 ·intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact Qcs (hf u hu)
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
theorem Qgv (D : ℕ) (ws : List W) :
  Qbc (shW D ws) = (Nat.shiftRight (Qbc ws).1 D, Nat.shiftRight (Qbc ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e1 : ∀ (v : W) (vs : List W), Qbc (v :: vs) =
    (v.s1 ||| (Qbc vs).1, (v.s1 &&& (Qbc vs).1) ||| (Qbc vs).2) := by
   intro v vs
   have h : Qbc (v :: vs) = stP (Qbc vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
   rw [h]; simp only [Qcm, Qa1]; rfl
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e2, e1, e1, ih]
  refine Prod.ext ?_ ?_
  ·exact (Nat.shiftRight_or_distrib).symm
  ·change ((w.s1 >>> D) &&& ((Qbc ws).1 >>> D)) ||| ((Qbc ws).2 >>> D) = ((w.s1 &&& (Qbc ws).1) ||| (Qbc ws).2) >>> D
   rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem QfE (D dup : ℕ) (ws : List W) :
  Qbp (Nat.shiftRight dup D) (shW D ws) =
   (Nat.shiftRight (Qbu (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (Qbu (Nat.pow 2 D) dup ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), Qbp dp (v :: vs) =
    stP (Qbp dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
  have f2 : ∀ (v : W) (vs : List W), Qbu (Nat.pow 2 D) dup (v :: vs) =
    stP (Qbu (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
      (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
  rw [e2, f1, f2, ih]
  simp only [Qcm, Qa1, bleS]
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
theorem Qe4 (d L H cm a3 D : ℕ) (ws : List W) :
  Qcw d L H cm a3 D ws = Qdv d L H cm a3 (shW D ws) := by
 unfold Qcw Qdv
 simp only [Qcm, Qa1]
 rw [Qgv]
 simp only [QfE]

def Qk1 (I : List W) : ℕ → List W :=
 List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
  (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def Qfo (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (Qk1 I m)), Qk1 I m⟩
theorem Qca {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
 subst e; exact h
theorem QbS (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
 have e : ndf x y = x ^^^ (x &&& y) := rfl
 rw [e, Nat.testBit_xor, Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> rfl
theorem Qa0 (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem QaL (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem Qfa (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem Qb3 (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
 apply Nat.exists_testBit_of_ne_zero
 intro e; subst e; exact Bool.noConfusion h
theorem Qlr {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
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
theorem Qej {n d x r : ℕ} (hd : 0 < d)
  (h : (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
 have hL : ∀ i < n, (Nat.xor (Qak n d) (QaE n d)).testBit (i * d + (d - 1)) = false := by
  intro i hi
  have hlt : i * d + (d - 1) < n * d := by
   have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
   rw [Nat.add_mul] at this; omega
  rw [Qfa, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
 generalize hz : Nat.shiftRight (Nat.land (QaE n d) (rowT (Nat.xor (Qak n d) (QaE n d)) x)) (Nat.pred d) = z at *
 have j5 : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
  intro k hk
  rw [← hz, Qb3, QaL, Bool.and_eq_true, kwTop_bit] at hk
  obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
  have e' : d - 1 + k = i * d + (d - 1) := e
  refine ⟨i, hi, by omega, ?_⟩
  have ik : (rowT (Nat.xor (Qak n d) (QaE n d)) x).testBit (d - 1 + k) = true := h2
  rw [e'] at ik
  exact Qei hd hL hi ik
 have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
 have h1 := Qlr hd z z Nat.lt_two_pow_self (fun k hk => by
  obtain ⟨i, _, e, _⟩ := j5 k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
 obtain ⟨i, hi, e, j, hj, hx⟩ := j5 _ h1
 have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
 refine ⟨?_, i * d + j, ?_, hx⟩
 ·rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
 ·rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem Qls {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * Qad d n < 2 ^ (n * d) ∧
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
   ·obtain ⟨j, hj, e⟩ := (Qbt d n i).mp hb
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
theorem Qev {n d x r : ℕ} (hd : 0 < d)
  (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
 have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [QaL]
  have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
   have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
   rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [this]; rfl
 obtain ⟨h1, h2⟩ := (Qls hd hc n).2 r h
 refine ⟨h1, ?_⟩
 rw [QaL, Bool.and_eq_true] at h2
 obtain ⟨t, ht⟩ := Qeu h2.2
 exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem QjA (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
 induction ws with
 | nil => intro acc; rfl
 | cons w ws ih =>
  intro acc
  have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
  rw [e, ih]; simp
theorem Qjy (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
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
theorem QjB (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
  vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
 induction vs with
 | nil => intros; rfl
 | cons v vs ih =>
  intro a b c e
  have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
  rw [h, ih]; rfl
theorem Qe0 (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
  (orF f vs a).testBit r = true := by
 induction vs with
 | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
 | cons v vs ih =>
  intro a h
  apply ih
  rw [Qa0, Bool.or_eq_true]
  rcases h with h | ⟨u, hu, hb⟩
  ·exact Or.inl (Or.inl h)
  ·rcases List.mem_cons.mp hu with rfl | hu
   ·exact Or.inl (Or.inr hb)
   ·exact Or.inr ⟨u, hu, hb⟩

theorem Qjj {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
  e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
  ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
 induction L with
 | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
 | cons z L ih =>
  intro c e h
  obtain ⟨h1, h2, h3⟩ := ih _ _ h
  rw [Qa0, QaL, Bool.or_eq_false_iff] at h1
  rw [Qa0, Bool.or_eq_true] at h2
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
theorem Qjz {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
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
theorem QeA {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
  (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
  (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
  (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
  (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
  (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
  Qe8 d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)
   fuel (L.map Prod.fst) A B C E = true := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro L A B C E hL hT hA hB hC hE
  have e : Qe8 d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)
   (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)
   (Qe8 d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
  rw [e, QjB]
  have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact Qe0 _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
   ·exact (he hk).elim
  have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact Qe0 _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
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
   exact Qe0 _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
  have gu := fun r => Qjj (r := r) L 0 0
  generalize orF V.p (L.map Prod.fst) 0 = a at *
  generalize orF V.m (L.map Prod.fst) 0 = b at *
  generalize orF V.c (L.map Prod.fst) 0 = c1 at *
  generalize dupF (L.map Prod.fst) 0 0 = c2 at *
  unfold vR0 vR1 vR2
  have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
   intro r hr h1 h2
   rw [QbS, Qa0, ga r hr h1 h2]
   cases hb : B.testBit r
   ·cases hc : C.testBit r
    ·rfl
    ·rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
  have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
   intro r hr h1 h2
   rw [QbS, Qa0, gb r hr h1 h2]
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
    rw [QbS, Qa0, Qa0, Bool.and_eq_true, kwFull_bit] at hr
    obtain ⟨hN, hr⟩ := hr
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rfl
  rw [cov]
  show vR3 d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qad d n) _ _ A B C E a b _ _ _ = true
  have ffp : ∀ r, (ndf (Qak n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
   intro r hr
   rw [QbS, Qa0, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rw [gm r hN h1 h2] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have ffn : ∀ r, (ndf (Qak n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
   intro r hr
   rw [QbS, Qa0, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gp r hN h1 h2] at hr; simp at hr
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have fon : ∀ r, (ndf (Qak n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
   intro r hr
   rw [QbS, Qa0, Qa0, Bool.and_eq_true, kwFull_bit] at hr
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
  have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = true := by
   intro r hr
   rw [Qa0, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hA r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qej hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa0, Bool.or_eq_true, QbS, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hC r' hx
     cases h1 : q.row (r' / d)
     ·rw [gb r' dZ h1 dY] at hb; exact Bool.noConfusion hb
     ·rfl
  have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = false := by
   intro r hr
   rw [Qa0, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hB r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qej hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa0, Bool.or_eq_true, QbS, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hE r' hx
     cases h1 : q.row (r' / d)
     ·rfl
     ·rw [ga r' dZ h1 dY] at hb; exact Bool.noConfusion hb
  have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fn (ndf A a)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = true := by
   intro r hr
   rw [Qa0, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hC r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qev hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa0, Bool.or_eq_true, QbS, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hA r' hx
     cases h1 : q.col (r' % d)
     ·rw [ga r' dZ dW h1] at hb; exact Bool.noConfusion hb
     ·rfl
  have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fp (ndf B b)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = false := by
   intro r hr
   rw [Qa0, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hE r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qev hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa0, Bool.or_eq_true, QbS, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hB r' hx
     cases h1 : q.col (r' % d)
     ·rfl
     ·rw [gb r' dZ dW h1] at hb; exact Bool.noConfusion hb
  generalize Nat.lor A (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
  generalize Nat.lor B (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
  generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fn (ndf A a))) = C' at *
  generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.lor fp (ndf B b))) = E' at *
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
   rw [Qjy, List.append_nil]
   have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map, List.map_map]; rfl
   rw [e2]
   apply ih
   ·intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply Qjz (hL x hx)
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
theorem QeX {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset)
  (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 != w.tt.testBit (Qav ps ns)[r].2) else false)
  (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 && !w.tt.testBit (Qav ps ns)[r].2) else false) :
  QfD fuel ns.length (Nat.xor (Qak ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
   (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length) D ws = true := by
 have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
   (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
  intro r hr
  have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have b : r % ns.length < ns.length := Nat.mod_lt _ hd
  have e := Qcd a b
  have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
  refine ⟨by rw [QaJ]; exact hr, ?_⟩
  rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
  congr 1; exact er.symm
 have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [Qb3, h0 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
 have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [Qb3, Qfa, h0 w hw, h1 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaJ]; exact hc), dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
 have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [Qb3, h0 w hw, dite_eq_left h, e]; rfl
 have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [Qb3, Qfa, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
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
 unfold QfD
 rw [Qcm, QjA, Qff, List.append_nil]

 have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
   (Nat.shiftRight (ndf (Qan ws).1 (Qan ws).2) D).testBit r = true →
   (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
    ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
  intro w hw r hN hs hU
  rw [Qb3, QbS, Bool.and_eq_true] at hU
  have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
   intro t ht hb
   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
   by_contra bD
   have := QcU hu hw (fun e => bD (by rw [e])) (es u hu r hb hN) hs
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
 apply QeA hd (qdOf q)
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
    rw [Qa0, hp]; rfl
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
    rw [Qa0, hp, Bool.or_true]
 ·intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
 all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem Qe3 {M ac k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (hf : ∀ v ∈ ws, WWF M (QaO M ac (List.range 36)) lanes v)
  (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaO M ac (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdu M ac k ws = true := by
 unfold Qdu
 simp only [Qa1]
 cases hb : Nat.beq k (Nat.succ (lenW ws))
 ·rfl
 ·obtain ⟨q⟩ := h hb
  have e1 : Qcw (QaZ M ac (List.range 36)).length
    (Nat.xor (Qak (Qbi M ac (List.range 36)).length (QaZ M ac (List.range 36)).length) (QaE (Qbi M ac (List.range 36)).length (QaZ M ac (List.range 36)).length))
    (QaE (Qbi M ac (List.range 36)).length (QaZ M ac (List.range 36)).length) (Nat.sub (Nat.pow 2 (QaZ M ac (List.range 36)).length) 1)
    (Qak (Qbi M ac (List.range 36)).length (QaZ M ac (List.range 36)).length)
    (preD (Qbi M ac (List.range 36)).length (QaZ M ac (List.range 36)).length) ws = true := by
   rw [Qe4]; exact Qe6 (QeE q hf)
  rw [e1]
  cases hd : Nat.ble 1 (QaZ M ac (List.range 36)).length
  ·rfl
  replace hd := Nat.ble_eq.mp hd
  show QfD 4 _ _ _ _ _ _ _ ws = true
  have e0 : QaF M ac (List.range 36) = Qav (Qbi M ac (List.range 36)) (QaZ M ac (List.range 36)) := rfl
  have q' : Q2Fact (Qav (Qbi M ac (List.range 36)) (QaZ M ac (List.range 36))) (ws.map W.tt).toFinset :=
   ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
  refine QeX (ps := Qbi M ac (List.range 36)) (ns := QaZ M ac (List.range 36)) hd 4 q' ?_ ?_
  ·intro w hw r
   have := QaK (Qcs (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdJ] at this
   exact this
  ·intro w hw r
   have := QaC (Qcs (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdJ] at this
   exact this

def PQ (M t p q : ℕ) : Prop := M.testBit p = true ∧ t.testBit p = true ∧ M.testBit q = true ∧ t.testBit q = false

structure Own (M t : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (pol : ℕ → Bool) : Prop where
 mem : ∀ p q, PQ M t p q → f p q ∈ s ∧ QDir (pol (f p q)) (f p q) p q
 rect : ∀ p q p' q', PQ M t p q → PQ M t p' q' → f p q = f p' q' → f p q' = f p q
theorem QjH {M a b z : ℕ} (hz : z ∈ bopM M a b) (e : Bool) :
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
theorem QeG {M t a b z : ℕ} {r : Finset ℕ} {f' : ℕ → ℕ → ℕ} {pol' : ℕ → Bool}
  (na : a ∉ r) (nb : b ∉ r) (aT : a ≠ b) (hz : z ∈ bopM M a b) (old : Own M t (insert z r) f' pol') :
  ∃ f, Own M t (insert a (insert b r)) f (fun w => if w = a ∨ w = b then pol' z else pol' w) := by
 obtain ⟨D, hD, hc⟩ := QjH hz (pol' z)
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
  have fc := QaB ht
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
   obtain ⟨f, hf⟩ := QeG na nb aT hz fg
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
  have fc := QaB ht
  have hi := Finset.card_insert_of_notMem bN
  rw [hi] at fc
  rw [List.length_cons] at hc
  rcases bA with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hm' : ∀ w ∈ insert z r, ¬ QDir true w p0 q0 := by
    intro w hw hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    ·rcases Qds hz hq with h | h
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
     obtain ⟨f, hf⟩ := QeG ha hb aT hz fg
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
theorem Qdx (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) : ∀ (ws : List W) (acc : List ℕ) (a b : ℕ), ∃ A B,
  covK g k ws acc a b = k ((ws.map g).reverse ++ acc) A B ∧
  (∀ r, A.testBit r = true ↔ a.testBit r = true ∨ ∃ w ∈ ws, (g w).testBit r = true) ∧
  (∀ r, B.testBit r = false → b.testBit r = false ∧ (a.testBit r = true → ∀ w ∈ ws, (g w).testBit r = false) ∧
   ∀ w ∈ ws, ∀ w' ∈ ws, (g w).testBit r = true → (g w').testBit r = true → w = w')
 | [], acc, a, b => ⟨a, b, rfl, by simp, by simp⟩
 | w :: ws, acc, a, b => by
  obtain ⟨A, B, h1, h2, h3⟩ := Qdx g k ws (g w :: acc) (Nat.lor a (g w)) (Nat.lor b (Nat.land a (g w)))
  refine ⟨A, B, ?_, ?_, ?_⟩
  ·have e : covK g k (w :: ws) acc a b = stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' =>
    stT (Nat.lor a x) fun a' => covK g k ws (x :: acc) a' b' := rfl
   rw [e, Qa1, Qa1, Qa1, h1]; simp
  ·intro r
   rw [h2, Qa0, Bool.or_eq_true]
   simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  ·intro r hr
   obtain ⟨g1, g2, g3⟩ := h3 r hr
   rw [Qa0, Bool.or_eq_false_iff, QaL] at g1
   obtain ⟨g1, g4⟩ := g1
   have g5 : (g w).testBit r = true → ∀ w' ∈ ws, (g w').testBit r = false := fun h =>
    g2 (by rw [Qa0, h, Bool.or_true])
   refine ⟨g1, fun ha => ?_, ?_⟩
   ·rw [ha, Bool.true_and] at g4
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    ·exact g4
    ·exact g2 (by rw [Qa0, ha, Bool.true_or]) w' hw'
   ·intro u hu v hv h h'
    rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
    ·rfl
    ·exact absurd h' (by rw [g5 h v hv1]; exact Bool.false_ne_true)
    ·exact absurd h (by rw [g5 h' u hu1]; exact Bool.false_ne_true)
    ·exact g3 u hu1 v hv1 h h'
theorem Qdf {n d U : ℕ} (hd : 0 < d) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r) :
  ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), (xs.map Prod.fst).Nodup →
   (∀ p ∈ xs, ∀ r, p.2.testBit r = true → U.testBit r = true → r < n * d ∧ F r = p.1) →
   (∀ p ∈ xs, ∀ r, acc.testBit r = true → F r ≠ p.1) →
   hDis d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qad d n) U (xs.map Prod.snd) acc = true
 | [], _, _, _, _ => rfl
 | p :: xs, acc, hn, h1, h2 => by
  rw [List.map_cons, List.nodup_cons] at hn
  have e : ∀ L H cm RS, hDis d L H cm RS U ((p :: xs).map Prod.snd) acc = stT (Nat.land p.2 U) fun f =>
   Bool.rec (motive := fun _ => Bool)
    (stT (Nat.land (rowS d L H cm f) (colS d cm RS f)) fun h =>
     Bool.rec (motive := fun _ => Bool) false (stT (Nat.lor acc h) (hDis d L H cm RS U (xs.map Prod.snd))) (Nat.beq (Nat.land acc h) 0))
    (hDis d L H cm RS U (xs.map Prod.snd) acc) (Nat.beq f 0) := fun _ _ _ _ => rfl
  rw [e, Qa1]
  cases hf : Nat.beq (Nat.land p.2 U) 0
  ·show stT _ _ = true
   rw [Qa1]
   have hh : ∀ r, (Nat.land (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.land p.2 U))).testBit r = true → F r = p.1 := by
    intro r h
    rw [QaL, Bool.and_eq_true] at h
    obtain ⟨_, r1, e1, b1⟩ := Qej hd h.1
    obtain ⟨_, r2, e2, b2⟩ := Qev hd h.2
    rw [QaL, Bool.and_eq_true] at b1 b2
    obtain ⟨l1, f1⟩ := h1 p List.mem_cons_self r1 b1.1 b1.2
    obtain ⟨l2, f2⟩ := h1 p List.mem_cons_self r2 b2.1 b2.2
    have := hr r1 r2 l1 l2 (f1.trans f2.symm)
    rw [e1, e2, Nat.mul_comm, Nat.div_add_mod] at this
    exact this.trans f1
   have hz : Nat.beq (Nat.land acc (Nat.land (rowS d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qad d n) (Nat.land p.2 U)))) 0 = true := by
    by_contra hc
    obtain ⟨r, hr'⟩ := bne0 (Bool.eq_false_iff.mpr hc)
    rw [QaL, Bool.and_eq_true] at hr'
    exact h2 p List.mem_cons_self r hr'.1 (hh r hr'.2)
   rw [hz]
   show stT _ _ = true
   rw [Qa1]
   refine Qdf hd F hr xs _ hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
   intro q hq r h
   rw [Qa0, Bool.or_eq_true] at h
   rcases h with h | h
   ·exact h2 q (List.mem_cons_of_mem _ hq) r h
   ·intro he
    exact hn.1 (List.mem_map.mpr ⟨q, hq, by rw [← he, hh r h]⟩)
  ·exact Qdf hd F hr xs acc hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
theorem Qc6 {n d : ℕ} (hd : 0 < d) {ws : List W} {g : W → ℕ} (aR : (ws.map W.tt).Nodup) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r)
  (hB : ∀ w ∈ ws, ∀ r, (g w).testBit r = true → r < n * d)
  (hO : ∀ r < n * d, ∃ w ∈ ws, w.tt = F r ∧ (g w).testBit r = true) :
  covK g (rEnd d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1) (Qak n d) (Qad d n)) ws [] 0 0 = true := by
 obtain ⟨A, B, h1, h2, h3⟩ := Qdx g (rEnd d (Nat.xor (Qak n d) (QaE n d)) (QaE n d) (Nat.sub (Nat.pow 2 d) 1)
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
 rw [Qa1]
 have e : (ws.map g).reverse = ((ws.map fun w => (w.tt, g w)).reverse).map Prod.snd := by simp [List.map_reverse, Function.comp_def]
 rw [e]
 apply Qdf hd F hr
 ·rw [List.map_reverse, List.nodup_reverse]; simpa [Function.comp_def] using aR
 ·intro p hp r h hU
  rw [List.mem_reverse, List.mem_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hl := hB w hw r h
  rw [QbS, Bool.and_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨w0, dt, e0, b0⟩ := hO r hl
  have := (h3 r hU.2).2.2 w hw w0 dt h b0
  exact ⟨hl, by rw [← e0, this]⟩
 ·intro p _ r h; simp at h
theorem QlB {D U : ℕ} (w : W) (r : ℕ) : (gCol D U w).testBit r =
    (((gPos D w).testBit r && !((Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) != 0)) ||
     ((Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r && !((Nat.land (gPos D w) U) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gCol vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not]
  cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 <;> simp [Qa0]
theorem Qgi {D V : ℕ} (g : W → ℕ) (w : W) (r : ℕ) : (gNx D V g w).testBit r =
    ((((g w).testBit r && (gPos D w).testBit r) && !((Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) != 0)) ||
     (((g w).testBit r && (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r) && !((Nat.land (Nat.land (g w) (gPos D w)) V) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gNx vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not, Qa1, ← QaL, ← QaL]
  cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight w.s0 D)) V) 0 <;>
    cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) 0 <;> simp [Qa0]
theorem rr_of {M t k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W} {zs : List ℕ} (aR : (ws.map W.tt).Nodup)
  (hf : ∀ v ∈ ws, WWF M (QaO M t (List.range 36)) lanes v)
  (hp : ∀ pq ∈ QaO M t (List.range 36), PQ M t pq.1 pq.2)
  (h : Qam (bopM M) (uopM M) t zs (ws.map W.tt).toFinset) (bv : zs.length ≤ k)
  (hQ : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaO M t (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdt (2 ^ (QaO M t (List.range 36)).length - 1) M t k ws = true := by
 have cF : (ws.map W.tt).toFinset.card = ws.length := by
  rw [List.toFinset_card_of_nodup aR, List.length_map]
 have hc := QaB h
 rw [cF] at hc
 have e0 : QaF M t (List.range 36) = Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36)) := rfl
 have b1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (preD (Qbi M t (List.range 36)).length (QaZ M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36)))[r].1 !=
    w.tt.testBit (Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaK (Qcs (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdJ] at this
  exact this
 have b0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (preD (Qbi M t (List.range 36)).length (QaZ M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36)))[r].1 &&
    !w.tt.testBit (Qav (Qbi M t (List.range 36)) (QaZ M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaC (Qcs (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdJ] at this
  exact this
 have pq : ∀ p ∈ Qbi M t (List.range 36), ∀ q ∈ QaZ M t (List.range 36), PQ M t p q := by
  intro p hp q hq
  simp only [Qbi, QaZ, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp hq
  exact ⟨hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩
 generalize hD : preD (Qbi M t (List.range 36)).length (QaZ M t (List.range 36)).length = D at b1 b0

 have key : 0 < (QaZ M t (List.range 36)).length → ∀ f pol, Own M t (ws.map W.tt).toFinset f pol →
   ((∀ w, pol w = true) → rrG Qfd M t ws = true) ∧ rrG Qfc M t ws = true := by
  intro hd f pol ho
  have hb : Nat.ble 1 (QaZ M t (List.range 36)).length = true := Nat.ble_eq.mpr hd
  unfold rrG Qfd Qfc
  simp only [Qa1]
  rw [hb, hD]
  generalize hps : Qbi M t (List.range 36) = ps at b1 b0 pq hd
  generalize hns : QaZ M t (List.range 36) = ns at b1 b0 pq hd
  have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
    (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∧
    PQ M t (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
   have b : r % ns.length < ns.length := Nat.mod_lt _ hd
   have e := Qcd a b
   have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
   rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
   exact ⟨by rw [QaJ]; exact hr, by congr 1; exact er.symm, pq _ (List.getElem_mem a) _ (List.getElem_mem b)⟩
  have lt0 : ∀ w ∈ ws, ∀ r, (gPos D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gPos, Qb3, b0 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
  have lt1 : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gAll, Qb3, b1 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaJ]; exact hc)] at hr; exact Bool.noConfusion hr
  have e0 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gPos D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gPos, Qb3, b0 w hw, dite_eq_left h, e]
  have e1 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gAll D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) != w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gAll, Qb3, b1 w hw, dite_eq_left h, e]
  have em : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = ((gAll D w).testBit r ^^ (gPos D w).testBit r) := by
   intro w _ r; rw [Qb3, Qfa, gAll, gPos, Qb3, Qb3]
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
   refine Qc6 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec lt0 ?_
   intro r hr
   obtain ⟨w, hw, e, q⟩ := own r hr
   refine ⟨w, hw, e, ?_⟩
   rw [jf] at q
   rw [e0 w hw r hr, q.1, q.2]; rfl
  ·obtain ⟨A, B, c1, c2, c3⟩ := Qdx (gAll D) (fun _ a b => stT (ndf a b) fun U =>
    Bool.rec (motive := fun _ => Bool) false
     (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd ns.length (Nat.xor (Qak ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length)) ws [] 0 0) ws [] 0 0)
     (covK (gCol D U) (rEnd ns.length (Nat.xor (Qak ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length)) ws [] 0 0)) ws [] 0 0
   show covK (gAll D) _ ws [] 0 0 = true
   simp only [Qa1] at c1 ⊢
   rw [c1]
   have un : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → (ndf A B).testBit r = true →
     r < ps.length * ns.length ∧ QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    have hl := lt1 w hw r h
    rw [QbS, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q⟩ := own r hl
    have b : (gAll D w0).testBit r = true := by
     rw [e1 w0 dt r hl, q.1, q.2]; cases pol w0.tt <;> rfl
    rw [(c3 r hU.2).2.2 w hw w0 dt h b]
    exact ⟨hl, q⟩
   have nz : ∀ x : ℕ, (x != 0) = true → ∃ r, x.testBit r = true := fun x hx =>
    Nat.exists_testBit_of_ne_zero (by simpa using hx)
   have hW : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → r < ps.length * ns.length := by
    intro w hw r h
    rw [QlB, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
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
    rw [QlB]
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
   have g2 := Qc6 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec hW (fun r hr => by
    obtain ⟨w, hw, e, _, b⟩ := jg r hr; exact ⟨w, hw, e, b⟩)
   rw [g2]
   obtain ⟨A', B', c1', _, c3'⟩ := Qdx (gCol D (ndf A B)) (fun _ a b => stT (ndf a b) fun V =>
    covK (gNx D V (gCol D (ndf A B))) (rEnd ns.length (Nat.xor (Qak ps.length ns.length) (QaE ps.length ns.length)) (QaE ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qak ps.length ns.length) (Qad ns.length ps.length)) ws [] 0 0) ws [] 0 0
   show covK (gCol D (ndf A B)) _ ws [] 0 0 = true
   simp only [Qa1] at c1' ⊢
   rw [c1']
   have un' : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → (ndf A' B').testBit r = true →
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    rw [QbS, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q, b⟩ := jg r (hW w hw r h)
    rw [(c3' r hU.2).2.2 w hw w0 dt h b]
    exact q
   refine Qc6 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec ?_ ?_
   ·intro w hw r h
    rw [Qgi, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact hW w hw r h.1.1
   ·intro r hr
    obtain ⟨w, hw, e, q, b⟩ := jg r hr
    refine ⟨w, hw, e, ?_⟩
    rw [Qgi, b, Bool.true_and, Bool.true_and]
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
 have nd : ∀ T, (0 < (QaZ M t (List.range 36)).length → rrG T M t ws = true) → rrG T M t ws = true := by
  intro T h
  by_cases hd : 0 < (QaZ M t (List.range 36)).length
  ·exact h hd
  ·have hb : Nat.ble 1 (QaZ M t (List.range 36)).length = false := by
    rw [Bool.eq_false_iff]; intro hh; exact hd (Nat.ble_eq.mp hh)
   unfold rrG; simp only [Qa1]; rw [hb]
 unfold Qdt
 rw [Qa1]
 cases h0 : Nat.beq (Nat.succ k) (lenW ws)
 ·cases h1 : Nat.beq k (lenW ws)
  ·exact Qe3 hf hQ
  ·cases h2 : Nat.beq (Qau false ws) (2 ^ (QaO M t (List.range 36)).length - 1)
   ·apply nd; intro hd
    rw [QdQ, Nat.beq_eq] at h1

    have ex : ∃ pq ∈ QaO M t (List.range 36), ∀ w ∈ ws, ¬ QDir true w.tt pq.1 pq.2 := by
     by_contra hc
     push_neg at hc
     have : Qau false ws = 2 ^ (QaO M t (List.range 36)).length - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [QbJ, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      ·rintro ⟨w, hw, h⟩
       have h' : w.s0.testBit r = true := h
       rw [QaC (hf w hw)] at h'
       by_contra hr
       rw [dite_eq_right hr] at h'; exact Bool.noConfusion h'
      ·intro hr
       obtain ⟨w, hw, q⟩ := hc _ (List.getElem_mem hr)
       refine ⟨w, hw, ?_⟩
       show w.s0.testBit r = true
       rw [QaC (hf w hw), dite_eq_left hr, q.1, q.2]; rfl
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
 ·rw [QdQ, Nat.beq_eq] at h0
  apply nd; intro hd
  obtain ⟨f, ho⟩ := own0 h (by rw [cF]; omega)
  exact (key hd f _ ho).1 (fun _ => rfl)
theorem Qd4 {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (dj : ac ≠ 0) (dk : ac ≠ M)
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (ed : ad = QaO M ac (List.range 36))
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbL (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
   (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
   QbR avM_fn lanes k pz ws →
   Qb0 (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k →
   Qb7 M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) k ls pz ws = true := by
 intro k; induction k with
 | zero =>
  intro ls pz zs ws aR _ _ aO bv
  have cC : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cC
  obtain ⟨x, rfl, hx⟩ := Qbd aR aO
  simp [Qb7, Qee, hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws aR _ _ aO bv
   exact Qci aR (QaG aO) bv
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws aR bu _ aO bv
    exact Qdm aR (fun w hw => (bu w hw).sub) dj dk (QaG aO) bv
   | succ k =>
    intro ls pz zs ws aR bu ax aO bv
    change (Qeo (2 ^ ad.length - 1) M ac (k + 3) ws && QfB M ac (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)
     (Qb7 M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)) ls pz ws) = true
    rw [Bool.and_eq_true]
    constructor
    ·have cF : (ws.map W.tt).toFinset.card = ws.length := by
      rw [List.toFinset_card_of_nodup aR, List.length_map]
     subst ed
     refine (Qe2 _ _ _ _ _).trans (rr_of aR bu hp (QaG aO) bv fun hq => ?_)
     rw [QdQ, Nat.beq_eq] at hq
     exact QeZ hp (QaG aO) (by omega)
    ·have i4 := Qfb M ac (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)
      (Qb7 M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)) ⟨ls, pz, ws⟩
     rw [i4, Bool.or_eq_true]
     by_cases hg : ws.map W.tt = [ac]
     ·left; simp [Qee, hg]
     ·right; rw [List.any_eq_true]
      obtain ⟨c, hc, zs', c4, cA, aP, hX, hY⟩ := Qfm hp bL aR bu ax aO bv hg
      exact ⟨c, hc, ih c.ls c.pz zs' c.ws cA aP hX hY c4⟩
def QaU (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * QaU tt ag
def QaT (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * QaT tt ag
lemma Qdc (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdS (QaU tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
 induction lanes with
 | nil => exact ⟨by simp [QaU], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaU
  have gi : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qaz]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaU tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
    rw [hm]; refine ⟨gi, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa9] using he
   | succ l =>
    rw [QaA]
    have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaU tt ag) / 64 =
      QaU tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qdb (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdS (QaT tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
 induction lanes with
 | nil => exact ⟨by simp [QaT], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaT
  have gi : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qaz]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaT tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
    rw [hm]; refine ⟨gi, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa9] using he
   | succ l =>
    rw [QaA]
    have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaT tt ag) / 64 =
      QaT tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qfl {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (bu : ∀ w ∈ ws, WWF M ad lanes w) (aI : ws.length ≤ 63) :
  sumC ws < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qae (sumC ws) l = Qal ws l ∧ Qal ws l ≤ ws.length := by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, Qal, Qcu], by simp [Qal]⟩⟩
 | cons w ag ih =>
  have bs := bu w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bu x (List.mem_cons_of_mem _ hx)
  have ⟨hZ, eQ⟩ := ih aG (by simp only [List.length_cons] at aI; omega)
  have ef := QaQ bs
  have du := QbV lanes.length w.c (sumC ag) ef.1 hZ (fun l hl => by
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
def Qaf : ℕ := 4434302556
lemma Qgh : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma Qbq (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
 rw [Qgh, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Qk2 (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map Qk2
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def QeS (M k : ℕ) : Prop := ¬ QbL (bopM M) (uopM M) (Qaf &&& M) k (avM M)
def Qef (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
 Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
 Nat.beq w.lo (loOf ad w.tt) && Nat.beq w.hi (hiOf ad w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (QaU w.tt lanes) && Nat.beq w.b (QaT w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOf ad w
 let hi := hiOf ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaU w lanes
 let b := QaT w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def Qbf : List ℕ → List ℕ → List ℕ
 | [], acc => acc.reverse
 | x :: xs, acc => if acc.contains x then Qbf xs acc else Qbf xs (x :: acc)
lemma Qfw {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (h : Qef M ad lanes w = true) : WWF M ad lanes w := by
 unfold Qef at h
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Qa9, QaP, Qeb] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a7, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
 refine ⟨a7, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
 ·rw [ha]; exact Qdc w.tt lanes
 ·rw [hb]; exact Qdb w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem QeN (W : List (List Bool)) (i r : ℕ) :
  (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem QaW (W : List (List Bool)) (i r : ℕ) :
  (beh W i).testBit r = (W.getD r []).getD i false := by
 rw [beh, QcF, QeN]
theorem QdB {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
 exact List.getElem_mem h
theorem QdC {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
 simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem QeL {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
  (step w g).getD i false = w.getD i false := by
 simp only [step, List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 ·rw [List.getElem?_append_left h]
 ·rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem QeM {w : List Bool} {g : Gate} :
  (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
 simp [step, List.getD_eq_getElem?_getD]
theorem QdP (W : List (List Bool)) (g : Gate) (r : ℕ) :
  (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < W.length
 ·simp [h]
 ·simp [h]
theorem Qe7 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
  (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaW, QaW, QdP]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]; rw [QeL (by rw [hl _ (QdB h)]; exact hi)]
 ·simp only [h, ↓reduceIte]; rw [QdC (Nat.le_of_not_lt h)]
theorem Qfx {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
  (hi : L ≤ i) : beh W i = 0 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaW, Nat.zero_testBit]
 by_cases h : r < W.length
 ·exact List.getD_eq_default _ _ (by rw [hl _ (QdB h)]; exact hi)
 ·rw [QdC (Nat.le_of_not_lt h)]; rfl
theorem Qjl {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
  (beh W i).testBit r = false := by
 rw [QaW, QdC (by omega)]; rfl
lemma QeJ {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_land, Qbq]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma Qfi {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Qbq]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def Qe1 (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem Qcf {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (g : Gate) (z : ℕ)
  (hz : ∀ r, (r < NM → z.testBit r =
    g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
   (NM ≤ r → z.testBit r = false)) :
  beh (W.map (fun w => step w g)) L = z := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaW, QdP]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]
  have := QeM (w := W.getD r []) (g := g)
  rw [hl _ (QdB h)] at this
  rw [this, (hz r).1 (hN ▸ h)]
 ·simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem Qfu {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (av : Finset ℕ) (ax : ∀ i, Qaw CELL_FULL av (beh W i))
  (g : Gate) (hg : Qe1 g) :
  ∃ z, (Qaw CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
    (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
   beh (W.map (fun w => step w g)) L = z := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨iz, aI⟩ := hg
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at iz
 simp only at aI
 have hi := Qjl hN
 have i0 : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [Qbq]; simp; omega
 have eR : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [Qbq]; simp; omega
 match inputs, aI with
 | [], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qcf hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
  ·refine ⟨0, Or.inl (Or.inl rfl), Qcf hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qcf hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
 | [i], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i, Or.inl (ax i), Qcf hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaW, GateOp.eval], hi i r⟩
  ·refine ⟨beh W i, Or.inl (ax i), Qcf hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaW, GateOp.eval], hi i r⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qcf hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaW, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | [i, j], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i &&& beh W j, ?_, Qcf hl hN _ _ ?_⟩
   ·by_cases cC : beh W i &&& beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i &&& beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·simp [jh] at cC
      ·left; rw [hi1, Nat.and_comm, QeJ (hi j)]; exact ax j
      ·rcases ax j with ji | hj1 | hjm
       ·simp [ji] at cC
       ·left; rw [hj1, QeJ (hi i)]; exact ax i
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.and_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaW, GateOp.eval], fun hr => by simp [hi i r hr]⟩
  ·refine ⟨beh W i ||| beh W j, ?_, Qcf hl hN _ _ ?_⟩
   ·by_cases cC : beh W i ||| beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i ||| beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·left; rw [jh, Nat.zero_or]; exact ax j
      ·rw [hi1, Nat.or_comm, Qfi (hi j)] at bR; exact absurd rfl bR
      ·rcases ax j with ji | hj1 | hjm
       ·left; rw [ji, Nat.or_zero]; exact ax i
       ·rw [hj1, Qfi (hi i)] at bR; exact absurd rfl bR
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.or_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaW, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qcf hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaW, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | _ :: _ :: _ :: _, h => simp at h
def QdA (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem Qfn (gs : List Gate) :
  ∀ W, QdA gs W = W.map (fun w => gs.foldl step w) := by
 induction gs with
 | nil => intro W; simp [QdA]
 | cons g gs ih => intro W; show QdA gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem QfA (gs : List Gate) (hg : ∀ g ∈ gs, Qe1 g)
  (dj : Qaf ≠ 0) (dk : Qaf ≠ CELL_FULL) :
  ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
   (∀ i, Qaw CELL_FULL av (beh W i)) → ∀ o, beh (QdA gs W) o = Qaf →
   QbL (bopM CELL_FULL) (uopM CELL_FULL) Qaf gs.length av := by
 induction gs with
 | nil =>
  intro L W av _ _ ax o ho
  rcases (ho ▸ ax o) with h0 | h1 | hmem
  ·exact absurd h0 dj
  ·exact absurd h1 dk
  ·exact hmem
 | cons g gs ih =>
  intro L W av hl hN ax o ho
  obtain ⟨z, hz, jj⟩ := Qfu hl hN av ax g (hg g (by simp))
  have jk : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
   intro w hw; obtain ⟨w0, dt, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 dt]
  have dZ : (W.map (fun w => step w g)).length = NM := by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a, ha, b, hb, aT, hz⟩ | ⟨a, ha, hz⟩
  ·have aL : ∀ i, Qaw CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact hin
    ·rw [Qe7 hl g hi]; exact ax i
   exact Or.inl (ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ av jk dZ aL o ho)
  ·have aL : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe7 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
  ·have aL : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe7 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inr ⟨a, ha, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
lemma Qlz : X_FULL.length = NM := by decide +kernel
lemma Qgg : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma Qb2 : Qaf ≠ 0 ∧ Qaf ≠ CELL_FULL ∧ Qaf &&& CELL_FULL = Qaf := by decide +kernel
lemma Qjh : (List.range 12).all (fun i =>
  let x := beh X_FULL i
  Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma Qji : enc (allCells.map (fun p => (4434302556 : ℕ).testBit (6 * p.1.val + p.2.val))) = Qaf := by decide +kernel
def QaM (i j w : Nat) : Nat :=
 if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem Qdk (i j w k : Nat) :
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
def Qai : List (Nat × Nat) → Nat → Nat
 | [], w => w
 | (i,j)::xs, w => QaM i j (Qai xs w)
def Qcc : List (Nat × Nat) → Equiv.Perm Nat
 | [] => Equiv.refl _
 | (i,j)::xs => (Equiv.swap i j).trans (Qcc xs)
theorem Qba (xs : List (Nat × Nat)) (w k : Nat) :
  (Qai xs w).testBit k = w.testBit (Qcc xs k) := by
 induction xs generalizing k with
 | nil => rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Qdk i j _ k).trans (ih _)
theorem Qdo (xs : List (Nat × Nat)) : Function.Injective (Qai xs) := by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩ := (Qcc xs).surjective k
 simpa only [Qba] using congrArg (fun z : Nat => z.testBit j) eq
theorem Qdp (xs : List (Nat × Nat)) (a b : Nat) :
  Qai xs (a &&& b) = Qai xs a &&& Qai xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qba, Nat.testBit_land]
theorem QdM (xs : List (Nat × Nat)) (a b : Nat) :
  Qai xs (a ||| b) = Qai xs a ||| Qai xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qba, Nat.testBit_lor]
theorem Qdn (xs : List (Nat × Nat)) (a b : Nat) :
  Qai xs (a ^^^ b) = Qai xs a ^^^ Qai xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qba, Nat.testBit_xor]
theorem Qc9 (xs : List (Nat × Nat)) : Qai xs 0 = 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [Qba]
theorem QcV (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
  QbL (bopM m) (uopM m) g k s →
  QbL (bopM (Qai xs m)) (uopM (Qai xs m))
   (Qai xs g) k (s.image (Qai xs)) := by
 let f := Qai xs
 have fi : Function.Injective f := Qdo xs
 have z0 : f 0 = 0 := Qc9 xs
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
    ·exact Finset.mem_insert.mpr (Or.inl (Qdp xs a b))
    ·rcases Finset.mem_singleton.mp h with rfl
     exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (QdM xs a b)))
   ·simpa only [Finset.image_insert] using ih _ next
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
    ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_singleton.mp member with rfl
    exact Finset.mem_singleton.mpr (Qdn xs m a)
   ·simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Qaq (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
 ¬ QbL (bopM M) (uopM M) (Qaf &&& M) k (avMA M A)
def Qem : List ℕ → ℕ → List ℕ
 | [], _ => []
 | x :: xs, am => if am % 2 = 1 then x :: Qem xs (am / 2) else Qem xs (am / 2)
def inpA (am : ℕ) : List ℕ := Qem INP_ALL am
theorem Qdl {M k : ℕ} (h : Qaq M INP_ALL k) : QeS M k := h
theorem Qgr {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
 intro x hx
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
 exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem QcG {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
  (h' : Qaq M A' k) : Qaq M A k :=
 fun hb => h' (Qbr hb (Qgr h))
theorem QbT {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
  (h' : Qaq M A' k) : Qaq M A k :=
 QcG (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def QbD (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
 ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
  ¬ Qb0 (bopM M) (uopM M) (Qaf &&& M) 0 zs S
theorem Qbl {M K : ℕ} {A : List ℕ} (h : QbD M A K []) :
  Qaq M A K := by
 intro hb
 obtain ⟨zs, bv, S, hS, aO⟩ := Qd7 hb
 exact h zs S bv hS (fun _ hr => nomatch hr) aO
theorem QdX (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
  (hA : A.all (fun a => a == w || A'.contains a) = true)
  (h1 : QbD M A' K req) (h2 : QbD M A K (w :: req)) : QbD M A K req := by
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
def QcB (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def Qco (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaO M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbf raw []).map (mkW ad lanes)
def Qcy (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) : Bool :=
 let ad := QaO M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land Qaf M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qao lanes.length) &&
 Nat.beq aq (QaN K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qaf p.1) 0 && !Nat.beq (Nat.land Qaf p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (Qef M ad lanes) &&
 A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem Qd3 {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
  {A req : List ℕ}
  (dc : Qcy M ac aw aj af aq K lanes inpw A = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (cp : ((inpw.sublists.filter (fun l => QcB M req l && Qbv aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qb7 M ac aw aj af K s.ls s.pz s.ws) = true) :
  QbD M A K req := by
 unfold Qcy at dc
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, Qa9, Qeb,
  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at dc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eg, bq⟩, ib⟩, ic⟩, gj⟩, gk⟩, eh⟩, gl⟩, hK13⟩, ej⟩,
  hnd_inpw⟩, hwf_inpw⟩, dy⟩, hsub_inpw⟩ := dc
 have dj : ac ≠ 0 := fun he => by simp [he] at ib
 have dk : ac ≠ M := fun he => by simp [he] at ic
 let ad := QaO M ac (List.range NM)
 have cq : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := Qeh M ac (List.range NM)
 have cr : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbL (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
  Qfw (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have cv : Qb0 (bopM M) (uopM M) ac 0 zs (l.map W.tt).toFinset := fh ▸ aO
 have dz := QaG cv
 have eT : l.length ≤ K + 1 := by
  have := QaB dz
  rw [List.toFinset_card_of_nodup cG, List.length_map] at this; omega
 have jo := Qda K lanes (by omega)
  (fun p hp => ⟨(c5 p hp).1, by have := (c5 p hp).2; omega⟩)
 have dl := Qfl cs (by omega)
 have dq := Qaj lanes.length (QaN K lanes) (sumC l) jo.1 dl.1 (fun idx bW => by
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bW]; exact List.getElem_mem bW
  have := c5 _ hmem
  rw [jo.2 idx bW, (dl.2 idx bW).1]; have := (dl.2 idx bW).2; omega)
 have en : QbR (fun M' => avMA M' A) lanes K (aq - sumC l) l := by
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
  exact QbK (avM_fn := fun M' => avMA M' A) cr cG cs en dz c6
 have bD : l.isEmpty = false := by
  cases hl : l
  ·exfalso
   have h1 := Qbm cq cs dz
   rw [hl, Qb8] at h1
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
       rw [Nat.testBit_land, Qbq] at this; simp [hb'] at this; exact this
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
       rw [Nat.testBit_land, Qbq] at this; simp [hb'] at this; exact this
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
 have bA : Qbv aj af aq K l = true := by
  unfold Qbv
  simp only [bD, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Qa9]
  refine ⟨⟨⟨eT, ii⟩, ?_⟩, ?_⟩
  ·rw [gk]
   cases aI : Nat.beq l.length (K + 1)
   ·simp only [Bool.not_false]; exact Qbm cq cs dz
   ·simp only [Bool.not_true]; exact Qbn cq cG cs dz c6 (Nat.beq_eq.mp aI)
  ·split_ifs with h
   ·rw [gk]; exact Qcl cq cG cs dz c6 h
   ·rfl
 have gv : QcB M req l = true := by
  simp only [QcB, List.all_eq_true, Qa9, List.contains_iff_mem]
  intro r hr
  have j8 := eS r hr
  rw [← fh] at j8
  exact List.mem_toFinset.mp j8
 have eV : l ∈ inpw.sublists.filter (fun l => QcB M req l && Qbv aj af aq K l) :=
  List.mem_filter.mpr ⟨gq, by simp [gv, bA]⟩
 have h1 := Qd4 (avM_fn := fun M' => avMA M' A) dj dk cq rfl cr K 0
  (aq - sumC l) zs l cG cs en cv c6
 rw [← gj, ← gk, ← eh] at h1
 have h2 := List.all_eq_true.mp cp ⟨0, Nat.sub aq (sumC l), l⟩ (List.mem_map.mpr ⟨l, eV, rfl⟩)
 change !Qb7 M ac aw aj af K 0 (aq - sumC l) l = true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
 cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
  (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem QkX (i j w : ℕ) : swF i j w = QaM i j w := by
 have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
  intro a
  change 1 &&& (w >>> a) = _
  rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
 unfold swF QaM
 rw [key i, key j]
 cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Qjp (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = Qai xs w := by
 induction xs with
 | nil => rfl
 | cons p xs ih =>
  obtain ⟨i, j⟩ := p
  change swF i j (pgF xs w) = QaM i j (Qai xs w)
  rw [QkX, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
 !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
 Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land Qaf M)) (Nat.land Qaf M') &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem Qfk (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
  (hc : tbC xs M M' A A' = true) (h : Qaq M' A' k) : Qaq M A k := by
 intro hb
 simp only [tbC, Bool.and_eq_true, Nat.beq_eq, Qjp, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := QcV xs M (Qaf &&& M) k (avMA M A) hb
 have hT' : Qai xs (Qaf &&& M) = Qaf &&& M' := hT
 rw [hM, hT'] at hb'
 refine h (Qbr hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, Qjp] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (Qai xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (Qai xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def QaY (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
 let ad := QaO M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land Qaf M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qao lanes.length) &&
 Nat.beq aq (QaN K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qaf p.1) 0 && !Nat.beq (Nat.land Qaf p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem Qea (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) :
  Qcy M ac aw aj af aq K lanes inpw A =
   (QaY M ac aw aj af aq K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (Qef M (QaO M ac (List.range NM)) lanes) &&
   A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
   inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem Qdj : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ Qbf xs acc ↔ y ∈ xs ∨ y ∈ acc := by
 intro xs
 induction xs with
 | nil => intro acc y; simp [Qbf]
 | cons x xs ih =>
  intro acc y
  by_cases hc : acc.contains x = true
  ·have hx : x ∈ acc := List.contains_iff_mem.mp hc
   rw [Qbf, if_pos hc, ih, List.mem_cons]
   constructor
   ·rintro (h | h)
    ·exact Or.inl (Or.inr h)
    ·exact Or.inr h
   ·rintro ((rfl | h) | h)
    ·exact Or.inr hx
    ·exact Or.inl h
    ·exact Or.inr h
  ·rw [Qbf, if_neg hc, ih, List.mem_cons, List.mem_cons]
   tauto
theorem Qd9 : ∀ (xs acc : List ℕ), acc.Nodup → (Qbf xs acc).Nodup := by
 intro xs
 induction xs with
 | nil => intro acc h; rw [Qbf]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc : acc.contains x = true
  ·rw [Qbf, if_pos hc]; exact ih acc h
  ·rw [Qbf, if_neg hc]
   exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem Qlt (ad lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW ad lanes w).tt = w := rfl
theorem Qfq (ad lanes : List (ℕ × ℕ)) :
  ∀ L : List ℕ, (L.map (mkW ad lanes)).map W.tt = L := by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons, ih, Qlt]
theorem Qed (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  (Qco M ac lanes A).map W.tt =
   Qbf ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
 Qfq _ _ _
theorem Qfv {M : ℕ} {ad lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
  (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
  Qef M ad lanes (mkW ad lanes y) = true := by
 have e : Qef M ad lanes (mkW ad lanes y) =
   (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
   Nat.beq (loOf ad y) (loOf ad y) && Nat.beq (hiOf ad y) (hiOf ad y) &&
   Nat.beq (Nat.xor (loOf ad y) (hiOf ad y)) (Nat.xor (loOf ad y) (hiOf ad y)) &&
   Nat.beq (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y)))
    (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y))) &&
   Nat.beq (QaU y lanes) (QaU y lanes) && Nat.beq (QaT y lanes) (QaT y lanes) &&
   Nat.beq (Nat.lor (QaU y lanes) (QaT y lanes))
    (Nat.lor (QaU y lanes) (QaT y lanes))) := rfl
 rw [e, hy, h0, h1]
 simp [Nat.beq_refl]
theorem QdO {M ac : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
  (hw : w ∈ Qco M ac lanes A) :
  ∃ x ∈ A, w = mkW (QaO M ac (List.range NM)) lanes (Nat.land x M) ∧
   Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
 simp only [Qco, List.mem_map] at hw
 obtain ⟨y, hy, rfl⟩ := hw
 have h := (Qdj _ [] y).mp hy
 simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
 exact ⟨x, hx, rfl, h0, h1⟩
theorem Qew {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
  (h : QaY M ac aw aj af aq K lanes = true) :
  Qcy M ac aw aj af aq K lanes (Qco M ac lanes A) A = true := by
 rw [Qea, h, Bool.true_and]
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
 refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
 ·rw [Qed]; exact Qd9 _ _ List.nodup_nil
 ·intro w hw
  obtain ⟨x, _, rfl, h0, h1⟩ := QdO hw
  exact Qfv (by rw [Qa9, Qa9, Nat.and_assoc, Nat.and_self]) h0 h1
 ·intro x hx
  show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
   ((Qco M ac lanes A).map W.tt).contains (Nat.land x M)) = true
  rw [Qed]
  cases h0 : Nat.beq (Nat.land x M) 0
  ·cases h1 : Nat.beq (Nat.land x M) M
   ·simp only [Bool.false_or]
    apply List.contains_iff_mem.mpr
    apply (Qdj _ _ _).mpr
    left
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
   ·simp
  ·simp
 ·intro w hw
  obtain ⟨x, hx, rfl, _, _⟩ := QdO hw
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem QdH {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : QaY M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (cp : (((Qco M ac lanes A).sublists.filter
   (fun l => QcB M req l && Qbv aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qb7 M ac aw aj af K s.ls s.pz s.ws) = true) :
  QbD M A K req :=
 Qd3 (Qew dc) hL cp
lemma Qgt (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
 show (w.testBit i).toNat = (w >>> i) &&& 1
 rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
 rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def Qjc (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) ad
def Qjg (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) ad
theorem Qjb (ad : List (ℕ × ℕ)) (w : ℕ) : Qjc ad w = loOf ad w := by
 unfold loOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : Qjc (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (Qjc t w)) := rfl
  rw [e, ih, ← Qgt]; rfl
theorem Qjf (ad : List (ℕ × ℕ)) (w : ℕ) : Qjg ad w = hiOf ad w := by
 unfold hiOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : Qjg (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (Qjg t w)) := rfl
  rw [e, ih, ← Qgt]; rfl
def mkWS (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := Qjc ad w
 let hi := Qjg ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaU w lanes
 let b := QaT w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem Qga (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS ad lanes = mkW ad lanes := by
 funext w; unfold mkWS mkW; simp only [Qjb, Qjf]
def QbZ (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaO M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbf raw []).map (mkWS ad lanes)
theorem Qfp (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  QbZ M ac lanes A = Qco M ac lanes A := by
 unfold QbZ Qco; simp only [Qga]
theorem QaS {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : QaY M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (cp : (((QbZ M ac lanes A).sublists.filter
   (fun l => QcB M req l && Qbv aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !Qb7 M ac aw aj af K s.ls s.pz s.ws) = true) :
  QbD M A K req :=
 QdH dc hL (by rw [← Qfp]; exact cp)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := Qgm ha hl
theorem QbX {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : Qaq M A K) :
  QbD M A K req := by
 intro zs S bv hS _ aO
 exact h (Qbr (Qdg (QbU (QaG aO)) bv) hS)
abbrev X (m a k : ℕ) := Qaq m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := QbD m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (aj : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
 List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
  (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj))
  (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem Qjo (aj : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq aj [] acc X out =
  Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj) := rfl
theorem QeU (aj : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq aj (w :: rem) acc X out =
  rq aj rem acc X (rq aj rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
 have h : rq aj (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
  (fun Y => rq aj rem acc X (rq aj rem (w :: acc) Y out)) := rfl
 rw [h, Qa1]
theorem QfC (aj : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
  l ∈ out → l ∈ rq aj rem acc X out
 | [], acc, X, out, h => by
  rw [Qjo]
  cases Nat.beq (Nat.land X aj) aj
  ·exact h
  ·exact List.mem_cons_of_mem _ h
 | w :: rem, acc, X, out, h => by
  rw [QeU]
  exact QfC aj l rem _ _ _ (QfC aj l rem _ _ _ h)
theorem QkZ (aj : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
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
  rw [Qjo, Nat.beq_eq.mpr e]
  exact List.mem_cons_self
 | cons a _ ih =>
  intro acc X out cov
  rw [QeU]
  exact ih acc X _ cov
 | cons_cons a _ ih =>
  intro acc X out cov
  rw [QeU, List.reverse_cons, List.append_assoc]
  refine QfC aj _ _ _ _ _ (ih (a :: acc) _ out ?_)
  intro b hb
  have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
   Nat.testBit_lor X (a.s0 ||| a.s1) b
  rw [e1]
  rcases cov b hb with h | ⟨w, hw, h⟩
  ·left; rw [h]; rfl
  ·rcases List.mem_cons.mp hw with rfl | hw
   ·left; rw [h, Bool.or_true]
   ·exact Or.inr ⟨w, hw, h⟩
theorem QeH (d : Bool) (b : ℕ) : ∀ l : List W, (Qau d l).testBit b = true →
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
  ·obtain ⟨v, hv, h2⟩ := QeH d b l h
   exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def QcS (aj : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq aj I.reverse [] 0 []).filter p
theorem Qby {M aj af aq K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
  (h : ((QcS aj I (fun l => QcB M req l && Qbv aj af aq K l)).map g).all f = true) :
  ((I.sublists.filter (fun l => QcB M req l && Qbv aj af aq K l)).map g).all f = true := by
 rw [List.all_eq_true] at h ⊢
 intro s hs
 obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
 obtain ⟨hl1, jp⟩ := List.mem_filter.mp hl
 refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, jp⟩, rfl⟩)
 have a7 : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
 have bA : Qbv aj af aq K l = true := by
  rw [Bool.and_eq_true] at jp; exact jp.2
 have hc : ∃ d, Qau d l = aj := by
  unfold Qbv at bA
  simp only [Bool.and_eq_true] at bA
  exact ⟨_, Nat.beq_eq.mp bA.1.2⟩
 obtain ⟨d, hd⟩ := hc
 have := QkZ aj a7 [] 0 [] (by
  intro b hb
  rw [← hd] at hb
  obtain ⟨w, hw, h2⟩ := QeH d b l hb
  exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
 rwa [List.reverse_reverse, List.append_nil] at this
def Qdw (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 let ac := Qaf &&& M
 let aw := M ^^^ ac
 let aj := 2 ^ (QaO M ac (List.range NM)).length - 1
 let af := Qao lanes.length
 let aq := QaN K lanes
 let inpw := QbZ M ac lanes A
 QaY M ac aw aj af aq K lanes &&
  (((QcS aj inpw (fun l => QcB M req l && Qbv aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qb7 M ac aw aj af K s.ls s.pz s.ws))
theorem QeC {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1)) (h : Qdw M K lanes A req = true)
  : QbD M A K req := by
 simp only [Qdw, Bool.and_eq_true] at h
 exact QaS h.1 hL (Qby h.2)
theorem Qet (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
 induction a with
 | nil => simp [enc]
 | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem Qgj (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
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
theorem Qgk (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
 induction L with
 | nil => rfl
 | cons c L ih =>
  have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
  rw [e, ih, ← Qgt]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem Qlu (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
   Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
  have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
   unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qet, Qgj, ih, ← Qgt, List.length_map]; rfl
theorem Qlw (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
  have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
   unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qet, ih, Qgk, List.length_map]; rfl
theorem QdI (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
  (QbY P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
 unfold QbY; rw [List.map_map]
 apply List.map_congr_left; intro r hr
 simp only [Function.comp]
 rw [hx, dif_pos (Qge hr), List.getD_eq_getElem _ _ (Qge hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) k
  (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem Qlx (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
 induction Z with
 | nil => intro s; rfl
 | cons q Z ih =>
  intro s
  have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
   (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
  rw [e, Qa1, ih, List.map_cons, List.cons_append, hdL]
  cases hdP (p, q) <;> rfl
theorem Qly (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
 induction P with
 | nil => funext s; rfl
 | cons p P ih =>
  have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
  funext s; rw [e, ih, Qlx]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (QbY P ++ P) w =
  cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
 rw [Qgk, ← QdI P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qas P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbY P).map fun pq => w.testBit pq.1).length := by
  rw [QdI P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qas P w r), List.length_map]
 rw [this]; show enc ((QbY P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qet]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (QbY P ++ P) w =
  cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
 rw [Qgk, ← QdI P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qat P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbY P).map fun pq => w.testBit pq.2).length := by
  rw [QdI P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qat P w r), List.length_map]
 rw [this]; show enc ((QbY P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qet]
def szK (M t : ℕ) (ak : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
  (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) ak k
theorem QkW (M t : ℕ) (ak : List ℕ) : ∀ k, szK M t ak k =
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
  rw [e, ih, QcA]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
 st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
 st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
 st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (QaU x lanes) fun a => st (QaT x lanes) fun b =>
 st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem Qk0 (M t : ℕ) (ak : List ℕ) : QaF M t ak =
  pr0 (ak.filter fun b => M.testBit b && t.testBit b) (ak.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem QfF (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
 unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
  wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
   k (mkW (QbY (pr0 P Z) ++ pr0 P Z) lanes x) := by
 unfold wK mkW
 simp only [QcA, Qlu, Qlw]
 rw [loPre, hiPre, QfF]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem QkT (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
  wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
   k (xs.map (mkW (QbY (pr0 P Z) ++ pr0 P Z) lanes)) := by
 induction xs with
 | nil => intro k; rfl
 | cons x xs ih =>
  intro k
  have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
   wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
    fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
     fun w => k (w :: L) := rfl
  rw [e, ih, wK_eq]; rfl
def Qc3 (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 st (Nat.land Qaf M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
 lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
 st (2 ^ (IX.length + n) - 1) fun aj => st (Qao lanes.length) fun af => st (QaN K lanes) fun aq =>
 st (Nat.xor M t) fun ng =>
 lK (Qbf ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
 wsK P Z IX B F E lanes xs fun I =>
 (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land Qaf p.1) 0 && !Nat.beq (Nat.land Qaf p.1) p.1 &&
   Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
  (((QcS aj I (fun l => QcB M req l && Qbv aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qb7 M t ng aj af K s.ls s.pz s.ws))
theorem QfH (M t : ℕ) : (ixH (QaF M t (List.range NM)).length (hdL (QaF M t (List.range NM)) 0)).length + (QaF M t (List.range NM)).length =
  (QaO M t (List.range NM)).length := by
 have h := congrArg List.length (QdI (QaF M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (QaF M t (List.range NM)) 0)
  (fun r => Qas _ 0 r))
 rw [List.length_map, List.length_map] at h
 unfold QaO; rw [List.length_append, h]
theorem QlA {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : Qc3 M K lanes A req = true) :
  Qdw M K lanes A req = true := by
 unfold Qc3 at h
 simp only [QcA, QkW, lK_eq, Qly, QkT] at h
 rw [← QfF, ← Qk0, QfH] at h
 have e : QbY (QaF M (Nat.land Qaf M) (List.range NM)) ++ QaF M (Nat.land Qaf M) (List.range NM) =
  QaO M (Nat.land Qaf M) (List.range NM) := rfl
 rw [e, ← Qga] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
 have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
 unfold Qdw QaY
 simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := Qjm
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  D a ((m,k+1)::ls) := cc (QbT hx h) t
theorem xx {m a k ls} (h : D a ls) (v : Qc3 m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
 Qbl (QeC h (QlA v))
theorem zz {m a k q ls} (h : D a ls) (v : Qc3 m k ls (inpA a) q = true := by decide +kernel) : E m a k q := QeC h (QlA v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
 QdX w hA (QbX _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := Qbl h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : Qaq M' A' k)
  (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : Qaq M A k := Qfk (uT n) hc h
def f0 : X 408944640 4095 2 := xx ee
def f1 : X 426086425 4095 7 := xx (sm f0 ee)
def f2 : X 443131520 4095 6 := xx ee
def f3 : X 426088000 4095 6 := xx ee
def f4 : X 443025024 4095 5 := xx ee
def f5 : X 3408717 4031 6 := xx ee
def f6 : X 939757056 2047 6 := xx ee
def t0 : X 5591061 4031 6 := tP 0xc4192214256312394416556 f5
def t1 : X 221511693 4031 6 := tP 0x908a0cb24b3d541445249561c69d71d f6
def t2 : X 419532825 4031 6 := tP 0x90ca10b24a28b31161d f6
def f7 : X 494260253 4031 9 := xx (sm t0 (sm t1 (sm t2 ee)))
def f8 : X 255652815 4083 10 := xx ee
def t3 : X 255591375 4087 9 := tP 0x1504409b10918c1ce20f2503133993d04194d651865c f7
def f9 : X 255652815 4087 10 := fin (sp 258048 f8 (zz (sm t3 ee)))
def f10 : X 3933135 4029 8 := xx ee
def f11 : X 31146233885 2551 9 := xx ee
def t4 : X 22554169365 3063 8 := tP 0x1404e0a00e010e1961d022224e3203964e051e55e5a27a2 f10
def f12 : X 31146233885 3063 9 := fin (sp 8726282760 f11 (zz (sm t4 ee)))
def f13 : X 33294250015 2935 10 := xx ee
def f14 : X 33294250015 3063 10 := fin (sp 2181570690 f13 (zz (sm f12 ee)))
def f15 : X 528349151 3061 11 := xx ee
def t5 : X 528347167 3063 10 := tP 0x8338f51561e65f6a06e1722821 f14
def f16 : X 528349151 3063 11 := fin (sp 4032 f15 (zz (sm t5 ee)))
def f17 : X 528349151 4087 11 := fin (sp 17452565520 f16 (zz (sm f9 ee)))
def f18 : X 426086425 3071 7 := xx ee
def f19 : X 22900901205 3071 6 := xx ee
def f20 : X 12779520 2047 3 := xx ee
def f21 : X 494262109 3061 10 := xx ee
def t6 : X 494260253 3063 9 := tP 0x8338f51561e6a06e1722821 f12
def f22 : X 494262109 3063 10 := fin (sp 4032 f21 (zz (sm t6 ee)))
def f23 : X 38654853120 2015 3 := xx ee
def t7 : X 12884902656 3551 3 := tP 0x20e251863 f23
def f24 : X 13962052429 3551 8 := xx (sm t7 ee)
def f25 : X 755161965 2029 9 := xx ee
def t8 : X 187245 2045 8 := tP 0x8c0c615220f2d431539e3e046149551e5607a0821 f24
def f26 : X 755161965 2045 9 := fin (sp 1056964608 f25 (zz (sm t8 ee)))
def f27 : X 460175067 3053 10 := xx ee
def t9 : X 460173339 3055 9 := tP 0x4208c0d21051581982102562dc31235838f3d545b4964dc59b61b65a69b6dc71d f26
def f28 : X 460175067 3055 10 := fin (sp 4032 f27 (zz (sm t9 ee)))
def f29 : X 11983725 2037 9 := xx ee
def f30 : X 11983725 2045 9 := fin (sp 16515072 f29 (zz (sm t8 ee)))
def f31 : X 494262109 3053 10 := xx ee
def t10 : X 494260253 3055 9 := tP 0x8c0d21051581982102562dc31238f3d541845b5155985da69c f30
def f32 : X 494262109 3055 10 := fin (sp 4032 f31 (zz (sm t10 ee)))
def f33 : X 24702185495 2935 9 := xx ee
def f34 : X 24702185495 3063 9 := fin (sp 2181570690 f33 (zz (sm t4 ee)))
def f35 : X 460175067 3061 10 := xx ee
def t11 : X 460173339 3063 9 := tP 0x8338f51561e65f6e0722 f34
def f36 : X 460175067 3063 10 := fin (sp 4032 f35 (zz (sm t11 ee)))
def f37 : X 6817408 3069 4 := xx ee
def f38 : X 8128479 3069 8 := xx (sm f37 ee)
def f39 : X 443025024 3069 6 := xx ee
def f40 : X 23622320150 3807 3 := xx ee
def t12 : X 1365 3069 4 := tP 0x70891131951c82162554d5556 f37
def t13 : X 408946176 3069 4 := tP 0x1dc2564db6dc f37
def t14 : X 1430 3069 3 := tP 0x841df2202a2822 f40
def t15 : X 5768576 3069 3 := tP 0x540961131d42162934df5205a27e2822 f40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f41 : X 528222175 3069 10 := xx (sm t12 (sm f37 (sm t13 (sm t14 (sm t15 (sm f39 (sm f38 ee)))))))
def t16 : X 325 4093 3 := tP 0x10091196217456 f20
def t17 : X 2622080 4093 3 := tP 0x1d02514154d6557 f20
def t18 : X 3933135 4093 7 := tP 0x4408c0d210618f1d02162583d44164db51c59861c f18
def t19 : X 511182720 4093 6 := tP 0x1c09610a19b1dc2152562964d651b55859e61a66069b6e27227a0 f19
def t20 : X 528222175 4029 10 := tP 0x1504c09b1091961ce21c3133993d3419518 f22
def t21 : X 528222175 3965 10 := tP 0x5808c0d21061dc20d25635a3d441a4db f28
def t22 : X 528222175 3837 10 := tP 0x1504c09b1091961ce21c3133993d3419518 f32
def t23 : X 528222175 3581 10 := tP 0x5808c0d21061dc20d25635a3d441a4db f36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f42 : X 528222175 4093 10 := fin (sp 17452565520 f41 (sp 8726282760 t23 (sp 4363141380 t22 (sp 2181570690 t21 (sp 1090785345 t20 (zz (sm t16 (sm t17 (sm t18 (sm t19 ee))))))))))
def f43 : X 528349151 4089 11 := xx ee
def f44 : X 528349151 4093 11 := fin (sp 258048 f43 (zz (sm f42 ee)))
def f45 : X 39738298368 2015 6 := xx ee
def t24 : X 151031808 3579 3 := tP 0x30e3983d145b6206e3 f23
def t25 : X 426086400 3579 6 := tP 0x3123983d841145249651c55c59761e6e07237a3 f45
def f46 : X 494260253 3579 9 := xx (sm t24 (sm t25 ee))
def f47 : X 528222175 2942 10 := xx ee
def t26 : X 255591375 3966 9 := tP 0x1504409b10918c1ce20f2503133993d04194d651865c f46
def f48 : X 528222175 3966 10 := fin (sp 17452565520 f47 (zz (sm t26 ee)))
def f49 : X 22554169344 3807 7 := xx ee
def f50 : X 13962052429 3806 8 := xx ee
def t27 : X 13962052416 3807 7 := tP 0x18c20e250312394415556862 f49
def f51 : X 13962052429 3807 8 := fin (sp 63 f50 (zz (sm t27 ee)))
def f52 : X 8128479 2935 9 := xx ee
def t28 : X 3933135 3959 8 := tP 0x5e0920c61e02154e1821 f51
def f53 : X 8128479 3959 9 := fin (sp 17452565520 f52 (zz (sm t28 ee)))
def f54 : X 528222175 3943 10 := xx ee
def f55 : X 528222175 3959 10 := fin (sp 1056964608 f54 (zz (sm f53 ee)))
def f56 : X 44034333248 2015 6 := xx ee
def t29 : X 5368709440 3999 3 := tP 0x18e2113917a3 f23
def t30 : X 14176748352 3999 6 := tP 0x18c20e25131149b51a5d861b7a1863 f45
def t31 : X 31625052189 3999 6 := tP 0x60890cb10c18b25b2e131b3da46049b55c5e261a6a07a18228628a3 f56
def f57 : X 31625054045 3999 9 := xx (sm t29 (sm t30 (sm t31 ee)))
def f58 : X 8255455 3323 10 := xx ee
def t32 : X 6125015 3835 9 := tP 0x100430840d610a18c1c921025228c31835a39b41c49e4e05215a261a6a26e071e7a0822 f57
def f59 : X 8255455 3835 10 := fin (sp 8726282760 f58 (zz (sm t32 ee)))
def t33 : X 1572870 3967 3 := tP 0x500914144534d6517 f20
def t34 : X 170393600 3967 3 := tP 0x4154534d559b5d965b f20
def t35 : X 3670926 3967 6 := tP 0x4a08b0cf1d021124f28b3d54144534db51c55d6dd71d f6
def t36 : X 528222175 3951 10 := tP 0x150540930d21161891c831b35a3993d841c61b65a f59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f60 : X 528222175 3967 10 := fin (sp 1056964608 t36 (sp 16515072 f55 (sp 4032 t21 (sp 63 f48 (zz (sm t33 (sm t34 (sm t35 ee))))))))
def f61 : X 15036055566 3551 5 := xx ee
def t37 : X 9850917 2039 5 := tP 0x104e08c0d115131339545f4a051555f5e1 f61
def t38 : X 10915881 2039 5 := tP 0x104f08c0d114c3133d445f4a04df55f5e1 f61
def t39 : X 39738298368 2039 5 := tP 0x4e08c0d130e4934e051e5635e379f863 f61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f62 : X 48330362925 2039 9 := xx (sm t37 (sm t38 (sm t39 ee)))
def f63 : X 766958445 2037 10 := xx ee
def t40 : X 766955565 2039 9 := tP 0x8338f51561e6a06e1763821 f62
def f64 : X 766958445 2039 10 := fin (sp 4032 f63 (zz (sm t40 ee)))
def f65 : X 528349151 3821 11 := xx ee
def t41 : X 528347167 3823 10 := tP 0x4508c0d21061582102562dc31235038f3d541645b4dc51559b5da65a69b6dc71d f64
def f66 : X 528349151 3823 11 := fin (sp 4032 f65 (zz (sm t41 ee)))
def t42 : X 460175067 4079 10 := tP 0x5808c0d21061dc2102563503d441a4db f60
def f67 : X 528349151 4079 11 := fin (sp 4363141380 f66 (zz (sm t42 ee)))
def t43 : X 87381 4095 5 := tP 0x70891131951c821625531939b41c4d555665b f4
def t44 : X 3933135 4095 7 := tP 0x4408c0d210618f1d02162583d44164db51c59861c f1
def t45 : X 95703 4095 6 := tP 0x904f0931151961d021925531b39c4db65c f2
def t46 : X 6030807 4095 6 := tP 0x904c08f1101961d52182503133d34154db51c61c f3
def t47 : X 7866270 4095 6 := tP 0x4608c0cf1101901d22182563d44184944db51c f3
def t48 : X 419534425 4095 6 := tP 0x120d511618931b3d841c495 f3
def t49 : X 528349151 4094 11 := tP 0x150540930d21161891c831b35a3993d841c f17
def t50 : X 528349151 4091 11 := tP 0x150540930d21161891c831b35a3993d841c f67
def t51 : X 528349151 4031 11 := tP 0x1504f09b1091961d021c313399518 f17
def t52 : X 528349151 3967 11 := tP 0x5808c0d21061dc21025635a3d44db f67
def t53 : X 528349151 3839 11 := tP 0x1504f09b1091961d021c313399518 f67
def t54 : X 528349151 3583 11 := tP 0x5808c0d21061dc21025635a3d44db f17
def t55 : X 528349151 3071 11 := tP 0x5808c0d21061dc21025635a3d44db f44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f68 : X 528349151 4095 11 := fin (sp 17452565520 t55 (sp 8726282760 t54 (sp 4363141380 t53 (sp 2181570690 t52 (sp 1090785345 t51 (sp 1056964608 f67 (sp 16515072 f17 (sp 258048 t50 (sp 4032 f44 (sp 63 t49 (zz (sm t43 (sm f4 (sm t44 (sm f1 (sm t45 (sm t46 (sm t47 (sm t48 (sm f3 (sm f2 ee)))))))))))))))))))))
def f69 : X 196608 2047 0 := xx ee
def t56 : X 6291456 3071 0 := tP 0x415456 f69
def t57 : X 21474837760 3071 3 := tP 0x2102915a05e2 f20
def f70 : X 31146116957 3071 8 := xx (sm t56 (sm t57 ee))
def t58 : X 13962052429 4095 7 := tP 0x840c418c20f2503123d441551655661e6e0721 f1
def f71 : X 31146116957 4095 8 := fin (sp 17452565520 f70 (zz (sm t58 ee)))
def t59 : X 6444023808 3967 3 := tP 0x4144534d45a05df7e0 f20
def f72 : X 24702185495 3967 8 := xx (sm t59 ee)
def t60 : X 22554169365 4095 7 := tP 0x8338f51561e6e0722 f1
def t61 : X 31146233885 3583 8 := tP 0x140550920d511632036139e3e14224d57e1 f72
def f73 : X 31146233885 4095 8 := fin (sp 8726282760 t61 (zz (sm t60 ee)))
def f74 : X 426086400 4095 5 := xx ee
def t62 : X 2884299 3583 6 := tP 0x150420930d21891c84d4 f5
def t63 : X 425984025 3583 6 := tP 0x150920d611219621525249b51855c61c f5
def t64 : X 443025024 3583 6 := tP 0x150930d61891d521524a29349b4d651955c65c f5
def f75 : X 460064475 3583 9 := xx (sm t62 (sm t63 (sm t64 ee)))
def f76 : X 31146235741 4062 10 := xx ee
def t65 : X 7722845 4094 9 := tP 0x1504f08f1091961d02103133983d941b51c61c65c6dc f75
def f77 : X 31146235741 4094 10 := fin (sp 67645734912 f76 (zz (sm t65 ee)))
def f78 : X 7604061 3071 6 := xx ee
def f79 : X 939753472 2047 4 := xx ee
def f80 : X 23628087318 3831 7 := xx ee
def f81 : X 3933135 3319 8 := xx ee
def t66 : X 2884299 3575 7 := tP 0x20470890c41061941d625f4a05155625a07e0822 f80
def f82 : X 3933135 3575 8 := fin (sp 4363141380 f81 (zz (sm t66 ee)))
def f83 : X 15179385 3065 9 := xx ee
def t67 : X 15175737 3067 8 := tP 0x450830c41051921d72152563123d74154564d6517 f82
def f84 : X 15179385 3067 9 := fin (sp 4032 f83 (zz (sm t67 ee)))
def f85 : X 31146235741 3833 10 := xx ee
def t68 : X 31146116957 3837 9 := tP 0x850d210615e20b2562e231e3d442246051e5e1822862 f84
def f86 : X 31146235741 3837 10 := fin (sp 258048 f85 (zz (sm t68 ee)))
def f87 : X 15179385 3061 9 := xx ee
def t69 : X 15175737 3063 8 := tP 0x1004f0910cc10f1511961d52172523163d54174524954d6515557 f10
def f88 : X 15179385 3063 9 := fin (sp 4032 f87 (zz (sm t69 ee)))
def f89 : X 31146235741 3577 10 := xx ee
def t70 : X 31146116957 3581 9 := tP 0x850d210615e20b2562e231e3d442246051e5e1822862 f88
def f90 : X 31146235741 3581 10 := fin (sp 258048 f89 (zz (sm t70 ee)))
def f91 : X 31146235741 3061 10 := xx ee
def f92 : X 31146235741 2557 10 := xx ee
def t71 : X 22548665685 3069 8 := tP 0x804e0a00e010e18a1d022224e2a03104124a04e051e5627a0 f10
def f93 : X 31146235741 3069 10 := fin (sp 16515072 f91 (sp 8726282760 f92 (zz (sm t71 ee))))
def t72 : X 21474919680 4093 4 := tP 0x20f29139b3e26e0720762 f79
def t73 : X 13958644557 4093 6 := tP 0x80a00e01892212604a051e5617a0 f5
def t74 : X 22548579669 4093 6 := tP 0x80a00e012018a2222602a04a051e5627a0 f5
def t75 : X 6657625 4093 6 := tP 0x8c0d21062102563d0414 f78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f94 : X 31146235741 4093 10 := fin (sp 17452565520 f93 (sp 8726282760 f90 (sp 4363141380 f86 (zz (sm t72 (sm t73 (sm t74 (sm t75 ee))))))))
def f95 : X 255591375 3943 9 := xx ee
def f96 : X 255591375 3959 9 := fin (sp 1056964608 f95 (zz (sm t28 ee)))
def f97 : X 31146235741 4025 10 := xx ee
def t76 : X 11983725 3838 9 := tP 0xf04e0910cc14e1891c820b3133983d945a4934da5185595db61969b f96
def t77 : X 16244605 2814 10 := tP 0x8c0d210615e2102562e03d44615e2821862 f97
def f98 : X 16244605 3838 10 := fin (sp 17452565520 t77 (zz (sm t76 ee)))
def t78 : X 31146233885 3835 9 := tP 0x8338f51561e6a16e0722821 f46
def f99 : X 31146235741 3835 10 := fin (sp 4032 f85 (zz (sm t78 ee)))
def f100 : X 31146235741 3571 10 := xx ee
def f101 : X 31146235741 2555 10 := xx ee
def t79 : X 13958697805 3579 8 := tP 0x80860c93123943d54a051e561 f24
def f102 : X 31146235741 3579 10 := fin (sp 16515072 f100 (sp 17452565520 f101 (zz (sm t79 ee))))
def f103 : X 31146235741 3065 10 := xx ee
def t80 : X 31146233885 3067 9 := tP 0x140a00e010514e19622224e2d031239e3d44164524a251e5565a26226a16e075e7a2821 f26
def f104 : X 31146235741 3067 10 := fin (sp 4032 f103 (zz (sm t80 ee)))
def t81 : X 69649 4091 3 := tP 0x11116317411457 f20
def t82 : X 5368729600 4091 3 := tP 0x31039141e45e5a05de7a0 f20
def t83 : X 22548664341 4091 6 := tP 0x908a10b24a2a02ce30f3913e041e4606e072275e7a0822 f6
def t84 : X 31146235741 4027 10 := tP 0x8c0d210615e2102562e23d44605e1822862 f98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f105 : X 31146235741 4091 10 := fin (sp 17452565520 f104 (sp 8726282760 f102 (sp 4363141380 f99 (sp 1090785345 t84 (zz (sm t81 (sm t82 (sm t83 ee))))))))
def f106 : X 31146116957 2999 9 := xx ee
def t85 : X 13962052429 4023 8 := tP 0x80860c94a051e561 f51
def f107 : X 31146116957 4023 9 := fin (sp 17452565520 f106 (zz (sm t85 ee)))
def f108 : X 32220119070 3319 8 := xx ee
def f109 : X 32220119070 3831 8 := fin (sp 8726282760 f108 (zz (sm f80 ee)))
def f110 : X 31146116957 3829 9 := xx ee
def t86 : X 31146115101 3831 8 := tP 0x149379f f109
def f111 : X 31146116957 3831 9 := fin (sp 4032 f110 (zz (sm t86 ee)))
def f112 : X 31146116957 2551 9 := xx ee
def t87 : X 13962052429 3575 8 := tP 0x80860c94a051e561 f24
def f113 : X 31146116957 3575 9 := fin (sp 17452565520 f112 (zz (sm t87 ee)))
def f114 : X 21480079360 3807 3 := xx ee
def t88 : X 21480079360 3063 3 := tP 0x5225a0 f114
def t89 : X 6815770 3063 4 := tP 0x470c910a1d5253296 f37
def f115 : X 32220119070 3063 8 := xx (sm t88 (sm t89 ee))
def f116 : X 31146116957 3061 9 := xx ee
def t90 : X 31146115101 3063 8 := tP 0x149379f f115
def f117 : X 31146116957 3063 9 := fin (sp 4032 f116 (zz (sm t90 ee)))
def t91 : X 21480079360 4087 3 := tP 0x4224565225a05e2 f20
def t92 : X 13962051597 4087 6 := tP 0x908a0cb24a2a02d43e041e4524a051e5606de721760821 f6
def f118 : X 31146116957 4087 9 := fin (sp 17452565520 f117 (sp 8726282760 f113 (sp 4363141380 f111 (sp 1090785345 f107 (zz (sm t91 (sm t92 ee)))))))
def f119 : X 31146235741 4083 10 := xx ee
def f120 : X 31146235741 4087 10 := fin (sp 258048 f119 (zz (sm f118 ee)))
def t93 : X 13962052416 4063 6 := tP 0x18a20b24a2922de3de41446049e5606de720761 f6
def t94 : X 22548665664 4063 6 := tP 0x18920b28c2de30f3913de4114606de720762 f6
def t95 : X 22554169344 4063 6 := tP 0x25228c2de3123923d441246049e5a06e071e7627a0 f6
def t96 : X 30072112896 4063 6 := tP 0x20b24a2962e23e24144605225625a06e0722761862 f6
def f121 : X 31146235712 4063 9 := xx (sm t93 (sm t94 (sm t95 (sm t96 ee))))
def f122 : X 31146235741 4063 10 := fin (sp 63 f76 (zz (sm f121 ee)))
def t97 : X 6656025 4095 5 := tP 0x70c910a1d52522963133d941b49c4dc6dc f4
def t98 : X 30072112896 4095 5 := tP 0x20c24f2903163d44154955155566226e0721822862 f74
def t99 : X 13958697805 4095 7 := tP 0x840c41902122553963d641649655661e6e0721 f1
def t100 : X 22548665685 4095 7 := tP 0x8318f2122953963d649655661e6e0722 f1
def t101 : X 26850201625 4095 6 := tP 0x70c910a1d525229630d3613de42249365e6e1722 f2
def t102 : X 30072112924 4095 6 := tP 0x860cc10f18f21024f28c3163d44154965166226e0721822862 f3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f123 : X 31146235741 4095 10 := fin (sp 67645734912 f122 (sp 16515072 f120 (sp 258048 f105 (sp 4032 f94 (sp 63 f77 (zz (sm t97 (sm t98 (sm t99 (sm t58 (sm t100 (sm t60 (sm t101 (sm t102 (sm f71 (sm f73 ee))))))))))))))))
def t103 : X 166400 2047 3 := tP 0x2502d63d7417597 f20
def t104 : X 671252480 2047 3 := tP 0x3d059b5dd f20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f124 : X 954437120 2047 8 := xx (sm t103 (sm f20 (sm t104 ee)))
def f125 : X 971477049 1983 9 := xx ee
def t105 : X 954433592 2047 8 := tP 0xc910a14b f124
def f126 : X 971477049 2047 9 := fin (sp 1090785345 f125 (zz (sm t105 ee)))
def f127 : X 48330365805 2037 10 := xx ee
def f128 : X 48330365805 2039 10 := fin (sp 4032 f127 (zz (sm f62 ee)))
def t106 : X 48318569325 2047 9 := tP 0x840c41902122552d63973d741749755759761e6e0721763 f126
def f129 : X 48330365805 2047 10 := fin (sp 16515072 f128 (zz (sm t106 ee)))
def f130 : X 1039654781 4077 11 := xx ee
def t107 : X 1039650877 4079 10 := tP 0x8c0d21061582102562dc31238f3d545b5155da61c69e6e07217637a1 f129
def f131 : X 1039654781 4079 11 := fin (sp 4032 f130 (zz (sm t107 ee)))
def t108 : X 33294251999 3967 11 := tP 0x4508c0d210615e1cb2102562e23513d44604d75e161e6a06e172275f7e0821862 f131
def f132 : X 33294251999 4095 11 := fin (sp 2181570690 t108 (zz (sm f123 ee)))
def t109 : X 443023386 4095 5 := tP 0x470c910a f4
def t110 : X 15036055566 4095 5 := tP 0x4c08f0d03203df42149f4df5165605a16216df7207e1821 f74
def t111 : X 23628087318 4095 5 := tP 0x4708910a51565f6e0722 f4
def f133 : X 32723435550 4095 8 := xx (sm t109 (sm t110 (sm t111 ee)))
def t112 : X 13086228480 4063 3 := tP 0x41a46059b5e16e0 f20
def t113 : X 21474837760 4063 3 := tP 0x2102914605a05e2 f20
def t114 : X 21480079360 4063 3 := tP 0x4144605e2 f20
def f134 : X 30541874944 4063 8 := xx (sm t112 (sm t113 (sm t114 ee)))
def t115 : X 22548665664 3039 6 := tP 0x1912122943113924174544948a3 f45
def t116 : X 30534534912 3039 6 := tP 0x20c24e29130e49b51a5dc69b7a18a3 f45
def f135 : X 31625172800 3039 9 := xx (sm t115 (sm t116 ee))
def t117 : X 14176801600 4063 8 := tP 0x18a3143953d651555661c7a2 f134
def f136 : X 31625172800 4063 9 := fin (sp 17452565520 f135 (zz (sm t117 ee)))
def f137 : X 31632773149 4083 10 := xx ee
def t118 : X 31625170973 4091 9 := tP 0x60880c910a18920931b3983da41c62169e6e0722 f136
def f138 : X 31632773149 4091 10 := fin (sp 16515072 f137 (zz (sm t118 ee)))
def f139 : X 32723435550 3047 9 := xx ee
def f140 : X 32723435550 3063 9 := fin (sp 1056964608 f139 (zz (sm f115 ee)))
def t119 : X 15270936590 4087 8 := tP 0x480890ca4d651955a59b65c69f6e07217e2 f134
def f141 : X 32723435550 4087 9 := fin (sp 17452565520 f140 (zz (sm t119 ee)))
def t120 : X 31632654365 4087 9 := tP 0x149361979f f141
def f142 : X 31632773149 4087 10 := fin (sp 258048 f137 (zz (sm t120 ee)))
def f143 : X 31146233856 3295 8 := xx ee
def f144 : X 31146233856 3807 8 := fin (sp 8726282760 f143 (zz (sm f49 ee)))
def f145 : X 31632773120 3791 9 := xx ee
def f146 : X 31632773120 3807 9 := fin (sp 1056964608 f145 (zz (sm f144 ee)))
def f147 : X 55848422656 2015 8 := xx ee
def f148 : X 65431392000 1999 9 := xx ee
def t121 : X 64424759040 2015 8 := tP 0x20f2542942e13d64164605165e2862 f147
def f149 : X 65431392000 2015 9 := fin (sp 1056964608 f148 (zz (sm t121 ee)))
def f150 : X 55848419328 2015 7 := xx ee
def f151 : X 56720834560 1999 8 := xx ee
def f152 : X 56720834560 2015 8 := fin (sp 1056964608 f151 (zz (sm f150 ee)))
def f153 : X 49085337600 1951 9 := xx ee
def t122 : X 47994552320 2015 8 := tP 0x3d051a55659b5dd6dc862 f152
def f154 : X 49085337600 2015 9 := fin (sp 1090785345 f153 (zz (sm t122 ee)))
def t123 : X 31632773120 3551 9 := tP 0x2142522962d531439a3d841c45b51659b61d7a3863 f149
def t124 : X 31632773120 3039 9 := tP 0x3123943d541145659771d8a3 f154
def f155 : X 31632773120 4063 9 := fin (sp 17452565520 t124 (sp 8726282760 t123 (sp 4363141380 f146 (zz (sm t95 ee)))))
def f156 : X 31632773149 4062 10 := xx ee
def f157 : X 31632773149 4063 10 := fin (sp 63 f156 (zz (sm f155 ee)))
def t125 : X 218157069 4095 5 := tP 0x100920d531b3963d841a49555a59a69c f74
def t126 : X 419532825 4095 5 := tP 0x120d511631b3d841c495 f74
def t127 : X 22548664341 4095 5 := tP 0xf0921153203963de42255e59e61e6e0722 f74
def t128 : X 22554169344 4095 5 := tP 0x38f51561e6e0722 f74
def t129 : X 494260253 4095 8 := tP 0x8338f51561e6a06e1722821 f73
def t130 : X 31632654365 4095 8 := tP 0x149361979f f133
def t131 : X 31632773149 4079 10 := tP 0x8338f51561e6a16e0722 f157
abbrev Qay (k : ℕ) (s : St) : Bool := !Qb7 31632773149 4433645596 27199127553 0xffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev QcD := QcZ 31632773149 0xffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev Qjx : List St := ((QcS 0xffffffffffffffffffffffffffffffffffffffff (QbZ 31632773149 4433645596 [(218157069,6),(419532825,6),(426086400,6),(22548664341,6),(22554169344,6),(426086425,8),(22554169365,8),(494260253,9),(31146233885,9),(31632654365,9)] (inpA 4095)) (fun l => QcB 31632773149 [258048,16515072,1056964608,67645734912] l && Qbv 0xffffffffffffffffffffffffffffffffffffffff 585610922974906400 603911334162221348 10 l)).map (fun l => (⟨0, Nat.sub 603911334162221348 (sumC l), l⟩ : St)))
abbrev Qlq : List W := [⟨29, 0xfffffffff803c01e007803c01, 0x10010010010010010010010010011401001001, 0xffeffeffe802c00e006802c00, 0x1001001001001ffeffeffe802c00f406802c00, 16781312, 0, 16781312⟩, ⟨118784, 0xfff0000000006003001800600300, 0xe00e00e00e00e00e00e00e4822142802482214, 0xff10000000002001001000200100, 0xe00e00e00eff100e00e00e2821143002282114, 18014398509481984, 0, 18014398509481984⟩, ⟨7602176, 0xffffff0000000000001c00e007801c00e0, 0x300300300300300300300301280a041041280a0, 0xfcffcf0000000000000c004006800c0040, 0x30030fcffcf0300300300300e804046840e8040, 262209, 0, 262209⟩, ⟨486539264, 0xfff0000000000000000000300180060030018, 0x1c01c01c01c01c01c01c01c00505088250050508, 0xe3f0000000000000000000200100020020010, 0x1c0e3f1c01c01c01c01c01c00605108230060510, 281543713226752, 0, 281543713226752⟩, ⟨31138512896, 0xfff00000000000000000000000c006001800c006, 0xe00e00e00e00e00e00e00e00a0484200a8a04842, 0x1ff0000000000000000000000080040010008004, 0x1ffe00e00e00e00e00e00e00a0884400b0a08844, 4399120257089, 0, 4399120257089⟩, ⟨1090785281, 0xffffff0000000007003c01e007003c0, 0x2412412412412412412412412011431641201143, 0xdbedbe0000000005002800800500280, 0x241241241dbedbe2412412415012830841501283, 0, 0, 0⟩, ⟨4363141124, 0xfff000000000000000000fff00e007801c00e007, 0x9209209209209209209209200a28c811400a28c, 0xf6d000000000000000000f6d0040030008004003, 0xf6d092092092092092092f6d00428b010800428b, 1073745984, 0, 1073745984⟩, ⟨8726282248, 0xfff000000000000fff0000318184062031818, 0x4244244244244244244244245248304022524830, 0xbdb000000000000bdb0000110080040011008, 0x424bdb424424424424bdb4245150280040515028, 68736516096, 0, 68736516096⟩, ⟨17452564496, 0xfff000000fff0000008c042021818c0420, 0x9089089089089089089089088d040028888d0400, 0x6f70000006f70000000000200101000020, 0x9089086f79089086f79089080100200909010020, 1, 0, 1⟩]
abbrev n158_R : List St := [254,255,382,383,446,447,478,479,510,511].map (Qfo 603911334162221348 Qlq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qlo : Qjx = n158_R := by decide +kernel
abbrev QkM : List St := (n158_R.take 1).flatMap (QcD 9)
def QkF : (QkM).all (Qay 9) = true := by decide +kernel
def QkG : (n158_R.take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) QkF
abbrev QkL : List St := ((n158_R.drop 1).take 1).flatMap (QcD 9)
def QkD : (QkL).all (Qay 9) = true := by decide +kernel
def QkE : ((n158_R.drop 1).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) QkD
abbrev QkK : List St := ((n158_R.drop 2).take 1).flatMap (QcD 9)
def QkB : (QkK).all (Qay 9) = true := by decide +kernel
def QkC : ((n158_R.drop 2).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) QkB
abbrev QkJ : List St := ((n158_R.drop 3).take 1).flatMap (QcD 9)
def Qkz : (QkJ).all (Qay 9) = true := by decide +kernel
def QkA : ((n158_R.drop 3).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qkz
abbrev QkI : List St := ((n158_R.drop 4).take 1).flatMap (QcD 9)
def Qi4 : (QkI).all (Qay 9) = true := by decide +kernel
def Qky : ((n158_R.drop 4).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qi4
abbrev Qi8 : List St := ((n158_R.drop 5).take 1).flatMap (QcD 9)
def Qi2 : (Qi8).all (Qay 9) = true := by decide +kernel
def Qi3 : ((n158_R.drop 5).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qi2
abbrev Qi7 : List St := ((n158_R.drop 6).take 1).flatMap (QcD 9)
def Qi0 : (Qi7).all (Qay 9) = true := by decide +kernel
def Qi1 : ((n158_R.drop 6).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qi0
abbrev Qi6 : List St := ((n158_R.drop 7).take 1).flatMap (QcD 9)
def QiY : (Qi6).all (Qay 9) = true := by decide +kernel
def QiZ : ((n158_R.drop 7).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) QiY
abbrev Qi5 : List St := ((n158_R.drop 8).take 1).flatMap (QcD 9)
def QiW : (Qi5).all (Qay 9) = true := by decide +kernel
def QiX : ((n158_R.drop 8).take 1).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) QiW
abbrev n158_Y19 : List St := (n158_R.drop 9).flatMap (QcD 9)
def QiU : (n158_Y19.take 5).all (Qay 9) = true := by decide +kernel
def QiT : ((n158_Y19.drop 5).take 1).all (Qay 9) = true := by decide +kernel
def QiS : ((n158_Y19.drop 6).take 6).all (Qay 9) = true := by decide +kernel
def QiR : ((n158_Y19.drop 12).take 8).all (Qay 9) = true := by decide +kernel
def QiQ : ((n158_Y19.drop 20).take 10).all (Qay 9) = true := by decide +kernel
def QiP : ((n158_Y19.drop 30).take 8).all (Qay 9) = true := by decide +kernel
def QiO : ((n158_Y19.drop 38).take 5).all (Qay 9) = true := by decide +kernel
def QiN : (n158_Y19.drop 43).all (Qay 9) = true := by decide +kernel
def QiV : (n158_R.drop 9).all (Qay 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qag n158_Y19 (Qay 9) 5 QiU (Qaa n158_Y19 (Qay 9) 5 1 QiT (Qaa n158_Y19 (Qay 9) 6 6 QiS (Qaa n158_Y19 (Qay 9) 12 8 QiR (Qaa n158_Y19 (Qay 9) 20 10 QiQ (Qaa n158_Y19 (Qay 9) 30 8 QiP (Qaa n158_Y19 (Qay 9) 38 5 QiO QiN)))))))
def QkH : (Qjx).all (Qay 10) = true := Qca Qlo (Qag n158_R (Qay 10) 1 QkG (Qaa n158_R (Qay 10) 1 1 QkE (Qaa n158_R (Qay 10) 2 1 QkC (Qaa n158_R (Qay 10) 3 1 QkA (Qaa n158_R (Qay 10) 4 1 Qky (Qaa n158_R (Qay 10) 5 1 Qi3 (Qaa n158_R (Qay 10) 6 1 Qi1 (Qaa n158_R (Qay 10) 7 1 QiZ (Qaa n158_R (Qay 10) 8 1 QiX QiV)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qlp : QaY 31632773149 4433645596 27199127553 0xffffffffffffffffffffffffffffffffffffffff 585610922974906400 603911334162221348 10 [(218157069,6),(419532825,6),(426086400,6),(22548664341,6),(22554169344,6),(426086425,8),(22554169365,8),(494260253,9),(31146233885,9),(31632654365,9)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qln : E 31632773149 4095 10 [258048,16515072,1056964608,67645734912] := QaS Qlp (sm t125 (sm t126 (sm f74 (sm t127 (sm t128 (sm f1 (sm t60 (sm t129 (sm f73 (sm t130 ee)))))))))) (Qby QkH)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f158 : X 31632773149 4095 10 := fin (sp 67645734912 f157 (sp 1056964608 t131 (sp 16515072 f142 (sp 258048 f138 Qln))))
def f159 : X 16110121920 4059 9 := xx ee
def t132 : X 16110060480 4063 8 := tP 0x18a1cb20f24a2922de4144604944e051655e5a05df6e071e76179f7e0 f124
def f160 : X 16110121920 4063 9 := fin (sp 258048 f159 (zz (sm t132 ee)))
def f161 : X 56922427392 2015 8 := xx ee
def f162 : X 48330365760 2007 9 := xx ee
def t133 : X 48318569280 2015 8 := tP 0x1902122542d63d7417497517597862 f161
def f163 : X 48330365760 2015 9 := fin (sp 16515072 f162 (zz (sm t133 ee)))
def f164 : X 50478382016 1887 10 := xx ee
def f165 : X 50478382016 2015 10 := fin (sp 2181570690 f164 (zz (sm f163 ee)))
def t134 : X 65431388220 2047 9 := tP 0x860c71081491da20e26030e35c3903e245c49a4db5225617227617a07e1822863 f160
def t135 : X 65447116860 2039 10 := tP 0x860c71081491da20e2602d430e35c3903e241445649a4db5225615a25e169c6dc75e7a07e0822863 f165
def f166 : X 65447116860 2047 10 := fin (sp 16515072 t135 (zz (sm t134 ee)))
def f167 : X 50478382063 4062 11 := xx ee
def t136 : X 66537902141 1983 11 := tP 0x5808c0d211815e1981dc2102562e235a3d44184604db59c5e169c6e27627e2 f167
def f168 : X 66537902141 2047 11 := fin (sp 1090785345 t136 (zz (sm f166 ee)))
def t137 : X 12516335 4095 10 := tP 0x4408c0d21061501961d821a25b2dc35e3d441a4604e159b5e261b69e6e1721862 f158
def t138 : X 50478382063 4063 11 := tP 0x4408c0d210615e1901d621825a2db35c3d44184604dd59a5e169c6dd75f7e2 f168
def f169 : X 50478382063 4095 11 := fin (sp 67645734912 t138 (zz (sm t137 ee)))
def f170 : X 28360312448 4063 6 := xx ee
def f171 : X 11814089408 4063 6 := xx ee
def f172 : X 27269632000 4063 5 := xx ee
def t139 : X 988282938 2047 6 := tP 0x470c910a15f1dc2564db5e17627e2 f170
def t140 : X 57996214326 2047 6 := tP 0x4708910a1551e22564e05195595db65f6e07227e38228628a3 f170
def t141 : X 65431142460 2047 6 := tP 0x860c710914c1da26032035c3e249a4db56169c6e27627a07e28218638a3 f171
def t142 : X 49404182574 2047 5 := tP 0x4c08f0d01523103d54214954d65185585a05db6216e071f7a18218a3 f172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f173 : X 67628433470 2047 9 := xx (sm t139 (sm t140 (sm t141 (sm t142 ee))))
def t143 : X 11451115 4095 8 := tP 0x204208c0d21061461941d62592da31b35c3df4604a14e151f5995e265b69c6e1721862 f133
def t144 : X 46182349547 4063 9 := tP 0x204208c0d210615e1d42562d931a35b3dc45d4a04e051c5e165a69b6e075f7a27e2822 f173
def f174 : X 46182349547 4095 9 := fin (sp 67645734912 t144 (zz (sm t143 ee)))
def f175 : X 46182349504 4095 7 := xx ee
def f176 : X 15036056448 4095 4 := xx ee
def t145 : X 7518028224 4095 5 := tP 0x18c1cf2103d04d551655661e6e071f7e0 f74
def t146 : X 7518056448 4095 5 := tP 0x34f3903d04d551655661e6e071f7e0 f74
def t147 : X 13958697792 4095 5 := tP 0x1902122553963d641649655661e6e0721 f74
def t148 : X 39728601408 4095 5 := tP 0x18f2102d230f3953d041245661e6e0723 f74
def t149 : X 47244823296 4095 4 := tP 0x1cb3933d44554d55157e3 f176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f177 : X 50478382016 4095 9 := xx (sm t145 (sm t146 (sm t147 (sm t148 (sm t149 (sm f175 ee))))))
def t150 : X 23628088704 4095 5 := tP 0x1cc20f2903104964d65156226e071f7e2 f74
def t151 : X 30534534912 4095 5 := tP 0x20c24f29031b3da41c49a55b59c6216e0722862 f74
def f178 : X 32723437440 4095 8 := xx (sm f4 (sm t150 (sm t151 ee)))
def f179 : X 65447116800 2007 9 := xx ee
def t152 : X 65431388160 2015 8 := tP 0x3d441a46059b5e1762 f152
def f180 : X 65447116800 2015 9 := fin (sp 16515072 f179 (zz (sm t152 ee)))
def t153 : X 166400 2043 3 := tP 0x2542d63e0462516822 f114
def t154 : X 9052160 2043 3 := tP 0x3544564e05175a05e2 f114
def t155 : X 38654853120 2043 3 := tP 0x3944565235a08a3 f114
def f181 : X 49404373888 2043 9 := xx (sm t153 (sm t154 (sm t155 ee)))
def t156 : X 38654853120 2047 3 := tP 0x3905a05e3 f20
def t157 : X 49404373888 2045 9 := tP 0x1d021625a2db35c38f41c4dd51559d6a16e071f7637e2821863 f180
def t158 : X 49404373888 2039 9 := tP 0x1d021625a2db35c39c3dc41c4dd51c55659a5db69f6e07217637e2823 f180
def t159 : X 49404373888 2015 9 := tP 0x1d021625a2db35c3dc41c4dd51655c59a5db6dd7e2862 f180
def f182 : X 49404373888 2047 9 := fin (sp 67645734912 t159 (sp 16515072 t158 (sp 258048 f181 (sp 4032 t157 (zz (sm t156 ee))))))
def t160 : X 13086228492 3838 4 := tP 0x870c91da26029a4db5615a0821 f37
def t161 : X 21480079380 3838 4 := tP 0x871091d42602944d65625a0 f37
def f183 : X 30541873180 3838 8 := xx (sm t160 (sm t161 ee))
def f184 : X 46182349504 3991 9 := xx ee
def t162 : X 11451072 4023 8 := tP 0x920c610c1921d224c2d431635a3db45c4a04e151755759c5e26a26dc821 f183
def f185 : X 46182349504 4023 9 := fin (sp 67645734912 f184 (zz (sm t162 ee)))
def f186 : X 50478382016 3767 10 := xx ee
def f187 : X 50478382016 4023 10 := fin (sp 4363141380 f186 (zz (sm f185 ee)))
def t163 : X 49404373888 4087 9 := tP 0x1c820e2602d434e3df4534e051f5615e1863 f182
def f188 : X 50478382016 4087 10 := fin (sp 1090785345 f187 (zz (sm t163 ee)))
def f189 : X 51266911168 4077 11 := xx ee
def t164 : X 50478382016 4093 10 := tP 0x18c1cf20e2512cd3123553943d74537e1863 f188
def f190 : X 51266911168 4093 11 := fin (sp 1056964608 f189 (zz (sm t164 ee)))
def f191 : X 408946176 3583 4 := xx ee
def f192 : X 15036056462 3551 8 := xx ee
def f193 : X 32723435550 2527 9 := xx ee
def t165 : X 15270936590 3551 8 := tP 0x1d921a25b f192
def f194 : X 32723435550 3551 9 := fin (sp 17452565520 f193 (zz (sm t165 ee)))
def f195 : X 32220119070 3807 8 := xx (sm f114 ee)
def f196 : X 732871360 1915 9 := xx ee
def t166 : X 698784320 2043 8 := tP 0x5808c0d210619824c2d23183d34544964db51b5985df6206e17627e2821862 f195
def f197 : X 732871360 2043 9 := fin (sp 2181570690 f196 (zz (sm t166 ee)))
def t167 : X 21480079360 3839 3 := tP 0x4224605225e2 f20
def t168 : X 13086228492 3839 4 := tP 0x890ca55a59b6e0721 f191
def t169 : X 23628087318 3839 6 := tP 0x140540930d61161932142564a051f56259f f5
def t170 : X 32723435550 3823 9 := tP 0x8351565f6a16e0722 f194
def t171 : X 32723435550 3807 9 := tP 0x460870c910b18b1dc2562e231c35a3d44604964db51c59a5e162269c72075f7e0821862 f197
def f198 : X 32723435550 3839 9 := fin (sp 67645734912 t171 (sp 1056964608 t170 (zz (sm t167 (sm t168 (sm t169 ee))))))
def f199 : X 67628433470 1791 10 := xx ee
def t172 : X 732871360 4087 9 := tP 0x580920cc1061981d224c2d83143563da45c49f4db51555a59a5e062165d6a06dc7217627e2821 f198
def t173 : X 46903769792 4055 10 := tP 0x580920cc10615e1981d224c2d831e3543d645a49c4db51555659e5e162065d6a16e17207637a27e3821862 f199
def f200 : X 46903769792 4087 10 := fin (sp 67645734912 t173 (zz (sm t172 ee)))
def f201 : X 30541874944 3551 8 := xx ee
def f202 : X 31625172800 2975 9 := xx ee
def t174 : X 14176801600 3999 8 := tP 0x18a24a3143953d651a55859b61c69c6dc7a2862 f201
def f203 : X 31625172800 3999 9 := fin (sp 17452565520 f202 (zz (sm t174 ee)))
def f204 : X 50478382016 1783 10 := xx ee
def t175 : X 64440483900 3067 9 := tP 0x860c810914a18920a3163973d441545651855a59b5dc6226a36e07217a3 f203
def t176 : X 65447116860 3051 10 := tP 0x860c71081491d420e2602da31435538f3e141a45b4a14d651a56259a5dc6a26e172275e7a07e2821863 f204
def f205 : X 65447116860 3067 10 := fin (sp 1056964608 t176 (zz (sm t175 ee)))
def f206 : X 67628687422 3451 11 := xx ee
def t177 : X 65447116860 3579 10 := tP 0xc43d051a55c59b5dd862 f205
def f207 : X 67628687422 3579 11 := fin (sp 2181570690 f206 (zz (sm t177 ee)))
def t178 : X 51266911168 3831 11 := tP 0x5808c0d210615e1981cc2122582de31035a3d44124604964db5985e161c75f7a2 f207
def f208 : X 51266911168 4087 11 := fin (sp 4363141380 t178 (zz (sm f200 ee)))
def f209 : X 32220243840 4059 9 := xx ee
def t179 : X 32220120960 4063 8 := tP 0x1cb20f24a2962e24144604d45205625a05df6e0722761862 f124
def f210 : X 32220243840 4063 9 := fin (sp 258048 f209 (zz (sm t179 ee)))
def f211 : X 65447120640 2007 10 := xx ee
def f212 : X 65447120640 2015 10 := fin (sp 16515072 f211 (zz (sm f149 ee)))
def t180 : X 49392315310 2047 9 := tP 0x4a0900d31541c820e2602902d534e3df4564e051f5615a07e18638a3 f210
def t181 : X 49404373934 2039 10 := tP 0x4a0900d615a1db20a2502962da35c39c3dc41c4dd51b55659c5da69f6e07217637e28238638a3 f212
def f213 : X 49404373934 2047 10 := fin (sp 16515072 t181 (zz (sm t180 ee)))
def t182 : X 51266908160 4079 10 := tP 0x5e08c0d21581df20d2532d931e36138f3d545b49e4e05155da61e65e69f6e17607e3821863 f213
def f214 : X 51266911168 4079 11 := fin (sp 4032 f189 (zz (sm t182 ee)))
def f215 : X 67628687422 1919 11 := xx ee
def f216 : X 67628687422 2047 11 := fin (sp 2181570690 f215 (zz (sm f166 ee)))
def f217 : X 50478382016 1983 10 := xx ee
def f218 : X 50478382016 2047 10 := fin (sp 1090785345 f217 (zz (sm f182 ee)))
def f219 : X 31632654365 2975 9 := xx ee
def t183 : X 14180155405 3999 8 := tP 0xc08e0d030e39441a46049a51556059b5e161b6a16e27a0821863 f161
def f220 : X 31632654365 3999 9 := fin (sp 17452565520 f219 (zz (sm t183 ee)))
def f221 : X 46903769792 1999 10 := xx ee
def t184 : X 732871360 2031 9 := tP 0x1808c0d21061981cc2522d83143563da45c49b4de51a59b5e061966169b6de71e7627a2822862 f220
def f222 : X 46903769792 2031 10 := fin (sp 67645734912 f221 (zz (sm t184 ee)))
def f223 : X 51266911168 1775 11 := xx ee
def f224 : X 51266911168 2031 11 := fin (sp 4363141380 f223 (zz (sm f222 ee)))
def f225 : X 51266911168 2047 11 := fin (sp 1056964608 f224 (zz (sm f218 ee)))
def f226 : X 49073544000 1999 9 := xx ee
def f227 : X 49073544000 2015 9 := fin (sp 1056964608 f226 (zz (sm t133 ee)))
def t185 : X 32723437440 3935 9 := tP 0x18a1ca28b3163943d54534d661c65c71d7a27e28a3 f227
def f228 : X 32723437440 4063 9 := fin (sp 2181570690 t185 (zz (sm f134 ee)))
def f229 : X 57996438966 2044 10 := xx ee
def t186 : X 57996438912 2045 9 := tP 0x1cc20f2922d53163583903e241a4524934db51855f59d5dd6e07627a27e28638a3 f154
def f230 : X 57996438966 2045 10 := fin (sp 63 f229 (zz (sm t186 ee)))
def t187 : X 57996435510 2047 9 := tP 0x4708810914a1e221025629635539941a45b4e051955959a5dc65f69f6e07227e38628a3 f228
def f231 : X 57996438966 2047 10 := fin (sp 4032 f230 (zz (sm t187 ee)))
def f232 : X 51266911168 3711 11 := xx ee
def t188 : X 49085340480 3839 10 := tP 0x4b08910614818b1d72152922d43143633a13d541e4604974e05155575975e162369e6e076179f7e18628a3 f231
def f233 : X 51266911168 3839 11 := fin (sp 2181570690 f232 (zz (sm t188 ee)))
def t189 : X 187478016 4095 5 := tP 0x3504d665c f74
def t190 : X 698781696 4095 5 := tP 0x3123d541745759771d f74
def t191 : X 14176748352 4095 5 := tP 0x18c20f25031b3da41849855a59b6216a16e071e7a1 f74
def t192 : X 39738298368 4095 5 := tP 0x31238f3d441745751559761e6e0723 f74
def t193 : X 721599168 4095 6 := tP 0x18a1d824c2d03133593d94184554db55959b61b65d6dd71d f2
def t194 : X 732695232 4095 6 := tP 0x18a1d82522cd35d3d741d4974db5975dd61d71d f2
def t195 : X 732871360 4095 8 := tP 0x5808c0d21061981cc2522d83143563da45c49f4db51a59f5e062169f71f7627e2822862 f133
def t196 : X 16361718720 4095 8 := tP 0x18a49661c7a2 f178
def t197 : X 49073544000 4095 8 := tP 0x1871cb28b3133943d54564d661965d71d79f7e38a3 f178
def t198 : X 46903769792 4095 9 := tP 0x180590db15d f174
def t199 : X 51266911168 4091 11 := tP 0x1cb3123573943d545365d7e3 f208
def t200 : X 51266911168 4063 11 := tP 0x5808c0d210615e1981cc2122582de31035a3d44124604964db5985e161c75f7a2 f216
def t201 : X 51266911168 3967 11 := tP 0x1cb3123573943d545365d7e3 f225
abbrev Qar (k : ℕ) (s : St) : Bool := !Qb7 51266911168 4430107200 46836803968 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820 k s.ls s.pz s.ws
abbrev QdN := QcZ 51266911168 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820
abbrev Qjw : List St := ((QcS 0xffffffffffffffffffffffffffffffffffffffffffffffffff (QbZ 51266911168 4430107200 [(187478016,6),(698781696,6),(7518028224,6),(7518056448,6),(14176748352,6),(39728601408,6),(39738298368,6),(721599168,7),(732695232,7),(732871360,9),(16361718720,9),(49073544000,9),(46182349504,8),(46903769792,10),(50478382016,10)] (inpA 4095)) (fun l => QcB 51266911168 [4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,34905131040] l && Qbv 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820 0x218638a28a4925965965965 11 l)).map (fun l => (⟨0, Nat.sub 0x218638a28a4925965965965 (sumC l), l⟩ : St)))
abbrev Qlm : List W := [⟨3008, 0x3ffffffff2204444440888881, 0x38001c000e000700038001c000e00072004504000858801, 0x3fff1fff80200040440080080, 0x38001c000e000700038001ffff1fff802001404400d0080, 68719738945, 0, 68719738945⟩, ⟨192512, 0xffffffffc000000001122222204444448, 0x1c000e000700038001c000e00070003800a202a404024028, 0xffe3fff1c000000001100200200440440, 0x1c000e000700038ffe3fff1c007000381180208600460460, 0x1001000001001000, 0, 0x1001000001001000⟩, ⟨12320768, 0x3ffffffff000000000000000008811111122222204, 0xe000700038001c000e000700038001c0d210011032003484, 0x3fc7ffe3f000000000000000000801100100220200, 0xe000703fc7ffe3f00e000700038001c05a01100110221680, 0x40000040041000000, 0, 0x40000040041000000⟩, ⟨788529152, 0x7fffc00000000000000000000000000088880011100022, 0xf00078003c001e000f00078003c001e000809800a01580202, 0x787fc00000000000000000000000000080080010000020, 0xf00787fc3c001e000f00078003c001e000881080a10480220, 0x1001000000001040041000, 0, 0x1001000000001040041000⟩, ⟨50465865728, 0xffff8000000000000000000000000000004440008888011110, 0xf00078003c001e000f00078003c001e00005402c01c8200150, 0xfff8000000000000000000000000000004000008800011000, 0xffff8003c001e000f00078003c001e00041002c8940211040, 18300271532703809, 0, 18300271532703809⟩, ⟨1090785344, 0x1ffff00007fffc0001ffff0037640026e8000d, 0x11000880044002200110008800440022000409240000680102, 0x1ddff0000777fc0001ddff003640002680000d, 0x1100088004401ddff1100777fc4401ddff043e40002680010f, 0, 0, 0⟩, ⟨2181570688, 0x3fffe0000000000000000000008800111100022200, 0x22049102488124409220491024881244090824120181028209, 0x377ec0000000000000000000008000011000002000, 0x22049102777ec440922049102488124409802403108100a009, 0x40000001041000040, 0, 0x40000001041000040⟩, ⟨4363141376, 0xffff8000000000000000000000000000004440008888011110, 0x4290214810a4085204290214810a40852400081c824815000, 0xfbd68000000000000000000000000000000440000088000110, 0xfbd68214810a4085204290214810a4085204408140ac804110, 0x41000041040000000041, 0, 0x41000041040000000041⟩, ⟨8726282752, 0x7fffc00000000000000003fffe000022888844511088a2, 0x405020281014080a0405020281014080a082d20824500020b4, 0x5fd7c00000000000000002febe00002008804001108802, 0x40505fd7d014080a0405020282febe80a0a05a80600110a816, 69793484800, 0, 69793484800⟩, ⟨34905131008, 0xffff80000000000001100022200044440, 0x8882444122209110488824441222091104310040120a140c40, 0x777d80000000000000000022000004000, 0x88824441222091104777dc441222091104200042300a104800, 0x1000000001041001, 0, 0x1000000001041001⟩]
abbrev n234_R : List St := [767,991,1023].map (Qfo 0x218638a28a4925965965965 Qlm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qlk : Qjw = n234_R := by decide +kernel
abbrev Qkx : List St := (n234_R.take 1).flatMap (QdN 10)
def Qkt : (Qkx).all (Qar 10) = true := by decide +kernel
def Qku : (n234_R.take 1).all (Qar 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) Qkt
abbrev Qkw : List St := ((n234_R.drop 1).take 1).flatMap (QdN 10)
def Qkr : (Qkw).all (Qar 10) = true := by decide +kernel
def Qks : ((n234_R.drop 1).take 1).all (Qar 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) Qkr
abbrev n234_Y5 : List St := (n234_R.drop 2).flatMap (QdN 10)
abbrev n234_Y6 : List St := (n234_Y5.take 1).flatMap (QdN 9)
def Qko : (n234_Y6.take 7).all (Qar 9) = true := by decide +kernel
def Qkn : (n234_Y6.drop 7).all (Qar 9) = true := by decide +kernel
def Qkp : (n234_Y5.take 1).all (Qar 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qag n234_Y6 (Qar 9) 7 Qko Qkn)
def Qkm : ((n234_Y5.drop 1).take 5).all (Qar 10) = true := by decide +kernel
def QiM : ((n234_Y5.drop 6).take 1).all (Qar 10) = true := by decide +kernel
def QiL : ((n234_Y5.drop 7).take 1).all (Qar 10) = true := by decide +kernel
def QiK : ((n234_Y5.drop 8).take 1).all (Qar 10) = true := by decide +kernel
def QiJ : ((n234_Y5.drop 9).take 9).all (Qar 10) = true := by decide +kernel
def QiI : ((n234_Y5.drop 18).take 1).all (Qar 10) = true := by decide +kernel
def QiH : ((n234_Y5.drop 19).take 2).all (Qar 10) = true := by decide +kernel
def QiG : ((n234_Y5.drop 21).take 7).all (Qar 10) = true := by decide +kernel
def QiF : ((n234_Y5.drop 28).take 1).all (Qar 10) = true := by decide +kernel
def QiE : ((n234_Y5.drop 29).take 4).all (Qar 10) = true := by decide +kernel
abbrev n234_Y19 : List St := ((n234_Y5.drop 33).take 1).flatMap (QdN 9)
def QiC : (n234_Y19.take 12).all (Qar 9) = true := by decide +kernel
def QiB : ((n234_Y19.drop 12).take 7).all (Qar 9) = true := by decide +kernel
def QiA : (n234_Y19.drop 19).all (Qar 9) = true := by decide +kernel
def QiD : ((n234_Y5.drop 33).take 1).all (Qar 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qag n234_Y19 (Qar 9) 12 QiC (Qaa n234_Y19 (Qar 9) 12 7 QiB QiA))
abbrev n234_Y23 : List St := ((n234_Y5.drop 34).take 1).flatMap (QdN 9)
def Qiy : (n234_Y23.take 9).all (Qar 9) = true := by decide +kernel
def Qix : (n234_Y23.drop 9).all (Qar 9) = true := by decide +kernel
def Qiz : ((n234_Y5.drop 34).take 1).all (Qar 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qag n234_Y23 (Qar 9) 9 Qiy Qix)
def Qiw : ((n234_Y5.drop 35).take 8).all (Qar 10) = true := by decide +kernel
def Qiv : ((n234_Y5.drop 43).take 3).all (Qar 10) = true := by decide +kernel
abbrev n234_Y28 : List St := ((n234_Y5.drop 46).take 1).flatMap (QdN 9)
def Qit : (n234_Y28.take 17).all (Qar 9) = true := by decide +kernel
def Qis : (n234_Y28.drop 17).all (Qar 9) = true := by decide +kernel
def Qiu : ((n234_Y5.drop 46).take 1).all (Qar 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qag n234_Y28 (Qar 9) 17 Qit Qis)
def Qir : (n234_Y5.drop 47).all (Qar 10) = true := by decide +kernel
def Qkq : (n234_R.drop 2).all (Qar 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n234_Y5 (Qar 10) 1 Qkp (Qaa n234_Y5 (Qar 10) 1 5 Qkm (Qaa n234_Y5 (Qar 10) 6 1 QiM (Qaa n234_Y5 (Qar 10) 7 1 QiL (Qaa n234_Y5 (Qar 10) 8 1 QiK (Qaa n234_Y5 (Qar 10) 9 9 QiJ (Qaa n234_Y5 (Qar 10) 18 1 QiI (Qaa n234_Y5 (Qar 10) 19 2 QiH (Qaa n234_Y5 (Qar 10) 21 7 QiG (Qaa n234_Y5 (Qar 10) 28 1 QiF (Qaa n234_Y5 (Qar 10) 29 4 QiE (Qaa n234_Y5 (Qar 10) 33 1 QiD (Qaa n234_Y5 (Qar 10) 34 1 Qiz (Qaa n234_Y5 (Qar 10) 35 8 Qiw (Qaa n234_Y5 (Qar 10) 43 3 Qiv (Qaa n234_Y5 (Qar 10) 46 1 Qiu Qir))))))))))))))))
def Qkv : (Qjw).all (Qar 11) = true := Qca Qlk (Qag n234_R (Qar 11) 1 Qku (Qaa n234_R (Qar 11) 1 1 Qks Qkq))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qll : QaY 51266911168 4430107200 46836803968 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820 0x218638a28a4925965965965 11 [(187478016,6),(698781696,6),(7518028224,6),(7518056448,6),(14176748352,6),(39728601408,6),(39738298368,6),(721599168,7),(732695232,7),(732871360,9),(16361718720,9),(49073544000,9),(46182349504,8),(46903769792,10),(50478382016,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qlj : E 51266911168 4095 11 [4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,34905131040] := QaS Qll (sm t189 (sm t190 (sm t145 (sm t146 (sm t191 (sm t148 (sm t192 (sm t193 (sm t194 (sm t195 (sm t196 (sm t197 (sm f175 (sm t198 (sm f177 ee))))))))))))))) (Qby Qkv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f234 : X 51266911168 4095 11 := fin (sp 34905131040 f225 (sp 4363141380 f233 (sp 2181570690 t201 (sp 67645734912 t200 (sp 1056964608 f214 (sp 16515072 f208 (sp 258048 t199 (sp 4032 f190 Qlj))))))))
def t202 : X 13086228480 4079 3 := tP 0x42145b5a05da6a1 f20
def f235 : X 31625172829 4079 9 := xx (sm t202 ee)
def f236 : X 51552387072 2015 3 := xx ee
def t203 : X 285282321 3055 3 := tP 0x11116317411456597622723 f236
def t204 : X 21810382080 3055 3 := tP 0x2102915a05e26a07228238a3 f236
def f237 : X 22900987221 3055 8 := xx (sm t203 (sm t204 ee))
def t205 : X 22548665685 3071 7 := tP 0x8318f2122953963d649655661e6e0722 f18
def f238 : X 22900987221 3071 8 := fin (sp 1056964608 f237 (zz (sm t205 ee)))
def f239 : X 31625172829 2559 9 := xx ee
def f240 : X 31625172829 3071 9 := fin (sp 8726282760 f239 (zz (sm f238 ee)))
def f241 : X 31625172829 4095 9 := fin (sp 1056964608 f235 (sp 17452565520 f240 (zz (sm t99 ee))))
def t206 : X 1835463 4095 5 := tP 0xc04f0901951d62183153d84164db51c55c59b61c f74
def t207 : X 22548579669 4095 5 := tP 0x70891131952162934d555665e6e0722 f4
def f242 : X 24702092759 4095 8 := xx (sm t206 (sm t207 (sm t111 (sm t150 ee))))
def f243 : X 14180156237 4021 9 := xx ee
def t208 : X 14176748365 4029 8 := tP 0x10610890db11b19b2132544e052055a5a061a6a06df7a27e2822862 f195
def f244 : X 14180156237 4029 9 := fin (sp 16515072 f243 (zz (sm t208 ee)))
def t209 : X 14377014 4091 8 := tP 0x4908a10b14f24b2962d035539b4174dc51d55759c6dc71d f124
def t210 : X 14643255 4027 9 := tP 0x100430840d610614818c21025231235539841a45b49b4de51a5575a05e16216a06de7a1821 f244
def f245 : X 14643255 4091 9 := fin (sp 1090785345 t210 (zz (sm t209 ee)))
def f246 : X 59070443575 4062 10 := xx ee
def t211 : X 14643255 4094 9 := tP 0x1004d09110c14e496517 f245
def f247 : X 59070443575 4094 10 := fin (sp 67645734912 f246 (zz (sm t211 ee)))
def f248 : X 59070447095 4092 11 := xx ee
def f249 : X 59070447095 4094 11 := fin (sp 4032 f248 (zz (sm f247 ee)))
def t212 : X 5368709440 4093 3 := tP 0x19021141e45e5a05de7a0 f20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f250 : X 16110060495 4093 9 := xx (sm t17 (sm t212 (sm t73 (sm t18 ee))))
def t213 : X 11012736 2045 3 := tP 0x1d02512d64154e25635a25e38a3 f236
def t214 : X 55834578176 2045 3 := tP 0x2102912d64225a05e28228a3 f236
def f251 : X 66588249984 2045 8 := xx (sm t213 (sm t214 ee))
def f252 : X 11814044363 3551 7 := xx ee
def f253 : X 61083975680 2015 6 := xx ee
def t215 : X 48318385005 2045 7 := tP 0x5e09e0c61471e12122d349e4e055e7a17e3821 f252
def t216 : X 49404185472 2045 6 := tP 0x1cf2102512d63d54214db51c55c5a05e171f75f8228a3 f253
def t217 : X 12323823 2045 8 := tP 0x440920ca10614c18a1ce2152502902d831239441549a4dc51e5605e261a6a27227a0822 f237
def t218 : X 50478189504 2045 8 := tP 0x18a4967a2 f251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f254 : X 50478189551 2045 10 := xx (sm t215 (sm t216 (sm t217 (sm t218 ee))))
def t219 : X 56908537205 3071 9 := tP 0x5e08c0c611e14619e1e221024a2a22e23123934144554e05205607e38628a3 f250
def t220 : X 57797729653 3055 10 := tP 0x5e08c0c611e15819e1e221024a29e2dc32239e4124534a24e051e5625da61e6a272275f7e3862 f254
def f255 : X 57797729653 3071 10 := fin (sp 1056964608 t220 (zz (sm t219 ee)))
def f256 : X 66521915261 2559 11 := xx ee
def f257 : X 66521915261 3071 11 := fin (sp 8726282760 f256 (zz (sm f255 ee)))
def f258 : X 16110060495 3895 9 := xx ee
def f259 : X 16110060495 4023 9 := fin (sp 2181570690 f258 (zz (sm t85 ee)))
def t221 : X 15036056462 4087 8 := tP 0x4a0960da1db20a25629a4dc51b55a69f6e07217e2821 f134
def f260 : X 16110060495 4087 9 := fin (sp 1090785345 f259 (zz (sm t221 ee)))
def f261 : X 16361718735 3822 10 := xx ee
def t222 : X 57996435510 3963 9 := tP 0x4608810914b18920b24b3163563973d44144534d851a59b5dd6226a36e075f7a37e38228638a3 f227
def t223 : X 59070443575 3899 10 := tP 0x5e08c0d21121461921e22102563223503964154584a24e05165565995da61e65f69f6e07a27e3822863 f261
def f262 : X 59070443575 3963 10 := fin (sp 1090785345 t223 (zz (sm t222 ee)))
def t224 : X 56922427445 4091 9 := tP 0x450c41051921d72142563123974144564d65175577e38628a3 f260
def f263 : X 59070443575 4091 10 := fin (sp 2181570690 f262 (zz (sm t224 ee)))
def f264 : X 59070447095 4089 11 := xx ee
def f265 : X 59070447095 4091 11 := fin (sp 4032 f264 (zz (sm f263 ee)))
def f266 : X 24702092759 3895 9 := xx ee
def t225 : X 23628088726 3959 8 := tP 0x620960ca1ca2152a14e0 f195
def f267 : X 24702092759 3959 9 := fin (sp 1090785345 f266 (zz (sm t225 ee)))
def f268 : X 1023663997 3311 10 := xx ee
def t226 : X 956538489 3567 9 := tP 0x5808c0d810614c1dc21025c2d03123d34144564984db51b59c61e6df7207627e2 f267
def f269 : X 1023663997 3567 10 := fin (sp 4363141380 f268 (zz (sm t226 ee)))
def f270 : X 66521915261 3535 11 := xx ee
def f271 : X 66521915261 3567 11 := fin (sp 67645734912 f270 (zz (sm f269 ee)))
def t227 : X 56922427445 4087 9 := tP 0x450c41051921d72142563123974144564d65175577e38628a3 f250
def t228 : X 59070447095 4085 11 := tP 0x4308c0d210615e1c92102562e234f3d44604984da51b59c5dd69b75f7e1 f256
def t229 : X 59070447095 3959 11 := tP 0x4308c0d210615e1c92102562e234f3d44604984da51b59c5dd69b75f7e1 f271
def f272 : X 59070447095 4087 11 := fin (sp 4032 t228 (sp 2181570690 t229 (zz (sm t227 ee))))
def f273 : X 64424759100 1535 9 := xx ee
def t230 : X 55834791220 2047 8 := tP 0x8910f15521628f2d53973d75565976e0722763 f124
def f274 : X 64424759100 2047 9 := fin (sp 8726282760 f273 (zz (sm t230 ee)))
def f275 : X 65431392060 2030 10 := xx ee
def t231 : X 65431392000 2031 9 := tP 0x20c2522942d531238f3e141745b4945175625dc61c6a16e07617a2863 f154
def f276 : X 65431392060 2031 10 := fin (sp 63 f275 (zz (sm t231 ee)))
def t232 : X 64440487740 2039 10 := tP 0xc424a3d051a55b59c5dd6dc862 f276
def f277 : X 64440487740 2047 10 := fin (sp 16515072 t232 (zz (sm f274 ee)))
def f278 : X 66521915261 1983 11 := xx ee
def t233 : X 65431392060 2047 10 := tP 0xc424a3d051a55c59b5dd6dc862 f277
def f279 : X 66521915261 2047 11 := fin (sp 1090785345 f278 (zz (sm t233 ee)))
def f280 : X 15036056462 4094 7 := xx ee
def f281 : X 16110060495 3998 9 := xx ee
def t234 : X 3933135 4030 8 := tP 0x150540930d21891c8 f82
def f282 : X 16110060495 4030 9 := fin (sp 67645734912 f281 (zz (sm t234 ee)))
def t235 : X 2621450 4094 3 := tP 0x500d14154d6557 f20
def t236 : X 1835463 4094 6 := tP 0x904a08b18f1d021125228f2d23d441145249b4dc51d6dc f6
def t237 : X 3408717 4094 6 := tP 0x920c6215 f5
def f283 : X 16110060495 4094 9 := fin (sp 1090785345 f282 (zz (sm t235 (sm t236 (sm t237 (sm f280 ee))))))
def f284 : X 16361718735 4078 10 := xx ee
def f285 : X 16361718735 4094 10 := fin (sp 1056964608 f284 (zz (sm f283 ee)))
def f286 : X 22900987221 3053 9 := xx ee
def f287 : X 22900987221 3069 9 := fin (sp 1056964608 f286 (zz (sm t71 ee)))
def f288 : X 31625172829 2557 10 := xx ee
def f289 : X 31625172829 3069 10 := fin (sp 8726282760 f288 (zz (sm f287 ee)))
def f290 : X 66521915261 1022 11 := xx ee
def t238 : X 31625172829 3070 10 := tP 0x80860c910a32039e3e142261a f289
def f291 : X 66521915261 3070 11 := fin (sp 34905131040 f290 (zz (sm t238 ee)))
def t239 : X 49073544045 4094 10 := tP 0x451cb3123933d44554d551565d7e3 f285
def f292 : X 66521915261 4094 11 := fin (sp 17452565520 f291 (zz (sm t239 ee)))
def f293 : X 59070447095 1983 11 := xx ee
def f294 : X 59070447095 2047 11 := fin (sp 1090785345 f293 (zz (sm f231 ee)))
def t240 : X 1863687 4095 5 := tP 0xf0500953563983d84164db51c55c59b6dc f74
def t241 : X 13315200 4095 5 := tP 0x1cc28f2d230f3553d24124584964db55759b5dc61b f74
def t242 : X 14110773 4095 7 := tP 0x830cc11214f3953d541445851b55b5dc61b f1
def t243 : X 212211 4095 6 := tP 0x904f1131551961c924c2962d931b34f41b45c55b65b6dc f2
def t244 : X 24702185495 4095 8 := tP 0x140430920d311632034f39e3df4224d57e1 f73
def t245 : X 57996435510 4095 8 := tP 0x4708810914a20a24a35539941a45b5175575dc65f6a36e07227e28628a3 f178
def t246 : X 14646775 4095 9 := tP 0x4308c0d21061491cf2102562d835a3d445b49c4de5205a15e261c6de7207a1821862 f241
def t247 : X 59070447095 4093 11 := tP 0x4308c0d210615e1c92102562e234f3d44604984da51b59c5dd69b75f7e1 f257
def t248 : X 59070447095 4063 11 := tP 0x4308c0d210615e1c92102562e234f3d44604984da51b59c5dd69b75f7e1 f279
def t249 : X 59070447095 4031 11 := tP 0x4308c0d210615e1c92102562e234f3d44604984da51b59c5dd69b75f7e1 f292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f295 : X 59070447095 4095 11 := fin (sp 34905131040 f294 (sp 1090785345 t249 (sp 67645734912 t248 (sp 16515072 f272 (sp 258048 f265 (sp 4032 t247 (sp 63 f249 (zz (sm t240 (sm t241 (sm t145 (sm t242 (sm t100 (sm t243 (sm f242 (sm t244 (sm t245 (sm t246 ee))))))))))))))))))
def t250 : X 22548579669 3070 6 := tP 0x70891131952162934d555665e6e0722 f39
def t251 : X 23628087318 3070 6 := tP 0x4708910a51565f6e0722 f39
def f296 : X 24702092759 3070 9 := xx (sm t250 (sm t251 ee))
def f297 : X 33294125023 2558 10 := xx ee
def f298 : X 33294125023 3070 10 := fin (sp 8726282760 f297 (zz (sm f296 ee)))
def f299 : X 33294125023 4094 10 := fin (sp 17452565520 f298 (zz (sm f283 ee)))
def t252 : X 21474837760 3039 3 := tP 0x20e2918a3 f23
def f300 : X 23628088726 3039 8 := xx (sm t252 ee)
def f301 : X 24702092759 2975 9 := xx ee
def f302 : X 24702092759 3039 9 := fin (sp 1090785345 f301 (zz (sm f300 ee)))
def f303 : X 33294125023 2527 10 := xx ee
def f304 : X 33294125023 3039 10 := fin (sp 8726282760 f303 (zz (sm f302 ee)))
def t253 : X 16110060495 4063 9 := tP 0x440850d210615e18c1cf21025131e3d44604d65175a05e161e6e072175f7e0821 f126
def f305 : X 33294125023 4063 10 := fin (sp 17452565520 f304 (zz (sm t253 ee)))
def f306 : X 33294125023 3007 10 := xx ee
def t254 : X 971477049 4094 9 := tP 0x450830c41051921d72152563123d74154564d651761e6df7207617e1821 f283
def t255 : X 971480697 4092 10 := tP 0x5808c0d21061581dc2102562cc31c3d04134544db51b5de61f6e072176279f7e2862 f306
def f307 : X 971480697 4094 10 := fin (sp 4032 t255 (zz (sm t254 ee)))
def f308 : X 33294125023 2943 10 := xx ee
def t256 : X 971477049 4079 9 := tP 0xcc11215841545b5dc f126
def t257 : X 971480697 4077 10 := tP 0x5808c0d21061581dc2102562cc31c3d04134544db51b5de61f6e072176279f7e2862 f308
def f309 : X 971480697 4079 10 := fin (sp 4032 t257 (zz (sm t256 ee)))
def t258 : X 1835463 3839 6 := tP 0x904a08b18f1d02112522932d43d241345449b4dc51d f6
def t259 : X 22548579669 3839 6 := tP 0x80860ca10a24a4a051e5627a0 f5
def t260 : X 23628088704 3839 6 := tP 0x1c920b2562932d43e241f4604e251f5a06e272075f7e2 f6
def f310 : X 24702092759 3839 9 := xx (sm t258 (sm t259 (sm t169 (sm t260 ee))))
def f311 : X 33294125023 3327 10 := xx ee
def f312 : X 33294125023 3839 10 := fin (sp 8726282760 f311 (zz (sm f310 ee)))
def f313 : X 33294125023 2559 10 := xx ee
def t261 : X 16110060495 3583 9 := tP 0x5e0920c61e12154e0 f250
def f314 : X 33294125023 3583 10 := fin (sp 17452565520 f313 (zz (sm t261 ee)))
def t262 : X 5242880 3071 0 := tP 0x414456 f69
def f315 : X 24702092759 3071 8 := xx (sm t262 ee)
def f316 : X 8592032256 4093 1 := xx ee
def f317 : X 32220120960 3063 7 := xx ee
def f318 : X 23628087318 3063 6 := xx ee
def t263 : X 22548579669 3069 6 := tP 0x119321429679f f318
def t264 : X 32220120960 3069 7 := tP 0x1d52142532967e1 f317
def f319 : X 33294125023 3069 10 := xx (sm t263 (sm t264 (sm f38 ee)))
def f320 : X 33294125023 2935 10 := xx ee
def f321 : X 33294125023 3063 10 := fin (sp 2181570690 f320 (zz (sm f117 ee)))
def t265 : X 19 3071 1 := tP 0x9055121261561 f316
def t266 : X 21480079360 3071 3 := tP 0x4144565a05e2 f20
def t267 : X 21474837780 3071 4 := tP 0x891152162552955625a06e2720822 f191
def t268 : X 21480079380 3071 4 := tP 0x8910a24a5155625a06e0722 f191
def t269 : X 32220120960 3071 7 := tP 0x6208a0d61df21f2532a24e051f55f5a27e1 f280
def t270 : X 7079643 3071 6 := tP 0x150420930d21161891c84d4 f78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f322 : X 33294125023 3071 10 := fin (sp 67645734912 f304 (sp 16515072 f321 (sp 4032 f319 (sp 63 f298 (zz (sm t265 (sm t266 (sm t267 (sm t268 (sm t269 (sm t270 (sm f78 (sm f315 (sm f70 ee))))))))))))))
def t271 : X 2884299 4095 5 := tP 0xa0560d919b29b49c59c65c6dc f4
def t272 : X 3670926 4095 5 := tP 0x4c08f0d01d22162583183d24164964db51c558 f74
def t273 : X 33294125023 4031 10 := tP 0x4508b0d210615e1cc20f2562e23223d44144604d45205e161e6e072275f7a17e1862 f307
def t274 : X 33294125023 3967 10 := tP 0x4508b0d210615e1cc20f2562e23223d44144604d45205e161e6e072275f7a17e1862 f309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f323 : X 33294125023 4095 10 := fin (sp 17452565520 f322 (sp 8726282760 f314 (sp 4363141380 f312 (sp 2181570690 t274 (sp 1090785345 t273 (sp 67645734912 f305 (sp 63 f299 (zz (sm t271 (sm t272 (sm t207 (sm t111 (sm t150 (sm t98 (sm t44 (sm t58 (sm f242 ee)))))))))))))))))
def f324 : X 971477049 2047 8 := xx ee
def t275 : X 16110060495 4063 8 := tP 0x440850d210615e18c1cf21025131e3d44604d65175a05e161e6e072175f7e0821 f324
def f325 : X 16110060495 4095 8 := fin (sp 67645734912 t275 (zz (sm t44 ee)))
def f326 : X 32723437440 4079 8 := xx ee
def f327 : X 16361718735 4078 9 := xx ee
def t276 : X 16361718720 4079 8 := tP 0x18a49661c7a2 f326
def f328 : X 16361718735 4079 9 := fin (sp 63 f327 (zz (sm t276 ee)))
def f329 : X 16361718735 4095 9 := fin (sp 1056964608 f328 (zz (sm f325 ee)))
def f330 : X 24702092759 4093 8 := xx ee
def f331 : X 24702186967 4089 9 := xx ee
def f332 : X 24702186967 4093 9 := fin (sp 258048 f331 (zz (sm f330 ee)))
def f333 : X 1005563963 1983 10 := xx ee
def t277 : X 988520506 2047 9 := tP 0x470c810914a1dc2102562963543da41f4604db51a59f5e17627e2 f228
def f334 : X 1005563963 2047 10 := fin (sp 1090785345 f333 (zz (sm t277 ee)))
def t278 : X 49073544045 4063 10 := tP 0x580980cc10615e20d2502d231835a3933d341a4604984db55b59a5e161e65d69b6e071e7637a0821863 f334
def f335 : X 66521915261 3039 10 := xx (sm t278 ee)
def t279 : X 1023663997 3071 9 := tP 0x5808c0d81061471dc21024d2d235a3d34544984db51b59a61a69e6df7207627a07e2822 f332
def f336 : X 66521915261 3071 10 := fin (sp 67645734912 f335 (zz (sm t279 ee)))
def t280 : X 59070443575 4095 9 := tP 0x5e08c0d21121461921e22102563223503964154584a24e05165565995da61e65f69f6e07a27e3822863 f329
def t281 : X 59070447095 4093 10 := tP 0x4308c0d210615e1c92102562e234f3d44604984da51b59c5dd69b75f7e1 f336
def f337 : X 59070447095 4095 10 := fin (sp 4032 t281 (zz (sm t280 ee)))
def t282 : X 352408917 4079 6 := tP 0x70891131951c821625531939b41f4d555662165b6a271f7e2 f170
def t283 : X 357912597 4079 6 := tP 0x708910a1d425229631339541949b4db51f55f62165f6a271f7e2 f170
def t284 : X 374867350 4079 6 := tP 0x4608910c18c1cc20d28f30f34f49651655665e69f7217a17e1 f171
def t285 : X 596523200 4079 6 := tP 0x18c1cd2512d13d155761e65f761 f171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f338 : X 937393655 4079 10 := xx (sm t282 (sm t283 (sm t284 (sm t285 ee))))
def f339 : X 59993193975 4047 11 := xx ee
def f340 : X 59993193975 4079 11 := fin (sp 67645734912 f339 (zz (sm f338 ee)))
def f341 : X 59993193975 4095 11 := fin (sp 1056964608 f340 (zz (sm f337 ee)))
def t286 : X 33806219231 3967 10 := tP 0x5808c0c510615e1dc21024b2e235a3d146049e4db5205a25e16de75f7e0822 f338
def f342 : X 33806219231 4095 10 := fin (sp 2181570690 t286 (zz (sm f241 ee)))
def f343 : X 31632774976 4091 9 := xx (sm t82 ee)
def t287 : X 39258832896 2031 3 := tP 0x3905a05e36a0763822 f236
def t288 : X 596523200 2031 6 := tP 0x1921c92532d734f4d561e661763 f56
def f344 : X 42540628416 2031 9 := xx (sm t287 (sm t288 ee))
def f345 : X 33814345664 3955 10 := xx ee
def t289 : X 33806219200 3963 9 := tP 0x18a1dc22224b2912d031135839e3d24134934db5215db61c69f6e17217617a28a3 f344
def f346 : X 33814345664 3963 10 := fin (sp 16515072 f345 (zz (sm t289 ee)))
def f347 : X 33814345664 4091 10 := fin (sp 2181570690 f346 (zz (sm f343 ee)))
def f348 : X 32723437440 4093 8 := xx ee
def f349 : X 66521915200 3069 9 := xx ee
def t290 : X 49073544000 4093 8 := tP 0x1871cb28b3133943d54564d661965d71d79f7e38a3 f348
def f350 : X 66521915200 4093 9 := fin (sp 17452565520 f349 (zz (sm t290 ee)))
def f351 : X 1056698302 4092 10 := xx ee
def t291 : X 1056694334 4094 9 := tP 0x460880c910a14b18a20b28b3163563973d54144534d851e5605a15e261c66369d71d763823863 f350
def f352 : X 1056698302 4094 10 := fin (sp 4032 f351 (zz (sm t291 ee)))
def t292 : X 33814345664 4031 10 := tP 0x5808c0d210615e1981dc2102562e235a3d44604db5e175f7e2 f352
def f353 : X 33814345664 4095 10 := fin (sp 258048 f347 (sp 1090785345 t292 (zz (sm f178 ee))))
def f354 : X 48330365805 4055 9 := xx ee
def t293 : X 11983725 4087 8 := tP 0xf0550830d510914918d2102532d63113573933de41645f49f4df51e5605975e279f f72
def f355 : X 48330365805 4087 9 := fin (sp 67645734912 f354 (zz (sm t293 ee)))
def f356 : X 49085340525 4071 10 := xx ee
def f357 : X 49085340525 4087 10 := fin (sp 1056964608 f356 (zz (sm f355 ee)))
def t294 : X 49073544045 4095 9 := tP 0x451cb3123933d44554d551565d7e3 f329
def f358 : X 49085340525 4095 10 := fin (sp 16515072 f357 (zz (sm t294 ee)))
def f359 : X 49404373888 2047 8 := xx ee
def f360 : X 66588503936 3063 9 := xx ee
def t295 : X 50176122880 4087 8 := tP 0x1ce21a2602d43993df45351d5636e0 f359
def t296 : X 51266908160 4023 9 := tP 0x1cd20e25128c2cf30d35939a3dd41845b49a55759a61b69d7a2863 f360
def f361 : X 51266908160 4087 9 := fin (sp 1090785345 t296 (zz (sm t295 ee)))
def f362 : X 66537905984 4085 10 := xx ee
def t297 : X 66537902080 4087 9 := tP 0x3504d665c7e2 f361
def f363 : X 66537905984 4087 10 := fin (sp 4032 f362 (zz (sm t297 ee)))
def t298 : X 66537905984 3071 10 := tP 0x21e24c2922d83a141545b5225dc6a3 f363
def f364 : X 66537905984 4095 10 := fin (sp 16515072 f363 (sp 17452565520 t298 (zz (sm t197 ee))))
def f365 : X 31632773120 4063 8 := xx ee
def f366 : X 66588503936 1919 9 := xx ee
def t299 : X 64440487680 2047 8 := tP 0x20c2522982da31238f3e141545b4985155625dc6a16e07227a1863 f365
def f367 : X 66588503936 2047 9 := fin (sp 2181570690 f366 (zz (sm t299 ee)))
def f368 : X 61083979264 4059 9 := xx ee
def t300 : X 954437120 4091 8 := tP 0x20b3d441a4605175e169d762 f134
def f369 : X 61083979264 4091 9 := fin (sp 67645734912 f368 (zz (sm t300 ee)))
def t301 : X 16510848 2047 9 := tP 0x1db21c24a2962d035d3a13d04174e252355b5a25dd6e27228628a3 f369
def t302 : X 66588503936 2015 10 := tP 0x1da21024a2962e235b3d04144604dc51b55a59c5df69b6dc7617e1862 f212
def f370 : X 66588503936 2047 10 := fin (sp 67645734912 t302 (zz (sm t301 ee)))
def f371 : X 67628691328 2031 10 := xx (sm f370 ee)
def f372 : X 67628691328 2047 10 := fin (sp 1056964608 f371 (zz (sm f367 ee)))
def t303 : X 67628691328 4091 10 := tP 0x1dc2222562d035d3a33d74db52169f f372
def f373 : X 67628691328 4095 10 := fin (sp 258048 t303 (sp 34905131040 f372 (zz (sm f178 ee))))
def f374 : X 32723437470 4092 9 := xx ee
def f375 : X 32723437470 4093 9 := fin (sp 63 f374 (zz (sm f348 ee)))
def f376 : X 32723437470 4095 9 := fin (sp 4032 f375 (zz (sm f133 ee)))
def f377 : X 939757056 2045 6 := xx ee
def t304 : X 14176800768 3999 7 := tP 0x3103d141151a59b5d861a69b7a28638a3 f150
def t305 : X 14180155392 3999 7 := tP 0x39441545249451a59b5d861a69b7a28638a3 f150
def t306 : X 22554169344 3999 6 := tP 0x25228c2de3123923d441246049e5a06e071e7627a0 f377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f378 : X 31632773120 3999 10 := xx (sm t304 (sm t305 (sm t306 ee)))
def f379 : X 12516335 1982 11 := xx ee
def t307 : X 12250030 2046 10 := tP 0x4c0900d21561d821a25b2dc31035e3d441a4604e159b5e261a69e6e171e7a1862 f378
def f380 : X 12516335 2046 11 := fin (sp 1090785345 f379 (zz (sm t307 ee)))
def f381 : X 228855 1915 9 := xx ee
def t308 : X 220533 2043 8 := tP 0x8c0c610614921024a2922d431539e42046149551e5607a0821 f51
def f382 : X 228855 2043 9 := fin (sp 2181570690 f381 (zz (sm t308 ee)))
def f383 : X 49085337600 2043 8 := xx ee
def f384 : X 23628087318 3807 6 := xx ee
def t309 : X 1863687 3838 7 := tP 0x1005609e3604204e25a27a0 f49
def t310 : X 9850917 3838 7 := tP 0x1009615e3123944174605a05e27a2 f49
def t311 : X 54093 3838 6 := tP 0x104f0830c410919321425631f3a03e24df52259f7e0 f384
def t312 : X 3408717 3838 6 := tP 0x10550830c410919321625f4a04e05155625a07e2822 f384
def t313 : X 195567 3838 9 := tP 0xf04d0910c410c14e18920b24a3d0 f382
def t314 : X 12323823 3838 9 := tP 0x150570930c41121541891cb20b24a3123543974154534d4517 f382
def t315 : X 12250030 3838 8 := tP 0x4c0920d815a1db21d25e2e03183613983da45249e4e351b5605dd61a6a16de7617a0823 f383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f385 : X 12516335 3838 11 := xx (sm t309 (sm t310 (sm t311 (sm t312 (sm t313 (sm t314 (sm t315 ee)))))))
def f386 : X 23628088726 3806 8 := xx ee
def t316 : X 23628088704 3807 7 := tP 0x1cc20e2903104964d67a27e2 f49
def f387 : X 23628088726 3807 8 := fin (sp 63 f386 (zz (sm t316 ee)))
def f388 : X 255591375 3895 9 := xx ee
def t317 : X 221512525 4023 8 := tP 0x10480860c41091871da21824a29b4934da51855659b61f6a06e2 f387
def f389 : X 255591375 4023 9 := fin (sp 2181570690 f388 (zz (sm t317 ee)))
def t318 : X 36873 3582 3 := tP 0x140d63203e25225a0 f114
def t319 : X 163880 3582 3 := tP 0xd41563e04625205a2 f114
def t320 : X 2621450 3582 3 := tP 0x540d64e05155625a0 f114
def t321 : X 845 3582 4 := tP 0x708a0d319521624a2934d5556 f37
def t322 : X 10915881 3582 7 := tP 0xe0d01543123953d641745e51656059e5e27a0822 f49
def t323 : X 54093 3582 6 := tP 0x10480860c410919321425631f3a03e27e0 f318
def t324 : X 170601 3582 6 := tP 0x104b0890c91061461932542d631f3e04624e252059f7e2 f384
def t325 : X 2884299 3582 6 := tP 0x20470890c41061941d625f4a05155625a07e0822 f384
def t326 : X 3408717 3582 6 := tP 0x10480860c410919321625f4a051656259f f318
def t327 : X 3994575 3582 9 := tP 0x150540930d21891c831835939a3db61b65a f389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f390 : X 12516335 3582 11 := xx (sm t318 (sm t319 (sm t320 (sm t321 (sm t322 (sm t323 (sm t324 (sm t325 (sm t326 (sm t327 ee))))))))))
def t328 : X 325 4094 3 := tP 0x10091196217417 f20
def t329 : X 147492 4094 3 := tP 0x90156397417457597 f20
def t330 : X 54093 4094 6 := tP 0x8c0c620f3123943d5 f5
def t331 : X 9850917 4094 6 := tP 0x908a14b24c2922cc30f3903d041445249b51c5dd71d f6
def t332 : X 10383399 4094 8 := tP 0x904a08b14f24c2922cc3103553963d641445449b4dc51d59c5db6dd71d f124
def t333 : X 11448363 4094 8 := tP 0x904a0cb15024c2922cc31635b41545649c4dd55b59d5dc6dd f124
def t334 : X 3994575 4094 9 := tP 0x4408c0d21061901d621825a35b3d44184dc59a69b6dc f7
def t335 : X 11983725 4094 9 := tP 0x920cc1061461902162582da3123943d441645b5155985dc69c f7
def t336 : X 12516335 3966 11 := tP 0x451cb3123573943d5453 f380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f391 : X 12516335 4094 11 := fin (sp 34905131040 f380 (sp 8726282760 f390 (sp 4363141380 f385 (sp 2181570690 t336 (zz (sm t328 (sm t329 (sm t235 (sm t330 (sm t237 (sm t331 (sm t332 (sm t333 (sm t334 (sm t335 ee)))))))))))))))
def f392 : X 50478382063 4062 12 := xx ee
def f393 : X 50478382063 4094 12 := fin (sp 67645734912 f392 (zz (sm f391 ee)))
def f394 : X 8128479 2557 9 := xx ee
def t337 : X 3933135 3581 8 := tP 0x150540930d21891c8 f10
def f395 : X 8128479 3581 9 := fin (sp 17452565520 f394 (zz (sm t337 ee)))
def f396 : X 30541874972 3068 9 := xx ee
def t338 : X 30541873180 3070 8 := tP 0x840c451c55a59b6a26e0721 f183
def f397 : X 30541874972 3070 9 := fin (sp 4032 f396 (zz (sm t338 ee)))
def t339 : X 426088025 3070 9 := tP 0x1504f09b1091961d021c30f3db4db51861c f395
def t340 : X 22900987221 3070 9 := tP 0x808610a32039e42261a f287
def t341 : X 31146233885 3070 9 := tP 0x140550920d511632036139e3e14224d57e1 f34
def f398 : X 31632775005 3070 12 := xx (sm t339 (sm t340 (sm f397 (sm t341 ee))))
def f399 : X 68719476735 2942 14 := xx ee
def f400 : X 68719476735 1022 14 := xx ee
def f401 : X 68719476735 3070 14 := fin (sp 2181570690 f399 (sp 34905131040 f400 (zz (sm f398 ee))))
def f402 : X 68719476735 3903 14 := xx ee
def t342 : X 66537902141 4031 12 := tP 0x5808c0d211815e1981dc2102562e235a3d44184604db59c5e169c6e27627e2 f393
def t343 : X 68719476735 4029 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f401
def f403 : X 68719476735 4031 14 := fin (sp 4032 t343 (sp 2181570690 f402 (zz (sm t342 ee))))
def f404 : X 16361718720 3949 9 := xx ee
def t344 : X 16110060480 3965 8 := tP 0x5e0920c619e1e12154e0 f192
def f405 : X 16361718720 3965 9 := fin (sp 1056964608 f404 (zz (sm t344 ee)))
def f406 : X 57996438966 3964 10 := xx ee
def t345 : X 57996435510 3966 9 := tP 0x460871081491881c820935239541845949651755759a5db62265f6a36e07a27e3823863 f405
def f407 : X 57996438966 3966 10 := fin (sp 4032 f406 (zz (sm t345 ee)))
def f408 : X 23997187478 3822 9 := xx ee
def t346 : X 23628088726 3838 8 := tP 0x620960ca1ca2152a14e0 f115
def f409 : X 23997187478 3838 9 := fin (sp 1056964608 f408 (zz (sm t346 ee)))
def f410 : X 57996438966 1790 10 := xx ee
def t347 : X 23628178838 3838 9 := tP 0x35939a41c f409
def f411 : X 57996438966 3838 10 := fin (sp 34905131040 f410 (zz (sm t347 ee)))
def t348 : X 5368709440 4029 3 := tP 0x19421651e5a07a2822 f114
def t349 : X 187433664 4029 6 := tP 0x18a49661c f39
def f412 : X 16361718720 4029 9 := xx (sm t348 (sm t349 ee))
def f413 : X 57996438966 3068 10 := xx ee
def t350 : X 57996435510 3070 9 := tP 0x460871081491881c820935239541845949651755759a5db62265f6a36e07a27e3823863 f412
def f414 : X 57996438966 3070 10 := fin (sp 4032 f413 (zz (sm t350 ee)))
def t351 : X 2621450 3966 3 := tP 0x4e0d13954534e0563 f23
def f415 : X 15270936590 3966 8 := xx (sm t351 ee)
def f416 : X 32723437440 3023 9 := xx ee
def t352 : X 32220120960 3039 8 := tP 0x6208a0d61e220a2562994e051955959a65f6a26e07e1822 f415
def f417 : X 32723437440 3039 9 := fin (sp 1056964608 f416 (zz (sm t352 ee)))
def t353 : X 57996435510 2046 9 := tP 0x4708810914a1e221025629635539941a45b4e051955959a5dc65f69f6e07227e38628a3 f417
def f418 : X 57996438966 2046 10 := fin (sp 4032 f229 (zz (sm t353 ee)))
def t354 : X 1572870 4094 3 := tP 0x500914144d6517 f20
def t355 : X 55834791220 4094 7 := tP 0x450c41051cb24a28b3934144554d55157e38628a3 f280
def t356 : X 55848419380 4094 7 := tP 0x450c41051d72142563974144564d65175577e38628a3 f280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f419 : X 57996438966 4094 10 := fin (sp 34905131040 f418 (sp 17452565520 f414 (sp 4363141380 f411 (sp 2181570690 f407 (zz (sm t354 (sm t355 (sm t356 ee))))))))
def t357 : X 6817408 3063 4 := tP 0x1d5253296 f37
def t358 : X 15445632 3063 7 := tP 0x20b3543df4204615175e27e2821862 f317
def t359 : X 64440487680 3063 8 := tP 0x20c2522982da3183903e241b45652256159d5e169b6e07627a0822863 f383
def f420 : X 66588503936 3063 10 := xx (sm t88 (sm t357 (sm t358 (sm f317 (sm t359 ee)))))
def f421 : X 66588503998 2558 11 := xx ee
def t360 : X 49404373934 3582 10 := tP 0x4a0900d61621c820e2602902d434e3df4534e051f5615e1863 f420
def f422 : X 66588503998 3582 11 := fin (sp 17452565520 f421 (zz (sm t360 ee)))
def f423 : X 66588503998 4094 11 := fin (sp 8726282760 f422 (zz (sm f419 ee)))
def t361 : X 50176122880 4087 9 := tP 0x1ce21a2602d43993df45351d5636e0 f182
def t362 : X 51266908160 4023 10 := tP 0x1cd20e25128c2cf30d35939a3dd41845b49a55759a61b69d7a2863 f420
def f424 : X 51266908160 4087 10 := fin (sp 1090785345 t362 (zz (sm t361 ee)))
def f425 : X 67628691328 2943 11 := xx ee
def t363 : X 65447120640 3071 10 := tP 0x20c24d2922d330d35538f3e141845b4d65185625995dc6226626a16e071e7617a27e2863 f424
def f426 : X 67628691328 3071 11 := fin (sp 2181570690 f425 (zz (sm t363 ee)))
def f427 : X 14180156237 3821 9 := xx ee
def t364 : X 13962052429 3837 8 := tP 0x5e0920c61e12154e0821 f82
def f428 : X 14180156237 3837 9 := fin (sp 1056964608 f427 (zz (sm t364 ee)))
def t365 : X 14180156224 4093 7 := tP 0x480890c61881d42152524e052155e61e6a16e079f7e1 f280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f429 : X 14180156237 4093 9 := fin (sp 4363141380 f428 (zz (sm t16 (sm t73 (sm t365 ee)))))
def t366 : X 14176801613 4093 9 := tP 0x3123943d5 f429
def f430 : X 31625172829 4093 10 := fin (sp 17452565520 f289 (zz (sm t366 ee)))
def f431 : X 59056029175 2943 10 := xx ee
def f432 : X 59056029175 3071 10 := fin (sp 2181570690 f431 (zz (sm t219 ee)))
def f433 : X 32723435550 2942 9 := xx ee
def f434 : X 32723435550 3070 9 := fin (sp 2181570690 f433 (zz (sm t338 ee)))
def f435 : X 30541873180 3039 8 := xx ee
def f436 : X 31632654365 3039 9 := fin (sp 1090785345 f219 (zz (sm f435 ee)))
def t367 : X 408944640 3071 3 := tP 0x41545659b5dc f20
def t368 : X 28360310810 3071 6 := tP 0x108319321529661f65f6a16e172279f821 f19
def t369 : X 32723435550 3055 9 := tP 0x108349351561f65f6a16e072279f f436
def t370 : X 32723435550 3039 9 := tP 0x149361979f f436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f437 : X 32723435550 3071 9 := fin (sp 67645734912 t370 (sp 1056964608 t369 (sp 16515072 f140 (sp 63 f434 (zz (sm t367 (sm t268 (sm t368 ee))))))))
def f438 : X 67628433470 1023 10 := xx ee
def f439 : X 67628433470 3071 10 := fin (sp 34905131040 f438 (zz (sm f437 ee)))
def t371 : X 12884902668 3582 4 := tP 0x870ca1e12134e05605a1 f37
def t372 : X 6389784 3582 3 := tP 0x500840d01163d641f5605a27e2822 f40
def f440 : X 30072227612 3582 8 := xx (sm t371 (sm t372 ee))
def f441 : X 31625172800 3069 8 := xx ee
def t373 : X 21474837760 3069 3 := tP 0x2142965225a0 f114
def t374 : X 30541874944 3069 7 := tP 0x1d522125b29b4d652255c59b69c71f7e2862 f317
def t375 : X 27269633600 3069 8 := tP 0x890ca1061892152562923123a13e241e49652255e61e6e17227a0821862 f440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f442 : X 31632774976 3069 10 := xx (sm t373 (sm t13 (sm t374 (sm t375 (sm f441 ee)))))
def t376 : X 3380 3069 3 := tP 0x4508421f2a02e27e2 f40
def t377 : X 13110400 3069 3 := tP 0x570961131d72962d34df5a05e2 f40
def t378 : X 14421495 3069 8 := tP 0x30490840ca11614e18f1d020a24f2922d53d54174a04e15155575a15e2821 f440
def t379 : X 16256958 3069 8 := tP 0x4e0960ca14f1d02152e03973e04204e15e2821 f440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f443 : X 16519167 3069 10 := xx (sm t12 (sm f37 (sm t14 (sm t376 (sm t377 (sm f38 (sm t378 (sm t379 ee))))))))
def f444 : X 3933120 4029 5 := xx ee
def f445 : X 43631411200 2043 5 := xx ee
def t380 : X 3445 3069 5 := tP 0x708911215318a1c820b24a2942d54d4 f444
def t381 : X 224640 3069 5 := tP 0x1cf2152972db35d3a13d042345755d5e36e3763 f445
def t382 : X 15208064 3069 5 := tP 0x18a20b496517 f444
def t383 : X 203889 3069 6 := tP 0x108c10614c1932942d631f4204625205a0822 f318
def t384 : X 15445632 3069 7 := tP 0x1d52172532962d73543df4204615175e2821862 f317
def t385 : X 228855 3069 9 := tP 0x5808c10615a1dc2102de3604626a07a0822 f287
def t386 : X 8255455 3069 10 := tP 0x150540930d21161891c831835939a3db41c61b65a f41
def t387 : X 16244605 3069 10 := tP 0x8c0d210615e2102562e03d44615e2821862 f93
def t388 : X 16510910 3069 10 := tP 0x4608c0d211815a1981db2102562dc35e3d44604e15e269e6e1721862 f442
abbrev Qa5 (k : ℕ) (s : St) : Bool := !Qb7 16777215 5117532 11659683 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Qju := QcZ 16777215 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev Qjv : List St := ((QcS 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff (QbZ 16777215 5117532 [(3445,6),(224640,6),(15208064,6),(203889,7),(15445632,8),(228855,10),(16519167,11),(8255455,11),(16244605,11),(16510910,11)] (inpA 3069)) (fun l => QcB 16777215 [] l && Qbv 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 603911265443015078 12 l)).map (fun l => (⟨0, Nat.sub 603911265443015078 (sumC l), l⟩ : St)))
abbrev Qli : List W := [⟨63, 0x7fffffffff9244924092481249, 0x1c00e007003801c00e007003801c00e0071440d04286089051, 0x7fe3ff1ff88204020010400208, 0x1c00e007003801c00e007003ffe3ff1ff88604420214408218, 16781376, 0, 16781376⟩, ⟨258048, 0xffffffc00000000000000000000092409240124802, 0xf007803c01e00f007803c01e00f007803c08086011148524e02, 0xe1ff0fc00000000000000000000010408200000000, 0xf007803c0e1ff0fc7803c01e00f007803c08014418308400600, 68719480833, 0, 68719480833⟩, ⟨16515072, 0x7fffffffff000000000000000000000000002409240924812490, 0x7003801c00e007003801c00e007003801c0028090688308120a0, 0xffc7fe3ff000000000000000000000000000400200104000410, 0xffc7fe3ffe007003801c00e007003801c000c00228114000430, 1074004033, 0, 1074004033⟩, ⟨266305, 0x1fff0007ffc000000fff8000000000242244044084c890, 0x4002001000800400200100080040020011440c00000008051, 0x1ffe0007ff8000000fff00000000002022040440844880, 0x4003ffe000fff8002001fff000400200130628404408448c1, 18014398526263360, 0, 18014398526263360⟩, ⟨532610, 0x3ffe000000000000000000000000000000001200024002400, 0x12809404a025012809404a025012809404a00002024070a1c00, 0x3f6a000000000000000000000000000000001000020002000, 0x12bf6a04a025012809404a025012809404a00010024230a3800, 281474976972801, 0, 281474976972801⟩, ⟨1065220, 0x1fff0240024000480009, 0x12409204902481240920490248124092049003280a1060c0000c, 0x1b6f0040004000080001, 0x124092049024812409204902481240921b6f0168085060880005, 17043456, 0, 17043456⟩, ⟨2130440, 0x1fff0000003ffe0009900112012200264, 0x2401200900480240120090048024012009008883050010010222, 0x16ff0000002dfe0001100102002200044, 0x240120090048024012016ff4802402dfe9001183142002210046, 1074004033, 0, 1074004033⟩, ⟨8521760, 0xfff800000000000000000000000090009200120002, 0x409204902481240920490248124092049024601010ca80242180, 0x7ed800000000000000000000000080001000120002, 0x40920490247edc09204902481240920490246080105880362182, 4398046511104, 0, 4398046511104⟩]
abbrev Qf9 : List St := [255].map (Qfo 603911265443015078 Qli)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qlg : Qjv = Qf9 := by decide +kernel
abbrev n446_Y1 : List St := (Qf9).flatMap (Qju 11)
def Qkj : (n446_Y1.take 3).all (Qa5 11) = true := by decide +kernel
def Qki : ((n446_Y1.drop 3).take 1).all (Qa5 11) = true := by decide +kernel
def Qkh : ((n446_Y1.drop 4).take 1).all (Qa5 11) = true := by decide +kernel
abbrev n446_Y5 : List St := ((n446_Y1.drop 5).take 1).flatMap (Qju 10)
def Qkf : (n446_Y5.take 3).all (Qa5 10) = true := by decide +kernel
def Qke : ((n446_Y5.drop 3).take 5).all (Qa5 10) = true := by decide +kernel
def Qkd : ((n446_Y5.drop 8).take 1).all (Qa5 10) = true := by decide +kernel
def Qkc : ((n446_Y5.drop 9).take 4).all (Qa5 10) = true := by decide +kernel
def Qiq : (n446_Y5.drop 13).all (Qa5 10) = true := by decide +kernel
def Qkg : ((n446_Y1.drop 5).take 1).all (Qa5 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n446_Y5 (Qa5 10) 3 Qkf (Qaa n446_Y5 (Qa5 10) 3 5 Qke (Qaa n446_Y5 (Qa5 10) 8 1 Qkd (Qaa n446_Y5 (Qa5 10) 9 4 Qkc Qiq))))
def Qip : ((n446_Y1.drop 6).take 2).all (Qa5 11) = true := by decide +kernel
def Qio : ((n446_Y1.drop 8).take 2).all (Qa5 11) = true := by decide +kernel
def Qin : ((n446_Y1.drop 10).take 2).all (Qa5 11) = true := by decide +kernel
def Qim : (n446_Y1.drop 12).all (Qa5 11) = true := by decide +kernel
def Qkk : (Qf9).all (Qa5 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n446_Y1 (Qa5 11) 3 Qkj (Qaa n446_Y1 (Qa5 11) 3 1 Qki (Qaa n446_Y1 (Qa5 11) 4 1 Qkh (Qaa n446_Y1 (Qa5 11) 5 1 Qkg (Qaa n446_Y1 (Qa5 11) 6 2 Qip (Qaa n446_Y1 (Qa5 11) 8 2 Qio (Qaa n446_Y1 (Qa5 11) 10 2 Qin Qim)))))))
def Qkl : (Qjv).all (Qa5 12) = true := Qca Qlg Qkk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qlh : QaY 16777215 5117532 11659683 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 603911265443015078 12 [(3445,6),(224640,6),(15208064,6),(203889,7),(15445632,8),(228855,10),(16519167,11),(8255455,11),(16244605,11),(16510910,11)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qlf : E 16777215 3069 12 [] := QaS Qlh (sm t380 (sm t381 (sm t382 (sm t383 (sm t384 (sm t385 (sm f443 (sm t386 (sm t387 (sm t388 ee)))))))))) (Qby Qkl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f446 : X 16777215 3069 12 := fin Qlf
def f447 : X 68719476735 3053 14 := xx ee
def f448 : X 68719476735 1021 14 := xx ee
def t389 : X 68719476735 3037 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f448
def f449 : X 68719476735 3069 14 := fin (sp 1056964608 f447 (sp 67645734912 t389 (zz (sm f446 ee))))
def f450 : X 49404373934 2044 11 := xx ee
def t390 : X 49404370990 2046 10 := tP 0x4c0900d215631235838f3d542145a4a14db5155a05dc6216a171f7a07e08218a3 f378
def f451 : X 49404373934 2046 11 := fin (sp 4032 f450 (zz (sm t390 ee)))
def f452 : X 67662512064 3003 12 := xx ee
def t391 : X 66588503936 3067 11 := tP 0x6208a0d61501df21f2532a22cd3633a33d74224e051f55f5e37e1 f451
def f453 : X 67662512064 3067 12 := fin (sp 1090785345 f452 (zz (sm t391 ee)))
def f454 : X 68719476735 3066 14 := xx ee
def f455 : X 68719476735 3051 14 := xx ee
def f456 : X 68719476735 3067 14 := fin (sp 63 f454 (sp 1056964608 f455 (zz (sm f453 ee))))
def f457 : X 16110060495 3549 9 := xx ee
def f458 : X 16110060495 3581 9 := fin (sp 67645734912 f457 (zz (sm t337 ee)))
def f459 : X 62174761017 3031 10 := xx ee
def t392 : X 971477049 3063 9 := tP 0x450830c41051921d72152563123d74154564d651761e6df7207617e1821 f458
def f460 : X 62174761017 3063 10 := fin (sp 67645734912 f459 (zz (sm t392 ee)))
def f461 : X 67628433470 1015 10 := xx ee
def f462 : X 67628433470 3063 10 := fin (sp 34905131040 f461 (zz (sm f140 ee)))
def f463 : X 24696157655 2941 9 := xx ee
def f464 : X 24696157655 3069 9 := fin (sp 2181570690 f463 (zz (sm t71 ee)))
def t393 : X 903303221 3063 9 := tP 0x5808c1121581921dc21029635a41445249c5da61e69f7207627e2 f464
def t394 : X 65447116800 3063 9 := tP 0x1cf20e2512d03553943d74174564db51a55d59a5dc6dc71d7e18638a3 f181
def t395 : X 66537652285 3063 10 := tP 0x149361979f f462
def f465 : X 66537902141 3063 12 := xx (sm t6 (sm t393 (sm f12 (sm t394 (sm f460 (sm t395 ee))))))
def f466 : X 68719476735 3061 14 := xx ee
def f467 : X 68719476735 2935 14 := xx ee
def f468 : X 68719476735 3063 14 := fin (sp 4032 f466 (sp 2181570690 f467 (zz (sm f465 ee))))
def t396 : X 15036056448 3551 7 := tP 0x1ce2102513904d65577e2863 f150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f469 : X 16110060495 3551 10 := xx (sm t396 (sm f24 (sm f252 ee)))
def f470 : X 48330365805 2037 11 := xx ee
def t397 : X 48318569325 2045 10 := tP 0x5e08c0c615e1e120f2e13123933d44554e05205607e3 f469
def f471 : X 48330365805 2045 11 := fin (sp 16515072 f470 (zz (sm t397 ee)))
def f472 : X 50478382063 1917 12 := xx ee
def f473 : X 50478382063 2045 12 := fin (sp 2181570690 f472 (zz (sm f471 ee)))
def f474 : X 68719476735 2927 14 := xx ee
def t398 : X 66537902141 3055 12 := tP 0x5e08c0d211e15819e1e22102562dc31236138f3d541e45b4e05155a25da61e6a26dc7217607e38218628a3 f473
def f475 : X 68719476735 3055 14 := fin (sp 4032 f447 (sp 2181570690 f474 (zz (sm t398 ee))))
def f476 : X 68719476735 2029 14 := xx ee
def f477 : X 68719476735 2045 14 := fin (sp 1056964608 f476 (sp 17452565520 f448 (zz (sm f473 ee))))
def f478 : X 68719476735 3007 14 := xx ee
def f479 : X 68719476735 2943 14 := xx ee
def f480 : X 68719476735 2815 14 := xx ee
def f481 : X 68719476735 2559 14 := xx ee
def f482 : X 68719476735 1023 14 := xx ee
def t399 : X 15708219 3071 9 := tP 0x4208c0d21061482102563163543d841a45b4de5185a05e16206a06de7a0 f429
def t400 : X 14646775 3071 10 := tP 0x4308c0d21061491cf2102562d835a3d445b49c4de5205a15e261c6de7207a1821862 f430
def t401 : X 16244605 3071 10 := tP 0x8c0d210615e2102562e03d44615e2821862 f94
def t402 : X 460175067 3071 10 := tP 0x5808c0d21061dc2102563503d441a4db f42
def t403 : X 494262109 3071 10 := tP 0x1504f09b1091961d021c30f3903d3419518 f42
def t404 : X 1056694334 3071 10 := tP 0x5c0960c71501da2142962ce35d3973d44db51555659a5da65a69f6e0722763 f419
def t405 : X 57811619893 3071 10 := tP 0x1922142962d7 f255
def t406 : X 66537652285 3071 10 := tP 0x149361979f f439
def t407 : X 66588503998 3071 11 := tP 0x620960ca1501e12152cf3633974e0 f423
def t408 : X 68719476735 3039 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f477
abbrev Qbw (k : ℕ) (s : St) : Bool := !Qb7 68719476735 4434302556 64285174179 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820 k s.ls s.pz s.ws
abbrev Qjs := QcZ 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820
abbrev Qjt : List St := ((QcS 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (QbZ 68719476735 4434302556 [(15708219,10),(14646775,11),(16244605,11),(460175067,11),(494262109,11),(1056694334,11),(33294125023,11),(57797729653,11),(57811619893,11),(59056029175,11),(66537652285,11),(528349151,12),(66521915261,12),(66588503998,12),(67628691328,12)] (inpA 3071)) (fun l => QcB 68719476735 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040] l && Qbv 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820 0x228a28a38e38e38e38e38e4 14 l)).map (fun l => (⟨0, Nat.sub 0x228a28a38e38e38e38e38e4 (sumC l), l⟩ : St)))
abbrev Qle : List W := [⟨63, 0x1fffffffffffffffff2142108108408421, 0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000076102102108008003, 0x1ffffe3ffffc7ffff80040008000400420, 0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8404000a000400422, 0x1000000000000000000000, 0, 0x1000000000000000000000⟩, ⟨4032, 0x3ffffffffffffffffe000000000000000000810842842142108, 0x380000700000e00001c0000380000700000e00001c0000380000700000e00001c0000389000208002102108, 0x3fffe3ffffc7ffff8e000000000000000000810842840040000, 0x380000700000e00001c0000380000700000e3fffe3ffffc7ffff8e0000e00001c0000389810a4a840040000, 0x1001000040000001, 0, 0x1001000040000001⟩, ⟨258048, 0xfffffffffffc00000000000000000000000000000000004204210210810842, 0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00210490090c80c00, 0xfff87ffff0fc00000000000000000000000000000000004004200200010042, 0x3c0000780000f00001e00003c0fff87ffff0fc001e00003c0000780000f00001e00003c04014680280490442, 0x1000001000000000, 0, 0x1000001000000000⟩, ⟨16515072, 0x1fffffffffffffffff000000000000000000000000000000000000000000000010a1085084204210, 0x1c0000380000700000e00001c0000380000700000e00001c0000380000700000e00001c000084804024004224, 0x1ff8fffff1ffffe3ff00000000000000000000000000000000000000000000001021081080200010, 0x1c00003801ff8fffff1ffffe3ff00380000700000e00001c0000380000700000e00001c0010258810a0200034, 0x1000040040000000000, 0, 0x1000040040000000000⟩, ⟨1056964608, 0xfffffe0000000000000000000000000000000000000000000000000000000000000000400020001080084, 0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0000c20020a012010c0, 0xf83ffe0000000000000000000000000000000000000000000000000000000000000000000000000080004, 0x3e000f83ffe0f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0000820000a00281044, 0x40000040001000001041, 0, 0x40000040001000001041⟩, ⟨67645734912, 0x7fffff0000000000000000000000000000000000000000000000000000000000000000000008008400420021000, 0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c00000049041440070010, 0x3ffff0000000000000000000000000000000000000000000000000000000000000000000008000400020001000, 0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c00008041441060051010, 0x40000000041041041, 0, 0x40000000041041041⟩, ⟨1090785345, 0x7fffff000001fffffc00000000000fffffe000000000000000000a80056000b0005a, 0x420010840021080042100084200108400210800421000842001084002108004210008420012802042000200053, 0x7bdffe000001ef7ff800000000000f7bffc000000000000000000280014000900008, 0x4200108400210800421000fbdffe084003ef7ff821000842001f7bffc108004210008420012282014000900009, 0x1040000000000040000000, 0, 0x1040000000000040000000⟩, ⟨2181570690, 0x3fffff80000000000000000000000000000000000000000000000000001001080004000200, 0x8404a1080942101284202508404a1080942101284202508404a1080942101284202508404a1401180112102000, 0x3bdfda80000000000000000000000000000000000000000000000000000000000004000200, 0x8404a10809421012bbdfda88404a1080942101284202508404a1080942101284202508404a0400100116102200, 0x1001001040001001000, 0, 0x1001001040001001000⟩, ⟨4363141380, 0x7fffff0000000000000000000000000000000000000000000000000000000000000007fffff8108408420421021, 0x84900109200212400424800849001092002124004248008490010920021240042480084908200428024405928, 0x7f7b6f0000000000000000000000000000000000000000000000000000000000000007f7b6f0108000400020001, 0x7f7b6f0109200212400424800849001092002124004248008490010920021240042487f7b6f0308020404024909, 262145, 0, 262145⟩, ⟨8726282760, 0xfffffe00000000000000000000000000000000007fffff000000000003fffff800000240092004b080584, 0x1009002012004024008048010090020120040240080480100900201200402400804801009000088810040080604, 0xdfedfe00000000000000000000000000000000006ff6ff0000000000037fb7f800000240012000b000180, 0x100900dfedfe40240080480100900201200402400804806ff6ff2012004024037fb7f900900248813000b000380, 18300271532703808, 0, 18300271532703808⟩, ⟨34905131040, 0xfffffe00000000000000000000000000000000000000004004200210010800, 0x4210248420490840921081242102484204908409210812421024842049084092108124210244104204208038080, 0x7bdfb600000000000000000000000000000000000000000000000010000800, 0x421024842049084092108124210247bdfb708409210812421024842049084092108124210240100004018028880, 0x40000001001040000, 0, 0x40000001001040000⟩]
abbrev Qf8 : List St := [2047].map (Qfo 0x228a28a38e38e38e38e38e4 Qle)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qlc : Qjt = Qf8 := by decide +kernel
abbrev n483_Y1 : List St := (Qf8).flatMap (Qjs 13)
def Qj9 : (n483_Y1.take 4).all (Qbw 13) = true := by decide +kernel
def Qj8 : ((n483_Y1.drop 4).take 1).all (Qbw 13) = true := by decide +kernel
def Qj7 : ((n483_Y1.drop 5).take 1).all (Qbw 13) = true := by decide +kernel
def Qj6 : ((n483_Y1.drop 6).take 1).all (Qbw 13) = true := by decide +kernel
abbrev n483_Y6 : List St := ((n483_Y1.drop 7).take 1).flatMap (Qjs 12)
def Qj4 : (n483_Y6.take 4).all (Qbw 12) = true := by decide +kernel
def Qj3 : (n483_Y6.drop 4).all (Qbw 12) = true := by decide +kernel
def Qj5 : ((n483_Y1.drop 7).take 1).all (Qbw 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n483_Y6 (Qbw 12) 4 Qj4 Qj3)
def Qj2 : ((n483_Y1.drop 8).take 2).all (Qbw 13) = true := by decide +kernel
def Qil : (n483_Y1.drop 10).all (Qbw 13) = true := by decide +kernel
def Qka : (Qf8).all (Qbw 14) = true := Qac _ _ _ _ _ 11 _ (by decide +kernel) (Qag n483_Y1 (Qbw 13) 4 Qj9 (Qaa n483_Y1 (Qbw 13) 4 1 Qj8 (Qaa n483_Y1 (Qbw 13) 5 1 Qj7 (Qaa n483_Y1 (Qbw 13) 6 1 Qj6 (Qaa n483_Y1 (Qbw 13) 7 1 Qj5 (Qaa n483_Y1 (Qbw 13) 8 2 Qj2 Qil))))))
def Qkb : (Qjt).all (Qbw 14) = true := Qca Qlc Qka
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qld : QaY 68719476735 4434302556 64285174179 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820 0x228a28a38e38e38e38e38e4 14 [(15708219,10),(14646775,11),(16244605,11),(460175067,11),(494262109,11),(1056694334,11),(33294125023,11),(57797729653,11),(57811619893,11),(59056029175,11),(66537652285,11),(528349151,12),(66521915261,12),(66588503998,12),(67628691328,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qlb : E 68719476735 3071 14 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040] := QaS Qld (sm t399 (sm t400 (sm t401 (sm t402 (sm t403 (sm t404 (sm f322 (sm f255 (sm t405 (sm f432 (sm t406 (sm t55 (sm f257 (sm t407 (sm f426 ee))))))))))))))) (Qby Qkb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f483 : X 68719476735 3071 14 := fin (sp 34905131040 f482 (sp 8726282760 f481 (sp 4363141380 f480 (sp 2181570690 f479 (sp 1090785345 f478 (sp 67645734912 t408 (sp 1056964608 f475 (sp 16515072 f468 (sp 258048 f456 (sp 4032 f449 (sp 63 f401 Qlb)))))))))))
def f484 : X 59993190455 4075 11 := xx ee
def f485 : X 59993190455 4091 11 := fin (sp 1056964608 f484 (zz (sm f263 ee)))
def f486 : X 937390135 4075 10 := xx ee
def f487 : X 937390135 4091 10 := fin (sp 1056964608 f486 (zz (sm f245 ee)))
def f488 : X 57811619893 4075 10 := xx ee
def f489 : X 57811619893 4091 10 := fin (sp 1056964608 f488 (zz (sm t224 ee)))
def f490 : X 66537902141 1979 12 := xx ee
def t409 : X 50478382063 3806 12 := tP 0x4408c0d210615e1901d621825a2db35c3d44184604dd59a5e169c6dd75f7e2 f490
def f491 : X 50478382063 3838 12 := fin (sp 67645734912 t409 (zz (sm f385 ee)))
def f492 : X 68719476735 3822 14 := xx ee
def f493 : X 68719476735 2814 14 := xx ee
def f494 : X 68719476735 3838 14 := fin (sp 1056964608 f492 (sp 17452565520 f493 (zz (sm f491 ee))))
def t410 : X 47244823296 2015 7 := tP 0x2102542d63d7417517597862 f150
def t411 : X 47983017984 2015 7 := tP 0x3d051a59b5dd862 f150
def t412 : X 55834791168 2015 7 := tP 0x2142962d7 f150
def f495 : X 65431392000 2015 10 := xx (sm t410 (sm t411 (sm t412 ee)))
def f496 : X 65447120640 2007 11 := xx ee
def f497 : X 65447120640 2015 11 := fin (sp 16515072 f496 (zz (sm f495 ee)))
def f498 : X 67662512064 3771 12 := xx ee
def t413 : X 66588503936 3835 11 := tP 0x1da22224a2962d035b3a33d04174dc51f55a59c5db6a16dc7217617e1862 f497
def f499 : X 67662512064 3835 12 := fin (sp 1090785345 f498 (zz (sm t413 ee)))
def f500 : X 68719476735 3834 14 := xx ee
def f501 : X 68719476735 3819 14 := xx ee
def f502 : X 68719476735 3835 14 := fin (sp 63 f500 (sp 1056964608 f501 (zz (sm f499 ee))))
def f503 : X 66588503936 1917 11 := xx ee
def t414 : X 64440487680 2045 10 := tP 0x20c2522982da31238f3e141545b4985155625dc6a16e07227a1863 f378
def f504 : X 66588503936 2045 11 := fin (sp 2181570690 f503 (zz (sm t414 ee)))
def f505 : X 68719472640 3451 12 := xx ee
def t415 : X 66537902080 3579 11 := tP 0x1d020e25128c2cf31035c39a3dd41845b49a4d655759a61b69b6dd79f7e2863 f504
def f506 : X 68719472640 3579 12 := fin (sp 2181570690 f505 (zz (sm t415 ee)))
def f507 : X 68719476735 3578 14 := xx ee
def f508 : X 68719476735 2807 14 := xx ee
def t416 : X 68719476735 3577 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f508
def f509 : X 68719476735 3579 14 := fin (sp 63 f507 (sp 4032 t416 (zz (sm f506 ee))))
def f510 : X 67628687422 2939 12 := xx ee
def t417 : X 51266908160 3823 11 := tP 0x21e24c2922d831e35e3a141545b4d851f55e5985d961e65e6a371e7e2 f497
def t418 : X 51266911168 3821 12 := tP 0x5808c0d210615e1981cc2122582de31035a3d44124604964db5985e161c75f7a2 f510
def f511 : X 51266911168 3823 12 := fin (sp 4032 t418 (zz (sm t417 ee)))
def f512 : X 68719476735 2799 14 := xx ee
def f513 : X 68719476735 3823 14 := fin (sp 63 f492 (sp 17452565520 f512 (zz (sm f511 ee))))
def f514 : X 494260253 3311 9 := xx ee
def t419 : X 426086425 3567 8 := tP 0x830c41922152563123d541651555661e6e0721 f51
def f515 : X 494260253 3567 9 := fin (sp 4363141380 f514 (zz (sm t419 ee)))
def f516 : X 23997187478 3943 9 := xx ee
def f517 : X 23997187478 3959 9 := fin (sp 1056964608 f516 (zz (sm t225 ee)))
def f518 : X 16110060495 3679 9 := xx ee
def f519 : X 16110060495 3807 9 := fin (sp 2181570690 f518 (zz (sm f51 ee)))
def f520 : X 31625172800 3567 8 := xx ee
def t420 : X 147492 2043 3 := tP 0x941563a0462516822 f114
def t421 : X 163880 2043 3 := tP 0xd41563e0462516822 f114
def t422 : X 170601 2043 6 := tP 0x108c0cc1061461932542d631f3e04624df5205a0822 f384
def t423 : X 47256354860 2043 8 := tP 0x8c0d015231038f3d54214564a15155a05de7a18a3 f144
def t424 : X 44034333289 2043 9 := tP 0x104b0890c91061461871d72152552922d23133d44564994d655a5dc6636a171e79f8218a3 f517
def t425 : X 11983725 2043 9 := tP 0x920cc1061461902162582da3123943d441645b5155985dc69c f515
def t426 : X 48318569325 2043 9 := tP 0x5e08c0c615e1e120f2e13123933d44554e05205607e3 f519
def t427 : X 48330365760 2043 8 := tP 0x21e24c2922d23a141545549851a55b5dc6a38a3 f520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f521 : X 48330365805 2043 11 := xx (sm t420 (sm t421 (sm t153 (sm t155 (sm t422 (sm t423 (sm t424 (sm t425 (sm t426 (sm t427 ee))))))))))
def f522 : X 50478382063 1915 12 := xx ee
def f523 : X 50478382063 2043 12 := fin (sp 2181570690 f522 (zz (sm f521 ee)))
def f524 : X 68719476735 2027 14 := xx ee
def f525 : X 68719476735 1019 14 := xx ee
def f526 : X 68719476735 2043 14 := fin (sp 1056964608 f524 (sp 17452565520 f525 (zz (sm f523 ee))))
def f527 : X 68719476735 3775 14 := xx ee
def f528 : X 68719476735 3711 14 := xx ee
def f529 : X 68719476735 3327 14 := xx ee
def f530 : X 68719476735 1791 14 := xx ee
def t428 : X 16361779200 3839 9 := tP 0x31335039f3d94d651e55865c6a17e2 f155
def t429 : X 24702186944 3839 9 := tP 0x1921c921e24c29231334f39f4134964d55227a27e1 f121
def t430 : X 16244605 3839 10 := tP 0x8c0d210615e2102562e03d44615e2821862 f105
def t431 : X 16357848015 3839 10 := tP 0x5808c0c410615e19e1d021125235a3d341146049e4db51b59e5e172075f7e1 f487
def t432 : X 49404373934 3839 10 := tP 0x4c0920d81591da21b25d2de31836138f3d545d4e05155db65f6a16e076179f7e3821 f424
def t433 : X 59056029175 3839 10 := tP 0x5208c10615e1941d62172982da35c4174604945175985e262269c72275f f489
def t434 : X 66537652285 3839 10 := tP 0x60870c910b14c18b1e22562dc3163613d545b4a24e05215615a15da61c65e69b6e27207607a17e38218628a3 f200
def t435 : X 51266718703 3839 11 := tP 0x580920c410615e18c1cd20e2502d131235a3944144604db5155565e161e65d6a16dc7207637e3862 f485
def t436 : X 68719476735 3837 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f456
def t437 : X 68719476735 3831 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f509
def t438 : X 68719476735 3807 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f531 : X 68719476735 3839 14 := fin (sp 34905131040 f530 (sp 17452565520 f480 (sp 8726282760 f529 (sp 2181570690 f528 (sp 1090785345 f527 (sp 67645734912 t438 (sp 1056964608 f513 (sp 16515072 t437 (sp 258048 f502 (sp 4032 t436 (sp 63 f494 (zz (sm t428 (sm t429 (sm t430 (sm t431 (sm t432 (sm t433 (sm t434 (sm t435 ee))))))))))))))))))))
def f532 : X 16777215 2558 12 := xx ee
def f533 : X 16777215 3582 12 := fin (sp 17452565520 f532 (zz (sm f390 ee)))
def f534 : X 68719476735 3566 14 := xx ee
def f535 : X 68719476735 1975 14 := xx ee
def t439 : X 68719476735 3550 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f535
def f536 : X 68719476735 3582 14 := fin (sp 1056964608 f534 (sp 67645734912 t439 (zz (sm f533 ee))))
def f537 : X 68719472640 3447 12 := xx ee
def t440 : X 66537902080 3575 11 := tP 0x1d72142562922d531735d39a3dc41845b4944db51a5585975dc61c6dc71d79f7e38628a3 f504
def f538 : X 68719472640 3575 12 := fin (sp 2181570690 f537 (zz (sm t440 ee)))
def f539 : X 68719476735 3574 14 := xx ee
def f540 : X 68719476735 2551 14 := xx ee
def t441 : X 68719476735 3573 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f540
def f541 : X 68719476735 3575 14 := fin (sp 63 f539 (sp 4032 t441 (zz (sm f538 ee))))
def f542 : X 68719476735 3439 14 := xx ee
def t442 : X 66537902141 3567 12 := tP 0x5e08c0d211e15819e1e22102562dc31236138f3d541e45b4e05155a25da61e6a26dc7217607e38218628a3 f523
def t443 : X 68719476735 3565 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f467
def f543 : X 68719476735 3567 14 := fin (sp 4032 t443 (sp 2181570690 f542 (zz (sm t442 ee))))
def f544 : X 65514491965 1527 11 := xx ee
def t444 : X 56922427445 2039 10 := tP 0x5e08c0d211e15219e1e221025631e3a245649e4e05225625a05e27e38628a3 f469
def f545 : X 65514491965 2039 11 := fin (sp 8726282760 f544 (zz (sm t444 ee)))
def f546 : X 66537902141 2023 12 := xx ee
def f547 : X 66537902141 2039 12 := fin (sp 1056964608 f546 (zz (sm f545 ee)))
def f548 : X 68719476735 2037 14 := xx ee
def f549 : X 68719476735 1911 14 := xx ee
def f550 : X 68719476735 2039 14 := fin (sp 4032 f548 (sp 2181570690 f549 (zz (sm f547 ee))))
def f551 : X 68719476735 3519 14 := xx ee
def f552 : X 68719476735 3455 14 := xx ee
def f553 : X 68719476735 1535 14 := xx ee
def t445 : X 732871360 3583 9 := tP 0x5808c0d21061981cc2522d83143563da45c49f4db51a59f5e062169f71f7627e2822862 f141
def t446 : X 16244605 3583 10 := tP 0x8c0d210615e2102562e03d44615e2821862 f120
def t447 : X 50176122926 3583 10 := tP 0x4c0920d815e31235a3d44604984db5e175f f424
def t448 : X 50478189551 3583 10 := tP 0x450c41cb24a3123573944154534d77e3862 f432
def t449 : X 66537652285 3583 10 := tP 0x60870c910b14c18b1dc2562e231c35a3d44604964db51a59a5e16226626a06e072075e7a07e0822 f200
def t450 : X 66521915261 3583 11 := tP 0x5808c0d810615e1dc21025c2e235a3da4604984db51a59c5e169b7617e1 f272
def t451 : X 68719476735 3581 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f468
def t452 : X 68719476735 3551 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f554 : X 68719476735 3583 14 := fin (sp 34905131040 f553 (sp 17452565520 f481 (sp 4363141380 f529 (sp 2181570690 f552 (sp 1090785345 f551 (sp 67645734912 t452 (sp 1056964608 f543 (sp 16515072 f541 (sp 258048 f509 (sp 4032 t451 (sp 63 f536 (zz (sm f75 (sm t445 (sm t446 (sm t447 (sm t448 (sm t449 (sm t450 ee)))))))))))))))))))
def f555 : X 16361779215 4062 10 := xx ee
def t453 : X 16361779200 4063 9 := tP 0x3504d665c7e2 f155
def f556 : X 16361779215 4063 10 := fin (sp 63 f555 (zz (sm t453 ee)))
def f557 : X 732871360 2047 8 := xx ee
def f558 : X 3670926 4093 5 := xx ee
def f559 : X 66537902141 1951 12 := xx ee
def t454 : X 50478382063 2014 12 := tP 0x4408c0d210615e1901d621825a2db35c3d44184604dd59a5e169c6dd75f7e2 f559
def f560 : X 50478382063 2046 12 := fin (sp 67645734912 t454 (zz (sm f380 ee)))
def f561 : X 12516335 1975 11 := xx ee
def t455 : X 12250030 2039 10 := tP 0x4a0900da15b1dc20a25a2902db35d39d41d4e05215625e369c6dc71d862 f495
def f562 : X 12516335 2039 11 := fin (sp 1090785345 f561 (zz (sm t455 ee)))
def f563 : X 66537902141 1503 12 := xx ee
def t456 : X 50478382063 2007 12 := tP 0x4408c0d210615e1901d621825a2db35c3d44184604dd59a5e169c6dd75f7e2 f563
def f564 : X 50478382063 2039 12 := fin (sp 67645734912 t456 (zz (sm f562 ee)))
def t457 : X 39728601408 2015 6 := tP 0x1922142d7 f45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f565 : X 48330365760 2015 10 := xx (sm f23 (sm t410 (sm t457 (sm f45 (sm t93 (sm f56 ee))))))
def f566 : X 65514491965 1951 11 := xx ee
def t458 : X 64440483900 2015 10 := tP 0x860c810914b1892102562e23163d44164604965e17a2 f565
def f567 : X 65514491965 2015 11 := fin (sp 1090785345 f566 (zz (sm t458 ee)))
def f568 : X 66537902141 1999 12 := xx ee
def f569 : X 66537902141 2015 12 := fin (sp 1056964608 f568 (zz (sm f567 ee)))
def t459 : X 183084 2047 6 := tP 0x8a0d015b21c2502db39d41d6dd f6
def t460 : X 47244820524 2047 6 := tP 0x890ca14b3903d06e0721763 f6
def t461 : X 153957 2047 5 := tP 0x10860cc14c1871cc20b2512d1313394455515 f558
def t462 : X 9850917 2047 5 := tP 0x10920cc14c1cc217251397493557 f558
def t463 : X 11274987 2047 6 := tP 0xa0560d915b19c1ca25229c2df4a14d95a15e26616e17e1862 f170
def t464 : X 12250030 2047 9 := tP 0x4c0900d21561d821a25b2dc31035e3d441a4604e159b5e261a69e6e171e7a1862 f155
def t465 : X 11451115 2047 8 := tP 0x180590db15d f557
def t466 : X 50478379055 2047 10 := tP 0x5e08c0d215831236138f3d54594e05155da61e65f6a16e07e3823 f556
def t467 : X 50478382063 2015 12 := tP 0x4408c0d210615e1901d621825a2db35c3d44184604dd59a5e169c6dd75f7e2 f569
abbrev Qap (k : ℕ) (s : St) : Bool := !Qb7 50478382063 4295889484 46182492579 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Qfh := QcZ 50478382063 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev Qjr : List St := ((QcS 0xffffffffffffffffffffffffffffffffffffffffffffffffffff (QbZ 50478382063 4295889484 [(183084,7),(47244820524,7),(153957,6),(9850917,6),(11274987,7),(12250030,10),(48318569325,10),(49404373888,10),(11451115,9),(50478379055,11)] (inpA 2047)) (fun l => QcB 50478382063 [63,4032,258048,16515072,67645734912] l && Qbv 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 604478682179463525 12 l)).map (fun l => (⟨0, Nat.sub 604478682179463525 (sumC l), l⟩ : St)))
abbrev Qla : List W := [⟨47, 0xffffffff9240924012480249, 0x7000700070007000700070007000700071c405040020a1071, 0xfff8fff88200820010400208, 0x7000700070007000700070007fff8fff88e00c20010421238, 4398046511104, 0, 4398046511104⟩, ⟨3008, 0xffffffff000000000124012480249004, 0x380038003800380038003800380038003802240020a0848808, 0xffc7ffc7000000000100010400201004, 0x380038003800380038ffc7ffc7003800380300010420a0180c, 18014398509744192, 0, 18014398509744192⟩, ⟨192512, 0xffffffff00000000000000004812480249004920, 0x1c001c001c001c001c001c001c001c001c0c1030c0041404304, 0xfe3ffe3f00000000000000000810400208000820, 0x1c001c001c0fe3ffe3f01c001c001c001c08911440208400a24, 16777216, 0, 16777216⟩, ⟨12320768, 0xffffffff0000000000000000000000002480249004920492, 0xe000e000e000e000e000e000e000e000e002080221214302082, 0xf1fff1ff0000000000000000000000000400048000820410, 0xe00f1fff1ff0e000e000e000e000e000e000400068210a22410, 68719480897, 0, 68719480897⟩, ⟨50465865728, 0xffff000000000000000000000000000000000009000920012000, 0xf000f000f000f000f000f000f000f000f0000018818d08010400, 0xfff000000000000000000000000000000000001000020002000, 0xffff000f000f000f000f000f000f000f0000011818428002400, 281476067495937, 0, 281476067495937⟩, ⟨1074008129, 0xffff0000ffff0000ffff000000004884089489129122, 0x1001100110011001100110011001100110011840008508021061, 0xeffe0000effe0000effe000000004084081081108102, 0x10011001effe1001effe1001effe1001100150c4081181108143, 4399120252993, 0, 4399120252993⟩, ⟨2148016258, 0xffff00000000000000000000000000002400240004800490, 0x204a204a204a204a204a204a204a204a204a04280400c3880410, 0xdfb500000000000000000000000000002000200004000080, 0x204adfb5204a204a204a204a204a204a204a20282000c7080080, 68719743041, 0, 68719743041⟩, ⟨4296032516, 0xffff0000000000000000000000000000ffff0249024920492009, 0x2900290029002900290029002900290029022070a1020442088, 0xfd6f0000000000000000000000000000fd6f0048004900090001, 0xfd6f0290029002900290029002900290fd6f204e0859000d0081, 281474993487872, 0, 281474993487872⟩, ⟨8592065032, 0xffff0000ffff00009120912012240244, 0x450045004500450045004500450045004500c180810014214306, 0xbaff0000baff00001020102002040040, 0x45004500450045004500baff4500baff450050a0102006054142, 266240, 0, 266240⟩]
abbrev Qf7 : List St := [511].map (Qfo 604478682179463525 Qla)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qk8 : Qjr = Qf7 := by decide +kernel
abbrev n570_Y1 : List St := (Qf7).flatMap (Qfh 11)
def QjZ : (n570_Y1.take 1).all (Qap 11) = true := by decide +kernel
abbrev n570_Y3 : List St := ((n570_Y1.drop 1).take 1).flatMap (Qfh 10)
def QjX : (n570_Y3.take 9).all (Qap 10) = true := by decide +kernel
def QjW : ((n570_Y3.drop 9).take 4).all (Qap 10) = true := by decide +kernel
def QjV : (n570_Y3.drop 13).all (Qap 10) = true := by decide +kernel
def QjY : ((n570_Y1.drop 1).take 1).all (Qap 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n570_Y3 (Qap 10) 9 QjX (Qaa n570_Y3 (Qap 10) 9 4 QjW QjV))
abbrev n570_Y7 : List St := ((n570_Y1.drop 2).take 1).flatMap (Qfh 10)
def QjT : (n570_Y7.take 6).all (Qap 10) = true := by decide +kernel
def QjS : ((n570_Y7.drop 6).take 9).all (Qap 10) = true := by decide +kernel
def Qik : ((n570_Y7.drop 15).take 5).all (Qap 10) = true := by decide +kernel
def Qij : ((n570_Y7.drop 20).take 10).all (Qap 10) = true := by decide +kernel
def Qii : (n570_Y7.drop 30).all (Qap 10) = true := by decide +kernel
def QjU : ((n570_Y1.drop 2).take 1).all (Qap 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n570_Y7 (Qap 10) 6 QjT (Qaa n570_Y7 (Qap 10) 6 9 QjS (Qaa n570_Y7 (Qap 10) 15 5 Qik (Qaa n570_Y7 (Qap 10) 20 10 Qij Qii))))
def Qih : ((n570_Y1.drop 3).take 2).all (Qap 11) = true := by decide +kernel
def Qig : ((n570_Y1.drop 5).take 1).all (Qap 11) = true := by decide +kernel
def Qif : ((n570_Y1.drop 6).take 1).all (Qap 11) = true := by decide +kernel
def Qie : ((n570_Y1.drop 7).take 1).all (Qap 11) = true := by decide +kernel
def Qid : ((n570_Y1.drop 8).take 2).all (Qap 11) = true := by decide +kernel
def Qic : ((n570_Y1.drop 10).take 2).all (Qap 11) = true := by decide +kernel
abbrev n570_Y19 : List St := ((n570_Y1.drop 12).take 1).flatMap (Qfh 10)
def Qia : (n570_Y19.take 8).all (Qap 10) = true := by decide +kernel
def Qh9 : ((n570_Y19.drop 8).take 19).all (Qap 10) = true := by decide +kernel
def Qh8 : (n570_Y19.drop 27).all (Qap 10) = true := by decide +kernel
def Qib : ((n570_Y1.drop 12).take 1).all (Qap 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n570_Y19 (Qap 10) 8 Qia (Qaa n570_Y19 (Qap 10) 8 19 Qh9 Qh8))
def Qh7 : ((n570_Y1.drop 13).take 1).all (Qap 11) = true := by decide +kernel
def Qh6 : ((n570_Y1.drop 14).take 3).all (Qap 11) = true := by decide +kernel
def Qh5 : ((n570_Y1.drop 17).take 3).all (Qap 11) = true := by decide +kernel
def Qh4 : ((n570_Y1.drop 20).take 1).all (Qap 11) = true := by decide +kernel
def Qh3 : ((n570_Y1.drop 21).take 4).all (Qap 11) = true := by decide +kernel
def Qh2 : ((n570_Y1.drop 25).take 4).all (Qap 11) = true := by decide +kernel
def Qh1 : ((n570_Y1.drop 29).take 3).all (Qap 11) = true := by decide +kernel
def Qh0 : (n570_Y1.drop 32).all (Qap 11) = true := by decide +kernel
def Qj0 : (Qf7).all (Qap 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n570_Y1 (Qap 11) 1 QjZ (Qaa n570_Y1 (Qap 11) 1 1 QjY (Qaa n570_Y1 (Qap 11) 2 1 QjU (Qaa n570_Y1 (Qap 11) 3 2 Qih (Qaa n570_Y1 (Qap 11) 5 1 Qig (Qaa n570_Y1 (Qap 11) 6 1 Qif (Qaa n570_Y1 (Qap 11) 7 1 Qie (Qaa n570_Y1 (Qap 11) 8 2 Qid (Qaa n570_Y1 (Qap 11) 10 2 Qic (Qaa n570_Y1 (Qap 11) 12 1 Qib (Qaa n570_Y1 (Qap 11) 13 1 Qh7 (Qaa n570_Y1 (Qap 11) 14 3 Qh6 (Qaa n570_Y1 (Qap 11) 17 3 Qh5 (Qaa n570_Y1 (Qap 11) 20 1 Qh4 (Qaa n570_Y1 (Qap 11) 21 4 Qh3 (Qaa n570_Y1 (Qap 11) 25 4 Qh2 (Qaa n570_Y1 (Qap 11) 29 3 Qh1 Qh0)))))))))))))))))
def Qj1 : (Qjr).all (Qap 12) = true := Qca Qk8 Qj0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qk9 : QaY 50478382063 4295889484 46182492579 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 604478682179463525 12 [(183084,7),(47244820524,7),(153957,6),(9850917,6),(11274987,7),(12250030,10),(48318569325,10),(49404373888,10),(11451115,9),(50478379055,11)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qk7 : E 50478382063 2047 12 [63,4032,258048,16515072,67645734912] := QaS Qk9 (sm t459 (sm t460 (sm t461 (sm t462 (sm t463 (sm t464 (sm t106 (sm f182 (sm t465 (sm t466 ee)))))))))) (Qby Qj1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f570 : X 50478382063 2047 12 := fin (sp 67645734912 t467 (sp 16515072 f564 (sp 258048 f523 (sp 4032 f473 (sp 63 f560 Qk7)))))
def t468 : X 5370019840 3999 3 := tP 0x3944524947a3 f23
def t469 : X 13962051597 3999 6 := tP 0xc08e0d130e3944604a05155575e17a1863 f45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f571 : X 31632654365 3999 10 := xx (sm t468 (sm t305 (sm t469 (sm t31 ee))))
def f572 : X 1005567680 2927 11 := xx ee
def t470 : X 732871360 3951 10 := tP 0x180920cc1061981d224c2d83143563da45c49b4de51555a59a5e061d6616a06dc71d7627a1821 f571
def f573 : X 1005567680 3951 11 := fin (sp 17452565520 f572 (zz (sm t470 ee)))
def f574 : X 1073741760 3695 12 := xx ee
def f575 : X 1073741760 3951 12 := fin (sp 4363141380 f574 (zz (sm f573 ee)))
def f576 : X 68719476735 3950 14 := xx ee
def f577 : X 68719476735 1903 14 := xx ee
def t471 : X 68719476735 3919 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f577
def f578 : X 68719476735 3951 14 := fin (sp 63 f576 (sp 67645734912 t471 (zz (sm f575 ee))))
def t472 : X 50478382063 3967 12 := tP 0x451cb3123573943d54537e3 f570
def f579 : X 68719476735 3967 14 := fin (sp 1056964608 f578 (sp 17452565520 f479 (zz (sm t472 ee))))
def t473 : X 66537902141 2031 12 := tP 0x8338f51561e6a16e0722763 f569
def f580 : X 68719476735 2031 14 := fin (sp 4032 f476 (sp 2181570690 f577 (zz (sm t473 ee))))
def f581 : X 68719476735 2047 14 := fin (sp 1056964608 f580 (sp 17452565520 f482 (zz (sm f570 ee))))
def t474 : X 255591375 4095 8 := tP 0x150440830db10918c1ce20f2503133903d94d651555861e6606a16e2822 f73
def t475 : X 460173339 4095 8 := tP 0x150420920d311631b34e3983d941c4934d451561e6606e17227a0821 f73
def t476 : X 956538489 4095 8 := tP 0x5808c0d810614c1dc21025c2d03123d34144564984db51b59c61e6df7207627e2 f242
def t477 : X 16244605 4095 10 := tP 0x8c0d210615e2102562e03d44615e2821862 f123
def t478 : X 971480697 4095 10 := tP 0x5808c0d21061581dc2102562cc31c3d04134544db51b5de61f6e072176279f7e2862 f323
def t479 : X 66537652285 4095 9 := tP 0x580980d210615e1dc2562e231835a3d44604db51c5e16226a26e27607e0822 f174
def t480 : X 1073737791 4095 10 := tP 0x4608c0d21081581882102562dc31235638f3d541c45b4de5155a05da61c6616a06de7237617a3823863 f358
def t481 : X 16361780175 4095 10 := tP 0x451cb3123513943d54534d765d7e3 f358
def t482 : X 1039654781 4095 11 := tP 0x5808c0d21061581dc2102562dc35a3d445a4db5db61e69f6e07217627e2822862 f132
def t483 : X 66521915261 4095 11 := tP 0x5808c0d810615e1dc21025c2e235a3da4604984db51a59c5e169b7617e1 f295
def t484 : X 66537902141 4095 11 := tP 0x5808c0d211815e1981dc2102562e235a3d44184604db59c5e169c6e27627e2 f169
def t485 : X 67628687422 4095 11 := tP 0x460870c810914b1891dc2102562e231c35a3d441c46049c4db59c5e161c75f7a2 f234
def t486 : X 937393655 4095 10 := tP 0x5808c0d21061521dc2102562d635a3d445449b4de51f5a05e16de7627e2822 f342
def t487 : X 1056698302 4095 10 := tP 0x4608c0d211815e1981dc2102562df35a3d44604db5e17627e2 f353
def t488 : X 66588503998 4095 10 := tP 0x4608c0d211815a1981db21a24c2922d831635c3973d44154534dd51855a5db6226a36e072175f7a37e3823863 f364
def t489 : X 68702961663 4095 11 := tP 0x5808c0d210615e1dc2102532e235a3d44604db59b5e175f f341
def t490 : X 68719476735 4094 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f403
def t491 : X 68719476735 4093 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f483
def t492 : X 68719476735 4091 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f531
def t493 : X 68719476735 4087 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f554
def t494 : X 68719476735 4079 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f579
def t495 : X 68719476735 4063 14 := tP 0x5808c0d210615e1dc2102562e235a3d44604db5e175f f581
abbrev Qab (k : ℕ) (s : St) : Bool := !Qb7 68719476735 4434302556 64285174179 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev Qbh := QcZ 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820
abbrev Qjq : List St := ((QcS 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (QbZ 68719476735 4434302556 [(255591375,9),(460173339,9),(732871360,9),(956538489,9),(12516335,11),(16244605,11),(971480697,11),(31146235741,11),(31632773149,11),(33294125023,11),(32723437470,10),(46182349547,10),(49073544045,10),(59070443575,10),(66537652285,10),(1073737791,11),(16361780175,11),(528349151,12),(1039654781,12),(33294251999,12),(50478382063,12),(51266911168,12),(59070447095,12),(66521915261,12),(66537902141,12),(67628687422,12),(937393655,11),(1056698302,11),(33806219231,11),(33814345664,11),(66537905984,11),(66588503998,11),(67628691328,11),(59993193975,12),(68702961663,12)] (inpA 4095)) (fun l => QcB 68719476735 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] l && Qbv 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 0x228a38e38e38e38a28a28a28a28a38e49249248e38e38e3965965 14 l)).map (fun l => (⟨0, Nat.sub 0x228a38e38e38e38a28a28a28a28a38e49249248e38e38e3965965 (sumC l), l⟩ : St)))
abbrev Qk6 : List W := [⟨63, 0x1fffffffffffffffff2142108108408421, 0x700000e00001c0000380000700000e00001c0000380000700000e00001c000038000076102102108008003, 0x1ffffe3ffffc7ffff80040008000400420, 0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8404000a000400422, 0x1001040000000000040000000000000000000000000001000, 0, 0x1001040000000000040000000000000000000000000001000⟩, ⟨4032, 0x3ffffffffffffffffe000000000000000000810842842142108, 0x380000700000e00001c0000380000700000e00001c0000380000700000e00001c0000389000208002102108, 0x3fffe3ffffc7ffff8e000000000000000000810842840040000, 0x380000700000e00001c0000380000700000e3fffe3ffffc7ffff8e0000e00001c0000389810a4a840040000, 0x41000000000000041040000001000000000040, 0, 0x41000000000000041040000001000000000040⟩, ⟨258048, 0xfffffffffffc00000000000000000000000000000000004204210210810842, 0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00210490090c80c00, 0xfff87ffff0fc00000000000000000000000000000000004004200200010042, 0x3c0000780000f00001e00003c0fff87ffff0fc001e00003c0000780000f00001e00003c04014680280490442, 0x1000001040000000000001, 0, 0x1000001040000000000001⟩, ⟨16515072, 0x1fffffffffffffffff000000000000000000000000000000000000000000000010a1085084204210, 0x1c0000380000700000e00001c0000380000700000e00001c0000380000700000e00001c000084804024004224, 0x1ff8fffff1ffffe3ff00000000000000000000000000000000000000000000001021081080200010, 0x1c00003801ff8fffff1ffffe3ff00380000700000e00001c0000380000700000e00001c0010258810a0200034, 0x1000000001000000040000000000000001000000000000040000, 0, 0x1000000001000000040000000000000001000000000000040000⟩, ⟨1056964608, 0xfffffe0000000000000000000000000000000000000000000000000000000000000000400020001080084, 0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0000c20020a012010c0, 0xf83ffe0000000000000000000000000000000000000000000000000000000000000000000000000080004, 0x3e000f83ffe0f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0000820000a00281044, 0x40000000000001001040000000040040040040041000000, 0, 0x40000000000001001040000000040040040040041000000⟩, ⟨67645734912, 0x7fffff0000000000000000000000000000000000000000000000000000000000000000000008008400420021000, 0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c00000049041440070010, 0x3ffff0000000000000000000000000000000000000000000000000000000000000000000008000400020001000, 0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c00008041441060051010, 0x41000000000001040040000000000001041041041, 0, 0x41000000000001040040000000000001041041041⟩, ⟨1090785345, 0x7fffff000001fffffc00000000000fffffe000000000000000000a80056000b0005a, 0x420010840021080042100084200108400210800421000842001084002108004210008420012802042000200053, 0x7bdffe000001ef7ff800000000000f7bffc000000000000000000280014000900008, 0x4200108400210800421000fbdffe084003ef7ff821000842001f7bffc108004210008420012282014000900009, 0x1040000040040000000000000000000001000000000000000, 0, 0x1040000040040000000000000000000001000000000000000⟩, ⟨2181570690, 0x3fffff80000000000000000000000000000000000000000000000000001001080004000200, 0x8404a1080942101284202508404a1080942101284202508404a1080942101284202508404a1401180112102000, 0x3bdfda80000000000000000000000000000000000000000000000000000000000004000200, 0x8404a10809421012bbdfda88404a1080942101284202508404a1080942101284202508404a0400100116102200, 0x1000000001040000001000001001000001041040040000, 0, 0x1000000001040000001000001001000001041040040000⟩, ⟨4363141380, 0x7fffff0000000000000000000000000000000000000000000000000000000000000007fffff8108408420421021, 0x84900109200212400424800849001092002124004248008490010920021240042480084908200428024405928, 0x7f7b6f0000000000000000000000000000000000000000000000000000000000000007f7b6f0108000400020001, 0x7f7b6f0109200212400424800849001092002124004248008490010920021240042487f7b6f0308020404024909, 0x40000001000041040, 0, 0x40000001000041040⟩, ⟨8726282760, 0xfffffe00000000000000000000000000000000007fffff000000000003fffff800000240092004b080584, 0x1009002012004024008048010090020120040240080480100900201200402400804801009000088810040080604, 0xdfedfe00000000000000000000000000000000006ff6ff0000000000037fb7f800000240012000b000180, 0x100900dfedfe40240080480100900201200402400804806ff6ff2012004024037fb7f900900248813000b000380, 0x40000000001000001000000000000040000000000000000000, 0, 0x40000000001000001000000000000040000000000000000000⟩, ⟨17452565520, 0x1fffffc00000000000000000000003fffff800000000001fffffc00000000000007200198004e000, 0x2102004204008408010810021020042040084080108100210200420400840801081002102000070001c81840000, 0x17bf7fc00000000000000000000002f7eff8000000000017bf7fc00000000000000200010000e000, 0x2102004204017bf7fd08100210200420400840802f7effa102004204017bf7fd08100210200000200050180e000, 0x41000001000001040000000001001001, 0, 0x41000001000001040000000001001001⟩, ⟨34905131040, 0xfffffe00000000000000000000000000000000000000004004200210010800, 0x4210248420490840921081242102484204908409210812421024842049084092108124210244104204208038080, 0x7bdfb600000000000000000000000000000000000000000000000010000800, 0x421024842049084092108124210247bdfb708409210812421024842049084092108124210240100004018028880, 0x41000000000000040041000000001041040000000041, 0, 0x41000000000000040041000000001041040000000041⟩]
abbrev Qf6 : List St := [4095].map (Qfo 0x228a38e38e38e38a28a28a28a28a38e49249248e38e38e3965965 Qk6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qk4 : Qjq = Qf6 := by decide +kernel
abbrev n582_Y1 : List St := (Qf6).flatMap (Qbh 13)
abbrev n582_Y2 : List St := (n582_Y1.take 1).flatMap (Qbh 12)
abbrev n582_Y3 : List St := (n582_Y2.take 1).flatMap (Qbh 11)
def QjN : (n582_Y3.take 1).all (Qab 11) = true := by decide +kernel
def QjM : ((n582_Y3.drop 1).take 4).all (Qab 11) = true := by decide +kernel
def QjL : ((n582_Y3.drop 5).take 5).all (Qab 11) = true := by decide +kernel
def QjK : ((n582_Y3.drop 10).take 1).all (Qab 11) = true := by decide +kernel
def QjJ : ((n582_Y3.drop 11).take 2).all (Qab 11) = true := by decide +kernel
def QjI : ((n582_Y3.drop 13).take 1).all (Qab 11) = true := by decide +kernel
def QhZ : (n582_Y3.drop 14).all (Qab 11) = true := by decide +kernel
def QjO : (n582_Y2.take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y3 (Qab 11) 1 QjN (Qaa n582_Y3 (Qab 11) 1 4 QjM (Qaa n582_Y3 (Qab 11) 5 5 QjL (Qaa n582_Y3 (Qab 11) 10 1 QjK (Qaa n582_Y3 (Qab 11) 11 2 QjJ (Qaa n582_Y3 (Qab 11) 13 1 QjI QhZ))))))
def QhY : ((n582_Y2.drop 1).take 1).all (Qab 12) = true := by decide +kernel
abbrev n582_Y12 : List St := ((n582_Y2.drop 2).take 1).flatMap (Qbh 11)
def QhW : (n582_Y12.take 1).all (Qab 11) = true := by decide +kernel
def QhV : ((n582_Y12.drop 1).take 8).all (Qab 11) = true := by decide +kernel
def QhU : ((n582_Y12.drop 9).take 2).all (Qab 11) = true := by decide +kernel
def QhT : ((n582_Y12.drop 11).take 2).all (Qab 11) = true := by decide +kernel
def QhS : (n582_Y12.drop 13).all (Qab 11) = true := by decide +kernel
def QhX : ((n582_Y2.drop 2).take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y12 (Qab 11) 1 QhW (Qaa n582_Y12 (Qab 11) 1 8 QhV (Qaa n582_Y12 (Qab 11) 9 2 QhU (Qaa n582_Y12 (Qab 11) 11 2 QhT QhS))))
def QhR : ((n582_Y2.drop 3).take 4).all (Qab 12) = true := by decide +kernel
abbrev n582_Y19 : List St := ((n582_Y2.drop 7).take 1).flatMap (Qbh 11)
def QhP : (n582_Y19.take 8).all (Qab 11) = true := by decide +kernel
def QhO : ((n582_Y19.drop 8).take 1).all (Qab 11) = true := by decide +kernel
def QhN : ((n582_Y19.drop 9).take 3).all (Qab 11) = true := by decide +kernel
abbrev n582_Y23 : List St := ((n582_Y19.drop 12).take 1).flatMap (Qbh 10)
def QhL : (n582_Y23.take 11).all (Qab 10) = true := by decide +kernel
def QhK : (n582_Y23.drop 11).all (Qab 10) = true := by decide +kernel
def QhM : ((n582_Y19.drop 12).take 1).all (Qab 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n582_Y23 (Qab 10) 11 QhL QhK)
def QhJ : (n582_Y19.drop 13).all (Qab 11) = true := by decide +kernel
def QhQ : ((n582_Y2.drop 7).take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y19 (Qab 11) 8 QhP (Qaa n582_Y19 (Qab 11) 8 1 QhO (Qaa n582_Y19 (Qab 11) 9 3 QhN (Qaa n582_Y19 (Qab 11) 12 1 QhM QhJ))))
abbrev n582_Y27 : List St := ((n582_Y2.drop 8).take 1).flatMap (Qbh 11)
def QhH : (n582_Y27.take 8).all (Qab 11) = true := by decide +kernel
def QhG : ((n582_Y27.drop 8).take 5).all (Qab 11) = true := by decide +kernel
def QhF : (n582_Y27.drop 13).all (Qab 11) = true := by decide +kernel
def QhI : ((n582_Y2.drop 8).take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y27 (Qab 11) 8 QhH (Qaa n582_Y27 (Qab 11) 8 5 QhG QhF))
def QhE : ((n582_Y2.drop 9).take 1).all (Qab 12) = true := by decide +kernel
abbrev n582_Y32 : List St := ((n582_Y2.drop 10).take 1).flatMap (Qbh 11)
def QhC : (n582_Y32.take 9).all (Qab 11) = true := by decide +kernel
def QhB : ((n582_Y32.drop 9).take 1).all (Qab 11) = true := by decide +kernel
def QhA : (n582_Y32.drop 10).all (Qab 11) = true := by decide +kernel
def QhD : ((n582_Y2.drop 10).take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y32 (Qab 11) 9 QhC (Qaa n582_Y32 (Qab 11) 9 1 QhB QhA))
def Qhz : ((n582_Y2.drop 11).take 2).all (Qab 12) = true := by decide +kernel
abbrev n582_Y37 : List St := ((n582_Y2.drop 13).take 1).flatMap (Qbh 11)
def Qhx : (n582_Y37.take 1).all (Qab 11) = true := by decide +kernel
def Qhw : ((n582_Y37.drop 1).take 4).all (Qab 11) = true := by decide +kernel
abbrev n582_Y40 : List St := ((n582_Y37.drop 5).take 1).flatMap (Qbh 10)
def Qhu : (n582_Y40.take 8).all (Qab 10) = true := by decide +kernel
def Qht : ((n582_Y40.drop 8).take 2).all (Qab 10) = true := by decide +kernel
def Qhs : ((n582_Y40.drop 10).take 1).all (Qab 10) = true := by decide +kernel
def Qhr : (n582_Y40.drop 11).all (Qab 10) = true := by decide +kernel
def Qhv : ((n582_Y37.drop 5).take 1).all (Qab 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qag n582_Y40 (Qab 10) 8 Qhu (Qaa n582_Y40 (Qab 10) 8 2 Qht (Qaa n582_Y40 (Qab 10) 10 1 Qhs Qhr)))
def Qhq : (n582_Y37.drop 6).all (Qab 11) = true := by decide +kernel
def Qhy : ((n582_Y2.drop 13).take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y37 (Qab 11) 1 Qhx (Qaa n582_Y37 (Qab 11) 1 4 Qhw (Qaa n582_Y37 (Qab 11) 5 1 Qhv Qhq)))
def Qhp : (n582_Y2.drop 14).all (Qab 12) = true := by decide +kernel
def QjP : (n582_Y1.take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y2 (Qab 12) 1 QjO (Qaa n582_Y2 (Qab 12) 1 1 QhY (Qaa n582_Y2 (Qab 12) 2 1 QhX (Qaa n582_Y2 (Qab 12) 3 4 QhR (Qaa n582_Y2 (Qab 12) 7 1 QhQ (Qaa n582_Y2 (Qab 12) 8 1 QhI (Qaa n582_Y2 (Qab 12) 9 1 QhE (Qaa n582_Y2 (Qab 12) 10 1 QhD (Qaa n582_Y2 (Qab 12) 11 2 Qhz (Qaa n582_Y2 (Qab 12) 13 1 Qhy Qhp))))))))))
abbrev n582_Y47 : List St := ((n582_Y1.drop 1).take 1).flatMap (Qbh 12)
def Qhn : (n582_Y47.take 2).all (Qab 12) = true := by decide +kernel
def Qhm : ((n582_Y47.drop 2).take 2).all (Qab 12) = true := by decide +kernel
def Qhl : ((n582_Y47.drop 4).take 4).all (Qab 12) = true := by decide +kernel
def Qhk : ((n582_Y47.drop 8).take 1).all (Qab 12) = true := by decide +kernel
def Qhj : (n582_Y47.drop 9).all (Qab 12) = true := by decide +kernel
def Qho : ((n582_Y1.drop 1).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y47 (Qab 12) 2 Qhn (Qaa n582_Y47 (Qab 12) 2 2 Qhm (Qaa n582_Y47 (Qab 12) 4 4 Qhl (Qaa n582_Y47 (Qab 12) 8 1 Qhk Qhj))))
def Qhi : ((n582_Y1.drop 2).take 1).all (Qab 13) = true := by decide +kernel
def Qhh : ((n582_Y1.drop 3).take 2).all (Qab 13) = true := by decide +kernel
def Qhg : ((n582_Y1.drop 5).take 1).all (Qab 13) = true := by decide +kernel
def Qhf : ((n582_Y1.drop 6).take 1).all (Qab 13) = true := by decide +kernel
abbrev n582_Y57 : List St := ((n582_Y1.drop 7).take 1).flatMap (Qbh 12)
def Qhd : (n582_Y57.take 2).all (Qab 12) = true := by decide +kernel
def Qhc : ((n582_Y57.drop 2).take 1).all (Qab 12) = true := by decide +kernel
def Qhb : (n582_Y57.drop 3).all (Qab 12) = true := by decide +kernel
def Qhe : ((n582_Y1.drop 7).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y57 (Qab 12) 2 Qhd (Qaa n582_Y57 (Qab 12) 2 1 Qhc Qhb))
abbrev n582_Y61 : List St := ((n582_Y1.drop 8).take 1).flatMap (Qbh 12)
def Qg9 : (n582_Y61.take 3).all (Qab 12) = true := by decide +kernel
def Qg8 : ((n582_Y61.drop 3).take 7).all (Qab 12) = true := by decide +kernel
def Qg7 : (n582_Y61.drop 10).all (Qab 12) = true := by decide +kernel
def Qha : ((n582_Y1.drop 8).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y61 (Qab 12) 3 Qg9 (Qaa n582_Y61 (Qab 12) 3 7 Qg8 Qg7))
def Qg6 : ((n582_Y1.drop 9).take 3).all (Qab 13) = true := by decide +kernel
def Qg5 : ((n582_Y1.drop 12).take 1).all (Qab 13) = true := by decide +kernel
abbrev n582_Y67 : List St := ((n582_Y1.drop 13).take 1).flatMap (Qbh 12)
def Qg3 : (n582_Y67.take 7).all (Qab 12) = true := by decide +kernel
def Qg2 : ((n582_Y67.drop 7).take 3).all (Qab 12) = true := by decide +kernel
def Qg1 : ((n582_Y67.drop 10).take 1).all (Qab 12) = true := by decide +kernel
def Qg0 : ((n582_Y67.drop 11).take 3).all (Qab 12) = true := by decide +kernel
def QgZ : ((n582_Y67.drop 14).take 1).all (Qab 12) = true := by decide +kernel
def QgY : (n582_Y67.drop 15).all (Qab 12) = true := by decide +kernel
def Qg4 : ((n582_Y1.drop 13).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y67 (Qab 12) 7 Qg3 (Qaa n582_Y67 (Qab 12) 7 3 Qg2 (Qaa n582_Y67 (Qab 12) 10 1 Qg1 (Qaa n582_Y67 (Qab 12) 11 3 Qg0 (Qaa n582_Y67 (Qab 12) 14 1 QgZ QgY)))))
abbrev n582_Y74 : List St := ((n582_Y1.drop 14).take 1).flatMap (Qbh 12)
def QgW : (n582_Y74.take 4).all (Qab 12) = true := by decide +kernel
def QgV : ((n582_Y74.drop 4).take 2).all (Qab 12) = true := by decide +kernel
def QgU : ((n582_Y74.drop 6).take 1).all (Qab 12) = true := by decide +kernel
def QgT : ((n582_Y74.drop 7).take 2).all (Qab 12) = true := by decide +kernel
def QgS : ((n582_Y74.drop 9).take 1).all (Qab 12) = true := by decide +kernel
def QgR : ((n582_Y74.drop 10).take 3).all (Qab 12) = true := by decide +kernel
def QgQ : (n582_Y74.drop 13).all (Qab 12) = true := by decide +kernel
def QgX : ((n582_Y1.drop 14).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y74 (Qab 12) 4 QgW (Qaa n582_Y74 (Qab 12) 4 2 QgV (Qaa n582_Y74 (Qab 12) 6 1 QgU (Qaa n582_Y74 (Qab 12) 7 2 QgT (Qaa n582_Y74 (Qab 12) 9 1 QgS (Qaa n582_Y74 (Qab 12) 10 3 QgR QgQ))))))
abbrev n582_Y82 : List St := ((n582_Y1.drop 15).take 1).flatMap (Qbh 12)
def QgO : (n582_Y82.take 5).all (Qab 12) = true := by decide +kernel
def QgN : ((n582_Y82.drop 5).take 3).all (Qab 12) = true := by decide +kernel
def QgM : (n582_Y82.drop 8).all (Qab 12) = true := by decide +kernel
def QgP : ((n582_Y1.drop 15).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y82 (Qab 12) 5 QgO (Qaa n582_Y82 (Qab 12) 5 3 QgN QgM))
abbrev n582_Y86 : List St := ((n582_Y1.drop 16).take 1).flatMap (Qbh 12)
def QgK : (n582_Y86.take 3).all (Qab 12) = true := by decide +kernel
def QgJ : ((n582_Y86.drop 3).take 4).all (Qab 12) = true := by decide +kernel
def QgI : (n582_Y86.drop 7).all (Qab 12) = true := by decide +kernel
def QgL : ((n582_Y1.drop 16).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y86 (Qab 12) 3 QgK (Qaa n582_Y86 (Qab 12) 3 4 QgJ QgI))
def QgH : ((n582_Y1.drop 17).take 1).all (Qab 13) = true := by decide +kernel
abbrev n582_Y91 : List St := ((n582_Y1.drop 18).take 1).flatMap (Qbh 12)
def QgF : (n582_Y91.take 5).all (Qab 12) = true := by decide +kernel
def QgE : ((n582_Y91.drop 5).take 4).all (Qab 12) = true := by decide +kernel
def QgD : (n582_Y91.drop 9).all (Qab 12) = true := by decide +kernel
def QgG : ((n582_Y1.drop 18).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y91 (Qab 12) 5 QgF (Qaa n582_Y91 (Qab 12) 5 4 QgE QgD))
def QgC : ((n582_Y1.drop 19).take 1).all (Qab 13) = true := by decide +kernel
abbrev n582_Y96 : List St := ((n582_Y1.drop 20).take 1).flatMap (Qbh 12)
def QgA : (n582_Y96.take 8).all (Qab 12) = true := by decide +kernel
def Qgz : ((n582_Y96.drop 8).take 1).all (Qab 12) = true := by decide +kernel
def Qgy : (n582_Y96.drop 9).all (Qab 12) = true := by decide +kernel
def QgB : ((n582_Y1.drop 20).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y96 (Qab 12) 8 QgA (Qaa n582_Y96 (Qab 12) 8 1 Qgz Qgy))
def Qf5 : ((n582_Y1.drop 21).take 1).all (Qab 13) = true := by decide +kernel
def Qf4 : ((n582_Y1.drop 22).take 2).all (Qab 13) = true := by decide +kernel
abbrev n582_Y102 : List St := ((n582_Y1.drop 24).take 1).flatMap (Qbh 12)
def Qf2 : (n582_Y102.take 2).all (Qab 12) = true := by decide +kernel
def Qf1 : ((n582_Y102.drop 2).take 1).all (Qab 12) = true := by decide +kernel
def Qf0 : ((n582_Y102.drop 3).take 3).all (Qab 12) = true := by decide +kernel
def QfZ : ((n582_Y102.drop 6).take 1).all (Qab 12) = true := by decide +kernel
def QfY : ((n582_Y102.drop 7).take 4).all (Qab 12) = true := by decide +kernel
def QfX : ((n582_Y102.drop 11).take 1).all (Qab 12) = true := by decide +kernel
def QfW : (n582_Y102.drop 12).all (Qab 12) = true := by decide +kernel
def Qf3 : ((n582_Y1.drop 24).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y102 (Qab 12) 2 Qf2 (Qaa n582_Y102 (Qab 12) 2 1 Qf1 (Qaa n582_Y102 (Qab 12) 3 3 Qf0 (Qaa n582_Y102 (Qab 12) 6 1 QfZ (Qaa n582_Y102 (Qab 12) 7 4 QfY (Qaa n582_Y102 (Qab 12) 11 1 QfX QfW))))))
abbrev n582_Y110 : List St := ((n582_Y1.drop 25).take 1).flatMap (Qbh 12)
def QfU : (n582_Y110.take 6).all (Qab 12) = true := by decide +kernel
abbrev n582_Y112 : List St := ((n582_Y110.drop 6).take 1).flatMap (Qbh 11)
def QfS : (n582_Y112.take 7).all (Qab 11) = true := by decide +kernel
def QfR : (n582_Y112.drop 7).all (Qab 11) = true := by decide +kernel
def QfT : ((n582_Y110.drop 6).take 1).all (Qab 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qag n582_Y112 (Qab 11) 7 QfS QfR)
def QfQ : (n582_Y110.drop 7).all (Qab 12) = true := by decide +kernel
def QfV : ((n582_Y1.drop 25).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y110 (Qab 12) 6 QfU (Qaa n582_Y110 (Qab 12) 6 1 QfT QfQ))
abbrev n582_Y116 : List St := ((n582_Y1.drop 26).take 1).flatMap (Qbh 12)
def QfO : (n582_Y116.take 6).all (Qab 12) = true := by decide +kernel
def QfN : ((n582_Y116.drop 6).take 4).all (Qab 12) = true := by decide +kernel
def QfM : ((n582_Y116.drop 10).take 1).all (Qab 12) = true := by decide +kernel
def QfL : (n582_Y116.drop 11).all (Qab 12) = true := by decide +kernel
def QfP : ((n582_Y1.drop 26).take 1).all (Qab 13) = true := Qac _ _ _ _ _ 10 _ (by decide +kernel) (Qag n582_Y116 (Qab 12) 6 QfO (Qaa n582_Y116 (Qab 12) 6 4 QfN (Qaa n582_Y116 (Qab 12) 10 1 QfM QfL)))
def QfK : ((n582_Y1.drop 27).take 3).all (Qab 13) = true := by decide +kernel
def QfJ : ((n582_Y1.drop 30).take 3).all (Qab 13) = true := by decide +kernel
def QfI : (n582_Y1.drop 33).all (Qab 13) = true := by decide +kernel
def QjQ : (Qf6).all (Qab 14) = true := Qac _ _ _ _ _ 11 _ (by decide +kernel) (Qag n582_Y1 (Qab 13) 1 QjP (Qaa n582_Y1 (Qab 13) 1 1 Qho (Qaa n582_Y1 (Qab 13) 2 1 Qhi (Qaa n582_Y1 (Qab 13) 3 2 Qhh (Qaa n582_Y1 (Qab 13) 5 1 Qhg (Qaa n582_Y1 (Qab 13) 6 1 Qhf (Qaa n582_Y1 (Qab 13) 7 1 Qhe (Qaa n582_Y1 (Qab 13) 8 1 Qha (Qaa n582_Y1 (Qab 13) 9 3 Qg6 (Qaa n582_Y1 (Qab 13) 12 1 Qg5 (Qaa n582_Y1 (Qab 13) 13 1 Qg4 (Qaa n582_Y1 (Qab 13) 14 1 QgX (Qaa n582_Y1 (Qab 13) 15 1 QgP (Qaa n582_Y1 (Qab 13) 16 1 QgL (Qaa n582_Y1 (Qab 13) 17 1 QgH (Qaa n582_Y1 (Qab 13) 18 1 QgG (Qaa n582_Y1 (Qab 13) 19 1 QgC (Qaa n582_Y1 (Qab 13) 20 1 QgB (Qaa n582_Y1 (Qab 13) 21 1 Qf5 (Qaa n582_Y1 (Qab 13) 22 2 Qf4 (Qaa n582_Y1 (Qab 13) 24 1 Qf3 (Qaa n582_Y1 (Qab 13) 25 1 QfV (Qaa n582_Y1 (Qab 13) 26 1 QfP (Qaa n582_Y1 (Qab 13) 27 3 QfK (Qaa n582_Y1 (Qab 13) 30 3 QfJ QfI)))))))))))))))))))))))))
def QjR : (Qjq).all (Qab 14) = true := Qca Qk4 QjQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qk5 : QaY 68719476735 4434302556 64285174179 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 0x228a38e38e38e38a28a28a28a28a38e49249248e38e38e3965965 14 [(255591375,9),(460173339,9),(732871360,9),(956538489,9),(12516335,11),(16244605,11),(971480697,11),(31146235741,11),(31632773149,11),(33294125023,11),(32723437470,10),(46182349547,10),(49073544045,10),(59070443575,10),(66537652285,10),(1073737791,11),(16361780175,11),(528349151,12),(1039654781,12),(33294251999,12),(50478382063,12),(51266911168,12),(59070447095,12),(66521915261,12),(66537902141,12),(67628687422,12),(937393655,11),(1056698302,11),(33806219231,11),(33814345664,11),(66537905984,11),(66588503998,11),(67628691328,11),(59993193975,12),(68702961663,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qk3 : E 68719476735 4095 14 [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := QaS Qk5 (sm t474 (sm t475 (sm t195 (sm t476 (sm t137 (sm t477 (sm t478 (sm f123 (sm f158 (sm f323 (sm f376 (sm f174 (sm t294 (sm t280 (sm t479 (sm t480 (sm t481 (sm f68 (sm t482 (sm f132 (sm f169 (sm f234 (sm f295 (sm t483 (sm t484 (sm t485 (sm t486 (sm t487 (sm f342 (sm f353 (sm f364 (sm t488 (sm f373 (sm f341 (sm t489 ee))))))))))))))))))))))))))))))))))) (Qby QjR)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f582 : X 68719476735 4095 14 := fin (sp 34905131040 f581 (sp 17452565520 f483 (sp 8726282760 f554 (sp 4363141380 f531 (sp 2181570690 f579 (sp 1090785345 f403 (sp 67645734912 t495 (sp 1056964608 t494 (sp 16515072 t493 (sp 258048 t492 (sp 4032 t491 (sp 63 t490 Qk3))))))))))))
lemma main_refute : QeS CELL_FULL 14 := Qdl (QbT (by decide +kernel) f582)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, Qe1 g) (hs : C.size ≤ 14)
    (jq : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4434302556 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have ax : ∀ i, Qaw CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp Qjh i (List.mem_range.mpr h)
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
    · exact Or.inl (Qfx Qgg (Nat.le_of_not_lt h))
  have jr : beh (QdA C.gates X_FULL) C.output = Qaf := by
    rw [← Qji, beh, Qfn, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact jq p.1 p.2
  have hb := Qdg (QfA C.gates hF Qb2.1 Qb2.2.1 12 X_FULL (avM CELL_FULL) Qgg Qlz ax C.output jr) hs
  rw [← Qb2.2.2] at hb
  exact main_refute hb
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [1, 14]⟩,
      ⟨GateOp.or, [7, 15]⟩,
      ⟨GateOp.or, [2, 10]⟩,
      ⟨GateOp.or, [11, 15]⟩,
      ⟨GateOp.or, [13, 16]⟩,
      ⟨GateOp.and, [12, 19]⟩,
      ⟨GateOp.and, [17, 18]⟩,
      ⟨GateOp.or, [1, 8]⟩,
      ⟨GateOp.or, [5, 14]⟩,
      ⟨GateOp.and, [22, 23]⟩,
      ⟨GateOp.or, [20, 21]⟩,
      ⟨GateOp.or, [24, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125300__k15_aux
theorem PEqualNP.Outside.V_meta_125300__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4434302556 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4434302556 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125300__k15_aux.wit, PEqualNP.Outside.V_meta_125300__k15_aux.legal, PEqualNP.Outside.V_meta_125300__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125300__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
