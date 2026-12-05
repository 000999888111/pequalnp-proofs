import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_124001__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (az : α)
def QbY : ℕ → Finset α → Prop
 | 0, av => az ∈ av
 | k + 1, av => QbY k av ∨
   (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, QbY k (insert z av)) ∨
   (∃ a ∈ av, ∃ z ∈ uop a, QbY k (insert z av))
def Qa0 : ℕ → Finset α → Finset α → Prop
 | 0, av0, av => av ⊆ av0
 | u + 1, av0, av => Qa0 u av0 av ∨
   (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, Qa0 u (insert z av0) av) ∨
   (∃ a ∈ av0, ∃ z ∈ uop a, Qa0 u (insert z av0) av)
def Qm7 (A : Finset α) (z : α) : Prop :=
 (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def Qbt (s : Finset α) (z : α) (s' : Finset α) : Prop :=
 ∃ A ag : Finset α, Qm7 bop uop A z ∧ z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def Qam : List α → Finset α → Prop
 | [], s => s = {az}
 | z :: zs, s => ∃ s', Qbt bop uop s z s' ∧ Qam zs s'
variable {bop uop az}
theorem Qdi {k n : ℕ} {av : Finset α} (h : QbY bop uop az k av) (bu : k ≤ n) :
  QbY bop uop az n av := by
 induction bu with
 | refl => exact h
 | step _ ih => exact Or.inl ih
theorem Qby {k : ℕ} {av1 av2 : Finset α} (h : QbY bop uop az k av1) (a6 : av1 ⊆ av2) :
  QbY bop uop az k av2 := by
 induction k generalizing av1 av2 with
 | zero => exact a6 h
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip a6)
  ·exact Or.inr (Or.inl ⟨a, a6 ha, b, a6 hb, aT, z, hz, ih tail (Finset.insert_subset_insert z a6)⟩)
  ·exact Or.inr (Or.inr ⟨a, a6 ha, z, hz, ih tail (Finset.insert_subset_insert z a6)⟩)
theorem Qbp {u : ℕ} {av0 av1 av2 : Finset α}
  (h : Qa0 bop uop u av0 av1) (a6 : av2 ⊆ av1) : Qa0 bop uop u av0 av2 := by
 induction u generalizing av0 with
 | zero => exact a6.trans h
 | succ u ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem QcW {u m : ℕ} {av0 av : Finset α}
  (hr : Qa0 bop uop u av0 av) (hb : QbY bop uop az m av) :
  QbY bop uop az (u + m) av0 := by
 induction u generalizing av0 with
 | zero => simpa using Qby hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a, ha, b, hb', aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb', aT, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem Qce {u : ℕ} {av0 av : Finset α} (h : Qa0 bop uop u av0 av) :
  Qa0 bop uop (u + 1) av0 av := Or.inl h
theorem Qco {u : ℕ} {av0 av : Finset α} (h : Qa0 bop uop u av0 av)
  {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (aT : a ≠ b) (hz : z ∈ bop a b) :
  Qa0 bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a, h ha, b, h hb, aT, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gz, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gz, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qcn {u : ℕ} {av0 av : Finset α} (h : Qa0 bop uop u av0 av)
  {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
  Qa0 bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, gz, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, gz, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qdr {u : ℕ} {av0 s s' : Finset α} {z : α}
  (hr : Qa0 bop uop u av0 s) (hs : Qbt bop uop s z s') :
  Qa0 bop uop (u + 1) av0 s' := by
 rcases hs with ⟨A, ag, bB, _, cx, rfl⟩
 have a6 : ag ⊆ s := cx ▸ Finset.subset_union_right
 rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbp (Qco hr ha hb aT hz) (Finset.insert_subset_insert z a6)
 ·have ha : a ∈ s := cx ▸ Finset.mem_union_left _ (by simp)
  exact Qbp (Qcn hr ha hz) (Finset.insert_subset_insert z a6)
theorem Qca {k : ℕ} {av : Finset α} (h : QbY bop uop az k av) :
  ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, Qam bop uop az zs s := by
 induction k generalizing av with
 | zero => exact ⟨[], Nat.le_refl 0, {az}, Finset.singleton_subset_iff.mpr h, rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, aT, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·obtain ⟨zs, aI, s, hs, bw⟩ := ih skip
   exact ⟨zs, Nat.le_succ_of_le aI, s, hs, bw⟩
  ·obtain ⟨zs, aI, t, ht, bw⟩ := ih tail
   by_cases sub : t ⊆ av
   ·exact ⟨zs, Nat.le_succ_of_le aI, t, sub, bw⟩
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
    simpa [ag, Finset.insert_erase d4] using bw
  ·obtain ⟨zs, aI, t, ht, bw⟩ := ih tail
   by_cases sub : t ⊆ av
   ·exact ⟨zs, Nat.le_succ_of_le aI, t, sub, bw⟩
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
    simpa [ag, Finset.insert_erase d4] using bw
theorem Qb2 {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) :
  QbY bop uop az zs.length s := by
 induction zs generalizing s with
 | nil => change s = {az} at h; rw [h]; exact Finset.mem_singleton_self az
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bB, _, cx, rfl⟩, bC⟩
  have hb := ih bC
  have a6 : insert z ag ⊆ insert z s := Finset.insert_subset_insert z (cx ▸ Finset.subset_union_right)
  rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·exact Or.inr (Or.inl ⟨a, cx ▸ Finset.mem_union_left _ (by simp),
    b, cx ▸ Finset.mem_union_left _ (by simp), aT, z, hz, Qby hb a6⟩)
  ·exact Or.inr (Or.inr ⟨a, cx ▸ Finset.mem_union_left _ (by simp), z, hz, Qby hb a6⟩)
theorem QaB {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) :
  s.card ≤ zs.length + 1 := by
 induction zs generalizing s with
 | nil => change s = {az} at h; simp [h]
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bB, aU, rfl, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (Finset.mem_union_right _ hm)
  have ht := ih bC; rw [Finset.card_insert_of_notMem bN] at ht
  have hu := Finset.card_union_le A ag
  rcases bB with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
  ·have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
   simp only [List.length_cons]; omega
  ·simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem QcL (D : α → Prop) (hd : D az)
  (fm : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  (i2 : ∀ a, ∀ z ∈ uop a, D z → D a)
  {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) : ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {az} at h; exact ⟨az, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bB, _, rfl, rfl⟩, bC⟩
  obtain ⟨w, hw, hD⟩ := ih bC
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases bB with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
   ·rcases fm a b w hz hD with ha | hb
    ·exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
    ·exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
   ·exact ⟨a, Finset.mem_union_left _ (by simp), i2 a w hz hD⟩
  ·exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem Qbz (D : α → Prop) (hd : D az)
  (fm : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  {zs : List α} {s : Finset α} (h : Qam bop uop az zs s) (hc : s.card = zs.length + 1) :
  ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {az} at h; exact ⟨az, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bB, aU, rfl, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (Finset.mem_union_right _ hm)
  have ht := QaB bC; rw [Finset.card_insert_of_notMem bN] at ht
  have hu := Finset.card_union_le A ag
  rcases bB with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
  ·have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
   have fo : (insert z ag).card = zs.length + 1 := by
    rw [Finset.card_insert_of_notMem bN]; simp only [List.length_cons] at hc; omega
   obtain ⟨w, hw, hD⟩ := ih bC fo
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·rcases fm a b w hz hD with ha | hb
    ·exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
    ·exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
   ·exact ⟨w, Finset.mem_union_right _ hw, hD⟩
  ·simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (az : ℕ)
def QcM (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
 ∃ A ag : Finset ℕ, Qm7 bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
  z ∉ s ∧ s = A ∪ ag ∧ s' = insert z ag
def Qb8 : ℕ → List ℕ → Finset ℕ → Prop
 | _, [], s => s = {az}
 | ls, z :: zs, s => ∃ s', QcM bop uop ls s z s' ∧ Qb8 z zs s'
variable {bop uop az}
theorem QaI {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : Qb8 bop uop az ls zs s) :
  Qam bop uop az zs s := by
 induction zs generalizing ls s with
 | nil => exact h
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, ag, bB, _, hz, hs, bP⟩, bC⟩
  exact ⟨s', ⟨A, ag, bB, hz, hs, bP⟩, ih bC⟩
lemma QdA {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
  (h1 : Qbt bop uop s0 z1 s1) (h2 : Qbt bop uop s1 z2 s2)
  (fq : ¬ QcM bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0, Qbt bop uop s' z1 s2) ∨
  (z2 < z1 ∧ ∃ sm, Qbt bop uop s0 z2 sm ∧ Qbt bop uop sm z1 s2) := by
 rcases h1 with ⟨A1, r1, cI, d7, hs0, hs1⟩
 rcases h2 with ⟨A2, r2, c7, d8, bd, i3⟩
 have bD : z1 ≠ z2 := fun he => d8 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have eW : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
  fq ⟨A2, r2, c7, hc, d8, bd, i3⟩
 have df : z1 ∉ A2 := fun hm => eW (Or.inr (Or.inl hm))
 have hlt : z2 < z1 := by
  have bu : z2 ≤ z1 := Nat.le_of_not_lt (fun h => eW (Or.inr (Or.inr h)))
  omega
 have fr : z1 ∈ r2 := by
  have hm : z1 ∈ A2 ∪ r2 := bd ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left df
 let Q := r2.erase z1
 have fs : z1 ∉ Q := Finset.notMem_erase z1 r2
 have cJ : r2 = insert z1 Q := (Finset.insert_erase fr).symm
 have e4 : z1 ∉ r1 := fun hm => d7 (hs0 ▸ Finset.mem_union_right _ hm)
 have cy : r1 = A2 ∪ Q := by
  ext x
  have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
   have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, bd, ← cJ]
   rw [this, Finset.union_insert]
  by_cases hx : x = z1
  ·subst hx; simp [e4, df, fs]
  ·simpa [Finset.mem_insert, hx] using hmem
 by_cases hz2_0 : z2 ∈ s0
 ·left
  have e5 : z2 ∉ r1 := fun hm => d8 (hs1 ▸ Finset.mem_insert_of_mem hm)
  have fu : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right e5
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
    ·exact Or.inl fu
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
def Qdf : List ℕ → List ℕ → Prop
 | [], [] => False
 | a :: xs, b :: ys => a < b ∨ (a = b ∧ Qdf xs ys)
 | _, _ => False
lemma QcN (pfx : List ℕ) {xs ys : List ℕ} (h : Qdf xs ys) :
  Qdf (pfx ++ xs) (pfx ++ ys) := by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma Qd9 : ∀ (t : ℕ) (P : List ℕ → Prop),
  (∃ xs, xs.length = t ∧ P xs) →
  ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ Qdf ys xs := by
 intro t; induction t with
 | zero =>
  intro P ⟨xs, aI, hP⟩
  have hx : xs = [] := List.eq_nil_of_length_eq_zero aI
  subst hx
  exact ⟨[], rfl, hP, fun ys g0 _ => by rw [List.eq_nil_of_length_eq_zero g0]; exact id⟩
 | succ t ih =>
  intro P gx
  classical
  have cK : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
   rcases gx with ⟨xs, aI, hP⟩
   cases xs with
   | nil => simp at aI
   | cons a tl => exact ⟨a, tl, Nat.succ.inj aI, hP⟩
  let a0 := Nat.find cK
  have fv : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec cK
  obtain ⟨tl0, e6, g6, e7⟩ := ih (fun tl => P (a0 :: tl)) fv
  refine ⟨a0 :: tl0, by simp [e6], g6, fun ys g0 jr fw => ?_⟩
  cases ys with
  | nil => simp at g0
  | cons b yt =>
   rcases fw with hlt | ⟨rfl, g7⟩
   ·exact Nat.find_min cK hlt ⟨yt, Nat.succ.inj g0, jr⟩
   ·exact e7 yt (Nat.succ.inj g0) jr g7
def QaD (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
 | [], s0, s => s = s0
 | z :: zs, s0, s => ∃ sm, Qbt bop uop s0 z sm ∧ QaD bop uop zs sm s
lemma Qc6 {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : QaD bop uop q s1 s2) :
  QaD bop uop (p ++ q) s0 s2 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bw⟩
  exact ⟨sm, hs, ih bw⟩
lemma Qdz {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : Qbt bop uop s1 z s2) :
  QaD bop uop (p ++ [z]) s0 s2 :=
 Qc6 h1 ⟨s2, h2, rfl⟩
lemma Qch {p q : List ℕ} {s0 s1 : Finset ℕ}
  (h1 : QaD bop uop p s0 s1) (h2 : Qam bop uop az q s1) :
  Qam bop uop az (p ++ q) s0 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, bw⟩
  exact ⟨sm, hs, ih bw⟩
lemma QcS {p : List ℕ} {av0 s0 s : Finset ℕ}
  (a6 : s0 ⊆ av0) (h : QaD bop uop p s0 s) :
  Qa0 bop uop p.length av0 s := by
 have h0 : Qa0 bop uop 0 av0 s0 := a6
 have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
   Qa0 bop uop u av0 s1 → QaD bop uop p s1 s2 → Qa0 bop uop (u + p.length) av0 s2 := by
  intro p; induction p with
  | nil => intro u s1 s2 hr aZ; subst aZ; simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm, i4, bw⟩
   have hr' := Qdr hr i4
   have res := ih (u + 1) sm s2 hr' bw
   simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Qc7 {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
  (bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qam bop uop az zs s)
  (d9 : ∀ ys, ys.length = t → (∃ s' ⊆ av0, Qam bop uop az ys s') → ¬ Qdf ys full_zs) :
  ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
   pfx ++ sfx = full_zs →
   full_zs.length = t →
   QaD bop uop pfx s0 s →
   Qam bop uop az sfx s →
   Qb8 bop uop az (pfx.getLastD 0) sfx s := by
 intro sfx; induction sfx with
 | nil => intro pfx s _ _ _ bw; exact bw
 | cons z2 sfx ih =>
  intro pfx s bI aI cL bw
  rcases bw with ⟨s_next, fx, cM⟩
  have g8 : QcM bop uop (pfx.getLastD 0) s z2 s_next := by
   cases hpeq : pfx.reverse with
   | nil =>
    have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
    subst hp
    rcases fx with ⟨A, ag, bB, hz, hs, bP⟩
    exact ⟨A, ag, bB, Or.inl rfl, hz, hs, bP⟩
   | cons z1 prev_rev =>
    have hp : pfx = prev_rev.reverse ++ [z1] := by
     have := congrArg List.reverse hpeq; simpa using this
    have g9 : pfx.getLastD 0 = z1 := by rw [hp]; simp
    rw [g9]
    by_contra fq
    have cN : ∃ s_prev, QaD bop uop prev_rev.reverse s0 s_prev ∧ Qbt bop uop s_prev z1 s := by
     rw [hp] at cL
     have go : ∀ L s_cur, QaD bop uop (L ++ [z1]) s_cur s →
       ∃ s_prev, QaD bop uop L s_cur s_prev ∧ Qbt bop uop s_prev z1 s := by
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
       change ∃ sm, Qbt bop uop s_cur u sm ∧ QaD bop uop (us ++ [z1]) sm s at hr
       rcases hr with ⟨sm, hsu, gA⟩
       obtain ⟨s_prev, gB, fy⟩ := ihp sm gA
       exact ⟨s_prev, ⟨sm, hsu, gB⟩, fy⟩
     exact go prev_rev.reverse s0 cL
    obtain ⟨s_prev, dg, fy⟩ := cN
    rcases QdA fy fx fq with ⟨s', fz, dr⟩ | ⟨hlt, sm, gC, gD⟩
    ·have bz : Qa0 bop uop prev_rev.reverse.length av0 s' :=
      Qbp (QcS hs0 dg) fz
     have ds : Qam bop uop az (z1 :: sfx) s' := ⟨s_next, dr, cM⟩
     have gE : QbY bop uop az (1 + sfx.length) s' := by
      simpa [Nat.add_comm] using Qb2 ds
     have cO : QbY bop uop az (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
      QcW bz gE
     obtain ⟨zs', ij, s_w, i5, gF⟩ := Qca cO
     have gG : zs'.length < t := by
      rw [← bI, hp] at aI; simp only [List.length_append, List.length_cons, List.length_nil] at aI; omega
     exact bZ zs' gG s_w i5 gF
    ·let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
     have fA : Qam bop uop az ys s0 :=
      Qch dg ⟨sm, gC, ⟨s_next, gD, cM⟩⟩
     have e8 : ys.length = t := by
      rw [← bI, hp] at aI; simp only [ys, List.length_append, List.length_cons, List.length_nil] at aI ⊢; omega
     have fw : Qdf ys full_zs := by
      have aZ : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← bI, hp]; simp
      rw [aZ]; exact QcN prev_rev.reverse (Or.inl hlt)
     exact d9 ys e8 ⟨s0, hs0, fA⟩ fw
  have e9 : QaD bop uop (pfx ++ [z2]) s0 s_next := Qdz cL fx
  have bQ : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using bI
  have fB : (pfx ++ [z2]).getLastD 0 = z2 := by simp
  have b8 := ih (pfx ++ [z2]) s_next bQ aI e9 cM
  rw [fB] at b8
  exact ⟨s_next, g8, b8⟩
theorem Qd8 {k : ℕ} {av0 : Finset ℕ} (h : QbY bop uop az k av0) :
  ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, Qb8 bop uop az 0 zs s := by
 classical
 obtain ⟨zs0, i6, s0, hs0, gH⟩ := Qca h
 have gx : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qam bop uop az zs s :=
  ⟨zs0.length, zs0, rfl, s0, hs0, gH⟩
 let t := Nat.find gx
 have gI : t ≤ k := le_trans (Nat.find_min' gx ⟨zs0, rfl, s0, hs0, gH⟩) i6
 have eA : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qam bop uop az zs s := Nat.find_spec gx
 have bZ : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qam bop uop az zs s := by
  intro zs hlt s hs bw
  exact Nat.find_min gx hlt ⟨zs, rfl, s, hs, bw⟩
 obtain ⟨zs, dh, ⟨s, hs, bw⟩, dA⟩ :=
  Qd9 t (fun xs => ∃ s ⊆ av0, Qam bop uop az xs s) eA
 refine ⟨zs, dh ▸ gI, s, hs, ?_⟩
 have aO := Qc7 hs bZ dA zs [] s rfl dh rfl bw
 simpa using aO
end Por
section Lists
theorem Qad {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
  (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
 rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem Qab {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
  (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
  (L.drop s).all f = true := by
 have ik : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s), List.all_append, h1, ik]; rfl
theorem Qm6 {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem QjW {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem Qbf {α : Type} {f : α → ℕ} {az : ℕ} {ws : List α}
  (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {az}) :
  ∃ a, ws = [a] ∧ f a = az := by
 have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
  cases ws with
  | nil => exact ⟨w, rfl, by simpa using hs⟩
  | cons => simp at hc
lemma QeC {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (aT : a ≠ b) :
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
lemma Qbb (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma QaT (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma Qec (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
  (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
 cases c <;> rfl
def Qaf (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma QcA (x l : ℕ) : Qaf x l = (x / 64 ^ l) % 64 := by
 unfold Qaf
 have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
 have dB : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, dB]
lemma Qay (x : ℕ) : Qaf x 0 = x % 64 := by rw [QcA]; simp
lemma Qaz (x l : ℕ) : Qaf x (l + 1) = Qaf (x / 64) l := by
 rw [QcA, QcA, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma Qa9 (x y l : ℕ) : Qaf (x &&& y) l = Qaf x l &&& Qaf y l := by
 unfold Qaf
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbX (x y l : ℕ) : Qaf (x ||| y) l = Qaf x l ||| Qaf y l := by
 unfold Qaf
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma Qb3 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qaf x l + Qaf y l < 64) →
  x + y < 64 ^ L ∧ ∀ l < L, Qaf (x + y) l = Qaf x l + Qaf y l := by
 intro L; induction L with
 | zero =>
  intro x y hx hy _
  have ev : x = 0 := by simp at hx; omega
  have i7 : y = 0 := by simp at hy; omega
  subst ev i7; exact ⟨by decide, fun l hl => by omega⟩
 | succ L ih =>
  intro x y hx hy gJ
  have gy : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have il : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
  have h0 : x % 64 + y % 64 < 64 := by simpa [Qay] using gJ 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qaf (x / 64) l + Qaf (y / 64) l < 64 := fun l hl => by
   simpa [Qaz] using gJ (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gy il di
  have dC : (x + y) / 64 = x / 64 + y / 64 := by omega
  have fC : (x + y) % 64 = x % 64 + y % 64 := by omega
  refine ⟨?_, fun l hl => ?_⟩
  ·have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
   omega
  ·cases l with
   | zero => rw [Qay, Qay, Qay, fC]
   | succ l => rw [Qaz, Qaz, Qaz, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
lemma Qai : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qaf y l ≤ Qaf x l) →
  x - y < 64 ^ L ∧ ∀ l < L, Qaf (x - y) l = Qaf x l - Qaf y l := by
 intro L; induction L with
 | zero =>
  intro x y hx hy _
  have ev : x = 0 := by simp at hx; omega
  have i7 : y = 0 := by simp at hy; omega
  subst ev i7; exact ⟨by decide, fun l hl => by omega⟩
 | succ L ih =>
  intro x y hx hy bu
  have gy : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have il : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
  have h0 : y % 64 ≤ x % 64 := by simpa [Qay] using bu 0 (Nat.zero_lt_succ L)
  have di : ∀ l < L, Qaf (y / 64) l ≤ Qaf (x / 64) l := fun l hl => by
   simpa [Qaz] using bu (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨i8, c8⟩ := ih (x / 64) (y / 64) gy il di
  have im : y / 64 ≤ x / 64 := by
   by_contra hlt
   have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
   have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, Qaf b l ≤ Qaf a l) → b ≤ a := by
    intro k; induction k with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ k ihk =>
     intro a b ha hb h
     have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
     have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
     have hhd : b % 64 ≤ a % 64 := by simpa [Qay] using h 0 (Nat.zero_lt_succ k)
     have bC := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [Qaz] using h (l + 1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x / 64) (y / 64) gy il di) (Nat.not_le_of_gt hgt)
  have dC : (x - y) / 64 = x / 64 - y / 64 := by omega
  have fC : (x - y) % 64 = x % 64 - y % 64 := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
  cases l with
  | zero => rw [Qay, Qay, Qay, fC]
  | succ l => rw [Qaz, Qaz, Qaz, dC]; exact c8 l (Nat.lt_of_succ_lt_succ hl)
def Qao : ℕ → ℕ
 | 0 => 0
 | L + 1 => 32 + 64 * Qao L
def QaQ (K : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (_, lb) :: ag => (32 + K - lb) + 64 * QaQ K ag
lemma QaV : ∀ (L x : ℕ), x < 64 ^ L →
  (x &&& Qao L = Qao L ↔ ∀ l < L, 32 ≤ Qaf x l) := by
 intro L; induction L with
 | zero =>
  intro x hx
  have ev : x = 0 := by simp at hx; omega
  subst ev; simp [Qao]
 | succ L ih =>
  intro x hx
  have gy : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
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
  rw [hm, hd, ih (x / 64) gy]
  have fD : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
  rw [fD (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  ·rintro ⟨h0, bC⟩ l hl
   cases l with
   | zero => rw [Qay]; exact h0
   | succ l => rw [Qaz]; exact bC l (Nat.lt_of_succ_lt_succ hl)
  ·intro h; exact ⟨by simpa [Qay] using h 0 (Nat.zero_lt_succ L),
    fun l hl => by simpa [Qaz] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma Qdc (K : ℕ) (lanes : List (ℕ × ℕ))
  (hK : K ≤ 30) (js : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
  QaQ K lanes < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qaf (QaQ K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
 induction lanes with
 | nil => exact ⟨by simp [QaQ], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  have hp := js p (by simp)
  obtain ⟨hlt, c8⟩ := ih (fun q hq => js q (List.mem_cons_of_mem _ hq))
  have hval : 32 + K - p.2 < 64 := by omega
  unfold QaQ
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
  ·cases l with
   | zero => rw [Qay]; simp only [List.getD_cons_zero]; omega
   | succ l =>
    rw [Qaz]
    have dC : ((32 + K - p.2) + 64 * QaQ K ag) / 64 = QaQ K ag := by omega
    rw [dC]; simpa [List.getD_cons_succ] using c8 l (Nat.lt_of_succ_lt_succ hl)
lemma QaY {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Qey {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma QdV {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma QeA {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
  (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
  (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qds {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma QdU {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma Qez {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u ||| x) ||| (v &&& y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma QeU {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u &&& x) ||| (v ||| y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qba {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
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
lemma QeS (M a b : ℕ) : bopM M a b = bopM M b a := by
 simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma Qax (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QaK (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QbI {M M' : ℕ} (a6 : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) a6
 simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma Qa8 {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) h
 simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma Qcd {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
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
    rcases ha with fv | ha1 | ham
    ·simp [fv] at h0
    ·left; rw [ha1, Nat.and_comm, Qax]; simpa [Nat.and_self] using hb
    ·rcases hb with i9 | hb1 | hbm
     ·simp [i9] at h0
     ·left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
   ·rw [QaK] at h0 h1 ⊢
    rcases ha with fv | ha1 | ham
    ·left; rw [fv, Nat.zero_or]; exact hb
    ·rw [ha1, Nat.or_comm, Qa8 (by rw [Nat.and_assoc, Nat.and_self])] at h1
     exact absurd rfl h1
    ·rcases hb with i9 | hb1 | hbm
     ·left; rw [i9, Nat.or_zero]; exact Or.inr (Or.inr ham)
     ·rw [hb1, Qa8 (by rw [Nat.and_assoc, Nat.and_self])] at h1
      exact absurd rfl h1
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma Qcc {M M' : ℕ} (a6 : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
  (ha : Qaw M' av (a &&& M')) (hz : z ∈ uopM M a) :
  Qaw M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 rw [QbI a6]
 rcases ha with fv | ha1 | ham
 ·left; right; left; simp [fv]
 ·left; left; simp [ha1]
 ·by_cases h0 : M' ^^^ (a &&& M') = 0
  ·exact Or.inl (Or.inl h0)
  ·by_cases h1 : M' ^^^ (a &&& M') = M'
   ·exact Or.inl (Or.inr (Or.inl h1))
   ·exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def Qag (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma QaJ (M' w : ℕ) : Qag M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
 unfold Qag; simp
theorem QbL {M M' ac : ℕ} (a6 : M' &&& M = M')
  (dj : ac &&& M' ≠ 0) (dk : ac &&& M' ≠ M') :
  ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
   Qam (bopM M) (uopM M) ac zs s →
   (∀ w ∈ s, Qaw M' av (w &&& M')) →
   ∃ m, m + (s.filter (fun w => Qag M' w = true)).card ≤ zs.length ∧
    QbY (bopM M') (uopM M') (ac &&& M') m av := by
 intro zs; induction zs with
 | nil =>
  intro s av bw ax
  change s = {ac} at bw; subst bw
  have hnf : Qag M' ac = false := by
   cases h : Qag M' ac
   ·rfl
   ·rcases (QaJ M' ac).mp h with h0 | h1
    ·exact absurd h0 dj
    ·exact absurd h1 dk
  have bO : ({ac} : Finset ℕ).filter (fun w => Qag M' w = true) = ∅ := by
   ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
   rintro rfl; simp [hnf]
  refine ⟨0, by simp [bO], ?_⟩
  rcases ax ac (Finset.mem_singleton_self _) with h0 | h1 | hm
  ·exact absurd h0 dj
  ·exact absurd h1 dk
  ·exact hm
 | cons z zs ih =>
  intro s av bw ax
  rcases bw with ⟨s', ⟨A, ag, bB, aU, hs, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have aQ : ∀ w ∈ ag, Qaw M' av (w &&& M') := fun w hw =>
   ax w (hs ▸ Finset.mem_union_right _ hw)
  rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have bF : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have cP : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ca := ax a bF
   have cQ := ax b cP
   have b9 : (s.filter (fun w => Qag M' w = true)).card ≤
     (ag.filter (fun w => Qag M' w = true)).card +
     (if Qag M' a = true then 1 else 0) + (if Qag M' b = true then 1 else 0) := by
    rw [hs, Finset.filter_union]
    have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => Qag M' w = true))
     (ag.filter (fun w => Qag M' w = true))
    have aV : (({a, b} : Finset ℕ).filter (fun w => Qag M' w = true)).card ≤
      (if Qag M' a = true then 1 else 0) + (if Qag M' b = true then 1 else 0) := by
     rw [Finset.filter_insert, Finset.filter_singleton]
     split_ifs
     ·exact le_trans (Finset.card_insert_le _ _) (by simp)
     ·simp
     ·simp
     ·simp
    omega
   have be : ((insert z ag).filter (fun w => Qag M' w = true)).card =
     (ag.filter (fun w => Qag M' w = true)).card + (if Qag M' z = true then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => bN (Finset.mem_filter.mp hm).1)]
    ·simp
   have cR : Qag M' a = true → Qag M' b = true → Qag M' z = true := by
    intro cS hfb
    rw [QaJ] at cS hfb ⊢
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    ·rw [Qax]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
    ·rw [QaK]
     rcases cS with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
   by_cases dD : Qag M' a = true ∨ Qag M' b = true ∨ Qag M' z = true
   ·have aS : Qaw M' av (z &&& M') := by
     rcases dD with cS | hfb | hfz
     ·rcases (QaJ M' a).mp cS with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaK, h0, Nat.zero_or]; exact cQ
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact cQ
       ·rw [QaK, h1, Nat.or_comm, Qa8 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaJ M' b).mp hfb with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaK, h0, Nat.or_zero]; exact ca
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ca
       ·rw [QaK, h1, Qa8 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaJ M' z).mp hfz with h0 | h1
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    refine ⟨m', ?_, hb'⟩
    simp only [List.length_cons]
    cases cS : Qag M' a <;> cases hfb : Qag M' b
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b9 be; omega
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b9 be; omega
    ·simp only [cS, hfb, Bool.false_eq_true, ↓reduceIte] at b9 be; omega
    ·have hfz := cR cS hfb
     simp only [cS, hfb, hfz, ↓reduceIte] at b9 be; omega
   ·push Not at dD
    obtain ⟨cS, hfb, hfz⟩ := dD
    have iA : Qag M' a = false := Bool.eq_false_iff.mpr cS
    have iB : Qag M' b = false := Bool.eq_false_iff.mpr hfb
    have iC : Qag M' z = false := Bool.eq_false_iff.mpr hfz
    simp only [iA, iB, iC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at b9 be
    rcases Qcd av ca cQ hz with aS | ⟨a', ha', b', hb', dE, cH⟩
    ·have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
     obtain ⟨m', hm', fE⟩ := ih (insert z ag) av bC aL
     exact ⟨m', by simp only [List.length_cons]; omega, fE⟩
    ·have aL : ∀ w ∈ insert z ag, Qaw M' (insert (z &&& M') av) (w &&& M') := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      ·rcases aQ w hw' with h0 | h1 | hm
       ·exact Or.inl h0
       ·exact Or.inr (Or.inl h1)
       ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     obtain ⟨m', hm', fE⟩ := ih (insert z ag) (insert (z &&& M') av) bC aL
     exact ⟨m' + 1, by simp only [List.length_cons]; omega,
      Or.inr (Or.inl ⟨a', ha', b', hb', dE, z &&& M', cH, fE⟩)⟩
  ·have bF : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ca := ax a bF
   have bJ : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
   have c9 : Qag M' z = Qag M' a := by
    rw [bJ, Bool.eq_iff_iff, QaJ, QaJ, QbI a6]
    constructor
    ·rintro (h0 | h1)
     ·right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
     ·left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
    ·rintro (h0 | h1)
     ·right; simp [h0]
     ·left; simp [h1]
   have b9 : (s.filter (fun w => Qag M' w = true)).card ≤
     (ag.filter (fun w => Qag M' w = true)).card + (if Qag M' a = true then 1 else 0) := by
    rw [hs, Finset.filter_union, Finset.filter_singleton]
    have hu := Finset.card_union_le (if Qag M' a = true then {a} else ∅)
     (ag.filter (fun w => Qag M' w = true))
    split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
   have be : ((insert z ag).filter (fun w => Qag M' w = true)).card =
     (ag.filter (fun w => Qag M' w = true)).card + (if Qag M' a = true then 1 else 0) := by
    rw [Finset.filter_insert, c9]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => bN (Finset.mem_filter.mp hm).1)]
    ·simp
   by_cases cS : Qag M' a = true
   ·have aS : Qaw M' av (z &&& M') := by
     rcases (QaJ M' z).mp (c9 ▸ cS) with h0 | h1
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
    have aL : ∀ w ∈ insert z ag, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ aS) (aQ w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z ag) av bC aL
    exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
   ·rcases Qcc a6 av ca hz with aS | ⟨a', ha', cH⟩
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
theorem QcI (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma Qc3 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
  (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < l.length
 ·simp [h]
 ·simp [h]
lemma Qar (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (loOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].1 else false := by
 rw [loOf, QcI, Qc3]
lemma Qat (ad : List (ℕ × ℕ)) (w r : ℕ) :
  (hiOf ad w).testBit r = if h : r < ad.length then w.testBit ad[r].2 else false := by
 rw [hiOf, QcI, Qc3]
lemma QmW (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a &&& b) = loOf ad a &&& loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qar, Qar, Qar]
 split_ifs <;> simp
lemma Qpp (ad : List (ℕ × ℕ)) (a b : ℕ) : loOf ad (a ||| b) = loOf ad a ||| loOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qar, Qar, Qar]
 split_ifs <;> simp
lemma Qm0 (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a &&& b) = hiOf ad a &&& hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qat, Qat, Qat]
 split_ifs <;> simp
lemma Qpq (ad : List (ℕ × ℕ)) (a b : ℕ) : hiOf ad (a ||| b) = hiOf ad a ||| hiOf ad b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qat, Qat, Qat]
 split_ifs <;> simp
lemma QmV {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.1 = true) (a : ℕ) :
  loOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ loOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qar, Qar]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
lemma QmZ {M : ℕ} {ad : List (ℕ × ℕ)} (hM : ∀ pq ∈ ad, M.testBit pq.2 = true) (a : ℕ) :
  hiOf ad (M ^^^ a) = (2 ^ ad.length - 1) ^^^ hiOf ad a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qat, Qat]
 by_cases hr : r < ad.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
def QaG (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 (ak.filter fun b => M.testBit b && ac.testBit b).flatMap fun p =>
  (ak.filter fun b => M.testBit b && !ac.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
 | [], _ => []
 | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * 37) % h.length) 0
def Qb7 (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def QaR (M ac : ℕ) (ak : List ℕ) : List (ℕ × ℕ) :=
 Qb7 (QaG M ac ak) ++ QaG M ac ak
lemma QjQ (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
 | [], s, h => by simp [hdL] at h
 | x :: l, s, h => by
  simp only [hdL, List.length_cons] at h ⊢
  cases hx : hdP x
  ·rw [hx] at h; have := QjQ r l (s + 1) h; omega
  ·rw [hx] at h
   rcases List.mem_cons.mp h with rfl | h
   ·omega
   ·have := QjQ r l (s + 1) h; omega
lemma QjP {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
 unfold ixH at h
 split_ifs at h with hl
 ·simp at h
 ·obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  by_cases hb : t * 37 % (hdL P 0).length < (hdL P 0).length
  ·rw [List.getD_eq_getElem _ _ hb]
   have := QjQ _ P 0 (List.getElem_mem hb); omega
  ·rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma QeL (P : List (ℕ × ℕ)) : (Qb7 P).length = if P.length ≤ 64 then 0 else 64 := by
 unfold Qb7 ixH; split_ifs <;> simp
lemma QjM {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ Qb7 P) : x ∈ P := by
 unfold Qb7 at h
 obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
 rw [List.getD_eq_getElem _ _ (QjP hr)]
 exact List.getElem_mem _
lemma QcH (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaG M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fF
 simp only [QaG, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at fF
 rcases fF with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
 exact ⟨hMp, htp, hMq, htq⟩
lemma Qei (M ac : ℕ) (ak : List ℕ) :
  ∀ pq ∈ QaR M ac ak,
   M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := by
 intro pq fF
 rcases List.mem_append.mp fF with h | h
 ·exact QcH M ac ak pq (QjM h)
 ·exact QcH M ac ak pq h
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
theorem QcG (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem Qa4 {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem QbP (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def Qda (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def QdN (ls a s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Qj9 (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : Qda ls a b s = true := by
 unfold Qda; simp only [brec]
 rcases h with rfl | h | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·subst h; simp [Nat.beq_eq]
 ·have iD : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
theorem QfI (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : QdN ls a s = true := by
 unfold QdN; simp only [brec]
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
theorem Qcf (d : Bool) : Qau d [] = 0 := rfl
theorem Qa6 (d : Bool) (w : W) (ws : List W) : Qau d (w :: ws) = (wsep d w) ||| Qau d ws := rfl
theorem Qdk (d : Bool) (l1 l2 : List W) : Qau d (l1 ++ l2) = Qau d l1 ||| Qau d l2 := by
 induction l1 with
 | nil => simp [Qcf]
 | cons x xs ih => simp [Qa6, ih, Nat.or_assoc]
theorem QbQ (d : Bool) (ws : List W) (r : ℕ) :
  (Qau d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
 induction ws with
 | nil => simp [Qcf]
 | cons w ws ih => simp [Qa6, ih]
def QbT (aj : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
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
def QcD (aj : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) (QbT aj ws 0 0) true (Nat.beq (Qau false ws) aj)
def memW (z : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
  ws
theorem Qpo (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
  change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
  rw [brec, ih, List.map_cons, List.contains_cons]
  have hq : Nat.beq z x.tt = (z == x.tt) := rfl
  rw [hq]; cases z == x.tt <;> simp
def Qbh (ai z : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
   false (Nat.beq z ai))
  false (Nat.beq z 0)
theorem Qc2 {ai z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ ai) (hm : z ∉ ws.map W.tt) :
  Qbh ai z ws = true := by
 unfold Qbh; simp only [brec, Qpo]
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
theorem QeX (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def Qcw (ac : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt ac) (fun _ _ _ => false) t) ws
theorem Qef (ac : ℕ) (ws : List W) : Qcw ac ws = (ws.map W.tt == [ac]) := by
 cases ws with
 | nil => rfl
 | cons a t =>
  cases t with
  | nil => simp [Qcw]; rfl
  | cons _ _ => simp [Qcw]
def QbU (ac aw : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool)
   (orB (Nat.beq a.tt ac) (Nat.beq a.tt aw))
   (fun b t2 _ => List.rec (motive := fun _ => Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) ac) (Nat.beq (Nat.lor a.tt b.tt) ac))
    (fun _ _ _ => false) t2)
   t)
  ws
def QcK (ai ac aw : ℕ) (ws : List W) : Bool :=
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
theorem QdR (ws : List W) : lenW ws = ws.length := by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def Qcx (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (QcD aj c)) chkS)
  (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (Qau false c) aj))
  chkT
def QjZ (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (a b : W) (sa sb : ℕ) (pre mid ah : List W) (tt pz0 : ℕ) (z : W) (aF : ℕ) : Bool :=
  revK mid ah fun m => revK pre m fun r =>
   orB
    (Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
      (Qcx aj false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) next tt pz0 (z :: r))
      (Nat.beq aF aj))
     (Nat.ble (Nat.sub sz 1) ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qcx aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pza (z :: a :: r))
        (Nat.beq (Nat.lor aF sa) aj))
       (Nat.beq (Nat.land pza af) af))
     (Nat.ble sz ae))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qcx aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pzb (z :: b :: r))
        (Nat.beq (Nat.lor aF sb) aj))
       (Nat.beq (Nat.land pzb af) af))
     (Nat.ble sz ae))
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive := fun _ => Bool) false
       (Qcx aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pzab (z :: a :: b :: r))
       (Nat.beq (Nat.land pzab af) af))
     (Nat.ble (Nat.succ sz) ae))))
def QfB (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) ap) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) ap) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor ao (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun aF =>
    QjZ aj af d ae sz next a b sa sb pre mid ah tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ aF)
def QfA (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) (tt : ℕ) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) ap) fun x =>
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) ap) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (QfB aj af d ae sz next a b sa sb ao pre mid ah ap tt x y zc pz0)
    (Qbh ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def bOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) ap) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (QfA ai aj af d ae sz pz next ws a b sa sb ao pre mid ah ap tt)
   (Qda ls a.tt b.tt tt)

def QdM (ls a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) true
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) (Nat.beq ls 0) true (Nat.beq a ls)) true (Nat.beq b ls))
  (Nat.ble (Nat.lor a b) ls)

def Qfg (aj af ae sz : ℕ) (a b : W) (sa sb pz0 aF : ℕ) : Bool :=
 orB (Nat.beq (Nat.lor aF sa) aj) (orB (Nat.beq (Nat.lor aF sb) aj) (orB (Nat.beq aF aj)
  (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) af) af)
   (Nat.ble (Nat.succ sz) ae))))
theorem QdW {aj af : ℕ} {d : Bool} {ae sz : ℕ} {next : ℕ → ℕ → List W → Bool}
  {a b : W} {sa sb : ℕ} {pre mid ah : List W} {tt pz0 : ℕ} {z : W} {aF : ℕ}
  (h : Qfg aj af ae sz a b sa sb pz0 aF = false) :
  QjZ aj af d ae sz next a b sa sb pre mid ah tt pz0 z aF = false := by
 unfold Qfg at h
 simp only [QbP, brec, Bool.or_eq_false_iff] at h
 obtain ⟨h1, h2, h3, h4⟩ := h
 unfold QjZ
 simp only [QcG, brec, QeX, QbP, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_or]
 cases h5 : Nat.ble (Nat.succ sz) ae
 ·rfl
 ·rw [h5] at h4; simp only [↓reduceIte] at h4; rw [h4]; rfl

def preA (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfg aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b)))
    (Nat.lor (Nat.lor ao (Qau d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af))
  (Qda ls a.tt b.tt (Nat.land a.tt b.tt))

def preO (aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (a b : W) (sa sb ao : ℕ) (ah : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qfg aj af ae sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b)))
    (Nat.lor (Nat.lor ao (Qau d ah))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af))
  (Qda ls a.tt b.tt (Nat.lor a.tt b.tt))
theorem Qfi {p g f k q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = false)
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
  (QjZ aj af d ae sz next a b sa sb pre mid ah tt (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor x y))
   ⟨tt, lo, hi, Nat.land lo (Nat.xor lo hi), Nat.xor lo hi, x, y, Nat.lor x y⟩
   (Nat.lor (Nat.lor ao (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) (Nat.land lo (Nat.xor lo hi)) (Nat.xor lo hi) d)))
  (Qbh ai tt ws)
theorem QeG {p g x q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = true) :
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false x g) p) = x := by
 cases p
 ·exact Bool.noConfusion h
 ·cases g
  ·exact Bool.noConfusion h
  ·rfl
theorem Qnx (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah false := by
 cases h : preA aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preA at h
  unfold bOne QfA QfB
  simp only [QcG]
  exact (Qfi h fun hq => QdW hq).symm
 ·unfold preA at h
  unfold bOne QfA QfB bNew
  simp only [QcG]
  exact (QeG h).symm
theorem Qnw (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) :
  Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa sb ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
   (preO aj af d ae sz ls pz a b sa sb ao ah) =
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah true := by
 cases h : preO aj af d ae sz ls pz a b sa sb ao ah
 ·unfold preO at h
  unfold bOne QfA QfB
  simp only [QcG]
  exact (Qfi h fun hq => QdW hq).symm
 ·unfold preO at h
  unfold bOne QfA QfB bNew
  simp only [QcG]
  exact (QeG h).symm
def bIn2 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (b : W) (ah : List W) (ih : List W → ℕ → Bool) (mid : List W) (ao : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b))) true
   (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.lor a.tt b.tt) (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi) (Nat.land a.a b.a) (Nat.lor a.b b.b) pz)
    (preO aj af d ae sz ls pz a b sa (wsep d b) ao ah)))
  true
  (Bool.rec (motive := fun _ => Bool) false (bNew ai aj af d ae sz next ws a b sa (wsep d b) ao pre mid ah (Nat.land a.tt b.tt) (Nat.land a.lo b.lo) (Nat.land a.hi b.hi) (Nat.lor a.a b.a) (Nat.land a.b b.b) pz)
   (preA aj af d ae sz ls pz a b sa (wsep d b) ao ah))
def QdX (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (ao : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun b ah ih mid ao =>
   Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor ao (wsep d b)))
    (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah ih mid ao) (QdM ls a.tt b.tt))
  rem mid ao
def Qfm (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ag ih pre al =>
   st (wsep d a) fun sa =>
    Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al sa)) true
     (QdX ai aj af d ae sz ls pz next ws a sa pre ag [] al))
  rem pre al
def Qpw (aj af : ℕ) (d : Bool) (ae sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (al : ℕ) (pre ah : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor aj a.lo) fun zlo =>
   st (Nat.xor aj a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor al (Qau d ah)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun aF =>
    revK pre ah fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Qcx aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq aF aj))
          (Nat.ble sz ae))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Qcx aj (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) ae) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) ae) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza af) af))
          (Nat.ble (Nat.succ sz) ae)))
def Qpv (ai aj af : ℕ) (d : Bool) (ae sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) (tt : ℕ) : Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (Qpw aj af d ae sz next a al pre ah tt pz0)
    (Qbh ai tt ws))
   (Nat.beq (Nat.land pz0 af) af)
def uOne (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (al : ℕ) (pre ah : List W) : Bool :=
 st (Nat.xor ai a.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (Qpv ai aj af d ae sz pz next ws a al pre ah tt)
   (QdN ls a.tt tt)
def uAux (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (al : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a ah ih pre al =>
   Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor al (wsep d a))) true
    (uOne ai aj af d ae sz ls pz next ws a al pre ah))
  rem pre al
def QfD (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun ae =>
      orB (Qcw ac ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (Qfm ai aj af true ae sz ls pz next ws ws [] 0)
               (uAux ai aj af true ae sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (Qfm ai aj af false ae sz ls pz next ws ws [] 0)
            (Nat.beq (Qau false ws) aj))
          (Nat.beq sz (Nat.succ ae)))
def QbE (step source packed n : ℕ) : Prop :=
 ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def Qb4 (s x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => Qb4 s x n ||| (x >>> (n*s))
def QcB (s x : ℕ) : ℕ → ℕ → ℕ
 | 0, n => Qb4 s x n
 | f+1, n =>
  if n ≤ 1 then Qb4 s x n else
  let h := n/2
  let a := QcB s x f h
  let b := a ||| (a >>> (h*s))
  if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def QjN (step n x : ℕ) : ℕ := QcB step x 5 n
def Qae (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => Qae d n ||| 2 ^ (n*d)
def QbM (rowStarts d x : ℕ) : ℕ := rowStarts &&& QjN 1 d x
def QbN (n d x : ℕ) : ℕ := (2^d-1) &&& QjN d n x
def Qav (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def Qbl (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && t.testBit b
def Qa2 (M t : ℕ) (ak : List ℕ) := ak.filter fun b => M.testBit b && !t.testBit b
def Qan : List W → ℕ × ℕ
 | [] => (0,0)
 | w :: ag =>
  let c := Qan ag
  (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def Qbj (dup : ℕ) (w : W) : ℕ × ℕ :=
 let u := w.s1 ^^^ (w.s1 &&& dup)
 let p := u &&& w.s0
 (p,u ^^^ p)
def Qc9 (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def Qe0 (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def Qbd (dup : ℕ) : List W → ℕ × ℕ
 | [] => (0,0)
 | w::ws =>
  let x := Qbj dup w
  let tail := Qbd dup ws
  if x.1 == 0 || x.2 == 0 then tail else Qe0 x tail
def QbD (ws : List W) := Qbd (Qan ws).2 ws
def QbS (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
 w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def Qdg (n d rowStarts : ℕ) (ws : List W) : Bool :=
 let a := QbD ws
 (QbM rowStarts d a.1 &&& QbM rowStarts d a.2 == 0) &&
 (QbN n d a.1 &&& QbN n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem Qct {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def Qbe (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def Qbu (dup : ℕ) (ws : List W) : ℕ × ℕ :=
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
def Qdw (d L H cm a3 : ℕ) (ws : List W) : Bool :=
 stP (Qbe ws) fun _ dp => stT dp fun dup =>
  stP (Qbu dup ws) fun a1 a2 => stT (Nat.land a1 a3) fun x => stT (Nat.land a2 a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)
def QaF (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (Qae d n) (Nat.pow 2 d)) 1
def Qaj (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
 List.rec (motive := fun _ => List W) []
  (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def QbB (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
      (Nat.ble B p)) ws
def QcC (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 stP (Qbe ws) fun _ dp => stT dp fun dup =>
  stP (QbB (Nat.pow 2 D) dup ws) fun a1 a2 =>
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
def Qfa (d L H cm a3 RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
 Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
  (fun _ ih vs A B C E => vAcc (vR0 d L H cm a3 RS ih vs A B C E) vs 0 0 0 0)
def QfF (fuel d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 stP (Qbe ws) fun u1 u2 =>
   vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => Qfa d L H cm a3 RS fuel vs 0 0 0 0) ws []
def Qdv (ai ac k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (Qbl ai ac (List.range 36)).length fun n =>
     stT (Qa2 ai ac (List.range 36)).length fun d =>
     stT (QaF n d) fun H => stT (Qaj n d) fun a3 =>
     stT (Nat.xor a3 H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (Qae d n) fun RS => QfF 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (QcC d L H cm a3 D ws))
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
def Qff (d L H cm a3 RS D : ℕ) (ws : List W) : Bool := covK (gPos D) (rEnd d L H cm a3 RS) ws [] 0 0

def gNx (D V : ℕ) (g : W → ℕ) (w : W) : ℕ :=
 stT (g w) fun x => vCol (Nat.land x (Nat.shiftRight w.s0 D)) (Nat.land x (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V
def Qfe (d L H cm a3 RS D : ℕ) (ws : List W) : Bool :=
 covK (gAll D) (fun _ a b => stT (ndf a b) fun U =>
  Bool.rec (motive := fun _ => Bool) false
   (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd d L H cm a3 RS) ws [] 0 0) ws [] 0 0)
   (covK (gCol D U) (rEnd d L H cm a3 RS) ws [] 0 0)) ws [] 0 0
def rrG (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (ai ac : ℕ) (ws : List W) : Bool :=
 stT (Qbl ai ac (List.range 36)).length fun n =>
 stT (Qa2 ai ac (List.range 36)).length fun d =>
 stT (QaF n d) fun H => stT (Qaj n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qae d n) fun RS =>
 Bool.rec (motive := fun _ => Bool) true (T d L H cm a3 RS D ws) (Nat.ble 1 d)

def Qdu (aj ai ac k : ℕ) (ws : List W) : Bool :=
 stT (lenW ws) fun l =>
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (Qdv ai ac k ws)
   (Bool.rec (motive := fun _ => Bool) (rrG Qfe ai ac ws) true (Nat.beq (Qau false ws) aj))
   (Nat.beq k l))
  (rrG Qff ai ac ws)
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
theorem QjV (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (a b : ℕ), covL k ws a b =
  k (Nat.lor a (Qbe ws).1) (Nat.lor b (Nat.lor (Qbe ws).2 (Nat.land a (Qbe ws).1)))
 | [], a, b => by
  show k a b = k (a ||| 0) (b ||| (0 ||| (a &&& 0)))
  simp
 | w :: ws, a, b => by
  have e : Qbe (w :: ws) = (Nat.lor w.s1 (Qbe ws).1, Nat.lor (Nat.land w.s1 (Qbe ws).1) (Qbe ws).2) := by
   have h : Qbe (w :: ws) = stP (Qbe ws) fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd) := rfl
   rw [h, Qct, Qa4, Qa4]
  show covL k ws (Nat.lor a w.s1) (Nat.lor b (Nat.land a w.s1)) = _
  rw [QjV k ws, e]
  congr 1 <;> apply Nat.eq_of_testBit_eq <;> intro i
  ·show ((a ||| w.s1) ||| (Qbe ws).1).testBit i = (a ||| (w.s1 ||| (Qbe ws).1)).testBit i
   rw [Nat.or_assoc]
  ·show ((b ||| (a &&& w.s1)) ||| ((Qbe ws).2 ||| ((a ||| w.s1) &&& (Qbe ws).1))).testBit i =
    (b ||| (((w.s1 &&& (Qbe ws).1) ||| (Qbe ws).2) ||| (a &&& (w.s1 ||| (Qbe ws).1)))).testBit i
   simp only [Nat.testBit_lor, Nat.testBit_land]
   cases a.testBit i <;> cases b.testBit i <;> cases w.s1.testBit i <;> cases (Qbe ws).1.testBit i <;>
    cases (Qbe ws).2.testBit i <;> rfl
theorem Qet (B dup : ℕ) (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (x y : ℕ), frcL B dup k ws x y =
  k (Nat.lor x (QbB B dup ws).1) (Nat.lor y (QbB B dup ws).2)
 | [], x, y => by
  show k x y = k (x ||| 0) (y ||| 0)
  simp
 | w :: ws, x, y => by
  have e : QbB B dup (w :: ws) = Bool.rec (motive := fun _ => ℕ × ℕ) ((QbB B dup ws).1, (QbB B dup ws).2)
    (Bool.rec (motive := fun _ => ℕ × ℕ) ((QbB B dup ws).1, (QbB B dup ws).2)
     (Nat.lor (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0) (QbB B dup ws).1,
      Nat.lor (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) (QbB B dup ws).2)
     (Nat.ble B (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
    (Nat.ble B (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) := by
   have h : QbB B dup (w :: ws) = stP (QbB B dup ws) fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u => stT (Nat.land u w.s0) fun p => stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q)) (Nat.ble B p) := rfl
   rw [h, Qct]
   simp only [Qa4]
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
  ·exact Qet B dup k ws x y
  ·cases Nat.ble B q
   ·exact Qet B dup k ws x y
   ·show frcL B dup k ws (Nat.lor x p) (Nat.lor y q) = k (Nat.lor x (Nat.lor p (QbB B dup ws).1)) (Nat.lor y (Nat.lor q (QbB B dup ws).2))
    rw [Qet B dup k ws]
    have o : ∀ a b c : ℕ, Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc
    rw [o, o]
def Qer (d L H cm a3 D : ℕ) (ws : List W) : Bool :=
 covL (fun _ b => stT b fun dup => frcL (Nat.pow 2 D) dup (fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) a3) fun x => stT (Nat.land (Nat.shiftRight a2 D) a3) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)) ws 0 0) ws 0 0
theorem Qe7 (d L H cm a3 D : ℕ) (ws : List W) : Qer d L H cm a3 D ws = QcC d L H cm a3 D ws := by
 have z : ∀ x : ℕ, Nat.lor 0 x = x := Nat.zero_or
 have z2 : ∀ x : ℕ, Nat.lor x 0 = x := Nat.or_zero
 have z3 : ∀ x : ℕ, Nat.land 0 x = 0 := Nat.zero_and
 unfold Qer QcC
 rw [QjV, Qct]
 simp only [Qa4, Qct, Qet, z, z2, z3]

structure KC where
 d : ℕ
 L : ℕ
 H : ℕ
 cm : ℕ
 a3 : ℕ
 RS : ℕ
 D : ℕ
def Qqr (ai ac : ℕ) : KC :=
 stT (Qbl ai ac (List.range 36)).length fun n =>
 stT (Qa2 ai ac (List.range 36)).length fun d =>
 stT (QaF n d) fun H => stT (Qaj n d) fun a3 => stT (Nat.xor a3 H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qae d n) fun RS => ⟨d, L, H, cm, a3, RS, D⟩
def Qeo (aj ai ac k : ℕ) (ws : List W) : Bool :=
 match Qqr ai ac with
 | ⟨d, L, H, cm, a3, RS, D⟩ =>
  stT (lenW ws) fun l =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (QfF 4 d L H cm a3 RS D ws) (Nat.ble 1 d))
       (Qer d L H cm a3 D ws))
      (Nat.beq k (Nat.succ l)))
     (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true (Qfe d L H cm a3 RS D ws) (Nat.ble 1 d)) true (Nat.beq (Qau false ws) aj))
     (Nat.beq k l))
    (Bool.rec (motive := fun _ => Bool) true (Qff d L H cm a3 RS D ws) (Nat.ble 1 d))
    (Nat.beq (Nat.succ k) l)
theorem Qe4 (aj ai ac k : ℕ) (ws : List W) : Qeo aj ai ac k ws = Qdu aj ai ac k ws := by
 unfold Qeo Qqr Qdu Qdv rrG
 simp only [Qa4, Qe7]
def Qep (aj ai ac k : ℕ) (ws : List W) : Bool := Qeo aj ai ac k ws
lemma QjO (c w : Bool) (h : !w = true) : !(c && w) = true := by
 cases c <;> simp_all
def QbO (ai ac aw aj af : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
  (fun _ _ ws => Qcw ac ws)
  (fun k ih =>
   Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => QbU ac aw ws)
    (fun k1 _ =>
     Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
      (fun _ _ ws => QcK ai ac aw ws)
      (fun k2 _ ls pz ws => Qep aj ai ac (k2+3) ws && QfD ai ac aj af (Nat.succ (Nat.succ k2)) ih ls pz ws)
      k1)
    k)
def rOfW (pre mid ah : List W) : List W := pre.reverse ++ (mid.reverse ++ ah)
def Qb9 (aj : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
 if chkT then (if Nat.beq (Qau false c) aj then [⟨ls, pz, c⟩] else [])
 else if chkS then (if QcD aj c then [⟨ls, pz, c⟩] else [])
 else [⟨ls, pz, c⟩]
theorem Qeh (aj : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
  Qcx aj chkT chkS next ls pz c = (Qb9 aj chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
 unfold Qcx Qb9; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (Qau false c) aj <;> cases QcD aj c <;> simp
def Qa5 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb ao : ℕ) (r ah : List W) (ap : Bool) : List St :=
  let tt := if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !Qda ls a.tt b.tt tt then [] else
  let x := if ap then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if ap then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbh ai tt ws then [] else
  let zlo := if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let aF := Nat.lor (Nat.lor ao (Qau d ah)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) ae && Nat.beq aF aj then Qb9 aj false (d && Nat.beq sz ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz ae && Nat.beq (Nat.land pza af) af && Nat.beq (Nat.lor aF sa) aj
   then Qb9 aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz ae && Nat.beq (Nat.land pzb af) af && Nat.beq (Nat.lor aF sb) aj
   then Qb9 aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pzab af) af
   then Qb9 aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pzab (nw :: a :: b :: r) else [])
def Qbn (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  List W → List W → ℕ → List St
 | [], _, _ => []
 | b :: ah, mid, ao =>
  let sb := wsep d b
  let r := rOfW pre mid ah
  Qa5 ai aj af d ae sz ls pz ws a b sa sb ao r ah false ++
  Qa5 ai aj af d ae sz ls pz ws a b sa sb ao r ah true ++
  Qbn ai aj af d ae sz ls pz ws a sa pre ah (b :: mid) (Nat.lor ao sb)
def Qa7 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ag, pre, al =>
  let sa := wsep d a
  Qbn ai aj af d ae sz ls pz ws a sa pre ag [] al ++
  Qa7 ai aj af d ae sz ls pz ws ag (a :: pre) (Nat.lor al sa)
def Qck (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) (a : W) (al : ℕ) (r ah : List W) : List St :=
  let tt := Nat.xor ai a.tt
  if !QdN ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 af) af then [] else
  if !Qbh ai tt ws then [] else
  let zlo := Nat.xor aj a.lo
  let zhi := Nat.xor aj a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let aF := Nat.lor (Nat.lor al (Qau d ah)) (if d then a.s1 else zs0)
  (if Nat.ble sz ae && Nat.beq aF aj
   then Qb9 aj (d && Nat.beq sz ae) (d && Nat.beq (Nat.succ sz) ae) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) ae && Nat.beq (Nat.land pza af) af
   then Qb9 aj (d && Nat.beq (Nat.succ sz) ae) (d && Nat.beq (Nat.succ (Nat.succ sz)) ae) tt pza (nw :: a :: r) else [])
def Qes (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: ah, pre, al =>
  Qck ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah ++
  Qes ai aj af d ae sz ls pz ws ah (a :: pre) (Nat.lor al (wsep d a))
def Qcl (ai aj af : ℕ) (nk : ℕ) (st0 : St) : List St :=
 let sz := lenW st0.ws
 let ae := Nat.succ nk
 if Nat.beq sz (Nat.succ ae) then
  if Nat.beq (Qau false st0.ws) aj then Qa7 ai aj af false ae sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  Qa7 ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  Qes ai aj af true ae sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma QcQ {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
  (if c = true then l else []).any f = (c && l.any f) := by
 cases c <;> simp
theorem QjY (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a b : W) (sa sb ao : ℕ) (pre mid ah : List W) (ap : Bool) :
  bOne ai aj af d ae sz ls pz next ws a b sa sb ao pre mid ah ap =
   (Qa5 ai aj af d ae sz ls pz ws a b sa sb ao (rOfW pre mid ah) ah ap).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold bOne QfA QfB QjZ Qa5 rOfW
 simp only [QcG, brec, QeX, QbP, Qeh]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·cases Qda ls a.tt b.tt (Nat.land a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbh ai (Nat.land a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcQ, hd, Bool.and_assoc]
 ·cases Qda ls a.tt b.tt (Nat.lor a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) af) af
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbh ai (Nat.lor a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcQ, hd, Bool.and_assoc]
theorem Qel {ls a b : ℕ} (h : QdM ls a b = false) :
  Qda ls a b (Nat.land a b) = false ∧ Qda ls a b (Nat.lor a b) = false := by
 unfold QdM at h
 simp only [brec] at h
 have bu : Nat.ble (Nat.lor a b) ls = true := by
  cases h0 : Nat.ble (Nat.lor a b) ls
  ·rw [h0] at h; exact Bool.noConfusion h
  ·rfl
 have iE : Nat.ble (Nat.land a b) ls = true :=
  Nat.ble_eq.mpr (le_trans (le_trans Nat.and_le_left Nat.left_le_or) (Nat.ble_eq.mp bu))
 rw [bu] at h
 cases h1 : Nat.beq b ls
 ·cases h2 : Nat.beq a ls
  ·rw [h1, h2] at h
   simp only [↓reduceIte, Bool.false_eq_true] at h
   unfold Qda
   rw [bu, iE, h1, h2, h]
   exact ⟨rfl, rfl⟩
  ·rw [h1, h2] at h; exact absurd h (by simp)
 ·rw [h1] at h; exact absurd h (by simp)
theorem Qj0 (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  ∀ rem mid ao,
   QdX ai aj af d ae sz ls pz next ws a sa pre rem mid ao =
    (Qbn ai aj af d ae sz ls pz ws a sa pre rem mid ao).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons b ah ih =>
  intro mid ao
  change Bool.rec (motive := fun _ => Bool)
   (QdX ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)))
   (bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdX ai aj af d ae sz ls pz next ws a sa pre ah) mid ao)
   (QdM ls a.tt b.tt) = _
  cases hp : QdM ls a.tt b.tt
  ·show QdX ai aj af d ae sz ls pz next ws a sa pre ah (b :: mid) (Nat.lor ao (wsep d b)) = _
   rw [ih]
   obtain ⟨h1, h2⟩ := Qel hp
   have k1 : Qa5 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false = [] := by
    unfold Qa5; simp only [Bool.false_eq_true, ↓reduceIte, h1, Bool.not_false]
   have k2 : Qa5 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true = [] := by
    unfold Qa5; simp only [↓reduceIte, h2, Bool.not_false]
   simp only [Qbn, k1, k2, List.nil_append]
  show bIn2 ai aj af d ae sz ls pz next ws a sa pre b ah (QdX ai aj af d ae sz ls pz next ws a sa pre ah) mid ao = _
  unfold bIn2
  rw [Qnx, Qnw, brec, brec, ih, QjY, QjY]
  simp only [Qbn, List.any_append]
  cases (Qa5 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah false).any (fun s => next s.ls s.pz s.ws) <;>
  cases (Qa5 ai aj af d ae sz ls pz ws a b sa (wsep d b) ao (rOfW pre mid ah) ah true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem QjX (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   Qfm ai aj af d ae sz ls pz next ws rem pre al =
    (Qa7 ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ag ih =>
  intro pre al
  change st (wsep d a) (fun sa =>
   Bool.rec (motive := fun _ => Bool)
    (Qfm ai aj af d ae sz ls pz next ws ag (a :: pre) (Nat.lor al sa)) true
    (QdX ai aj af d ae sz ls pz next ws a sa pre ag [] al)) = _
  rw [QcG, brec, ih, Qj0]
  simp only [Qa7, List.any_append]
  cases (Qbn ai aj af d ae sz ls pz ws a (wsep d a) pre ag [] al).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qnt (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (al : ℕ) (pre ah : List W) :
  uOne ai aj af d ae sz ls pz next ws a al pre ah =
   (Qck ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold uOne Qpv Qpw Qck
 simp only [QcG, brec, QeX, QbP, Qeh]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases QdN ls a.tt (Nat.xor ai a.tt)
 ·simp
 ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  cases Nat.beq (Nat.land (Nat.sub pz a.c) af) af
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Qbh ai (Nat.xor ai a.tt) ws
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, QcQ, hd, Bool.and_assoc]
theorem Qnu (ai aj af : ℕ) (d : Bool) (ae sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre al,
   uAux ai aj af d ae sz ls pz next ws rem pre al =
    (Qes ai aj af d ae sz ls pz ws rem pre al).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a ah ih =>
  intro pre al
  change Bool.rec (motive := fun _ => Bool)
   (uAux ai aj af d ae sz ls pz next ws ah (a :: pre) (Nat.lor al (wsep d a))) true
   (uOne ai aj af d ae sz ls pz next ws a al pre ah) = _
  rw [brec, ih, Qnt]
  simp only [Qes, List.any_append]
  cases (Qck ai aj af d ae sz ls pz ws a al (pre.reverse ++ ah) ah).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qfd (ai ac aj af : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
  QfD ai ac aj af nk next st0.ls st0.pz st0.ws =
   (Qcw ac st0.ws || (Qcl ai aj af nk st0).any (fun s => next s.ls s.pz s.ws)) := by
 unfold QfD Qcl
 simp only [QcG, QbP, brec, QjX, Qnu]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 ·simp [List.any_append]
 ·cases Nat.beq (Qau false st0.ws) aj <;> simp
theorem Qac (ai ac aw aj af k : ℕ) (L : List St)
  (h1 : L.all (fun s => !Qcw ac s.ws) = true)
  (h2 : (L.flatMap (Qcl ai aj af (k + 2))).all
   (fun s => !QbO ai ac aw aj af (k + 2) s.ls s.pz s.ws) = true) :
  L.all (fun s => !QbO ai ac aw aj af (k + 3) s.ls s.pz s.ws) = true := by
 rw [List.all_eq_true]; intro s hs
 change !(Qep aj ai ac (k+3) s.ws && QfD ai ac aj af (k + 2) (QbO ai ac aw aj af (k + 2)) s.ls s.pz s.ws) = true
 apply QjO
 rw [Qfd]
 have iF : Qcw ac s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
 rw [iF, Bool.false_or, Bool.not_eq_true']
 cases h : (Qcl ai aj af (k + 2) s).any (fun c => QbO ai ac aw aj af (k + 2) c.ls c.pz c.ws)
 ·rfl
 ·exfalso
  obtain ⟨c, hc, cA⟩ := List.any_eq_true.mp h
  have hm : c ∈ L.flatMap (Qcl ai aj af (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
  have := List.all_eq_true.mp h2 c hm
  simp [cA] at this
def sumC (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def Qbk (aj af aq k : ℕ) (l : List W) : Bool :=
 !l.isEmpty && Nat.ble l.length (k + 1) &&
 Nat.beq (Nat.land (Nat.sub aq (sumC l)) af) af &&
 Nat.beq (Qau (!Nat.beq l.length (k + 1)) l) aj &&
 (if Nat.beq l.length k then QcD aj l else true)
end FastEval
section Soundness
def QdT (x L : ℕ) (P : ℕ → Prop) : Prop :=
 x < 64 ^ L ∧ ∀ l < L, Qaf x l ≤ 1 ∧ (Qaf x l = 1 → P l)
structure WWF (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
 sub : w.tt &&& M = w.tt
 hlo : w.lo = loOf ad w.tt
 hhi : w.hi = hiOf ad w.tt
 hs1 : w.s1 = w.lo ^^^ w.hi
 hs0 : w.s0 = w.lo &&& w.s1
 ha : QdT w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
 hb : QdT w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
 hc : w.c = w.a ||| w.b
lemma QaU {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) :
  QdT w.c lanes.length (fun l => Qag (lanes.getD l (0, 0)).1 w.tt = true) := by
 refine ⟨hw.hc ▸ Qba hw.ha.1 hw.hb.1, fun l hl => ?_⟩
 rw [hw.hc, QbX]
 have ⟨ha1, haP⟩ := hw.ha.2 l hl
 have ⟨hb1, hbP⟩ := hw.hb.2 l hl
 obtain ⟨h1, h2⟩ := Qey ha1 hb1
 refine ⟨h1, fun he => (QaJ _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 ·exact Or.inl (haP ha)
 ·exact Or.inr (hbP hb)
lemma QaC {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s0.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 && !w.tt.testBit ad[r].2) else false := by
 rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qar, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma QbG {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  (w.hi &&& w.s1).testBit r = if h : r < ad.length then (!w.tt.testBit ad[r].1 && w.tt.testBit ad[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qar, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma QaM {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M ad lanes w) (r : ℕ) :
  w.s1.testBit r = if h : r < ad.length then (w.tt.testBit ad[r].1 != w.tt.testBit ad[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, Qar, Qat]
 split_ifs with hr
 ·cases w.tt.testBit ad[r].1 <;> cases w.tt.testBit ad[r].2 <;> rfl
 ·rfl
lemma Qpt {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [ha.hlo, hb.hlo, QmW]
 ·rw [ha.hhi, hb.hhi, Qm0]
 ·refine ⟨Qba ha.ha.1 hb.ha.1, fun l hl => ?_⟩
  rw [QbX]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := Qey u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax]
  rcases h2 he with h | h
  ·rw [uP h, Nat.zero_and]
  ·rw [vP h, Nat.and_zero]
 ·refine ⟨QaY ha.hb.1, fun l hl => ?_⟩
  rw [Qa9]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := QdV u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma Qqx {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [QaK, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, Qpp]
 ·rw [ha.hhi, hb.hhi, Qpq]
 ·refine ⟨QaY ha.ha.1, fun l hl => ?_⟩
  rw [Qa9]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := QdV u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaK, uP (h2 he).1, vP (h2 he).2]; rfl
 ·refine ⟨Qba ha.hb.1 hb.hb.1, fun l hl => ?_⟩
  rw [QbX]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := Qey u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaK]
  rcases h2 he with h | h
  ·rw [uP h, Nat.or_comm, Qa8 (by rw [Nat.and_assoc, Nat.and_self])]
  ·rw [vP h, Qa8 (by rw [Nat.and_assoc, Nat.and_self])]
lemma Qps {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
  (gK : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
  (cb : ∀ p ∈ lanes, p.1 &&& M = p.1)
  (ha : WWF M ad lanes a) :
  let aj := 2 ^ ad.length - 1
  let lo := aj ^^^ a.lo
  let hi := aj ^^^ a.hi
  WWF M ad lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·apply Nat.eq_of_testBit_eq; intro r
  have a6 := congrArg (fun n => n.testBit r) ha.sub
  simp only [Nat.testBit_land, Nat.testBit_xor] at a6 ⊢
  revert a6; cases M.testBit r <;> cases a.tt.testBit r <;> simp
 ·rw [ha.hlo, QmV (fun pq h => (gK pq h).1)]
 ·rw [ha.hhi, QmZ (fun pq h => (gK pq h).2)]
 ·rw [ha.hs1]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_xor]
  cases (2 ^ ad.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 ·rw [ha.hs1, ha.hlo, ha.hhi]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qar, Qat]
  by_cases hr : r < ad.length
  ·simp only [hr, ↓reduceDIte, decide_true]
   cases a.tt.testBit ad[r].1 <;> cases a.tt.testBit ad[r].2 <;> rfl
  ·simp [hr]
 ·refine ⟨ha.hb.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.hb.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [QbI (cb _ hmem), hP he, Nat.xor_self]
 ·refine ⟨ha.ha.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.ha.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [QbI (cb _ hmem), hP he, Nat.xor_zero]
 ·rw [ha.hc, Nat.or_comm]
lemma Qc4 {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M ad lanes a) (hb : WWF M ad lanes b) (ap : Bool) :
  ∀ l < lanes.length,
   let za := if ap then a.a &&& b.a else a.a ||| b.a
   let zb := if ap then a.b ||| b.b else a.b &&& b.b
   let zc := za ||| zb
   Qaf (a.c &&& b.c) l ≤ Qaf zc l := by
 intro l hl
 have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
 have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
 rw [ha.hc, hb.hc]
 cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa9, QbX]
 ·exact Qds h1 h2 h3 h4
 ·exact QdU h1 h2 h3 h4
lemma Qm4 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qfb (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
  (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 revert hd; simp only [Nat.testBit_xor, hp, hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma QcF (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = true ∧ z.testBit q = false) :
  (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma QeT (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = false ∧ z.testBit q = true) :
  (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qbr {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {ws : List W} (bv : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) :
  Qau true ws = 2 ^ ad.length - 1 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbQ, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 ≠ ac.testBit ad[r].2 := by simp [cT.2.1, cT.2.2.2]
  obtain ⟨t, ht, hd⟩ := QcL (fun w => w.testBit ad[r].1 ≠ w.testBit ad[r].2)
   iG (Qm4 M ad[r].1 ad[r].2) (Qfb M ad[r].1 ad[r].2 cT.1 cT.2.2.1) h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s1.testBit r = true
  rw [QaM (bv w hw)]; simp [hr, hd]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep true w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s1.testBit r = true at d0
   rw [QaM (bv w hw)] at d0; simp [hr] at d0
lemma Qbs {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bv : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bu : zs.length ≤ k) (hc : ws.length = k + 1) :
  Qau false ws = 2 ^ ad.length - 1 := by
 have cd := QaB h
 rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
 have bJ : zs.length = k := by omega
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbQ, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have cT := hp _ (List.getElem_mem hr)
  have iG : ac.testBit ad[r].1 = true ∧ ac.testBit ad[r].2 = false := ⟨cT.2.1, cT.2.2.2⟩
  obtain ⟨t, ht, hd⟩ := Qbz (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
   iG (QcF M ad[r].1 ad[r].2) h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s0.testBit r = true
  rw [QaC (bv w hw)]; simp [hr, hd.1, hd.2]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep false w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp h1
   change w.s0.testBit r = true at d0
   rw [QaC (bv w hw)] at d0; simp [hr] at d0
theorem QbC {M ac : ℕ} {ad : List (ℕ × ℕ)}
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
  intro s bw hc
  rcases bw with ⟨s', ⟨A, ag, bB, aU, hs, rfl⟩, bC⟩
  have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have fG := QaB bC; rw [Finset.card_insert_of_notMem bN] at fG
  rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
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
    obtain ⟨w, hw, hd⟩ := Qbz (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
     ⟨cT.2.1, cT.2.2.2⟩ (QcF M ad[r].1 ad[r].2) bC bq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    ·rcases QcF M ad[r].1 ad[r].2 a b w hz hd with h1 | h2
     ·exact Or.inl ⟨a, bP ▸ by simp, h1⟩
     ·exact Or.inl ⟨b, bP ▸ by simp, h2⟩
    ·exact Or.inl ⟨w, bP ▸ by simp [hw'], hd⟩
   ·push Not at cU; obtain ⟨bf, ce⟩ := cU
    have dl : s.card = ag.card + 2 := by
     rw [bP, Finset.card_insert_of_notMem (by simp [aT, bf]), Finset.card_insert_of_notMem ce]
    have bq : (insert z ag).card = zs.length := by
     rw [Finset.card_insert_of_notMem bN]; simp only [List.length_cons] at hc; omega
    obtain ⟨R', S', iH, iI, br, bK⟩ := ih (insert z ag) bC bq
    have gL : R'.erase z ⊆ ag := fun u hu =>
     (Finset.mem_insert.mp (iH (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have gM : S'.erase z ⊆ ag := fun u hu =>
     (Finset.mem_insert.mp (iI (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    by_cases hzR : z ∈ R'
    ·have iJ : z ∉ S' := Finset.disjoint_left.mp br hzR
     have b3 : S' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iI hu)).resolve_left (fun he => iJ (he ▸ hu))
     refine ⟨insert a (insert b (R'.erase z)), S',
      bP ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b gL),
      b3.trans (fun u hu => bP ▸ by simp [hu]), ?_, fun r hr => ?_⟩
     ·rw [Finset.disjoint_left]; intro u hu iK
      rcases Finset.mem_insert.mp hu with rfl | hu1
      ·exact bf (b3 iK)
      ·rcases Finset.mem_insert.mp hu1 with rfl | hu2
       ·exact ce (b3 iK)
       ·exact Finset.disjoint_left.mp br (Finset.mem_erase.mp hu2).2 iK
     ·rcases bK r hr with ⟨w, hw, dt⟩ | ⟨w, hw, io⟩
      ·by_cases hwz : w = z
       ·subst hwz
        rcases QcF M ad[r].1 ad[r].2 a b w hz dt with h1 | h2
        ·exact Or.inl ⟨a, by simp, h1⟩
        ·exact Or.inl ⟨b, by simp, h2⟩
       ·exact Or.inl ⟨w, by simp [hwz, hw], dt⟩
      ·exact Or.inr ⟨w, hw, io⟩
    ·by_cases iJ : z ∈ S'
     ·have b4 : R' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iH hu)).resolve_left (fun he => hzR (he ▸ hu))
      refine ⟨R', insert a (insert b (S'.erase z)),
       b4.trans (fun u hu => bP ▸ by simp [hu]),
       bP ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b gM), ?_, fun r hr => ?_⟩
      ·rw [Finset.disjoint_right]; intro u hu iL
       rcases Finset.mem_insert.mp hu with rfl | hu1
       ·exact bf (b4 iL)
       ·rcases Finset.mem_insert.mp hu1 with rfl | hu2
        ·exact ce (b4 iL)
        ·exact Finset.disjoint_right.mp br (Finset.mem_erase.mp hu2).2 iL
      ·rcases bK r hr with ⟨w, hw, dt⟩ | ⟨w, hw, io⟩
       ·exact Or.inl ⟨w, hw, dt⟩
       ·by_cases hwz : w = z
        ·subst hwz
         rcases QeT M ad[r].1 ad[r].2 a b w hz io with h1 | h2
         ·exact Or.inr ⟨a, by simp, h1⟩
         ·exact Or.inr ⟨b, by simp, h2⟩
        ·exact Or.inr ⟨w, by simp [hwz, hw], io⟩
     ·have b4 : R' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iH hu)).resolve_left (fun he => hzR (he ▸ hu))
      have b3 : S' ⊆ ag := fun u hu => (Finset.mem_insert.mp (iI hu)).resolve_left (fun he => iJ (he ▸ hu))
      exact ⟨R', S', b4.trans (fun u hu => bP ▸ by simp [hu]), b3.trans (fun u hu => bP ▸ by simp [hu]), br, bK⟩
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
   obtain ⟨w, hw, hd⟩ := Qbz (fun w => w.testBit ad[r].1 = true ∧ w.testBit ad[r].2 = false)
    ⟨cT.2.1, cT.2.2.2⟩ (QcF M ad[r].1 ad[r].2) bC bq
   rcases Finset.mem_insert.mp hw with rfl | hw'
   ·right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
    rw [bJ, Nat.testBit_xor, Nat.testBit_xor, cT.1, cT.2.2.1] at hd
    cases ha1 : a.testBit ad[r].1 <;> cases ha2 : a.testBit ad[r].2 <;> simp_all
   ·exact Or.inl ⟨w, hw', hd⟩
lemma Qcz {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (ag : List W) (bv : ∀ w ∈ ag, WWF M ad lanes w)
  (R S : Finset ℕ) (r0 sA : ℕ)
  (hR : R ⊆ (ag.map W.tt).toFinset) (hS : S ⊆ (ag.map W.tt).toFinset)
  (bK : ∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
   (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
   (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true))
  (hhi : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (Qau true ag)) (2 ^ ad.length - 1) = true := by
 rw [Nat.beq_eq, QaT, QaT]
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Nat.testBit_lor, QbQ, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < ad.length
 ·simp only [hr, decide_true, Bool.or_eq_true]
  rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
  ·exact Or.inl (Or.inl h1)
  ·exact Or.inl (Or.inr h2)
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaM (bv w hw)]; simp [hr, hu1, hu2]
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaM (bv w hw)]; simp [hr, hu1, hu2]
 ·simp only [hr, decide_false]
  have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
  have h3 : ag.any (fun w => (wsep true w).testBit r) = false := by
   cases hq : ag.any (fun w => (wsep true w).testBit r)
   ·rfl
   ·exfalso; obtain ⟨w, hw, d0⟩ := List.any_eq_true.mp hq
    change w.s1.testBit r = true at d0
    rw [QaM (bv w hw)] at d0; simp [hr] at d0
  simp [h1, h2, h3]
lemma QcR {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
  ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
  ∀ (R S : Finset ℕ) (r0 sA : ℕ),
   R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
   (∀ r (hr : r < ad.length), r0.testBit r = true ∨ sA.testBit r = true ∨
    (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
    (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true)) →
   (∀ r, ad.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
   QbT (2 ^ ad.length - 1) ws r0 sA = true := by
 intro ws; induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ bK hhi
  have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
  have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1) = true
  rw [Nat.beq_eq, QaT]; apply Nat.eq_of_testBit_eq; intro r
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
  intro aR bv R S r0 sA hR hS br bK hhi
  have cV : w.tt ∉ ag.map W.tt ∧ (ag.map W.tt).Nodup := List.nodup_cons.mp aR
  have bs := bv w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bv x (List.mem_cons_of_mem _ hx)
  change (stT (Nat.land w.hi w.s1) (fun wA => stT (Qau true ag) (fun suf =>
   fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (orB
     (Bool.rec false (QbT (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Bool.rec false (QbT (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1))))
     (Bool.rec false (QbT (2 ^ ad.length - 1) ag r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ ad.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (QbT (2 ^ ad.length - 1) ag r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ ad.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2 ^ ad.length - 1))))) r0 sA = true
  simp only [Qa4, QcG, brec]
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
    rw [QaT, Nat.testBit_lor, QaC bs]; simp [h1, h2, hlt]
   have c0 : ∀ r, ad.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < ad.length := by omega
    rw [QaT, Nat.testBit_lor, Qbb, QbG bs]; simp [h1, h2, hlt]
   have dF : w.tt ∉ S → ∀ r (hr : r < ad.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
     (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro fH r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; rw [QaT, Nat.testBit_lor, h1]; rfl
    ·right; left; exact h2
    ·by_cases huw : u = w.tt
     ·subst huw; left; rw [QaT, Nat.testBit_lor, QaC bs]; simp [hr, hu1, hu2]
     ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    ·right; right; right; exact ⟨u, hu, hu1, hu2⟩
   have dG : w.tt ∉ R → ∀ r (hr : r < ad.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
     (∃ u ∈ R, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
     (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
    intro ip r hr
    rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; exact h1
    ·right; left; rw [QaT, Nat.testBit_lor, h2]; rfl
    ·right; right; left; exact ⟨u, hu, hu1, hu2⟩
    ·by_cases huw : u = w.tt
     ·subst huw; right; left; rw [QaT, Nat.testBit_lor, Qbb, QbG bs]; simp [hr, hu1, hu2]
     ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
   by_cases eB : Nat.beq (Nat.lor r0 w.s0) r0 = true
   ·simp only [eB, ↓reduceIte]
    have gN : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp eB
    have cB : ∀ r (hr : r < ad.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
      (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
      (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
     intro r hr
     rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
     ·left; exact h1
     ·right; left; rw [QaT, Nat.testBit_lor, h2]; rfl
     ·by_cases huw : u = w.tt
      ·subst huw; left; rw [← gN, QaT, Nat.testBit_lor, QaC bs]; simp [hr, hu1, hu2]
      ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     ·by_cases huw : u = w.tt
      ·subst huw; right; left; rw [QaT, Nat.testBit_lor, Qbb, QbG bs]; simp [hr, hu1, hu2]
      ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    have cW := Qcz ag aG (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
     (aA R hR) (aA S hS) cB c0
    simp only [cW, ↓reduceIte]
    exact ih cV.2 aG (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
     (aA R hR) (aA S hS) (br.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) cB c0
   ·simp only [eB, Bool.false_eq_true, ↓reduceIte]
    by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
    ·simp only [hs1, ↓reduceIte]
     have gO : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
     have cB : ∀ r (hr : r < ad.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
       (∃ u ∈ R.erase w.tt, u.testBit ad[r].1 = true ∧ u.testBit ad[r].2 = false) ∨
       (∃ u ∈ S.erase w.tt, u.testBit ad[r].1 = false ∧ u.testBit ad[r].2 = true) := by
      intro r hr
      rcases bK r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
      ·left; rw [QaT, Nat.testBit_lor, h1]; rfl
      ·right; left; exact h2
      ·by_cases huw : u = w.tt
       ·subst huw; left; rw [QaT, Nat.testBit_lor, QaC bs]; simp [hr, hu1, hu2]
       ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      ·by_cases huw : u = w.tt
       ·subst huw; right; left; rw [← gO, QaT, Nat.testBit_lor, Qbb, QbG bs]; simp [hr, hu1, hu2]
       ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     have cW := Qcz ag aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) cB cz
     simp only [cW, ↓reduceIte]
     exact ih cV.2 aG (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (aA R hR) (aA S hS) (br.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) cB cz
    ·simp only [hs1, Bool.false_eq_true, ↓reduceIte, QbP, Bool.or_eq_true]
     by_cases fH : w.tt ∈ S
     ·right
      have ip : w.tt ∉ R := Finset.disjoint_right.mp br fH
      have b4 : R ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => ip (he ▸ hu)))
      have cW := Qcz ag aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) b4 (aA S hS) (dG ip) c0
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       b4 (aA S hS) (br.mono_right (Finset.erase_subset _ _)) (dG ip) c0
     ·left
      have b3 : S ⊆ (ag.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => fH (he ▸ hu)))
      have cW := Qcz ag aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA (aA R hR) b3 (dF fH) cz
      simp only [cW, ↓reduceIte]
      exact ih cV.2 aG (R.erase w.tt) S (Nat.lor r0 w.s0) sA
       (aA R hR) b3 (br.mono_left (Finset.erase_subset _ _)) (dF fH) cz
lemma Qcs {M ac : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (aR : (ws.map W.tt).Nodup)
  (bv : ∀ w ∈ ws, WWF M ad lanes w)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset)
  (bu : zs.length ≤ k) (hc : ws.length = k) :
  QcD (2 ^ ad.length - 1) ws = true := by
 unfold QcD; rw [brec]
 by_cases h0 : Nat.beq (Qau false ws) (2 ^ ad.length - 1) = true
 ·simp only [h0, ↓reduceIte]
 ·simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have cd := QaB h
  rw [List.toFinset_card_of_nodup aR, List.length_map, hc] at cd
  by_cases htight : zs.length + 1 = k
  ·exfalso
   have dH := Qbs hp aR bv h (Nat.le_refl _) (by omega)
   simp [dH] at h0
  ·have bJ : zs.length = k := by omega
   obtain ⟨R, S, hR, hS, br, bK⟩ :=
    QbC hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup aR, List.length_map, hc, bJ])
   exact QcR ws aR bv R S 0 0 hR hS br
    (fun r hr => Or.inr (Or.inr (bK r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma Qcp {M ac : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup)
  (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bu : zs.length ≤ 1) :
  QbU ac (M ^^^ ac) ws = true := by
 cases zs with
 | nil =>
  obtain ⟨a, rfl, ha⟩ := Qbf aR h
  simp [QbU, QbP, ha]
 | cons z zs =>
  have cC : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at bu; omega)
  subst cC
  rcases h with ⟨s', ⟨A, ag, bB, aU, hs, rfl⟩, bC⟩
  change insert z ag = {ac} at bC
  have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have jt : ag = ∅ := by
   have hc := congrArg Finset.card bC
   rw [Finset.card_insert_of_notMem bN, Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst jt
  have hzg : z = ac := Finset.singleton_injective (by simpa using bC)
  subst hzg
  rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have bP : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
   have aI : ws.length = 2 := by
    rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, bP, Finset.card_pair aT]
   match ws, aI, bP with
   | [x, y], _, bP =>
    have dI : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using bP
    have gz : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
     have hx : x.tt ∈ ({a, b} : Finset ℕ) := dI ▸ by simp
     have hy : y.tt ∈ ({a, b} : Finset ℕ) := dI ▸ by simp
     simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
     have bD : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp aR).1
     rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
      first | exact absurd (h1.trans h2.symm) bD | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases gz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    ·rcases hz.1 with he | he <;> simp [QbU, QbP, h1, h2, ← he]
    ·rcases hz.1 with he | he
     ·simp only [QbU, QbP, Bool.or_eq_true, Nat.beq_eq, Qbb]; left; rw [h1, h2, Nat.and_comm, ← he]
     ·simp only [QbU, QbP, Bool.or_eq_true, Nat.beq_eq, QaT]; right; rw [h1, h2, Nat.or_comm, ← he]
  ·have bP : (ws.map W.tt).toFinset = {a} := by simpa using hs
   obtain ⟨x, rfl, hx⟩ := Qbf aR bP
   simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
   have hae : a = M ^^^ z := by
    have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
   simp [QbU, QbP, hx, hae]
lemma Qdn {M ac : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (a6 : ∀ w ∈ ws, w.tt &&& M = w.tt) (dj : ac ≠ 0) (dk : ac ≠ M)
    (h : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bu : zs.length ≤ 2) :
    QcK M ac (M ^^^ ac) ws = true := by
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
  · have eB := Qcp aR h h1
    cases ws with
    | nil => simp [QbU] at eB
    | cons a t =>
      cases t with
      | nil => simpa [QcK, QbU] using eB
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [QbU, QbP, Bool.or_eq_true, Nat.beq_eq] at eB
          simp only [QcK, QcG, QbP, Bool.or_eq_true, Nat.beq_eq]
          rcases eB with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [QbU] at eB
  · have eY : zs.length = 2 := by omega
    have cD := QaB h
    rw [List.toFinset_card_of_nodup aR, List.length_map, eY] at cD
    match zs, eY with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, a7, cI, gP, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, c7, gQ, hs1, rfl⟩, bC⟩⟩
      change insert z2 rest2 = {ac} at bC
      have iM : z2 ∉ rest2 := fun hm => gQ (hs1 ▸ Finset.mem_union_right _ hm)
      have iN : rest2 = ∅ := by
        have hc := congrArg Finset.card bC
        rw [Finset.card_insert_of_notMem iM, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst iN
      have hz2g : z2 = ac := Finset.singleton_injective (by simpa using bC)
      subst z2
      have bd : insert z1 a7 = A2 := by simpa using hs1
      have eC : z1 ∉ a7 := fun hm => gP (hs0 ▸ Finset.mem_union_right _ hm)
      have fI : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases cI with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, cD, fI with
      | [x], _, _ =>
        have eD : ({x.tt} : Finset ℕ) = A1 ∪ a7 := by simpa using hs0
        rcases cI with ⟨a, b, aT, rfl, bR⟩ | ⟨a, rfl, bR⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact aT (ha.trans hb.symm)
        · have iO : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := eD ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have aB : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp bR).1
          have eE : a7 ⊆ {a} := by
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
            have ew := bj a (iO ▸ a6 x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ct
            rcases cf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ct.1 with h | h
              · exact dj (h.trans (aB ▸ ew.1))
              · exact dk (h.trans (aB ▸ ew.2))
            · rcases ct.1 with h | h
              · exact dj (h.trans (Nat.and_comm _ _ ▸ aB ▸ ew.1))
              · exact dk (h.trans (Nat.or_comm _ _ ▸ aB ▸ ew.2))
          · have cg : z1 = u := Finset.mem_singleton.mp (bd ▸ Finset.mem_insert_self z1 a7)
            have bS : ac = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp ct).1
              rwa [← cg] at this
            have hxt : x.tt = ac := by rw [bS, aB, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, iO]
            simp [QcK, QbP, hxt]
      | [x, y], _, _ =>
        have ju : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp aR).1
        have gR : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ a7 := by simpa using hs0
        simp only [QcK, QcG, QbP, Bool.or_eq_true, Nat.beq_eq, Qbb, QaT, Qec]
        have bk : ∀ u, u ∈ A1 ∪ a7 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← gR] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases cI with ⟨a, b, aT, rfl, bR⟩ | ⟨a, rfl, bR⟩
        · have fJ : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := bk a (Finset.mem_union_left _ (by simp))
            have hb := bk b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl aT | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have dJ : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at bR
            rcases fJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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
              · have hv : v ∈ a7 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left d3.symm
                exact ⟨v, bk v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ a7 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left d3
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
          · have cg : z1 = u := Finset.mem_singleton.mp (bd ▸ Finset.mem_insert_self z1 a7)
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
              · have hv : v ∈ a7 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left d3.symm
                exact ⟨v, bk v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ a7 := (Finset.mem_insert.mp (bd.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left d3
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
              have ew := bj x.tt (a6 x (by simp))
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
              have ew := bj y.tt (a6 y (by simp))
              rcases fa with h | h
              · exact dj (h.trans (aB ▸ ew.1))
              · exact dk (h.trans (aB ▸ ew.2))
          · have cg : z1 = u := Finset.mem_singleton.mp (bd ▸ Finset.mem_insert_self z1 a7)
            have bS : ac = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp ct).1
              rwa [← cg] at h1
            have jv : a = ac := by rw [bS, aB, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases fb with rfl | rfl
            · left; exact jv
            · right; left; exact jv
      | [x, y, w], _, _ =>
        have fK : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp aR
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have gS : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ a7 := by simpa using hs0
        have dK : (A1 ∪ a7).card = 3 := by
          rw [← gS, Finset.card_insert_of_notMem (by simp [fK.1, fK.2.1]),
              Finset.card_insert_of_notMem (by simp [fK.2.2]), Finset.card_singleton]
        rcases cI with ⟨a, b, aT, rfl, bR⟩ | ⟨a, rfl, _⟩
        · rcases c7 with ⟨u, v, d3, rfl, ct⟩ | ⟨u, rfl, _⟩
          · have dL : a7.card = 1 := by
              have iP : (insert z1 a7).card = 2 := by rw [bd, Finset.card_pair d3]
              rw [Finset.card_insert_of_notMem eC] at iP; omega
            obtain ⟨c, gT⟩ := Finset.card_eq_one.mp dL
            subst gT
            have cf : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := bd ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := bd ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl d3 | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have fL : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [gS]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have gU : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at dK; have := Finset.card_insert_le a {b}; simp at this; omega
            have gV : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at dK; have := Finset.card_insert_le a {b}; simp at this; omega
            have fM : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := fL ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := fL ▸ by simp
              have fc : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := fL ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb fc
              rcases fc with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl aT
                | exact absurd rfl gU
                | exact absurd rfl gV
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
            simp only [QcK, QcG, QbP, Bool.or_eq_true, Nat.beq_eq, Qbb, QaT]
            have iq : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases fM with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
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
            have ir : (insert z1 a7).card = 1 := by rw [bd, Finset.card_singleton]
            rw [Finset.card_insert_of_notMem eC] at ir
            have jt : a7.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) a7
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have dL : a7.card ≤ 1 := by
            rcases c7 with ⟨u, v, d3, rfl, _⟩ | ⟨u, rfl, _⟩
            · have iP : (insert z1 a7).card = 2 := by rw [bd, Finset.card_pair d3]
              rw [Finset.card_insert_of_notMem eC] at iP; omega
            · have ir : (insert z1 a7).card = 1 := by rw [bd, Finset.card_singleton]
              rw [Finset.card_insert_of_notMem eC] at ir; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) a7; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def Qal (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => Qaf w.c l).sum
lemma QcU {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (aR : (ws.map W.tt).Nodup) (bv : ∀ w ∈ ws, WWF M ad lanes w)
  {l : ℕ} (hl : l < lanes.length) :
  Qal ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => Qag (lanes.getD l (0, 0)).1 t = true)).card := by
 induction ws with
 | nil => simp [Qal]
 | cons w ag ih =>
  have cV := List.nodup_cons.mp aR
  have bs := bv w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bv x (List.mem_cons_of_mem _ hx)
  have iht := ih cV.2 aG
  have ⟨ir, hcP⟩ := (QaU bs).2 l hl
  simp only [Qal, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
  have hnm : w.tt ∉ (ag.map W.tt).toFinset.filter (fun t => Qag (lanes.getD l (0, 0)).1 t = true) :=
   fun hm => cV.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf : Qag (lanes.getD l (0, 0)).1 w.tt = true
  ·simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold Qal at iht; omega
  ·have hc0 : Qaf w.c l = 0 := by
    by_contra bD; exact hf (hcP (by omega))
   simp only [hf, hc0, Nat.zero_add]; exact iht
def QbZ (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
 pz < 64 ^ lanes.length ∧
 ∀ l < lanes.length,
  let M_l := (lanes.getD l (0, 0)).1
  let lb_l := (lanes.getD l (0, 0)).2
  Qaf pz l ≤ 62 ∧
  ∃ u : ℕ, ∃ av : Finset ℕ,
   Qa0 (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
   (∀ w ∈ ws, Qaw M_l av (w.tt &&& M_l)) ∧
   Qaf pz l + lb_l + Qal ws l = 32 + u + k
lemma QbR {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbY (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
  {k pz : ℕ} {zs : List ℕ} {ws : List W}
  (aR : (ws.map W.tt).Nodup) (bv : ∀ w ∈ ws, WWF M ad lanes w)
  (ax : QbZ avM_fn lanes k pz ws)
  (bw : Qam (bopM M) (uopM M) ac zs (ws.map W.tt).toFinset) (bu : zs.length ≤ k) :
  pz &&& Qao lanes.length = Qao lanes.length := by
 rw [QaV lanes.length pz ax.1]
 intro l hl
 have hmem : lanes.getD l (0, 0) ∈ lanes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
 obtain ⟨fN, gW, gX, hlb1, iQ⟩ := bL _ hmem
 obtain ⟨_, u, av, bz, ay, aZ⟩ := ax.2 l hl
 have fO : ∀ t ∈ (ws.map W.tt).toFinset, Qaw (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
  intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact ay w hw
 obtain ⟨m, jw, iR⟩ := QbL fN gW gX zs (ws.map W.tt).toFinset av bw fO
 have cO := QcW bz iR
 have iS : (lanes.getD l (0, 0)).2 ≤ u + m := by
  by_contra hlt
  exact iQ (Qdi cO (by omega))
 have bO := QcU aR bv hl
 omega
lemma Qc0 {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
      (c ∈ Qa5 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qau d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah false ∨
       c ∈ Qa5 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor a5 (Qau d l1)) (rOfW pre (l1.reverse ++ acc) ah) ah true) →
      c ∈ Qbn ai aj af d ae sz ls pz ws a (wsep d a) pre (l1 ++ (b :: ah)) acc a5 := by
  intro l1; induction l1 with
  | nil =>
    intro acc a5 ah c hc
    simp only [List.nil_append, Qbn, List.mem_append, List.reverse_nil, Qcf, QaT, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc a5 ah c hc
    simp only [List.cons_append, Qbn, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
    simpa [List.reverse_cons, List.append_assoc, Qa6, QaT, Nat.or_assoc] using hc
lemma QcZ {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (a5 : ℕ) (l1 ah : List W) (c : St),
      (c ∈ Qa5 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah false ∨
       c ∈ Qa5 ai aj af d ae sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor a5 (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse ah) ah true) →
      c ∈ Qa7 ai aj af d ae sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) acc a5 := by
  intro l0; induction l0 with
  | nil =>
    intro acc a5 l1 ah c hc
    simp only [List.nil_append, Qa7, List.mem_append, List.reverse_nil, Qcf, QaT, Nat.or_zero] at hc ⊢
    left; exact Qc0 l1 [] a5 ah c (by simpa using hc)
  | cons y ys ih =>
    intro acc a5 l1 ah c hc
    simp only [List.cons_append, Qa7, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor a5 (wsep d y)) l1 ah c
    simpa [List.reverse_cons, List.append_assoc, Qa6, QaT, Nat.or_assoc] using hc
lemma Qem {ai aj af : ℕ} {d : Bool} {ae sz ls pz : ℕ} {ws : List W} {a : W} :
  ∀ (l0 acc : List W) (a5 : ℕ) (ah : List W) (c : St),
   c ∈ Qck ai aj af d ae sz ls pz ws a (Nat.lor a5 (Qau d l0)) ((l0.reverse ++ acc).reverse ++ ah) ah →
   c ∈ Qes ai aj af d ae sz ls pz ws (l0 ++ (a :: ah)) acc a5 := by
 intro l0; induction l0 with
 | nil =>
  intro acc a5 ah c hc
  simp only [List.nil_append, Qes, List.mem_append, List.reverse_nil, Qcf, QaT, Nat.or_zero] at hc ⊢
  left; exact hc
 | cons y ys ih =>
  intro acc a5 ah c hc
  simp only [List.cons_append, Qes, List.mem_append]; right
  apply ih (y :: acc) (Nat.lor a5 (wsep d y)) ah c
  simpa [List.reverse_cons, List.append_assoc, Qa6, QaT, Nat.or_assoc] using hc
lemma QcT {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : Qal l1 l = Qal l2 l :=
 (hp.map _).sum_eq
lemma QcO {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {k pz : ℕ} {ws r : List W} {a b nw : W} (ap : Bool)
  (a8 : WWF M ad lanes a) (bg : WWF M ad lanes b)
  (bT : nw.tt = if ap then a.tt ||| b.tt else a.tt &&& b.tt)
  (cE : nw.c = (if ap then a.a &&& b.a else a.a ||| b.a) ||| (if ap then a.b ||| b.b else a.b &&& b.b))
  (fP : nw.tt ∈ bopM M a.tt b.tt)
  (a9 : ws.Perm (a :: b :: r))
  (ax : QbZ avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qaf pz l)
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
  QbZ avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qaf pz0 l ≤ 62 ∧
   Qaf pz0 l + Qaf nw.c l = Qaf pz l + Qaf (a.c &&& b.c) l) := by
 have au := QaU a8
 have aH := QaU bg
 have eF : a.c &&& b.c < 64 ^ lanes.length := QaY au.1
 have fQ : nw.c < 64 ^ lanes.length := by
  rw [cE]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
  ·exact Qba (Qba a8.ha.1 bg.ha.1) (QaY a8.hb.1)
  ·exact Qba (QaY a8.ha.1) (Qba a8.hb.1 bg.hb.1)
 have dm : ∀ l < lanes.length, Qaf nw.c l ≤ 1 := by
  intro l hl; rw [cE]
  have h1 := (a8.ha.2 l hl).1; have h2 := (a8.hb.2 l hl).1
  have h3 := (bg.ha.2 l hl).1; have h4 := (bg.hb.2 l hl).1
  cases ap <;> simp only [↓reduceIte, Bool.false_eq_true, Qa9, QbX]
  ·exact Qez h1 h2 h3 h4
  ·exact QeU h1 h2 h3 h4
 have dM : ∀ l < lanes.length, Qaf (a.c &&& b.c) l ≤ 1 := by
  intro l hl; rw [Qa9]
  have h1 := (au.2 l hl).1; have h2 := (aH.2 l hl).1
  exact (QdV h1 h2).1
 have du := Qb3 lanes.length pz (a.c &&& b.c) ax.1 eF (fun l hl => by
  have := (ax.2 l hl).1; have := dM l hl; omega)
 have aM := Qai lanes.length (pz + (a.c &&& b.c)) nw.c du.1 fQ (fun l hl => by
  rw [du.2 l hl]; have := bt l hl; have := dm l hl; omega)
 have hcl := Qc4 a8 bg ap
 have ar : ∀ l < lanes.length, Qaf ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
   31 ≤ Qaf ((pz + (a.c &&& b.c)) - nw.c) l ∧
   Qaf ((pz + (a.c &&& b.c)) - nw.c) l + Qaf nw.c l = Qaf pz l + Qaf (a.c &&& b.c) l := by
  intro l hl
  rw [aM.2 l hl, du.2 l hl]
  have iu := (ax.2 l hl).1
  have jx := bt l hl
  have hcz := dm l hl
  have iT : Qaf (a.c &&& b.c) l ≤ Qaf nw.c l := by rw [cE]; exact hcl l hl
  omega
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    Qa0 (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: b :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qaf ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + Qal (nw :: r) l = 32 + u' + k := by
  intro l hl
  obtain ⟨_, u, av, bz, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have cu : b ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qal ws l = Qaf a.c l + Qaf b.c l + Qal r l := by
   rw [QcT a9 l]; simp only [Qal, List.map_cons, List.sum_cons]; omega
  have dN : Qal (nw :: r) l = Qaf nw.c l + Qal r l := by
   simp only [Qal, List.map_cons, List.sum_cons]
  have ⟨_, _, eH⟩ := ar l hl
  have gY := (au.2 l hl).1; have iU := (aH.2 l hl).1
  by_cases hboth0 : Qaf a.c l = 0 ∧ Qaf b.c l = 0
  ·rcases Qcd av (ay a aX) (ay b cu) fP with aS | ⟨a', ha', b', hb', dE, cH⟩
   ·refine ⟨u + 1, av, Qce bz, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact aS
     ·rw [hwa]; exact ay a aX
     ·rw [hwb]; exact ay b cu
     ·exact ay w (ch w hrw)
    ·have iV : Qaf (a.c &&& b.c) l = 0 := by rw [Qa9, hboth0.1, hboth0.2]; rfl
     omega
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qco bz ha' hb' dE cH, ?_, ?_⟩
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
    ·have iV : Qaf (a.c &&& b.c) l = 0 := by rw [Qa9, hboth0.1, hboth0.2]; rfl
     omega
  ·have gZ : Qaf a.c l = 1 ∨ Qaf b.c l = 1 := by omega
   have aS : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rcases gZ with iv | hcb
    ·rcases (QaJ _ _).mp ((au.2 l hl).2 iv) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaK, h0, Nat.zero_or]; exact ay b cu
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact ay b cu
      ·rw [QaK, h1, Nat.or_comm, Qa8 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
    ·rcases (QaJ _ _).mp ((aH.2 l hl).2 hcb) with h0 | h1
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaK, h0, Nat.or_zero]; exact ay a aX
     ·rw [bT]; cases ap <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ay a aX
      ·rw [QaK, h1, Qa8 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
   refine ⟨u, av, bz, ?_, ?_⟩
   ·intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hwb | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·rw [hwb]; exact ay b cu
    ·exact ay w (ch w hrw)
   ·have hrel := (QeA gY iU).2 gZ
    rw [Qa9] at eH
    omega
 refine ⟨?_, aM.1, fun l hl => ⟨(ar l hl).1, (ar l hl).2.2⟩⟩
 cases a4 <;> cases keepB
 ·refine ⟨aM.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  exact ⟨(ar l hl).1, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), bQ⟩
 ·have jy := Qai lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c aM.1 aH.1
   (fun l hl => by have := (ar l hl).2.1; have := (aH.2 l hl).1; omega)
  refine ⟨jy.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fR := (ar l hl).2.1; have hcb := (aH.2 l hl).1
  rw [jy.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have dl : Qal (nw :: b :: r) l = Qaf b.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
 ·have cZ := Qai lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c aM.1 au.1
   (fun l hl => by have := (ar l hl).2.1; have := (au.2 l hl).1; omega)
  refine ⟨cZ.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fR := (ar l hl).2.1; have iv := (au.2 l hl).1
  rw [cZ.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => ci w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have dl : Qal (nw :: a :: r) l = Qaf a.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
 ·have cZ := Qai lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c aM.1 au.1
   (fun l hl => by have := (ar l hl).2.1; have := (au.2 l hl).1; omega)
  have eI := Qai lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c cZ.1 aH.1
   (fun l hl => by rw [cZ.2 l hl]; have := (ar l hl).2.1; have := (au.2 l hl).1; have := (aH.2 l hl).1; omega)
  refine ⟨eI.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ar l hl).1; have fR := (ar l hl).2.1
  have iv := (au.2 l hl).1; have hcb := (aH.2 l hl).1
  rw [eI.2 l hl, cZ.2 l hl]
  refine ⟨by omega, u', av', hr', ci, ?_⟩
  have dl : Qal (nw :: a :: b :: r) l = Qaf a.c l + Qaf b.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  dsimp only at bQ ⊢; rw [dl]; omega
lemma Qc1 {M : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (cb : ∀ p ∈ lanes, p.1 &&& M = p.1)
  {k pz : ℕ} {ws r : List W} {a nw : W}
  (a8 : WWF M ad lanes a)
  (bT : nw.tt = M ^^^ a.tt) (cE : nw.c = a.c)
  (fS : nw.tt ∈ uopM M a.tt)
  (a9 : ws.Perm (a :: r))
  (ax : QbZ avM_fn lanes (k + 1) pz ws)
  (bt : ∀ l < lanes.length, 32 ≤ Qaf pz l)
  (a4 : Bool) :
  let pz0 := pz - a.c
  let pz' := if a4 then pz0 - a.c else pz0
  let cws := if a4 then nw :: a :: r else nw :: r
  QbZ avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qaf pz0 l ≤ 62 ∧ Qaf pz0 l = Qaf pz l - Qaf a.c l) := by
 have au := QaU a8
 have aM := Qai lanes.length pz a.c ax.1 au.1 (fun l hl => by
  have := bt l hl; have := (au.2 l hl).1; omega)
 have aC : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    Qa0 (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qaf (pz - a.c) l + lb_l + Qal (nw :: r) l = 32 + u' + k := by
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨_, u, av, bz, ay, aZ⟩ := ax.2 l hl
  have aX : a ∈ ws := a9.mem_iff.mpr (by simp)
  have ch : ∀ x ∈ r, x ∈ ws := fun x hx => a9.mem_iff.mpr (by simp [hx])
  have eG : Qal ws l = Qaf a.c l + Qal r l := by
   rw [QcT a9 l]; simp only [Qal, List.map_cons, List.sum_cons]
  have dN : Qal (nw :: r) l = Qaf a.c l + Qal r l := by
   simp only [Qal, List.map_cons, List.sum_cons, cE]
  have gY := (au.2 l hl).1; have jx := bt l hl
  rw [aM.2 l hl]
  by_cases hca0 : Qaf a.c l = 0
  ·rcases Qcc (cb _ hmem) av (ay a aX) fS with aS | ⟨a', ha', cH⟩
   ·refine ⟨u + 1, av, Qce bz, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact aS
    ·rw [hwa]; exact ay a aX
    ·exact ay w (ch w hrw)
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qcn bz ha' cH, ?_, by omega⟩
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
  ·have h7 : Qaf a.c l = 1 := by omega
   have aS : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rw [bT, QbI (cb _ hmem)]
    rcases (QaJ _ _).mp ((au.2 l hl).2 h7) with h0 | h1
    ·right; left; rw [h0, Nat.xor_zero]
    ·left; rw [h1, Nat.xor_self]
   refine ⟨u, av, bz, ?_, by omega⟩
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
 ·have cZ := Qai lanes.length (pz - a.c) a.c aM.1 au.1
   (fun l hl => by rw [aM.2 l hl]; have := bt l hl; have := (au.2 l hl).1; omega)
  refine ⟨cZ.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', ci, bQ⟩ := aC l hl
  have iu := (ax.2 l hl).1; have jx := bt l hl; have iv := (au.2 l hl).1
  rw [cZ.2 l hl, aM.2 l hl]
  refine ⟨by omega, u', av', hr', ci, ?_⟩
  have dl : Qal (nw :: a :: r) l = Qaf a.c l + Qal (nw :: r) l := by
   simp only [Qal, List.map_cons, List.sum_cons]; omega
  rw [aM.2 l hl] at bQ
  omega
lemma Qfp {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
    (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ QbY (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (aR : (ws.map W.tt).Nodup) (bv : ∀ w ∈ ws, WWF M ad lanes w)
    (ax : QbZ avM_fn lanes (k + 3) pz ws)
    (aO : Qb8 (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset)
    (bu : zs.length ≤ k + 3) (iF : ws.map W.tt ≠ [ac]) :
    ∃ c ∈ Qcl M (2 ^ ad.length - 1) (Qao lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
        QbZ avM_fn lanes (k + 2) c.pz c.ws ∧
        Qb8 (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
  have bw := QaI aO
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := Qbf aR aO
    exact absurd (by simp [hx]) iF
  | cons z zs' =>
    rcases aO with ⟨s', ⟨A, ag, bB, da, aU, hs, rfl⟩, b8⟩
    have bl := QaI b8
    have bN : z ∉ ag := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
    have c4 : zs'.length ≤ k + 2 := by simp only [List.length_cons] at bu; omega
    have dO := QaB bl
    rw [Finset.card_insert_of_notMem bN] at dO
    have bt : ∀ l < lanes.length, 32 ≤ Qaf pz l :=
      (QaV lanes.length pz ax.1).mp (QbR bL aR bv ax bw bu)
    let aj := 2 ^ ad.length - 1
    let gd := Qao lanes.length
    have bh : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
        (cws.map W.tt).toFinset = insert z ag →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ Qb9 aj chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws cA aP bO hT hS
      unfold Qb9; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := Qcs hp cA aP (bO ▸ bl) c4 (hS rfl)
          simp [hd, aj]
      · have h0 := Qbs hp cA aP (bO ▸ bl) c4 (hT rfl)
        simp [h0, aj]
    rcases bB with ⟨a_tt, b_tt, fT, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have bF : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have cP : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, dP, rfl⟩ := List.mem_map.mp bF
      obtain ⟨wb, dQ, rfl⟩ := List.mem_map.mp cP
      have h8 : wa ≠ wb := fun he => fT (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 ah : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: ah))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ ag →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
            (cws.map W.tt).toFinset = insert z ag → Qau d cws = aj) →
          ∃ c ∈ Qa7 M aj gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M ad lanes w) ∧
              QbZ avM_fn lanes (k + 2) c.pz c.ws ∧
              Qb8 (bopM M) (uopM M) ac c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 ah hws aD cH eJ fU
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
        have fV : ws.length = r.length + 2 := by simpa using a9.length_eq
        have a8 : WWF M ad lanes a := bv a (a9.mem_iff.mpr (by simp))
        have bg : WWF M ad lanes b := bv b (a9.mem_iff.mpr (by simp))
        have aG : ∀ w ∈ r, WWF M ad lanes w := fun w hw => bv w (a9.mem_iff.mpr (by simp [hw]))
        have aN := Finset.mem_filter.mp cH
        have iW : Qbh M z ws = true :=
          Qc2 aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
        have fW : Qda ls a.tt b.tt z = true := Qj9 ls a.tt b.tt z eJ
        have h9 : ∃ ap : Bool, z = if ap then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at aN
          rcases aN.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨ap, bE⟩ := h9
        let zlo := if ap then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if ap then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if ap then a.a &&& b.a else a.a ||| b.a
        let zb := if ap then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have b5 : WWF M ad lanes nw := by
          cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst bE; exact Qpt a8 bg
          · subst bE; exact Qqx a8 bg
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
        have fX := QcO (nw := nw) ap a8 bg bE rfl cH a9 ax bt a4 keepB
        have bi := fX.1
        have bn := fX.2.1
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
            have b6 : ((nw :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have aE : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b6, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b5; exact aG w hw, b6, aE⟩
          · have ha' : a.tt ∉ ag := by simpa [a4] using hka
            have hb' : b.tt ∈ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, fd, ck], List.nodup_cons.mpr ⟨ce, cj⟩⟩
            have b6 : ((nw :: b :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have aE : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b6, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b5; rcases List.mem_cons.mp hw with rfl | hw; exact bg; exact aG w hw, b6, aE⟩
          · have ha' : a.tt ∈ ag := by simpa [a4] using hka
            have hb' : b.tt ∉ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, dn, ck], List.nodup_cons.mpr ⟨bf, cj⟩⟩
            have b6 : ((nw :: a :: r).map W.tt).toFinset = insert z ag := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, bM, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have aE : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b6, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b5; rcases List.mem_cons.mp hw with rfl | hw; exact a8; exact aG w hw, b6, aE⟩
          · have ha' : a.tt ∈ ag := by simpa [a4] using hka
            have hb' : b.tt ∈ ag := by simpa [keepB] using hkb
            have aJ : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, dn, fd, ck], List.nodup_cons.mpr ⟨by simp [dE, bf], List.nodup_cons.mpr ⟨ce, cj⟩⟩⟩
            have b6 : ((nw :: a :: b :: r).map W.tt).toFinset = insert z ag := by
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
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aJ, b6, Finset.card_insert_of_notMem bN]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, aJ, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact b5; rcases List.mem_cons.mp hw with rfl | hw; exact a8; rcases List.mem_cons.mp hw with rfl | hw; exact bg; exact aG w hw, b6, aE⟩
        obtain ⟨cws, cpz, bA, bo, cA, aP, bO, aE⟩ := dv
        have bG : QbZ avM_fn lanes (k + 2) cpz cws := by rw [bA, bo]; exact bi
        have aY : cpz &&& gd = gd := QbR bL cA aP bG (bO ▸ bl) c4
        have bY : pz0 &&& gd = gd := by
          rw [QaV lanes.length pz0 bn]
          intro l hl
          have eK := (QaV lanes.length cpz bG.1).mp aY l hl
          have iw : Qaf cpz l ≤ Qaf pz0 l := by
            rw [bo]
            have au := QaU a8; have aH := QaU bg
            have fR : ∀ j < lanes.length, 31 ≤ Qaf pz0 j := by
              intro j hj
              have hq : Qaf pz0 j + Qaf nw.c j = Qaf pz j + Qaf (a.c &&& b.c) j := (fX.2.2 j hj).2
              have := bt j hj
              have := (QaU b5).2 j hj |>.1
              omega
            cases a4 <;> cases keepB
            · exact le_refl _
            · rw [(Qai lanes.length pz0 b.c bn aH.1 (fun j hj => by
                have := fR j hj; have := (aH.2 j hj).1; omega)).2 l hl]; omega
            · rw [(Qai lanes.length pz0 a.c bn au.1 (fun j hj => by
                have := fR j hj; have := (au.2 j hj).1; omega)).2 l hl]; omega
            · have cZ := Qai lanes.length pz0 a.c bn au.1 (fun j hj => by
                have := fR j hj; have := (au.2 j hj).1; omega)
              have eI := Qai lanes.length (pz0 - a.c) b.c cZ.1 aH.1 (fun j hj => by
                rw [cZ.2 j hj]; have := fR j hj; have := (au.2 j hj).1; have := (aH.2 j hj).1; omega)
              rw [eI.2 l hl, cZ.2 l hl]; omega
          omega
        have dw : Qau d cws = aj := fU cws cA aP bO
        have bU : Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah) = Qau d r := by
          simp [r, Qdk, Nat.or_assoc]
        have hG : ⟨z, cpz, cws⟩ ∈ Qa5 M aj gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) r ah ap := by
          unfold Qa5
          have cv : Qda ls a.tt b.tt (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qbb, QaT, ← bE] using fW
          have fe : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if ap then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if ap then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, Qbb, QaT, pz0, nw, zc, za, zb] using bY
          have fY : Qbh M (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases ap <;> simp only [↓reduceIte, Bool.false_eq_true] at bE ⊢ <;> simpa [Qbb, QaT, ← bE] using iW
          simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fY]
          have dx : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr bY
          have cl : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah)) (if d then zs1 else zs0) =
              wsep d nw ||| Qau d r := by
            rw [bU, QaT, Nat.or_comm]; cases d <;> rfl
          have db : (⟨if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if ap then Nat.land a.a b.a else Nat.lor a.a b.a,
              if ap then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if ap then Nat.land a.a b.a else Nat.lor a.a b.a) (if ap then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases ap <;> simp [nw, bE, zlo, zhi, zs1, zs0, za, zb, zc]
          have hH : (if ap then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases ap <;> simp [bE]
          have eM : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if ap then Nat.land a.a b.a else Nat.lor a.a b.a) (if ap then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases ap <;> rfl
          simp only [eM, dx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have dS : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d ah))
              (if d then Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if ap then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if ap then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| Qau d r := by
            cases ap <;> simpa [zlo, zhi, zs1, zs0, Qbb, QaT, Qec] using cl
          rw [db, hH, dS]
          simp only [List.mem_append]
          cases hka : a4 <;> cases hkb : keepB <;> simp only [hka, hkb] at bA bo
          · subst bA; subst bo
            left; left; left
            have b7 : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at aE; omega)
            have bH : Nat.beq (wsep d nw ||| Qau d r) aj = true := by simpa [Nat.beq_eq, Qa6] using dw
            simp only [b7, bH, Bool.and_self, ↓reduceIte]
            exact bh false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) cA aP bO (by simp)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst bA; subst bo
            left; right
            have b7 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d b)) aj = true := by
              rw [Nat.beq_eq, QaT, ← dw, Qa6, Qa6]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qau d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [b7, cn, bH, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst bA; subst bo
            left; left; right
            have b7 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr aY
            have bH : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d a)) aj = true := by
              rw [Nat.beq_eq, QaT, ← dw, Qa6, Qa6]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qau d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [b7, cn, bH, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst bA; subst bo
            right
            have b7 : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
            have cn : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr aY
            simp only [b7, cn, Bool.and_self, ↓reduceIte]
            exact bh (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) cA aP bO
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have dT : ⟨z, cpz, cws⟩ ∈ Qa7 M aj gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have fZ : ⟨z, cpz, cws⟩ ∈ Qa7 M aj gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: ah)))) [] 0 := by
            apply QcZ l0 [] 0 l1 ah ⟨z, cpz, cws⟩
            have iX : rOfW (l0.reverse ++ []) l1.reverse ah = r := by simp [rOfW, r]
            rw [iX]
            cases ap
            · exact Or.inl hG
            · exact Or.inr hG
          rwa [← hws] at fZ
        exact ⟨⟨z, cpz, cws⟩, dT, zs', c4, cA, aP, bG, bO ▸ b8⟩
      unfold Qcl; simp only [QdR]
      split_ifs with htight dH
      · have iY : ws.length = k + 4 := Nat.beq_eq.mp htight
        have co : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M ad lanes w) →
            (cws.map W.tt).toFinset = insert z ag → Qau false cws = aj := by
          intro cws cA aP bO
          have d0 : ws.length ≤ ag.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) ag
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hI : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup cA, bO, Finset.card_insert_of_notMem bN]; omega
          exact Qbs hp cA aP (bO ▸ bl) c4 hI
        have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := QeC dP dQ h8
        · exact go hws hs hz bV co
        · exact go hws (by rw [hs, Finset.pair_comm]) (QeS M wa.tt wb.tt ▸ hz) (by tauto) co
      · exfalso
        have h0 := Qbs hp aR bv bw bu (Nat.beq_eq.mp htight)
        simp [h0] at dH
      · have bV : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases da with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, ah, hws | hws⟩ := QeC dP dQ h8
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz bV (fun _ _ aP bO => Qbr hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (QeS M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ aP bO => Qbr hp aP (bO ▸ bl))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have bF : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, aX, rfl⟩ := List.mem_map.mp bF
      have aN := Finset.mem_filter.mp hz
      have bJ : z = M ^^^ a.tt := Finset.mem_singleton.mp aN.1
      have gf : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup aR, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) ag; rw [Finset.card_singleton] at this; omega
      have iW : Qbh M z ws = true :=
        Qc2 aN.2.1 aN.2.2 (fun hm => aU (List.mem_toFinset.mpr hm))
      have gg : QdN ls a.tt z = true := QfI ls a.tt z (by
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
      have fV : ws.length = r.length + 1 := by simpa using a9.length_eq
      have a8 : WWF M ad lanes a := bv a aX
      have aG : ∀ w ∈ r, WWF M ad lanes w := fun w hw => bv w (a9.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, aj ^^^ a.lo, aj ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have b5 : WWF M ad lanes nw := by
        subst bJ
        exact Qps (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (bL p h).1) a8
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
      have fX := Qc1 (nw := nw) (fun p h => (bL p h).1) a8 bJ rfl hz a9 ax bt a4
      have bi := fX.1
      have bn := fX.2.1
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
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact b5; exact aG w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact b5; rcases List.mem_cons.mp hw with rfl | hw; exact a8; exact aG w hw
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
      have aY : cpz &&& gd = gd := QbR bL aJ aP bi (bO ▸ bl) c4
      have bY : (pz - a.c) &&& gd = gd := by
        rw [QaV lanes.length (pz - a.c) bn]
        intro l hl
        have eK := (QaV lanes.length cpz bi.1).mp aY l hl
        cases hka : a4 <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at eK
        · exact eK
        · have au := QaU a8
          have cZ := Qai lanes.length (pz - a.c) a.c bn au.1
            (fun j hj => by rw [(fX.2.2 j hj).2]; have := bt j hj; have := (au.2 j hj).1; omega)
          rw [cZ.2 l hl] at eK; omega
      have dw : Qau true cws = aj := Qbr hp aP (bO ▸ bl)
      have bU : Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true ah) = Qau true r := by
        simp [r, Qdk]
      have hun : ⟨z, cpz, cws⟩ ∈ Qck M aj gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (Qau true l0)) r ah := by
        unfold Qck
        have cv : QdN ls a.tt (Nat.xor M a.tt) = true := by simpa [Qec, ← bJ] using gg
        have fe : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr bY
        have fY : Qbh M (Nat.xor M a.tt) ws = true := by simpa [Qec, ← bJ] using iW
        simp only [cv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fe, fY, List.mem_append]
        have db : (⟨Nat.xor M a.tt, Nat.xor aj a.lo, Nat.xor aj a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, bJ]
        have cl : Nat.lor (Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true ah)) a.s1 = wsep true nw ||| Qau true r := by
          rw [bU, QaT, Nat.or_comm]; rfl
        rw [db, cl, show Nat.xor M a.tt = z from bJ.symm]
        cases hka : a4 <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at aJ aP bO aE aY dw ⊢
        · left
          have b7 : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr gf
          have bH : Nat.beq (wsep true nw ||| Qau true r) aj = true := by simpa [Nat.beq_eq, Qa6] using dw
          simp only [b7, bH, Bool.and_self, ↓reduceIte]
          exact bh (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) aJ aP bO
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have b7 : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at aE; omega)
          have cn : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr aY
          simp only [b7, cn, Bool.and_self, ↓reduceIte]
          exact bh (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) aJ aP bO
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have aZ := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have eN : ⟨z, cpz, cws⟩ ∈ Qes M aj gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have fZ : ⟨z, cpz, cws⟩ ∈ Qes M aj gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: ah)) [] 0 := by
          apply Qem l0 [] 0 ah ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at fZ
      unfold Qcl; simp only [QdR]
      have eO : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [eO, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ eN, zs', c4, aJ, aP, bi, bO ▸ b8⟩
theorem Qfu (step source : ℕ) : QbE step source 0 0 := by
 intro r
 simp
theorem QeN (step source : ℕ) : QbE step source source 1 := by
 intro r
 simp
theorem QcP {step src a b n m : ℕ}
  (ha : QbE step src a n) (hb : QbE step src b m) :
  QbE step src (a ||| (b >>> (n * step))) (n + m) := by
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
theorem Qcg (s x n : ℕ) : QbE s x (Qb4 s x n) n := by
 induction n with
 | zero => exact Qfu _ _
 | succ n ih => exact QcP ih (QeN _ _)
theorem QdS (s x f n : ℕ) : QbE s x (QcB s x f n) n := by
 induction f generalizing n with
 | zero => exact Qcg _ _ _
 | succ f ih =>
  simp only [QcB]
  split
  ·exact Qcg _ _ _
  ·have h := QcP (ih (n/2)) (ih (n/2))
   split
   ·rename_i hn
    have iZ : n/2+n/2 = n := by omega
    rwa [iZ] at h
   ·rename_i hn
    have iZ : n/2+n/2+1 = n := by omega
    have hh := QcP h (QeN s x)
    rwa [iZ] at hh
theorem QbF (step n x r : ℕ) :
  (QjN step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
 QdS step x 5 n r
theorem QbA (d n r : ℕ) :
  (Qae d n).testBit r = true ↔ ∃ i < n, r=i*d := by
 induction n with
 | zero => simp [Qae]
 | succ n ih =>
  rw [Qae, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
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
theorem Qd6 {n d x y : ℕ}
  (h : QbM (Qae d n) d x &&& QbM (Qae d n) d y ≠ 0) :
  ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbM, Nat.testBit_land, Bool.and_eq_true, QbA, QbF, Nat.mul_one] at hr
 obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
 subst r
 exact ⟨i,hi,hx,hy⟩
theorem Qd7 {n d x y : ℕ}
  (h : QbN n d x &&& QbN n d y ≠ 0) :
  ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbN, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, QbF] at hr
 obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
 exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem QaL (ps ns : List ℕ) : (Qav ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [Qav]
  | cons p ps ih => change (ns.map _ ++ Qav ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Qcr {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  i * ns.length + j < (Qav ps ns).length := by
 rw [QaL]
 calc
  _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
  _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem Qcj {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  (Qav ps ns)[i * ns.length + j]'(Qcr hi hj) = (ps[i],ns[j]) := by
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
def QeV (ad : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
 ∀ i j, (i,j) ∈ ad → ∃ w ∈ s, QDir (sg w) w i j
theorem QdI {ps s sg} (h : QeV ps s sg) : Nonempty (Q2Fact ps s) := by
 refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
 ·intro i j hh; simp [QDir] at hh
 ·intro i j eP; obtain ⟨w,hw,hd⟩ := h i j eP; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem QdG {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
 obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem Qdt {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
  QDir d a i j ∨ QDir d b i j := by
 cases d
 ·exact QeT M i j a b z hz h
 ·exact QcF M i j a b z hz h
theorem Qnv {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
  (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
  Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let color := fun w => if w = a ∨ w = b then old.color z else old.color w
 have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
   (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases Qdt hz hd with ha | hb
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
theorem Qj8 {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
  (hz : z ∈ uopM M a) (old : QeV ps (insert z r) sg) :
  Nonempty (Q2Fact ps (insert a r)) := by
 let c := fun v => if v = a then none else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·exact Or.inl (Qfb M i j (hm _ eP).1 (hm _ eP).2 a v hz (QdG hd))
 ·by_cases eq : v = a
  ·exact Or.inl (eq ▸ QdG hd)
  ·exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem QdH {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (aT : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
  (old : QeV ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j eP; obtain ⟨v,hv,hd⟩ := old i j eP
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·rcases Qdt hz hd with ha | hb'
  ·exact Or.inl (QdG ha)
  ·exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm aT],hb'⟩
 ·by_cases ea : v = a
  ·exact Or.inl (ea ▸ QdG hd)
  ·refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
   by_cases eb : v = b
   ·subst v; simp [c,Ne.symm aT,hb hv]
   ·simp [c,ea,eb]
theorem Qdj {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ p ∈ ps, ac.testBit p.1 = true ∧ ac.testBit p.2 = false)
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : s.card = zs.length+1) :
  QeV ps s (fun _ => true) := by
 intro i j him
 exact Qbz (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => Qdt hz h) h hc
theorem QbJ {M ac : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card) : ∃ sg, QeV ps s sg := by
 have card := QaB h
 by_cases eq : s.card = zs.length+1
 ·exact ⟨_,Qdj (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
 ·obtain ⟨R,S,hR,hS,hd,fc⟩ := QbC hp zs s h (by omega)
  refine ⟨fun w => decide (w ∈ R),?_⟩
  intro i j hm
  obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
  rcases fc idx hi with ⟨w,hw,hJ⟩ | ⟨w,hw,hJ⟩
  ·exact ⟨w,hR hw,by simpa [QDir,he,hw] using hJ⟩
  ·have nr := Finset.disjoint_right.mp hd hw
   exact ⟨w,hS hw,by simpa [QDir,he,nr] using hJ⟩
theorem Qe1 {M ac : ℕ} {ps : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  {zs : List ℕ} {s : Finset ℕ}
  (h : Qam (bopM M) (uopM M) ac zs s) (hc : zs.length ≤ s.card+1) :
  Nonempty (Q2Fact ps s) := by
 induction zs generalizing s with
 | nil =>
  obtain ⟨sg,hs⟩ := QbJ hp h (by simp); exact QdI hs
 | cons z zs ih =>
  by_cases small : (z::zs).length ≤ s.card
  ·obtain ⟨sg,hs⟩ := QbJ hp h small; exact QdI hs
  have aK : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
  rcases h with ⟨s',⟨F,r,bB,aU,hs,rfl⟩,ht⟩
  have znot : z ∉ r := fun hz => aU (hs ▸ Finset.mem_union_right _ hz)
  have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
  rcases bB with ⟨a,b,aT,rfl,hz⟩ | ⟨a,rfl,hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   rw [aD] at aK ⊢
   by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
   ·have rc : r.card = zs.length := by simpa [ha,hb] using aK
    exact QdH aT hz (fun _ => rfl) (Qdj (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hV⟩ := QbJ hp ht (by omega)
    exact QdH aT hz (fun h => (hb h).elim) hV
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨sg,hV⟩ := QbJ hp ht (by omega)
    have cH : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
    rw [Finset.insert_comm a b]
    exact QdH (Ne.symm aT) cH (fun h => (ha h).elim) hV
   ·have rc : r.card+1+1 = zs.length := by simpa [ha,hb,aT,Finset.card_insert_of_notMem] using aK
    obtain ⟨ft⟩ := ih ht (by omega)
    exact Qnv ha hb hz ft
  ·have aD : s = insert a r := by rw [hs]; ext; simp
   rw [aD] at aK ⊢
   have rc : zs.length ≤ r.card+1 := by rw [← aK]; exact Finset.card_insert_le _ _
   obtain ⟨sg,hV⟩ := QbJ hp ht (by omega)
   exact Qj8 (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hV
def Qj4 (s : Finset ℕ) (w i j : ℕ) : Prop :=
 ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem QeY {ps s w i j} (q : Q2Fact ps s) (hu : Qj4 s w i j)
  (diff : q.word.testBit i ≠ q.word.testBit j) :
  q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
 cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
  have eq := hu v hv (by simp [v0,v1])
  subst w; exact ⟨vc,v0.symm,v1.symm⟩
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
  have eq := hu v hv (by simp [v1,v0])
  subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem QdF {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : Qj4 s w i j) :
  (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
  (∃ d, q.color w = some d ∧ QDir d w i j) := by
 rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
 ·exact Or.inl (QeY q hu hd)
 ·have eq := hu v hv (QdG vd)
  subst w; exact Or.inr ⟨d,vc,vd⟩
theorem QdZ {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
  (hu : Qj4 s w i j) (et : Qj4 s w i' j') (opp : w.testBit i ≠ w.testBit i') :
  q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
 rcases QdF q hp hu with hh | ⟨d,hd,hi,_⟩
 ·exact hh.2
 ·rcases QdF q hp' et with hh | ⟨d',hJ,gh,_⟩
  ·simp [hd] at hh
  ·have he : d = d' := Option.some.inj (hd.symm.trans hJ)
   exact (opp (hi.trans (he.trans gh.symm))).elim
theorem Qed {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
  (Qan ws).1.testBit r = true := by
 induction ws with
 | nil => simp at hm
 | cons a t ih =>
  rw [Qan, Nat.testBit_lor, Bool.or_eq_true]
  rcases List.mem_cons.mp hm with he | ht
  ·subst w; exact Or.inl hw
  ·exact Or.inr (ih ht)
theorem QcX {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (bD : a ≠ b)
  (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (Qan ws).2.testBit r = true := by
 induction ws with
 | nil => simp at ha
 | cons w t ih =>
  rw [Qan, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
  rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
  ·exact False.elim (bD (e1.trans e2.symm))
  ·subst a; exact Or.inl ⟨h1,Qed t2 h2⟩
  ·subst b; exact Or.inl ⟨h2,Qed t1 h1⟩
  ·exact Or.inr (ih t1 t2)
theorem QeE {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (Qc9 d (Qbj dup w)).testBit r = true) :
  w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
 cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
  simp_all [Qc9,Qbj,Nat.testBit_xor]
theorem Qj6 (d : Bool) (a b : ℕ × ℕ) :
  Qc9 d (Qe0 a b) = Qc9 d a ||| Qc9 d b := by cases d <;> rfl
theorem Qd2 {dup r : ℕ} {ws : List W} {d : Bool} :
  (Qc9 d (Qbd dup ws)).testBit r = true →
  ∃ w ∈ ws, (Qc9 d (Qbj dup w)).testBit r = true ∧ Qc9 (!d) (Qbj dup w) ≠ 0 := by
 induction ws with
 | nil => cases d <;> simp [Qbd,Qc9]
 | cons w t ih =>
  intro h
  simp only [Qbd] at h
  split at h
  ·obtain ⟨u,ht,hb,hm⟩ := ih h
   exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
  ·rename_i hn
   rw [Qj6,Nat.testBit_lor,Bool.or_eq_true] at h
   rcases h with hw | ht
   ·refine ⟨w,List.mem_cons_self,hw,?_⟩
    cases d <;> simp_all [Qc9,Bool.or_eq_true]
   ·obtain ⟨u,hu,hb,hm⟩ := ih ht
    exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem Qcu {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
  (h : (Qc9 d (Qbj (Qan ws).2 w)).testBit r = true) : QbS ws w r d := by
 obtain ⟨hw,hd,h0⟩ := QeE h
 refine ⟨hm,hw,h0,?_⟩
 intro u hu hb
 by_contra hn
 have hh := QcX hu hm hn hb hw
 simp_all
theorem Qd0 {ws : List W} {r : ℕ} {d : Bool}
  (h : (Qc9 d (QbD ws)).testBit r = true) :
  ∃ w, QbS ws w r d ∧ ∃ s, QbS ws w s (!d) := by
 obtain ⟨w,hm,hw,hn⟩ := Qd2 h
 obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
 exact ⟨w,Qcu hm hw,s,Qcu hm hs⟩
theorem Qeq {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
  (hp : ∀ i < n, ∀ j < d, (QbD ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
  (hn : ∀ i < n, ∀ j < d, (QbD ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
  Qdg n d (Qae d n) ws = true := by
 simp only [Qdg,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·by_contra h
  obtain ⟨i,hi,⟨j,hj,h1⟩,j',hW,h2⟩ := Qd6 h
  have := (hp i hi j hj h1).1
  have := (hn i hi j' hW h2).1
  simp_all
 ·by_contra h
  obtain ⟨j,hj,⟨i,hi,h1⟩,i',gh,h2⟩ := Qd7 h
  have := (hp i hi j hj h1).2
  have := (hn i' gh j hj h2).2
  simp_all
theorem QbV {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
  (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QbS ws w r d) :
  ∃ hr : r < ps.length,
   Qj4 (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
 obtain ⟨hm,h1,h0,hu⟩ := hp
 rw [QaM (hf w hm)] at h1
 by_cases hr : r < ps.length
 ·rw [dite_eq_left hr] at h1
  rw [QaC (hf w hm),dite_eq_left hr] at h0
  refine ⟨hr,?_,?_⟩
  ·intro v hv bD
   obtain ⟨u,jz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
   have hot : u.s1.testBit r = true := by
    rw [QaM (hf u jz),dite_eq_left hr]
    simpa using bD
   exact congrArg W.tt (hu u jz hot)
  ·unfold QDir
   cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
 ·simp [hr] at h1
theorem Qcq {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (Qav ps ns) lanes v)
  {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
  (h : (Qc9 d (QbD ws)).testBit (i*ns.length+j) = true) :
  q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
 obtain ⟨v,pv,r,pr⟩ := Qd0 h
 obtain ⟨_,u1,d1⟩ := QbV hf pv
 obtain ⟨hr,u2,d2⟩ := QbV hf pr
 rw [Qcj hi hj] at u1 d1
 have hm : (ps[i],ns[j]) ∈ Qav ps ns := Qcj hi hj ▸ List.getElem_mem (Qcr hi hj)
 have hm' := List.getElem_mem hr
 have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (Qav ps ns)[r].1 := by
  rw [d1.1, d2.1]; cases d <;> decide
 obtain ⟨dV,gi⟩ := QdZ q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
 exact ⟨dV.trans d1.1,gi.trans d1.2⟩
theorem Qd1 {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaG M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaG M t ak) lanes v) :
  Qdg (Qbl M t ak).length (Qa2 M t ak).length
   (Qae (Qa2 M t ak).length (Qbl M t ak).length) ws = true := by
 let ps := Qbl M t ak; let ns := Qa2 M t ak
 let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
 let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
 apply Qeq rows cols
 ·intro i hi j hj h
  have hh := Qcq (ps := ps) (ns := ns) (d := true) q hf hi hj h
  have gh : i < ps.length := hi
  have hW : j < ns.length := hj
  simpa [rows,cols,gh,hW] using hh
 ·intro i hi j hj h
  have hh := Qcq (ps := ps) (ns := ns) (d := false) q hf hi hj h
  have gh : i < ps.length := hi
  have hW : j < ns.length := hj
  simpa [rows,cols,gh,hW] using hh
theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
 by_cases h : a = 0
 ·subst h; rfl
 ·have h1 : Nat.beq a 0 = false := by
   cases hh : Nat.beq a 0
   ·rfl
   ·exact absurd (Nat.eq_of_beq_eq_true hh) h
  rw [h1]; symm; simpa using h
theorem Qfh (ws : List W) : Qbe ws = Qan ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbe (w :: ws) = stP (Qbe ws)
   (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
  rw [e, Qct, ih]
  simp only [Qa4, Qan]
  rfl
theorem Qd3 (dup : ℕ) (ws : List W) : Qbu dup ws = Qbd dup ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbu dup (w :: ws) = stP (Qbu dup ws)
   (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := rfl
  rw [e, Qct, ih]
  simp only [Qa4, Qbd, Qbj, Qe0, nbeq0]
  generalize Qbd dup ws = tail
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
theorem Qpr {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
 have h' : (a ||| (a >>> s)).testBit r = true := h
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
 exact h'
theorem QeR {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
  ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
 intro r h
 rcases Qpr h with h | h
 ·exact ha r h
 ·obtain ⟨t, ht⟩ := ha _ h
  refine ⟨c + t, ?_⟩
  have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
   show r + (c + t) * d = r + c * d + t * d
   rw [Nat.add_mul]; omega
  rw [e]; exact ht
theorem Qev {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
 QeR (QeR (QeR (QeR (QeR (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem Qej {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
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
theorem kwTop_bit {n d r : ℕ} : (QaF n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
 have e : QaF n d = (Qae d n * 2 ^ d) >>> 1 := rfl
 rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, QbA]
 constructor
 ·rintro ⟨h1, i, hi, h2⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  ·subst h0; simp at h2
  ·exact ⟨i, hi, h0, by omega⟩
 ·rintro ⟨i, hi, h0, h⟩
  exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (Qaj n d).testBit r = true ↔ r < n * d := by
 have e : Qaj n d = 2 ^ (n * d) - 1 := rfl
 rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem Qe8 {n d : ℕ} {ws : List W} (h : Qdg n d (Qae d n) ws = true) :
  Qdw d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qaj n d) ws = true := by
 unfold Qdw
 simp only [Qct, Qa4, Qfh, Qd3]
 unfold Qdg QbD at h
 dsimp only at h
 rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
 obtain ⟨hr, hc⟩ := h
 generalize (Qbd (Qan ws).2 ws).1 = a1 at *
 generalize (Qbd (Qan ws).2 ws).2 = a2 at *
 have cw : ∀ a q : ℕ, (Nat.land a (Qaj n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
  intro a q hq
  have j0 : (a &&& Qaj n d).testBit q = true := hq
  rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at j0
  exact j0
 have dW : Nat.land (QaF n d) (Nat.land (rowT (Nat.xor (Qaj n d) (QaF n d)) (Nat.land a1 (Qaj n d)))
   (rowT (Nat.xor (Qaj n d) (QaF n d)) (Nat.land a2 (Qaj n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : (QaF n d &&& (rowT (Nat.xor (Qaj n d) (QaF n d)) (Nat.land a1 (Qaj n d)) &&&
   rowT (Nat.xor (Qaj n d) (QaF n d)) (Nat.land a2 (Qaj n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at dX
  obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := dX
  have hL : ∀ i < n, (Nat.xor (Qaj n d) (QaF n d)).testBit (i * d + (d - 1)) = false := by
   intro i hi
   have e : (Nat.xor (Qaj n d) (QaF n d)) = Qaj n d ^^^ QaF n d := rfl
   have hlt : i * d + (d - 1) < n * d := by
    have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at this; omega
   rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  obtain ⟨j1, hj1, hx⟩ := Qej hd hL hi h1
  obtain ⟨j2, hj2, hy⟩ := Qej hd hL hi h2
  have b : (QbM (Qae d n) d a1 &&& QbM (Qae d n) d a2).testBit (i * d) = true := by
   simp only [QbM, Nat.testBit_land, Bool.and_eq_true, QbA, QbF, Nat.mul_one]
   exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (cw _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (cw _ _ hy).1⟩
  rw [hr] at b; simp at b
 have dY : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (Qaj n d))) (colT d (Nat.land a2 (Qaj n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra bD
  rw [Bool.not_eq_false] at bD
  have dX : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (Qaj n d)) &&& colT d (Nat.land a2 (Qaj n d)))).testBit r = true := bD
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at dX
  obtain ⟨iy, h1, h2⟩ := dX
  obtain ⟨t1, hx⟩ := Qev h1
  obtain ⟨t2, hy⟩ := Qev h2
  have tn : ∀ t, r + t * d < n * d → t < n := by
   intro t ht
   exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
  have b : (QbN n d a1 &&& QbN n d a2).testBit r = true := by
   simp only [QbN, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, QbF]
   exact ⟨⟨iy, t1, tn _ (cw _ _ hx).2, (cw _ _ hx).1⟩, iy, t2, tn _ (cw _ _ hy).2, (cw _ _ hy).1⟩
  rw [hc] at b; simp at b
 rw [dW, dY]
 cases Nat.beq (Nat.land a1 (Qaj n d)) 0 <;> cases Nat.beq (Nat.land a2 (Qaj n d)) 0 <;> rfl
theorem Qpz (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
  (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e, ih]; rfl
theorem QdL (M t : ℕ) (ak : List ℕ) :
  preD (Qbl M t ak).length (Qa2 M t ak).length = (Qb7 (QaG M t ak)).length := by
 have e : QaG M t ak = Qav (Qbl M t ak) (Qa2 M t ak) := rfl
 rw [QeL, e, QaL]
 unfold preD
 cases h : Nat.ble (Nat.mul (Qbl M t ak).length (Qa2 M t ak).length) 64
 ·have : ¬ (Qbl M t ak).length * (Qa2 M t ak).length ≤ 64 := fun hh => by
   rw [← Nat.ble_eq] at hh
   exact Bool.false_ne_true (h.symm.trans hh)
  rw [if_neg this]
 ·have hh : (Qbl M t ak).length * (Qa2 M t ak).length ≤ 64 := Nat.ble_eq.mp h
  rw [if_pos hh]
theorem Qft (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qar, Qar]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qfv (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qat, Qat]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qcy {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
  WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
 sub := h.sub
 hlo := by show w.lo >>> A.length = _; rw [h.hlo, Qft]
 hhi := by show w.hi >>> A.length = _; rw [h.hhi, Qfv]
 hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
 hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
 ha := h.ha
 hb := h.hb
 hc := h.hc
theorem QeF {M t : ℕ} {ak : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaR M t ak) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaR M t ak) lanes v) :
  Qdg (Qbl M t ak).length (Qa2 M t ak).length
   (Qae (Qa2 M t ak).length (Qbl M t ak).length)
   (shW (preD (Qbl M t ak).length (Qa2 M t ak).length) ws) = true := by
 rw [QdL, Qpz]
 have e : (ws.map fun w => (⟨w.tt, w.lo >>> (Qb7 (QaG M t ak)).length, w.hi >>> (Qb7 (QaG M t ak)).length,
   w.s0 >>> (Qb7 (QaG M t ak)).length, w.s1 >>> (Qb7 (QaG M t ak)).length, w.a, w.b, w.c⟩ : W)).map W.tt
   = ws.map W.tt := by
  rw [List.map_map]; rfl
 refine Qd1 (lanes := lanes) ?_ ?_
 ·rw [e]
  exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
 ·intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact Qcy (hf u hu)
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
theorem Qj7 (D : ℕ) (ws : List W) :
  Qbe (shW D ws) = (Nat.shiftRight (Qbe ws).1 D, Nat.shiftRight (Qbe ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e1 : ∀ (v : W) (vs : List W), Qbe (v :: vs) =
    (v.s1 ||| (Qbe vs).1, (v.s1 &&& (Qbe vs).1) ||| (Qbe vs).2) := by
   intro v vs
   have h : Qbe (v :: vs) = stP (Qbe vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
   rw [h]; simp only [Qct, Qa4]; rfl
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e2, e1, e1, ih]
  refine Prod.ext ?_ ?_
  ·exact (Nat.shiftRight_or_distrib).symm
  ·change ((w.s1 >>> D) &&& ((Qbe ws).1 >>> D)) ||| ((Qbe ws).2 >>> D) = ((w.s1 &&& (Qbe ws).1) ||| (Qbe ws).2) >>> D
   rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem QfG (D dup : ℕ) (ws : List W) :
  Qbu (Nat.shiftRight dup D) (shW D ws) =
   (Nat.shiftRight (QbB (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (QbB (Nat.pow 2 D) dup ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), Qbu dp (v :: vs) =
    stP (Qbu dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
  have f2 : ∀ (v : W) (vs : List W), QbB (Nat.pow 2 D) dup (v :: vs) =
    stP (QbB (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
      (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
  rw [e2, f1, f2, ih]
  simp only [Qct, Qa4, bleS]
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
theorem Qe6 (d L H cm a3 D : ℕ) (ws : List W) :
  QcC d L H cm a3 D ws = Qdw d L H cm a3 (shW D ws) := by
 unfold QcC Qdw
 simp only [Qct, Qa4]
 rw [Qj7]
 simp only [QfG]

def QpC (I : List W) : ℕ → List W :=
 List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
  (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def QdE (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (QpC I m)), QpC I m⟩
theorem Qbm {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
 subst e; exact h
theorem Qb0 (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
 have e : ndf x y = x ^^^ (x &&& y) := rfl
 rw [e, Nat.testBit_xor, Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> rfl
theorem Qa3 (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem QaN (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem Qfc (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem Qcb (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
 apply Nat.exists_testBit_of_ne_zero
 intro e; subst e; exact Bool.noConfusion h
theorem Qqn {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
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
    intro k j3
    rw [Nat.testBit_div_two_pow] at j3
    have := hk _ j3
    rwa [Nat.add_mod_right] at this) (r - d) hr
   rw [Nat.testBit_div_two_pow] at h3
   have e2 : (r - d) / d * d + d = r / d * d := by
    have : r / d = (r - d) / d + 1 := by
     conv_lhs => rw [show r = (r - d) + d by omega]
     exact Nat.add_div_right _ hd
    rw [this, Nat.add_mul, Nat.one_mul]
   rwa [e2] at h3
theorem Qek {n d x r : ℕ} (hd : 0 < d)
  (h : (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
 have hL : ∀ i < n, (Nat.xor (Qaj n d) (QaF n d)).testBit (i * d + (d - 1)) = false := by
  intro i hi
  have hlt : i * d + (d - 1) < n * d := by
   have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
   rw [Nat.add_mul] at this; omega
  rw [Qfc, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
 generalize hz : Nat.shiftRight (Nat.land (QaF n d) (rowT (Nat.xor (Qaj n d) (QaF n d)) x)) (Nat.pred d) = z at *
 have j4 : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
  intro k hk
  rw [← hz, Qcb, QaN, Bool.and_eq_true, kwTop_bit] at hk
  obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
  have e' : d - 1 + k = i * d + (d - 1) := e
  refine ⟨i, hi, by omega, ?_⟩
  have ik : (rowT (Nat.xor (Qaj n d) (QaF n d)) x).testBit (d - 1 + k) = true := h2
  rw [e'] at ik
  exact Qej hd hL hi ik
 have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
 have h1 := Qqn hd z z Nat.lt_two_pow_self (fun k hk => by
  obtain ⟨i, _, e, _⟩ := j4 k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
 obtain ⟨i, hi, e, j, hj, hx⟩ := j4 _ h1
 have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
 refine ⟨?_, i * d + j, ?_, hx⟩
 ·rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
 ·rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem Qqo {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * Qae d n < 2 ^ (n * d) ∧
  ∀ r, (c * Qae d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
 intro n
 induction n with
 | zero => exact ⟨by simp [Qae], fun r h => by simp [Qae] at h⟩
 | succ n ih =>
  have hlt : Qae d n < 2 ^ (n * d) := by
   apply Nat.lt_pow_two_of_testBit
   intro i hi
   cases hb : (Qae d n).testBit i
   ·rfl
   ·obtain ⟨j, hj, e⟩ := (QbA d n i).mp hb
    have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
    omega
  have e0 : Qae d (n + 1) = 2 ^ (n * d) * 1 + Qae d n := by
   rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
  have e : c * Qae d (n + 1) = 2 ^ (n * d) * c + c * Qae d n := by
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
theorem Qew {n d x r : ℕ} (hd : 0 < d)
  (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
 have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [QaN]
  have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
   have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
   rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [this]; rfl
 obtain ⟨h1, h2⟩ := (Qqo hd hc n).2 r h
 refine ⟨h1, ?_⟩
 rw [QaN, Bool.and_eq_true] at h2
 obtain ⟨t, ht⟩ := Qev h2.2
 exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem Qnr (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
 induction ws with
 | nil => intro acc; rfl
 | cons w ws ih =>
  intro acc
  have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
  rw [e, ih]; simp
theorem Qnp (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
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
theorem Qns (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
  vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
 induction vs with
 | nil => intros; rfl
 | cons v vs ih =>
  intro a b c e
  have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
  rw [h, ih]; rfl
theorem Qe2 (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
  (orF f vs a).testBit r = true := by
 induction vs with
 | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
 | cons v vs ih =>
  intro a h
  apply ih
  rw [Qa3, Bool.or_eq_true]
  rcases h with h | ⟨u, hu, hb⟩
  ·exact Or.inl (Or.inl h)
  ·rcases List.mem_cons.mp hu with rfl | hu
   ·exact Or.inl (Or.inr hb)
   ·exact Or.inr ⟨u, hu, hb⟩

theorem Qm3 {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
  e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
  ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
 induction L with
 | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
 | cons z L ih =>
  intro c e h
  obtain ⟨h1, h2, h3⟩ := ih _ _ h
  rw [Qa3, QaN, Bool.or_eq_false_iff] at h1
  rw [Qa3, Bool.or_eq_true] at h2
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
theorem Qnq {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
  (jc : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
   ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
  VOk q (vUp1 on v) t := by
 unfold vUp1
 cases hz : Nat.beq (Nat.land v.c on) 0
 ·show VOk q (vFix v (Nat.land v.c on)) t
  unfold vFix
  have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
   intro r hr
   rw [QaN, QaN, Bool.and_eq_true, Bool.and_eq_true] at hr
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
   rw [QaN, QaN, Bool.and_eq_true, Bool.and_eq_true] at hr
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
    rw [QaN, hv.2.1 hk r hr hs, b r hr, hs]; rfl
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
  ·obtain ⟨r, hr⟩ := bne0 hm
   obtain ⟨a, b⟩ := um r hr
   refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
   ·intro hk r hr hs
    show (Nat.land v.c v.m).testBit r = true
    rw [QaN, hv.2.2 hk r hr hs, b r hr, hs]; rfl
  ·exact hv
 ·exact hv
theorem QeB {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
  (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
  (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
  (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
  (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
  (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
  Qfa d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qaj n d) (Qae d n)
   fuel (L.map Prod.fst) A B C E = true := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro L A B C E hL hT hA hB hC hE
  have e : Qfa d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qaj n d) (Qae d n)
   (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qaj n d) (Qae d n)
   (Qfa d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qaj n d) (Qae d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
  rw [e, Qns]
  have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact Qe2 _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
   ·exact (he hk).elim
  have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact Qe2 _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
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
   exact Qe2 _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
  have gu := fun r => Qm3 (r := r) L 0 0
  generalize orF V.p (L.map Prod.fst) 0 = a at *
  generalize orF V.m (L.map Prod.fst) 0 = b at *
  generalize orF V.c (L.map Prod.fst) 0 = c1 at *
  generalize dupF (L.map Prod.fst) 0 0 = c2 at *
  unfold vR0 vR1 vR2
  have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
   intro r hr h1 h2
   rw [Qb0, Qa3, ga r hr h1 h2]
   cases hb : B.testBit r
   ·cases hc : C.testBit r
    ·rfl
    ·rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
  have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
   intro r hr h1 h2
   rw [Qb0, Qa3, gb r hr h1 h2]
   cases hb : A.testBit r
   ·cases hc : E.testBit r
    ·rfl
    ·rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
  generalize ndf a (Nat.lor B C) = p at *
  generalize ndf b (Nat.lor A E) = m at *
  have cov : Nat.beq (ndf (Qaj n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
   cases h : Nat.beq (ndf (Qaj n d) (Nat.lor (Nat.lor p m) c1)) 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [Qb0, Qa3, Qa3, Bool.and_eq_true, kwFull_bit] at hr
    obtain ⟨hN, hr⟩ := hr
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rfl
  rw [cov]
  show vR3 d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qae d n) _ _ A B C E a b _ _ _ = true
  have ffp : ∀ r, (ndf (Qaj n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
   intro r hr
   rw [Qb0, Qa3, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rw [gm r hN h1 h2] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have ffn : ∀ r, (ndf (Qaj n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
   intro r hr
   rw [Qb0, Qa3, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gp r hN h1 h2] at hr; simp at hr
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have fon : ∀ r, (ndf (Qaj n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
   intro r hr
   rw [Qb0, Qa3, Qa3, Bool.and_eq_true, kwFull_bit] at hr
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
  generalize ndf (Qaj n d) (Nat.lor m c1) = fp at *
  generalize ndf (Qaj n d) (Nat.lor p c1) = fn at *
  generalize ndf (Qaj n d) (Nat.lor (Nat.lor p m) c2) = on at *
  unfold vR3
  have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = true := by
   intro r hr
   rw [Qa3, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hA r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qek hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa3, Bool.or_eq_true, Qb0, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hC r' hx
     cases h1 : q.row (r' / d)
     ·rw [gb r' dZ h1 dY] at hb; exact Bool.noConfusion hb
     ·rfl
  have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = false := by
   intro r hr
   rw [Qa3, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hB r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qek hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa3, Bool.or_eq_true, Qb0, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.1
    ·obtain ⟨dZ, dY⟩ := hE r' hx
     cases h1 : q.row (r' / d)
     ·rfl
     ·rw [ga r' dZ h1 dY] at hb; exact Bool.noConfusion hb
  have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) (Nat.lor fn (ndf A a)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = true := by
   intro r hr
   rw [Qa3, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hC r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qew hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa3, Bool.or_eq_true, Qb0, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hA r' hx
     cases h1 : q.col (r' % d)
     ·rw [ga r' dZ dW h1] at hb; exact Bool.noConfusion hb
     ·rfl
  have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) (Nat.lor fp (ndf B b)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = false := by
   intro r hr
   rw [Qa3, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hE r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qew hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [Qa3, Bool.or_eq_true, Qb0, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.2
    ·obtain ⟨dZ, dW⟩ := hB r' hx
     cases h1 : q.col (r' % d)
     ·rfl
     ·rw [gb r' dZ dW h1] at hb; exact Bool.noConfusion hb
  generalize Nat.lor A (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
  generalize Nat.lor B (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
  generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) (Nat.lor fn (ndf A a))) = C' at *
  generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) (Nat.lor fp (ndf B b))) = E' at *
  unfold vR4
  have z1 : Nat.beq (Nat.land A' B') 0 = true := by
   cases h : Nat.beq (Nat.land A' B') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaN, Bool.and_eq_true] at hr
    have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  have z2 : Nat.beq (Nat.land C' E') 0 = true := by
   cases h : Nat.beq (Nat.land C' E') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaN, Bool.and_eq_true] at hr
    have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  rw [z1, z2]
  cases jc : Nat.beq on 0
  ·show vUpd on _ (L.map Prod.fst) [] = true
   rw [Qnp, List.append_nil]
   have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map, List.map_map]; rfl
   rw [e2]
   apply ih
   ·intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply Qnq (hL x hx)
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
theorem QeZ {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset)
  (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 != w.tt.testBit (Qav ps ns)[r].2) else false)
  (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 && !w.tt.testBit (Qav ps ns)[r].2) else false) :
  QfF fuel ns.length (Nat.xor (Qaj ps.length ns.length) (QaF ps.length ns.length)) (QaF ps.length ns.length)
   (Nat.sub (Nat.pow 2 ns.length) 1) (Qaj ps.length ns.length) (Qae ns.length ps.length) D ws = true := by
 have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
   (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
  intro r hr
  have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have b : r % ns.length < ns.length := Nat.mod_lt _ hd
  have e := Qcj a b
  have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
  refine ⟨by rw [QaL]; exact hr, ?_⟩
  rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
  congr 1; exact er.symm
 have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [Qcb, h0 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaL]; exact hc)] at hr; exact Bool.noConfusion hr
 have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [Qcb, Qfc, h0 w hw, h1 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaL]; exact hc), dite_eq_right (by rw [QaL]; exact hc)] at hr; exact Bool.noConfusion hr
 have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [Qcb, h0 w hw, dite_eq_left h, e]; rfl
 have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := aV r hr
  rw [Qcb, Qfc, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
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
 unfold QfF
 rw [Qct, Qnr, Qfh, List.append_nil]

 have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
   (Nat.shiftRight (ndf (Qan ws).1 (Qan ws).2) D).testBit r = true →
   (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
    ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
  intro w hw r hN hs hU
  rw [Qcb, Qb0, Bool.and_eq_true] at hU
  have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
   intro t ht hb
   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
   by_contra bD
   have := QcX hu hw (fun e => bD (by rw [e])) (es u hu r hb hN) hs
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
 apply QeB hd (qdOf q)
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
     rw [QaN, Bool.and_eq_true] at hr'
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
    rw [Qa3, hp]; rfl
  ·intro hk r hr hs
   show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
   have hp := (em w hw r hr).trans hs
   have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
    cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
    ·obtain ⟨r', hr'⟩ := bne0 h
     rw [QaN, Bool.and_eq_true] at hr'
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
    rw [Qa3, hp, Bool.or_true]
 ·intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
 all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem Qe5 {M ac k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (hf : ∀ v ∈ ws, WWF M (QaR M ac (List.range 36)) lanes v)
  (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaR M ac (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdv M ac k ws = true := by
 unfold Qdv
 simp only [Qa4]
 cases hb : Nat.beq k (Nat.succ (lenW ws))
 ·rfl
 ·obtain ⟨q⟩ := h hb
  have e1 : QcC (Qa2 M ac (List.range 36)).length
    (Nat.xor (Qaj (Qbl M ac (List.range 36)).length (Qa2 M ac (List.range 36)).length) (QaF (Qbl M ac (List.range 36)).length (Qa2 M ac (List.range 36)).length))
    (QaF (Qbl M ac (List.range 36)).length (Qa2 M ac (List.range 36)).length) (Nat.sub (Nat.pow 2 (Qa2 M ac (List.range 36)).length) 1)
    (Qaj (Qbl M ac (List.range 36)).length (Qa2 M ac (List.range 36)).length)
    (preD (Qbl M ac (List.range 36)).length (Qa2 M ac (List.range 36)).length) ws = true := by
   rw [Qe6]; exact Qe8 (QeF q hf)
  rw [e1]
  cases hd : Nat.ble 1 (Qa2 M ac (List.range 36)).length
  ·rfl
  replace hd := Nat.ble_eq.mp hd
  show QfF 4 _ _ _ _ _ _ _ ws = true
  have e0 : QaG M ac (List.range 36) = Qav (Qbl M ac (List.range 36)) (Qa2 M ac (List.range 36)) := rfl
  have q' : Q2Fact (Qav (Qbl M ac (List.range 36)) (Qa2 M ac (List.range 36))) (ws.map W.tt).toFinset :=
   ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
  refine QeZ (ps := Qbl M ac (List.range 36)) (ns := Qa2 M ac (List.range 36)) hd 4 q' ?_ ?_
  ·intro w hw r
   have := QaM (Qcy (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdL] at this
   exact this
  ·intro w hw r
   have := QaC (Qcy (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdL] at this
   exact this

def PQ (M t p q : ℕ) : Prop := M.testBit p = true ∧ t.testBit p = true ∧ M.testBit q = true ∧ t.testBit q = false

structure Own (M t : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (pol : ℕ → Bool) : Prop where
 mem : ∀ p q, PQ M t p q → f p q ∈ s ∧ QDir (pol (f p q)) (f p q) p q
 rect : ∀ p q p' q', PQ M t p q → PQ M t p' q' → f p q = f p' q' → f p q' = f p q
theorem Qny {M a b z : ℕ} (hz : z ∈ bopM M a b) (e : Bool) :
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
theorem QeH {M t a b z : ℕ} {r : Finset ℕ} {f' : ℕ → ℕ → ℕ} {pol' : ℕ → Bool}
  (na : a ∉ r) (nb : b ∉ r) (aT : a ≠ b) (hz : z ∈ bopM M a b) (old : Own M t (insert z r) f' pol') :
  ∃ f, Own M t (insert a (insert b r)) f (fun w => if w = a ∨ w = b then pol' z else pol' w) := by
 obtain ⟨D, hD, hc⟩ := Qny hz (pol' z)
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
  rcases h with ⟨s', ⟨A, r, bB, aU, hs, rfl⟩, ht⟩
  have bN : z ∉ r := fun hm => aU (hs ▸ Finset.mem_union_right _ hm)
  have fc := QaB ht
  have hi := Finset.card_insert_of_notMem bN
  rw [hi] at fc
  rw [List.length_cons] at hc
  rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hb1 := Finset.card_insert_le b r
   have ha1 := Finset.card_insert_le a (insert b r)
   rw [← aD] at ha1
   have na : a ∉ r := fun ha => by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at aD; rw [aD] at hc; omega
   have nb : b ∉ r := fun hb => by
    rw [Finset.insert_eq_of_mem hb] at aD; have := Finset.card_insert_le a r; rw [aD] at hc; omega
   obtain ⟨f', fg⟩ := ih ht (by rw [hi]; omega)
   obtain ⟨f, hf⟩ := QeH na nb aT hz fg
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
  rcases h with ⟨s', ⟨A, r, bB, aU, hs, rfl⟩, ht⟩
  have bN : z ∉ r := fun hx => aU (hs ▸ Finset.mem_union_right _ hx)
  have fc := QaB ht
  have hi := Finset.card_insert_of_notMem bN
  rw [hi] at fc
  rw [List.length_cons] at hc
  rcases bB with ⟨a, b, aT, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have aD : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hm' : ∀ w ∈ insert z r, ¬ QDir true w p0 q0 := by
    intro w hw hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    ·rcases Qdt hz hq with h | h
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
     obtain ⟨f, hf⟩ := QeH ha hb aT hz fg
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
theorem Qdy (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) : ∀ (ws : List W) (acc : List ℕ) (a b : ℕ), ∃ A B,
  covK g k ws acc a b = k ((ws.map g).reverse ++ acc) A B ∧
  (∀ r, A.testBit r = true ↔ a.testBit r = true ∨ ∃ w ∈ ws, (g w).testBit r = true) ∧
  (∀ r, B.testBit r = false → b.testBit r = false ∧ (a.testBit r = true → ∀ w ∈ ws, (g w).testBit r = false) ∧
   ∀ w ∈ ws, ∀ w' ∈ ws, (g w).testBit r = true → (g w').testBit r = true → w = w')
 | [], acc, a, b => ⟨a, b, rfl, by simp, by simp⟩
 | w :: ws, acc, a, b => by
  obtain ⟨A, B, h1, h2, h3⟩ := Qdy g k ws (g w :: acc) (Nat.lor a (g w)) (Nat.lor b (Nat.land a (g w)))
  refine ⟨A, B, ?_, ?_, ?_⟩
  ·have e : covK g k (w :: ws) acc a b = stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' =>
    stT (Nat.lor a x) fun a' => covK g k ws (x :: acc) a' b' := rfl
   rw [e, Qa4, Qa4, Qa4, h1]; simp
  ·intro r
   rw [h2, Qa3, Bool.or_eq_true]
   simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  ·intro r hr
   obtain ⟨g1, g2, g3⟩ := h3 r hr
   rw [Qa3, Bool.or_eq_false_iff, QaN] at g1
   obtain ⟨g1, g4⟩ := g1
   have g5 : (g w).testBit r = true → ∀ w' ∈ ws, (g w').testBit r = false := fun h =>
    g2 (by rw [Qa3, h, Bool.or_true])
   refine ⟨g1, fun ha => ?_, ?_⟩
   ·rw [ha, Bool.true_and] at g4
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    ·exact g4
    ·exact g2 (by rw [Qa3, ha, Bool.true_or]) w' hw'
   ·intro u hu v hv h h'
    rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
    ·rfl
    ·exact absurd h' (by rw [g5 h v hv1]; exact Bool.false_ne_true)
    ·exact absurd h (by rw [g5 h' u hu1]; exact Bool.false_ne_true)
    ·exact g3 u hu1 v hv1 h h'
theorem Qdh {n d U : ℕ} (hd : 0 < d) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r) :
  ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), (xs.map Prod.fst).Nodup →
   (∀ p ∈ xs, ∀ r, p.2.testBit r = true → U.testBit r = true → r < n * d ∧ F r = p.1) →
   (∀ p ∈ xs, ∀ r, acc.testBit r = true → F r ≠ p.1) →
   hDis d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qae d n) U (xs.map Prod.snd) acc = true
 | [], _, _, _, _ => rfl
 | p :: xs, acc, hn, h1, h2 => by
  rw [List.map_cons, List.nodup_cons] at hn
  have e : ∀ L H cm RS, hDis d L H cm RS U ((p :: xs).map Prod.snd) acc = stT (Nat.land p.2 U) fun f =>
   Bool.rec (motive := fun _ => Bool)
    (stT (Nat.land (rowS d L H cm f) (colS d cm RS f)) fun h =>
     Bool.rec (motive := fun _ => Bool) false (stT (Nat.lor acc h) (hDis d L H cm RS U (xs.map Prod.snd))) (Nat.beq (Nat.land acc h) 0))
    (hDis d L H cm RS U (xs.map Prod.snd) acc) (Nat.beq f 0) := fun _ _ _ _ => rfl
  rw [e, Qa4]
  cases hf : Nat.beq (Nat.land p.2 U) 0
  ·show stT _ _ = true
   rw [Qa4]
   have hh : ∀ r, (Nat.land (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) (Nat.land p.2 U))).testBit r = true → F r = p.1 := by
    intro r h
    rw [QaN, Bool.and_eq_true] at h
    obtain ⟨_, r1, e1, b1⟩ := Qek hd h.1
    obtain ⟨_, r2, e2, b2⟩ := Qew hd h.2
    rw [QaN, Bool.and_eq_true] at b1 b2
    obtain ⟨l1, f1⟩ := h1 p List.mem_cons_self r1 b1.1 b1.2
    obtain ⟨l2, f2⟩ := h1 p List.mem_cons_self r2 b2.1 b2.2
    have := hr r1 r2 l1 l2 (f1.trans f2.symm)
    rw [e1, e2, Nat.mul_comm, Nat.div_add_mod] at this
    exact this.trans f1
   have hz : Nat.beq (Nat.land acc (Nat.land (rowS d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qae d n) (Nat.land p.2 U)))) 0 = true := by
    by_contra hc
    obtain ⟨r, hr'⟩ := bne0 (Bool.eq_false_iff.mpr hc)
    rw [QaN, Bool.and_eq_true] at hr'
    exact h2 p List.mem_cons_self r hr'.1 (hh r hr'.2)
   rw [hz]
   show stT _ _ = true
   rw [Qa4]
   refine Qdh hd F hr xs _ hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
   intro q hq r h
   rw [Qa3, Bool.or_eq_true] at h
   rcases h with h | h
   ·exact h2 q (List.mem_cons_of_mem _ hq) r h
   ·intro he
    exact hn.1 (List.mem_map.mpr ⟨q, hq, by rw [← he, hh r h]⟩)
  ·exact Qdh hd F hr xs acc hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
theorem Qc8 {n d : ℕ} (hd : 0 < d) {ws : List W} {g : W → ℕ} (aR : (ws.map W.tt).Nodup) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r)
  (hB : ∀ w ∈ ws, ∀ r, (g w).testBit r = true → r < n * d)
  (hO : ∀ r < n * d, ∃ w ∈ ws, w.tt = F r ∧ (g w).testBit r = true) :
  covK g (rEnd d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1) (Qaj n d) (Qae d n)) ws [] 0 0 = true := by
 obtain ⟨A, B, h1, h2, h3⟩ := Qdy g (rEnd d (Nat.xor (Qaj n d) (QaF n d)) (QaF n d) (Nat.sub (Nat.pow 2 d) 1)
  (Qaj n d) (Qae d n)) ws [] 0 0
 rw [h1, List.append_nil]
 unfold rEnd
 have hA : Nat.beq A (Qaj n d) = true := by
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
 rw [Qa4]
 have e : (ws.map g).reverse = ((ws.map fun w => (w.tt, g w)).reverse).map Prod.snd := by simp [List.map_reverse, Function.comp_def]
 rw [e]
 apply Qdh hd F hr
 ·rw [List.map_reverse, List.nodup_reverse]; simpa [Function.comp_def] using aR
 ·intro p hp r h hU
  rw [List.mem_reverse, List.mem_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hl := hB w hw r h
  rw [Qb0, Bool.and_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨w0, dt, e0, b0⟩ := hO r hl
  have := (h3 r hU.2).2.2 w hw w0 dt h b0
  exact ⟨hl, by rw [← e0, this]⟩
 ·intro p _ r h; simp at h
theorem Qqw {D U : ℕ} (w : W) (r : ℕ) : (gCol D U w).testBit r =
    (((gPos D w).testBit r && !((Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) != 0)) ||
     ((Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r && !((Nat.land (gPos D w) U) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gCol vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not]
  cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 <;> simp [Qa3]
theorem QjS {D V : ℕ} (g : W → ℕ) (w : W) (r : ℕ) : (gNx D V g w).testBit r =
    ((((g w).testBit r && (gPos D w).testBit r) && !((Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) != 0)) ||
     (((g w).testBit r && (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r) && !((Nat.land (Nat.land (g w) (gPos D w)) V) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gNx vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not, Qa4, ← QaN, ← QaN]
  cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight w.s0 D)) V) 0 <;>
    cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) 0 <;> simp [Qa3]
theorem rr_of {M t k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W} {zs : List ℕ} (aR : (ws.map W.tt).Nodup)
  (hf : ∀ v ∈ ws, WWF M (QaR M t (List.range 36)) lanes v)
  (hp : ∀ pq ∈ QaR M t (List.range 36), PQ M t pq.1 pq.2)
  (h : Qam (bopM M) (uopM M) t zs (ws.map W.tt).toFinset) (bu : zs.length ≤ k)
  (hQ : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaR M t (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdu (2 ^ (QaR M t (List.range 36)).length - 1) M t k ws = true := by
 have cF : (ws.map W.tt).toFinset.card = ws.length := by
  rw [List.toFinset_card_of_nodup aR, List.length_map]
 have hc := QaB h
 rw [cF] at hc
 have e0 : QaG M t (List.range 36) = Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36)) := rfl
 have b1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (preD (Qbl M t (List.range 36)).length (Qa2 M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36)))[r].1 !=
    w.tt.testBit (Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaM (Qcy (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdL] at this
  exact this
 have b0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (preD (Qbl M t (List.range 36)).length (Qa2 M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36)))[r].1 &&
    !w.tt.testBit (Qav (Qbl M t (List.range 36)) (Qa2 M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaC (Qcy (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdL] at this
  exact this
 have pq : ∀ p ∈ Qbl M t (List.range 36), ∀ q ∈ Qa2 M t (List.range 36), PQ M t p q := by
  intro p hp q hq
  simp only [Qbl, Qa2, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp hq
  exact ⟨hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩
 generalize hD : preD (Qbl M t (List.range 36)).length (Qa2 M t (List.range 36)).length = D at b1 b0

 have key : 0 < (Qa2 M t (List.range 36)).length → ∀ f pol, Own M t (ws.map W.tt).toFinset f pol →
   ((∀ w, pol w = true) → rrG Qff M t ws = true) ∧ rrG Qfe M t ws = true := by
  intro hd f pol ho
  have hb : Nat.ble 1 (Qa2 M t (List.range 36)).length = true := Nat.ble_eq.mpr hd
  unfold rrG Qff Qfe
  simp only [Qa4]
  rw [hb, hD]
  generalize hps : Qbl M t (List.range 36) = ps at b1 b0 pq hd
  generalize hns : Qa2 M t (List.range 36) = ns at b1 b0 pq hd
  have aV : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
    (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∧
    PQ M t (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
   have b : r % ns.length < ns.length := Nat.mod_lt _ hd
   have e := Qcj a b
   have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
   rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
   exact ⟨by rw [QaL]; exact hr, by congr 1; exact er.symm, pq _ (List.getElem_mem a) _ (List.getElem_mem b)⟩
  have lt0 : ∀ w ∈ ws, ∀ r, (gPos D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gPos, Qcb, b0 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaL]; exact hc)] at hr; exact Bool.noConfusion hr
  have lt1 : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gAll, Qcb, b1 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaL]; exact hc)] at hr; exact Bool.noConfusion hr
  have e0 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gPos D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gPos, Qcb, b0 w hw, dite_eq_left h, e]
  have e1 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gAll D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) != w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := aV r hr
   rw [gAll, Qcb, b1 w hw, dite_eq_left h, e]
  have em : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = ((gAll D w).testBit r ^^ (gPos D w).testBit r) := by
   intro w _ r; rw [Qcb, Qfc, gAll, gPos, Qcb, Qcb]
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
   refine Qc8 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec lt0 ?_
   intro r hr
   obtain ⟨w, hw, e, q⟩ := own r hr
   refine ⟨w, hw, e, ?_⟩
   rw [jf] at q
   rw [e0 w hw r hr, q.1, q.2]; rfl
  ·obtain ⟨A, B, c1, c2, c3⟩ := Qdy (gAll D) (fun _ a b => stT (ndf a b) fun U =>
    Bool.rec (motive := fun _ => Bool) false
     (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd ns.length (Nat.xor (Qaj ps.length ns.length) (QaF ps.length ns.length)) (QaF ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qaj ps.length ns.length) (Qae ns.length ps.length)) ws [] 0 0) ws [] 0 0)
     (covK (gCol D U) (rEnd ns.length (Nat.xor (Qaj ps.length ns.length) (QaF ps.length ns.length)) (QaF ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qaj ps.length ns.length) (Qae ns.length ps.length)) ws [] 0 0)) ws [] 0 0
   show covK (gAll D) _ ws [] 0 0 = true
   simp only [Qa4] at c1 ⊢
   rw [c1]
   have un : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → (ndf A B).testBit r = true →
     r < ps.length * ns.length ∧ QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    have hl := lt1 w hw r h
    rw [Qb0, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q⟩ := own r hl
    have b : (gAll D w0).testBit r = true := by
     rw [e1 w0 dt r hl, q.1, q.2]; cases pol w0.tt <;> rfl
    rw [(c3 r hU.2).2.2 w hw w0 dt h b]
    exact ⟨hl, q⟩
   have nz : ∀ x : ℕ, (x != 0) = true → ∃ r, x.testBit r = true := fun x hx =>
    Nat.exists_testBit_of_ne_zero (by simpa using hx)
   have fh : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → r < ps.length * ns.length := by
    intro w hw r h
    rw [Qqw, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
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
    rw [Qqw]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (gPos D w) (ndf A B) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaN, Bool.and_eq_true] at h1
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
      rw [QaN, Bool.and_eq_true, em w hw] at h1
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
   have g2 := Qc8 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec fh (fun r hr => by
    obtain ⟨w, hw, e, _, b⟩ := jg r hr; exact ⟨w, hw, e, b⟩)
   rw [g2]
   obtain ⟨A', B', c1', _, c3'⟩ := Qdy (gCol D (ndf A B)) (fun _ a b => stT (ndf a b) fun V =>
    covK (gNx D V (gCol D (ndf A B))) (rEnd ns.length (Nat.xor (Qaj ps.length ns.length) (QaF ps.length ns.length)) (QaF ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qaj ps.length ns.length) (Qae ns.length ps.length)) ws [] 0 0) ws [] 0 0
   show covK (gCol D (ndf A B)) _ ws [] 0 0 = true
   simp only [Qa4] at c1' ⊢
   rw [c1']
   have un' : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → (ndf A' B').testBit r = true →
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    rw [Qb0, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, dt, _, q, b⟩ := jg r (fh w hw r h)
    rw [(c3' r hU.2).2.2 w hw w0 dt h b]
    exact q
   refine Qc8 hd aR (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) ec ?_ ?_
   ·intro w hw r h
    rw [QjS, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact fh w hw r h.1.1
   ·intro r hr
    obtain ⟨w, hw, e, q, b⟩ := jg r hr
    refine ⟨w, hw, e, ?_⟩
    rw [QjS, b, Bool.true_and, Bool.true_and]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (gPos D w)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaN, QaN, Bool.and_eq_true, Bool.and_eq_true] at h1
      have s0 := h1.1.2
      rw [e0 w hw r1 (fh w hw r1 h1.1.1), Bool.and_eq_true, Bool.not_eq_true'] at s0
      have := (un' w hw r1 h1.1.1 h1.2).1
      rw [hq, s0.1] at this; exact Bool.noConfusion this
     rw [z, em w hw, e1 w hw r hr, e0 w hw r hr, q.1, q.2]; simp
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaN, QaN, Bool.and_eq_true, Bool.and_eq_true, em w hw] at h1
      have l1 := fh w hw r1 h1.1.1
      have s1 := h1.1.2
      rw [e1 w hw r1 l1, e0 w hw r1 l1] at s1
      have := un' w hw r1 h1.1.1 h1.2
      rw [hq] at this
      rw [this.1, this.2] at s1; exact Bool.noConfusion s1
     rw [z, e0 w hw r hr, q.1, q.2]; simp
 have nd : ∀ T, (0 < (Qa2 M t (List.range 36)).length → rrG T M t ws = true) → rrG T M t ws = true := by
  intro T h
  by_cases hd : 0 < (Qa2 M t (List.range 36)).length
  ·exact h hd
  ·have hb : Nat.ble 1 (Qa2 M t (List.range 36)).length = false := by
    rw [Bool.eq_false_iff]; intro hh; exact hd (Nat.ble_eq.mp hh)
   unfold rrG; simp only [Qa4]; rw [hb]
 unfold Qdu
 rw [Qa4]
 cases h0 : Nat.beq (Nat.succ k) (lenW ws)
 ·cases h1 : Nat.beq k (lenW ws)
  ·exact Qe5 hf hQ
  ·cases h2 : Nat.beq (Qau false ws) (2 ^ (QaR M t (List.range 36)).length - 1)
   ·apply nd; intro hd
    rw [QdR, Nat.beq_eq] at h1

    have ex : ∃ pq ∈ QaR M t (List.range 36), ∀ w ∈ ws, ¬ QDir true w.tt pq.1 pq.2 := by
     by_contra hc
     push_neg at hc
     have : Qau false ws = 2 ^ (QaR M t (List.range 36)).length - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [QbQ, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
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
    obtain ⟨pq', fF, iQ⟩ := ex
    have hm : ∀ w ∈ (ws.map W.tt).toFinset, ¬ QDir true w pq'.1 pq'.2 := by
     intro w hw
     rw [List.mem_toFinset, List.mem_map] at hw
     obtain ⟨u, hu, rfl⟩ := hw
     exact iQ u hu
    by_cases hz : zs.length = k
    ·obtain ⟨f, pol, ho⟩ := own1 (hp _ fF) h (by rw [cF]; omega) hm
     exact (key hd f pol ho).2
    ·obtain ⟨f, ho⟩ := own0 h (by rw [cF]; omega)
     obtain ⟨m, q⟩ := ho.mem _ _ (hp _ fF)
     exact (hm _ m q).elim
   ·rfl
 ·rw [QdR, Nat.beq_eq] at h0
  apply nd; intro hd
  obtain ⟨f, ho⟩ := own0 h (by rw [cF]; omega)
  exact (key hd f _ ho).1 (fun _ => rfl)
theorem Qd5 {M ac : ℕ} {avM_fn : ℕ → Finset ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (dj : ac ≠ 0) (dk : ac ≠ M)
  (hp : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ ac.testBit pq.2 = false)
  (ed : ad = QaR M ac (List.range 36))
  (bL : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbY (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
   (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M ad lanes w) →
   QbZ avM_fn lanes k pz ws →
   Qb8 (bopM M) (uopM M) ac ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k →
   QbO M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) k ls pz ws = true := by
 intro k; induction k with
 | zero =>
  intro ls pz zs ws aR _ _ aO bu
  have cC : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cC
  obtain ⟨x, rfl, hx⟩ := Qbf aR aO
  simp [QbO, Qef, hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws aR _ _ aO bu
   exact Qcp aR (QaI aO) bu
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws aR bv _ aO bu
    exact Qdn aR (fun w hw => (bv w hw).sub) dj dk (QaI aO) bu
   | succ k =>
    intro ls pz zs ws aR bv ax aO bu
    change (Qep (2 ^ ad.length - 1) M ac (k + 3) ws && QfD M ac (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)
     (QbO M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)) ls pz ws) = true
    rw [Bool.and_eq_true]
    constructor
    ·have cF : (ws.map W.tt).toFinset.card = ws.length := by
      rw [List.toFinset_card_of_nodup aR, List.length_map]
     subst ed
     refine (Qe4 _ _ _ _ _).trans (rr_of aR bv hp (QaI aO) bu fun hq => ?_)
     rw [QdR, Nat.beq_eq] at hq
     exact Qe1 hp (QaI aO) (by omega)
    ·have i4 := Qfd M ac (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)
      (QbO M ac (M ^^^ ac) (2 ^ ad.length - 1) (Qao lanes.length) (k + 2)) ⟨ls, pz, ws⟩
     rw [i4, Bool.or_eq_true]
     by_cases hg : ws.map W.tt = [ac]
     ·left; simp [Qef, hg]
     ·right; rw [List.any_eq_true]
      obtain ⟨c, hc, zs', c4, cA, aP, hX, hY⟩ := Qfp hp bL aR bv ax aO bu hg
      exact ⟨c, hc, ih c.ls c.pz zs' c.ws cA aP hX hY c4⟩
def QaX (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * QaX tt ag
def QaW (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: ag => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * QaW tt ag
lemma Qde (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdT (QaX tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
 induction lanes with
 | nil => exact ⟨by simp [QaX], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaX
  have gj : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qay]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaX tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
    rw [hm]; refine ⟨gj, fun he => ?_⟩
    simpa [Nat.beq_eq, Qbb] using he
   | succ l =>
    rw [Qaz]
    have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaX tt ag) / 64 =
      QaX tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qdd (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdT (QaW tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
 induction lanes with
 | nil => exact ⟨by simp [QaW], fun l hl => by simp at hl⟩
 | cons p ag ih =>
  unfold QaW
  have gj : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qay]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaW tt ag) % 64 =
      (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
    rw [hm]; refine ⟨gj, fun he => ?_⟩
    simpa [Nat.beq_eq, Qbb] using he
   | succ l =>
    rw [Qaz]
    have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaW tt ag) / 64 =
      QaW tt ag := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qfo {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (bv : ∀ w ∈ ws, WWF M ad lanes w) (aI : ws.length ≤ 63) :
  sumC ws < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qaf (sumC ws) l = Qal ws l ∧ Qal ws l ≤ ws.length := by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, Qal, QcA], by simp [Qal]⟩⟩
 | cons w ag ih =>
  have bs := bv w (by simp)
  have aG : ∀ x ∈ ag, WWF M ad lanes x := fun x hx => bv x (List.mem_cons_of_mem _ hx)
  have ⟨hZ, eQ⟩ := ih aG (by simp only [List.length_cons] at aI; omega)
  have ef := QaU bs
  have du := Qb3 lanes.length w.c (sumC ag) ef.1 hZ (fun l hl => by
   have := (ef.2 l hl).1; have := (eQ l hl).1; have := (eQ l hl).2
   simp only [List.length_cons] at aI; omega)
  refine ⟨du.1, fun l hl => ?_⟩
  change Qaf (w.c + sumC ag) l = Qaf w.c l + Qal ag l ∧
   Qaf w.c l + Qal ag l ≤ ag.length + 1
  rw [du.2 l hl, (eQ l hl).1]
  have := (ef.2 l hl).1; have := (eQ l hl).2
  exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 374682571
lemma QjR : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma Qbw (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
 rw [QjR, Nat.testBit_two_pow_sub_one]
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Qeg (M : ℕ) (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
 Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
 Nat.beq w.lo (loOf ad w.tt) && Nat.beq w.hi (hiOf ad w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (QaX w.tt lanes) && Nat.beq w.b (QaW w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOf ad w
 let hi := hiOf ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaX w lanes
 let b := QaW w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def Qbi : List ℕ → List ℕ → List ℕ
 | [], acc => acc.reverse
 | x :: xs, acc => if acc.contains x then Qbi xs acc else Qbi xs (x :: acc)
lemma Qfy {M : ℕ} {ad : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (h : Qeg M ad lanes w = true) : WWF M ad lanes w := by
 unfold Qeg at h
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Qbb, QaT, Qec] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a6, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
 refine ⟨a6, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
 ·rw [ha]; exact Qde w.tt lanes
 ·rw [hb]; exact Qdd w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem QeQ (W : List (List Bool)) (i r : ℕ) :
  (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem QaS (W : List (List Bool)) (i r : ℕ) :
  (beh W i).testBit r = (W.getD r []).getD i false := by
 rw [beh, QcI, QeQ]
theorem QdC {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
 exact List.getElem_mem h
theorem QdD {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
 simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem QeO {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
  (step w g).getD i false = w.getD i false := by
 simp only [step, List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 ·rw [List.getElem?_append_left h]
 ·rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem QeP {w : List Bool} {g : Gate} :
  (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
 simp [step, List.getD_eq_getElem?_getD]
theorem QdQ (W : List (List Bool)) (g : Gate) (r : ℕ) :
  (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < W.length
 ·simp [h]
 ·simp [h]
theorem Qe9 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
  (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaS, QaS, QdQ]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]; rw [QeO (by rw [hl _ (QdC h)]; exact hi)]
 ·simp only [h, ↓reduceIte]; rw [QdD (Nat.le_of_not_lt h)]
theorem Qfz {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
  (hi : L ≤ i) : beh W i = 0 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaS, Nat.zero_testBit]
 by_cases h : r < W.length
 ·exact List.getD_eq_default _ _ (by rw [hl _ (QdC h)]; exact hi)
 ·rw [QdD (Nat.le_of_not_lt h)]; rfl
theorem Qm5 {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
  (beh W i).testBit r = false := by
 rw [QaS, QdD (by omega)]; rfl
lemma QeM {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_land, Qbw]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma Qfl {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Qbw]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def Qe3 (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem Qcm {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (g : Gate) (z : ℕ)
  (hz : ∀ r, (r < NM → z.testBit r =
    g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
   (NM ≤ r → z.testBit r = false)) :
  beh (W.map (fun w => step w g)) L = z := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaS, QdQ]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]
  have := QeP (w := W.getD r []) (g := g)
  rw [hl _ (QdC h)] at this
  rw [this, (hz r).1 (hN ▸ h)]
 ·simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem Qfw {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (av : Finset ℕ) (ax : ∀ i, Qaw CELL_FULL av (beh W i))
  (g : Gate) (hg : Qe3 g) :
  ∃ z, (Qaw CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
    (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
   beh (W.map (fun w => step w g)) L = z := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨iz, aI⟩ := hg
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at iz
 simp only at aI
 have hi := Qm5 hN
 have i0 : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [Qbw]; simp; omega
 have eR : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [Qbw]; simp; omega
 match inputs, aI with
 | [], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qcm hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
  ·refine ⟨0, Or.inl (Or.inl rfl), Qcm hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qcm hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [eR r hr, GateOp.eval], i0 r⟩
 | [i], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i, Or.inl (ax i), Qcm hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaS, GateOp.eval], hi i r⟩
  ·refine ⟨beh W i, Or.inl (ax i), Qcm hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaS, GateOp.eval], hi i r⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qcm hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaS, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | [i, j], _ =>
  rcases iz with rfl | rfl | rfl
  ·refine ⟨beh W i &&& beh W j, ?_, Qcm hl hN _ _ ?_⟩
   ·by_cases cC : beh W i &&& beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i &&& beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·simp [jh] at cC
      ·left; rw [hi1, Nat.and_comm, QeM (hi j)]; exact ax j
      ·rcases ax j with ji | hj1 | hjm
       ·simp [ji] at cC
       ·left; rw [hj1, QeM (hi i)]; exact ax i
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.and_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaS, GateOp.eval], fun hr => by simp [hi i r hr]⟩
  ·refine ⟨beh W i ||| beh W j, ?_, Qcm hl hN _ _ ?_⟩
   ·by_cases cC : beh W i ||| beh W j = 0
    ·exact Or.inl (Or.inl cC)
    ·by_cases bR : beh W i ||| beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl bR))
     ·rcases ax i with jh | hi1 | him
      ·left; rw [jh, Nat.zero_or]; exact ax j
      ·rw [hi1, Nat.or_comm, Qfl (hi j)] at bR; exact absurd rfl bR
      ·rcases ax j with ji | hj1 | hjm
       ·left; rw [ji, Nat.or_zero]; exact ax i
       ·rw [hj1, Qfl (hi i)] at bR; exact absurd rfl bR
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.or_self]; exact ax j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, cC, bR⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaS, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qcm hl hN _ _ ?_⟩
   ·rcases ax i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases cC : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl cC)
     ·by_cases bR : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl bR))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, cC, bR⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, eR r hr, QaS, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, i0 r hr, hi i r hr]⟩
 | _ :: _ :: _ :: _, h => simp at h
def QdB (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem Qfq (gs : List Gate) :
  ∀ W, QdB gs W = W.map (fun w => gs.foldl step w) := by
 induction gs with
 | nil => intro W; simp [QdB]
 | cons g gs ih => intro W; show QdB gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem QfC {t : ℕ} (gs : List Gate) (hg : ∀ g ∈ gs, Qe3 g)
  (dj : t ≠ 0) (dk : t ≠ CELL_FULL) :
  ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
   (∀ i, Qaw CELL_FULL av (beh W i)) → ∀ o, beh (QdB gs W) o = t →
   QbY (bopM CELL_FULL) (uopM CELL_FULL) t gs.length av := by
 induction gs with
 | nil =>
  intro L W av _ _ ax o ho
  rcases (ho ▸ ax o) with h0 | h1 | hmem
  ·exact absurd h0 dj
  ·exact absurd h1 dk
  ·exact hmem
 | cons g gs ih =>
  intro L W av hl hN ax o ho
  obtain ⟨z, hz, jj⟩ := Qfw hl hN av ax g (hg g (by simp))
  have jk : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
   intro w hw; obtain ⟨w0, dt, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 dt]
  have dZ : (W.map (fun w => step w g)).length = NM := by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a, ha, b, hb, aT, hz⟩ | ⟨a, ha, hz⟩
  ·have aL : ∀ i, Qaw CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact hin
    ·rw [Qe9 hl g hi]; exact ax i
   exact Or.inl (ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ av jk dZ aL o ho)
  ·have aL : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe9 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inl ⟨a, ha, b, hb, aT, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
  ·have aL : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [jj]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe9 hl g hi]
     rcases ax i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inr ⟨a, ha, z, hz,
    ih (fun g ia => hg g (List.mem_cons_of_mem _ ia)) (L + 1) _ (insert z av) jk dZ aL o ho⟩)
def QaO (i j w : Nat) : Nat :=
 if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem Qdm (i j w k : Nat) :
  (QaO i j w).testBit k = w.testBit (Equiv.swap i j k) := by
 by_cases eqij : i = j
 ·subst j
  simp [QaO]
 by_cases ki : k = i
 ·subst k
  simp only [Equiv.swap_apply_left]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaO, if_pos h] using h
  ·simp only [QaO, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.true_or]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 by_cases kj : k = j
 ·subst k
  simp only [Equiv.swap_apply_right]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaO, if_pos h] using h.symm
  ·simp only [QaO, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.or_true]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 ·rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  unfold QaO
  split
  ·rfl
  ·simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
    Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def Qah : List (Nat × Nat) → Nat → Nat
 | [], w => w
 | (i,j)::xs, w => QaO i j (Qah xs w)
def Qci : List (Nat × Nat) → Equiv.Perm Nat
 | [] => Equiv.refl _
 | (i,j)::xs => (Equiv.swap i j).trans (Qci xs)
theorem Qbc (xs : List (Nat × Nat)) (w k : Nat) :
  (Qah xs w).testBit k = w.testBit (Qci xs k) := by
 induction xs generalizing k with
 | nil => rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Qdm i j _ k).trans (ih _)
theorem Qdp (xs : List (Nat × Nat)) : Function.Injective (Qah xs) := by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩ := (Qci xs).surjective k
 simpa only [Qbc] using congrArg (fun z : Nat => z.testBit j) eq
theorem Qdq (xs : List (Nat × Nat)) (a b : Nat) :
  Qah xs (a &&& b) = Qah xs a &&& Qah xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qbc, Nat.testBit_land]
theorem QdO (xs : List (Nat × Nat)) (a b : Nat) :
  Qah xs (a ||| b) = Qah xs a ||| Qah xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qbc, Nat.testBit_lor]
theorem Qdo (xs : List (Nat × Nat)) (a b : Nat) :
  Qah xs (a ^^^ b) = Qah xs a ^^^ Qah xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qbc, Nat.testBit_xor]
theorem Qdb (xs : List (Nat × Nat)) : Qah xs 0 = 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [Qbc]
theorem QcY (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
  QbY (bopM m) (uopM m) g k s →
  QbY (bopM (Qah xs m)) (uopM (Qah xs m))
   (Qah xs g) k (s.image (Qah xs)) := by
 let f := Qah xs
 have fi : Function.Injective f := Qdp xs
 have z0 : f 0 = 0 := Qdb xs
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
    ·exact Finset.mem_insert.mpr (Or.inl (Qdq xs a b))
    ·rcases Finset.mem_singleton.mp h with rfl
     exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (QdO xs a b)))
   ·simpa only [Finset.image_insert] using ih _ next
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
    ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_singleton.mp member with rfl
    exact Finset.mem_singleton.mpr (Qdo xs m a)
   ·simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Qaq (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
 ¬ QbY (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)
def Qen : List ℕ → ℕ → List ℕ
 | [], _ => []
 | x :: xs, am => if am % 2 = 1 then x :: Qen xs (am / 2) else Qen xs (am / 2)
def inpA (am : ℕ) : List ℕ := Qen INP_ALL am
theorem Qj1 {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
 intro x hx
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
 exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem QcJ {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
  (h' : Qaq M A' k) : Qaq M A k :=
 fun hb => h' (Qby hb (Qj1 h))
theorem QcV {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
  (h' : Qaq M A' k) : Qaq M A k :=
 QcJ (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def QbH (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
 ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
  ¬ Qb8 (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S
theorem Qbq {M K : ℕ} {A : List ℕ} (h : QbH M A K []) :
  Qaq M A K := by
 intro hb
 obtain ⟨zs, bu, S, hS, aO⟩ := Qd8 hb
 exact h zs S bu hS (fun _ hr => nomatch hr) aO
theorem QdY (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
  (hA : A.all (fun a => a == w || A'.contains a) = true)
  (h1 : QbH M A' K req) (h2 : QbH M A K (w :: req)) : QbH M A K req := by
 intro zs S bu hS eS aO
 by_cases hw : w &&& M ∈ S
 ·refine h2 zs S bu hS ?_ aO
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr'
  ·exact hw
  ·exact eS r hr'
 ·refine h1 zs S bu ?_ eS aO
  intro x hx
  have j5 := hS hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at j5 ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := j5
  refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
  have hb := List.all_eq_true.mp hA a ha
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
  rcases hb with rfl | hmem
  ·exact absurd hx hw
  ·exact hmem
def Qb6 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def Qcv (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaR M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbi raw []).map (mkW ad lanes)
def QcE (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) : Bool :=
 let ad := QaR M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land TARGET_FULL M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qao lanes.length) &&
 Nat.beq aq (QaQ K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (Qeg M ad lanes) &&
 A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem Qd4 {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
  {A req : List ℕ}
  (dc : QcE M ac aw aj af aq K lanes inpw A = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (cp : ((inpw.sublists.filter (fun l => Qb6 M req l && Qbk aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !QbO M ac aw aj af K s.ls s.pz s.ws) = true) :
  QbH M A K req := by
 unfold QcE at dc
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, Qbb, Qec,
  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at dc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eg, bq⟩, ib⟩, ic⟩, gk⟩, gl⟩, eh⟩, gn⟩, hK13⟩, ej⟩,
  hnd_inpw⟩, hwf_inpw⟩, dy⟩, hsub_inpw⟩ := dc
 have dj : ac ≠ 0 := fun he => by simp [he] at ib
 have dk : ac ≠ M := fun he => by simp [he] at ic
 let ad := QaR M ac (List.range NM)
 have cq : ∀ pq ∈ ad, M.testBit pq.1 = true ∧ ac.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ ac.testBit pq.2 = false := Qei M ac (List.range NM)
 have cr : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ ac &&& p.1 ≠ 0 ∧ ac &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbY (bopM p.1) (uopM p.1) (ac &&& p.1) (p.2 - 1) (avMA p.1 A) := by
  intro p hp
  obtain ⟨⟨⟨⟨ek, jl⟩, jm⟩, jn⟩, _⟩ := ej p hp
  have de : ac &&& p.1 = TARGET_FULL &&& p.1 := by
   rw [bq, Nat.and_assoc, Nat.and_comm M p.1, ek]
  refine ⟨ek, ?_, ?_, jn, ?_⟩
  ·rw [de]; intro he; simp [he] at jl
  ·rw [de]; intro he; simp [he] at jm
  ·rw [de]; exact hL p hp
 have c5 : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
  intro p hp
  have hc := ej p hp
  exact ⟨hc.1.2, hc.2⟩
 intro zs S c6 gq eS aO
 rw [← bq] at aO
 let l := inpw.filter (fun w => decide (w.tt ∈ S))
 have gr : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
 have cG : (l.map W.tt).Nodup := by
  have ie : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
  exact hnd_inpw.sublist ie
 have cs : ∀ w ∈ l, WWF M ad lanes w := fun w hw =>
  Qfy (hwf_inpw w (List.mem_filter.mp hw).1)
 have fj : (l.map W.tt).toFinset = S := by
  ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  ·rintro ⟨w, ⟨_, fH⟩, rfl⟩; exact fH
  ·intro j6
   have fk := gq j6
   simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at fk
   rcases fk with ⟨⟨u, el, rfl⟩, ev, i1⟩
   rcases dy u el with (h0 | h1) | hmem
   ·exact absurd h0 ev
   ·exact absurd h1 i1
   ·obtain ⟨w, ig, fl⟩ := List.mem_map.mp hmem
    exact ⟨w, ⟨ig, fl.symm ▸ j6⟩, fl⟩
 have cv : Qb8 (bopM M) (uopM M) ac 0 zs (l.map W.tt).toFinset := fj ▸ aO
 have dz := QaI cv
 have eT : l.length ≤ K + 1 := by
  have := QaB dz
  rw [List.toFinset_card_of_nodup cG, List.length_map] at this; omega
 have jo := Qdc K lanes (by omega)
  (fun p hp => ⟨(c5 p hp).1, by have := (c5 p hp).2; omega⟩)
 have dl := Qfo cs (by omega)
 have dq := Qai lanes.length (QaQ K lanes) (sumC l) jo.1 dl.1 (fun idx bW => by
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bW]; exact List.getElem_mem bW
  have := c5 _ hmem
  rw [jo.2 idx bW, (dl.2 idx bW).1]; have := (dl.2 idx bW).2; omega)
 have en : QbZ (fun M' => avMA M' A) lanes K (aq - sumC l) l := by
  rw [gn]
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
  exact QbR (avM_fn := fun M' => avMA M' A) cr cG cs en dz c6
 have bD : l.isEmpty = false := by
  cases hl : l
  ·exfalso
   have h1 := Qbr cq cs dz
   rw [hl, Qcf] at h1
   have gv : 0 < ad.length := by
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
       rw [Nat.testBit_land, Qbw] at this; simp [hb'] at this; exact this
      rw [bq, Nat.testBit_land, ez, Bool.and_false]
    have gi : ∃ b < NM, M.testBit b = true ∧ ac.testBit b = false := by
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
       rw [Nat.testBit_land, Qbw] at this; simp [hb'] at this; exact this
      rw [bq, Nat.testBit_land, ez, Bool.and_false]
    obtain ⟨p, jn, hp2, hp3⟩ := dV
    obtain ⟨q, hq1, hq2, hq3⟩ := gi
    have hmem : (p, q) ∈ ad := by
     simp only [ad, QaR, List.mem_append]
     right
     simp only [QaG, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true']
     exact ⟨p, ⟨jn, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
    exact List.length_pos_of_mem hmem
   have hpow : 1 < 2 ^ ad.length := Nat.one_lt_pow (Nat.ne_of_gt gv) (by decide)
   omega
  ·rfl
 have bB : Qbk aj af aq K l = true := by
  unfold Qbk
  simp only [bD, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Qbb]
  refine ⟨⟨⟨eT, ii⟩, ?_⟩, ?_⟩
  ·rw [gl]
   cases aI : Nat.beq l.length (K + 1)
   ·simp only [Bool.not_false]; exact Qbr cq cs dz
   ·simp only [Bool.not_true]; exact Qbs cq cG cs dz c6 (Nat.beq_eq.mp aI)
  ·split_ifs with h
   ·rw [gl]; exact Qcs cq cG cs dz c6 h
   ·rfl
 have gw : Qb6 M req l = true := by
  simp only [Qb6, List.all_eq_true, Qbb, List.contains_iff_mem]
  intro r hr
  have j7 := eS r hr
  rw [← fj] at j7
  exact List.mem_toFinset.mp j7
 have eV : l ∈ inpw.sublists.filter (fun l => Qb6 M req l && Qbk aj af aq K l) :=
  List.mem_filter.mpr ⟨gr, by simp [gw, bB]⟩
 have h1 := Qd5 (avM_fn := fun M' => avMA M' A) dj dk cq rfl cr K 0
  (aq - sumC l) zs l cG cs en cv c6
 rw [← gk, ← gl, ← eh] at h1
 have h2 := List.all_eq_true.mp cp ⟨0, Nat.sub aq (sumC l), l⟩ (List.mem_map.mpr ⟨l, eV, rfl⟩)
 change !QbO M ac aw aj af K 0 (aq - sumC l) l = true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
 cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
  (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem Qpy (i j w : ℕ) : swF i j w = QaO i j w := by
 have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
  intro a
  change 1 &&& (w >>> a) = _
  rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
 unfold swF QaO
 rw [key i, key j]
 cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Qm9 (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = Qah xs w := by
 induction xs with
 | nil => rfl
 | cons p xs ih =>
  obtain ⟨i, j⟩ := p
  change swF i j (pgF xs w) = QaO i j (Qah xs w)
  rw [Qpy, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
 !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
 Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem Qfn (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
  (hc : tbC xs M M' A A' = true) (h : Qaq M' A' k) : Qaq M A k := by
 intro hb
 simp only [tbC, Bool.and_eq_true, Nat.beq_eq, Qm9, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := QcY xs M (TARGET_FULL &&& M) k (avMA M A) hb
 have hT' : Qah xs (TARGET_FULL &&& M) = TARGET_FULL &&& M' := hT
 rw [hM, hT'] at hb'
 refine h (Qby hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, Qm9] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (Qah xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (Qah xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def QaE (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
 let ad := QaR M ac (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq ac (Nat.land TARGET_FULL M) && !Nat.beq ac 0 && !Nat.beq ac M &&
 Nat.beq aw (Nat.xor M ac) &&
 Nat.beq aj (2 ^ ad.length - 1) &&
 Nat.beq af (Qao lanes.length) &&
 Nat.beq aq (QaQ K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem Qeb (M ac aw aj af aq K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) :
  QcE M ac aw aj af aq K lanes inpw A =
   (QaE M ac aw aj af aq K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (Qeg M (QaR M ac (List.range NM)) lanes) &&
   A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
   inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem Qdl : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ Qbi xs acc ↔ y ∈ xs ∨ y ∈ acc := by
 intro xs
 induction xs with
 | nil => intro acc y; simp [Qbi]
 | cons x xs ih =>
  intro acc y
  by_cases hc : acc.contains x = true
  ·have hx : x ∈ acc := List.contains_iff_mem.mp hc
   rw [Qbi, if_pos hc, ih, List.mem_cons]
   constructor
   ·rintro (h | h)
    ·exact Or.inl (Or.inr h)
    ·exact Or.inr h
   ·rintro ((rfl | h) | h)
    ·exact Or.inr hx
    ·exact Or.inl h
    ·exact Or.inr h
  ·rw [Qbi, if_neg hc, ih, List.mem_cons, List.mem_cons]
   tauto
theorem Qea : ∀ (xs acc : List ℕ), acc.Nodup → (Qbi xs acc).Nodup := by
 intro xs
 induction xs with
 | nil => intro acc h; rw [Qbi]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc : acc.contains x = true
  ·rw [Qbi, if_pos hc]; exact ih acc h
  ·rw [Qbi, if_neg hc]
   exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem Qqp (ad lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW ad lanes w).tt = w := rfl
theorem Qfs (ad lanes : List (ℕ × ℕ)) :
  ∀ L : List ℕ, (L.map (mkW ad lanes)).map W.tt = L := by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons, ih, Qqp]
theorem Qee (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  (Qcv M ac lanes A).map W.tt =
   Qbi ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
 Qfs _ _ _
theorem Qfx {M : ℕ} {ad lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
  (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
  Qeg M ad lanes (mkW ad lanes y) = true := by
 have e : Qeg M ad lanes (mkW ad lanes y) =
   (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
   Nat.beq (loOf ad y) (loOf ad y) && Nat.beq (hiOf ad y) (hiOf ad y) &&
   Nat.beq (Nat.xor (loOf ad y) (hiOf ad y)) (Nat.xor (loOf ad y) (hiOf ad y)) &&
   Nat.beq (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y)))
    (Nat.land (loOf ad y) (Nat.xor (loOf ad y) (hiOf ad y))) &&
   Nat.beq (QaX y lanes) (QaX y lanes) && Nat.beq (QaW y lanes) (QaW y lanes) &&
   Nat.beq (Nat.lor (QaX y lanes) (QaW y lanes))
    (Nat.lor (QaX y lanes) (QaW y lanes))) := rfl
 rw [e, hy, h0, h1]
 simp [Nat.beq_refl]
theorem QdP {M ac : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
  (hw : w ∈ Qcv M ac lanes A) :
  ∃ x ∈ A, w = mkW (QaR M ac (List.range NM)) lanes (Nat.land x M) ∧
   Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
 simp only [Qcv, List.mem_map] at hw
 obtain ⟨y, hy, rfl⟩ := hw
 have h := (Qdl _ [] y).mp hy
 simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
 exact ⟨x, hx, rfl, h0, h1⟩
theorem Qex {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
  (h : QaE M ac aw aj af aq K lanes = true) :
  QcE M ac aw aj af aq K lanes (Qcv M ac lanes A) A = true := by
 rw [Qeb, h, Bool.true_and]
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
 refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
 ·rw [Qee]; exact Qea _ _ List.nodup_nil
 ·intro w hw
  obtain ⟨x, _, rfl, h0, h1⟩ := QdP hw
  exact Qfx (by rw [Qbb, Qbb, Nat.and_assoc, Nat.and_self]) h0 h1
 ·intro x hx
  show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
   ((Qcv M ac lanes A).map W.tt).contains (Nat.land x M)) = true
  rw [Qee]
  cases h0 : Nat.beq (Nat.land x M) 0
  ·cases h1 : Nat.beq (Nat.land x M) M
   ·simp only [Bool.false_or]
    apply List.contains_iff_mem.mpr
    apply (Qdl _ _ _).mpr
    left
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
   ·simp
  ·simp
 ·intro w hw
  obtain ⟨x, hx, rfl, _, _⟩ := QdP hw
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem QdJ {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : QaE M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (cp : (((Qcv M ac lanes A).sublists.filter
   (fun l => Qb6 M req l && Qbk aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !QbO M ac aw aj af K s.ls s.pz s.ws) = true) :
  QbH M A K req :=
 Qd4 (Qex dc) hL cp
lemma Qj5 (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
 show (w.testBit i).toNat = (w >>> i) &&& 1
 rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
 rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def QmY (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) ad
def Qm2 (ad : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) ad
theorem QmX (ad : List (ℕ × ℕ)) (w : ℕ) : QmY ad w = loOf ad w := by
 unfold loOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : QmY (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (QmY t w)) := rfl
  rw [e, ih, ← Qj5]; rfl
theorem Qm1 (ad : List (ℕ × ℕ)) (w : ℕ) : Qm2 ad w = hiOf ad w := by
 unfold hiOf
 induction ad with
 | nil => rfl
 | cons pq t ih =>
  have e : Qm2 (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (Qm2 t w)) := rfl
  rw [e, ih, ← Qj5]; rfl
def mkWS (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := QmY ad w
 let hi := Qm2 ad w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaX w lanes
 let b := QaW w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem QjL (ad : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS ad lanes = mkW ad lanes := by
 funext w; unfold mkWS mkW; simp only [QmX, Qm1]
def Qbv (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let ad := QaR M ac (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbi raw []).map (mkWS ad lanes)
theorem Qfr (M ac : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  Qbv M ac lanes A = Qcv M ac lanes A := by
 unfold Qbv Qcv; simp only [QjL]
theorem Qas {M ac aw aj af aq K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (dc : QaE M ac aw aj af aq K lanes = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (cp : (((Qbv M ac lanes A).sublists.filter
   (fun l => Qb6 M req l && Qbk aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun s => !QbO M ac aw aj af K s.ls s.pz s.ws) = true) :
  QbH M A K req :=
 QdJ dc hL (by rw [← Qfr]; exact cp)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := QjW ha hl
theorem Qb5 {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : Qaq M A K) :
  QbH M A K req := by
 intro zs S bu hS _ aO
 exact h (Qby (Qdi (Qb2 (QaI aO)) bu) hS)
abbrev X (m a k : ℕ) := Qaq m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := QbH m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (aj : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
 List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
  (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj))
  (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem Qm8 (aj : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq aj [] acc X out =
  Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X aj) aj) := rfl
theorem QeW (aj : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq aj (w :: rem) acc X out =
  rq aj rem acc X (rq aj rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
 have h : rq aj (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
  (fun Y => rq aj rem acc X (rq aj rem (w :: acc) Y out)) := rfl
 rw [h, Qa4]
theorem QfE (aj : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
  l ∈ out → l ∈ rq aj rem acc X out
 | [], acc, X, out, h => by
  rw [Qm8]
  cases Nat.beq (Nat.land X aj) aj
  ·exact h
  ·exact List.mem_cons_of_mem _ h
 | w :: rem, acc, X, out, h => by
  rw [QeW]
  exact QfE aj l rem _ _ _ (QfE aj l rem _ _ _ h)
theorem QpA (aj : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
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
  rw [Qm8, Nat.beq_eq.mpr e]
  exact List.mem_cons_self
 | cons a _ ih =>
  intro acc X out cov
  rw [QeW]
  exact ih acc X _ cov
 | cons_cons a _ ih =>
  intro acc X out cov
  rw [QeW, List.reverse_cons, List.append_assoc]
  refine QfE aj _ _ _ _ _ (ih (a :: acc) _ out ?_)
  intro b hb
  have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
   Nat.testBit_lor X (a.s0 ||| a.s1) b
  rw [e1]
  rcases cov b hb with h | ⟨w, hw, h⟩
  ·left; rw [h]; rfl
  ·rcases List.mem_cons.mp hw with rfl | hw
   ·left; rw [h, Bool.or_true]
   ·exact Or.inr ⟨w, hw, h⟩
theorem QeI (d : Bool) (b : ℕ) : ∀ l : List W, (Qau d l).testBit b = true →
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
  ·obtain ⟨v, hv, h2⟩ := QeI d b l h
   exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def Qb1 (aj : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq aj I.reverse [] 0 []).filter p
theorem Qa1 {M aj af aq K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
  (h : ((Qb1 aj I (fun l => Qb6 M req l && Qbk aj af aq K l)).map g).all f = true) :
  ((I.sublists.filter (fun l => Qb6 M req l && Qbk aj af aq K l)).map g).all f = true := by
 rw [List.all_eq_true] at h ⊢
 intro s hs
 obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
 obtain ⟨hl1, jp⟩ := List.mem_filter.mp hl
 refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, jp⟩, rfl⟩)
 have a6 : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
 have bB : Qbk aj af aq K l = true := by
  rw [Bool.and_eq_true] at jp; exact jp.2
 have hc : ∃ d, Qau d l = aj := by
  unfold Qbk at bB
  simp only [Bool.and_eq_true] at bB
  exact ⟨_, Nat.beq_eq.mp bB.1.2⟩
 obtain ⟨d, hd⟩ := hc
 have := QpA aj a6 [] 0 [] (by
  intro b hb
  rw [← hd] at hb
  obtain ⟨w, hw, h2⟩ := QeI d b l hb
  exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
 rwa [List.reverse_reverse, List.append_nil] at this
def Qdx (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 let ac := TARGET_FULL &&& M
 let aw := M ^^^ ac
 let aj := 2 ^ (QaR M ac (List.range NM)).length - 1
 let af := Qao lanes.length
 let aq := QaQ K lanes
 let inpw := Qbv M ac lanes A
 QaE M ac aw aj af aq K lanes &&
  (((Qb1 aj inpw (fun l => Qb6 M req l && Qbk aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !QbO M ac aw aj af K s.ls s.pz s.ws))
theorem QeD {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1)) (h : Qdx M K lanes A req = true)
  : QbH M A K req := by
 simp only [Qdx, Bool.and_eq_true] at h
 exact Qas h.1 hL (Qa1 h.2)
theorem Qeu (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
 induction a with
 | nil => simp [enc]
 | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem QjT (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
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
theorem QjU (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
 induction L with
 | nil => rfl
 | cons c L ih =>
  have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
  rw [e, ih, ← Qj5]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem Qqq (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
   Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
  have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
   unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qeu, QjT, ih, ← Qj5, List.length_map]; rfl
theorem Qqs (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
  have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
   unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qeu, ih, QjU, List.length_map]; rfl
theorem QdK (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
  (Qb7 P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
 unfold Qb7; rw [List.map_map]
 apply List.map_congr_left; intro r hr
 simp only [Function.comp]
 rw [hx, dif_pos (QjP hr), List.getD_eq_getElem _ _ (QjP hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) k
  (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem Qqt (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
 induction Z with
 | nil => intro s; rfl
 | cons q Z ih =>
  intro s
  have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
   (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
  rw [e, Qa4, ih, List.map_cons, List.cons_append, hdL]
  cases hdP (p, q) <;> rfl
theorem Qqu (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
 induction P with
 | nil => funext s; rfl
 | cons p P ih =>
  have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
  funext s; rw [e, ih, Qqt]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (Qb7 P ++ P) w =
  cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
 rw [QjU, ← QdK P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qar P w r)]
 have : (ixH P.length (hdL P 0)).length = ((Qb7 P).map fun pq => w.testBit pq.1).length := by
  rw [QdK P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qar P w r), List.length_map]
 rw [this]; show enc ((Qb7 P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qeu]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (Qb7 P ++ P) w =
  cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
 rw [QjU, ← QdK P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qat P w r)]
 have : (ixH P.length (hdL P 0)).length = ((Qb7 P).map fun pq => w.testBit pq.2).length := by
  rw [QdK P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qat P w r), List.length_map]
 rw [this]; show enc ((Qb7 P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qeu]
def szK (M t : ℕ) (ak : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
  (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) ak k
theorem Qpx (M t : ℕ) (ak : List ℕ) : ∀ k, szK M t ak k =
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
  rw [e, ih, QcG]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
 st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
 st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
 st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (QaX x lanes) fun a => st (QaW x lanes) fun b =>
 st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem QpB (M t : ℕ) (ak : List ℕ) : QaG M t ak =
  pr0 (ak.filter fun b => M.testBit b && t.testBit b) (ak.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem QfH (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
 unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
  wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
   k (mkW (Qb7 (pr0 P Z) ++ pr0 P Z) lanes x) := by
 unfold wK mkW
 simp only [QcG, Qqq, Qqs]
 rw [loPre, hiPre, QfH]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem Qpu (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
  wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
   k (xs.map (mkW (Qb7 (pr0 P Z) ++ pr0 P Z) lanes)) := by
 induction xs with
 | nil => intro k; rfl
 | cons x xs ih =>
  intro k
  have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
   wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
    fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
     fun w => k (w :: L) := rfl
  rw [e, ih, wK_eq]; rfl
def Qc5 (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 st (Nat.land TARGET_FULL M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
 lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
 st (2 ^ (IX.length + n) - 1) fun aj => st (Qao lanes.length) fun af => st (QaQ K lanes) fun aq =>
 st (Nat.xor M t) fun ng =>
 lK (Qbi ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
 wsK P Z IX B F E lanes xs fun I =>
 (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
   Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
  (((Qb1 aj I (fun l => Qb6 M req l && Qbk aj af aq K l)).map
   (fun l => (⟨0, Nat.sub aq (sumC l), l⟩ : St))).all
   (fun (s : St) => !QbO M t ng aj af K s.ls s.pz s.ws))
theorem QfJ (M t : ℕ) : (ixH (QaG M t (List.range NM)).length (hdL (QaG M t (List.range NM)) 0)).length + (QaG M t (List.range NM)).length =
  (QaR M t (List.range NM)).length := by
 have h := congrArg List.length (QdK (QaG M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (QaG M t (List.range NM)) 0)
  (fun r => Qar _ 0 r))
 rw [List.length_map, List.length_map] at h
 unfold QaR; rw [List.length_append, h]
theorem Qqv {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : Qc5 M K lanes A req = true) :
  Qdx M K lanes A req = true := by
 unfold Qc5 at h
 simp only [QcG, Qpx, lK_eq, Qqu, Qpu] at h
 rw [← QfH, ← QpB, QfJ] at h
 have e : Qb7 (QaG M (Nat.land TARGET_FULL M) (List.range NM)) ++ QaG M (Nat.land TARGET_FULL M) (List.range NM) =
  QaR M (Nat.land TARGET_FULL M) (List.range NM) := rfl
 rw [e, ← QjL] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
 have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
 unfold Qdx QaE
 simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := Qm6
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  D a ((m,k+1)::ls) := cc (QcV hx h) t
theorem xx {m a k ls} (h : D a ls) (v : Qc5 m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
 Qbq (QeD h (Qqv v))
theorem zz {m a k q ls} (h : D a ls) (v : Qc5 m k ls (inpA a) q = true := by decide +kernel) : E m a k q := QeD h (Qqv v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
 QdY w hA (Qb5 _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := Qbq h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : Qaq M' A' k)
  (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : Qaq M A k := Qfn (uT n) hc h
def f0 : X 1597440 4095 2 := xx ee
def t0 : X 6292992 4095 2 := tP 0x24d28e4d5516 f0
def f1 : X 7456540 4095 7 := xx (sm t0 ee)
def f2 : X 7989150 3967 8 := xx ee
def t1 : X 486658077 4095 7 := tP 0x808f11b20c24c29841a51a55b59c f1
def t2 : X 486659933 4093 8 := tP 0x104908f11b18720c29830d41a4d851a55b59c f2
def f3 : X 486659933 4095 8 := fin (sp 4032 t2 (zz (sm t1 ee)))
def f4 : X 238551054 4095 5 := xx ee
def t3 : X 7341852 4095 5 := tP 0x540950d611421325929a4d551655659b65b69b f4
def t4 : X 221511693 4095 5 := tP 0x14934d851a55b619 f4
def t5 : X 352322901 4095 5 := tP 0x105a0980dc11c1932142954d851a55c61965a6dc f4
def t6 : X 425985600 4095 5 := tP 0x4608a0c924a4934d851c55b59c61969c f4
def f5 : X 494143325 4095 8 := xx (sm t3 (sm t4 (sm t5 (sm t6 ee))))
def f6 : X 6292992 3071 3 := xx ee
def f7 : X 268436480 4079 0 := xx ee
def t7 : X 17039360 4087 0 := tP 0x29849861c f7
def t8 : X 3145740 4087 3 := tP 0x890ca24a295516 f6
def f8 : X 494260253 4087 8 := xx (sm t7 (sm t8 ee))
def f9 : X 494260253 4095 8 := fin (sp 16515072 f8 (zz (sm t1 ee)))
def f10 : X 238551950 4095 6 := xx ee
def f11 : X 119275527 4095 5 := xx ee
def f12 : X 238608384 4095 4 := xx ee
def f13 : X 1597824 4095 3 := xx ee
def t9 : X 51130368 4095 3 := tP 0x1cc20d3523934d8519 f13
def t10 : X 323749056 4095 5 := tP 0x604708a51669c f11
def t11 : X 443025024 4095 5 := tP 0x4708a0c924a51669c f4
def t12 : X 187478016 4095 4 := tP 0x30e3523933d54944d851955b61a65a f12
def t13 : X 7190208 4095 6 := tP 0x5008a0d61901cc2102523163503d441949a4d451a59b69b f10
def t14 : X 453097152 4095 6 := tP 0x5008a0dc1901cd20d25931c3d341451955b61b65c69c f10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14 : X 460175040 4095 8 := xx (sm t9 (sm t10 (sm t11 (sm t12 (sm t13 (sm t14 ee))))))
def f15 : X 218157069 4079 6 := xx ee
def f16 : X 7456512 3071 6 := xx ee
def t15 : X 7454748 4094 6 := tP 0x160950d411631038f51855a59b61b69b f15
def t16 : X 221511693 4094 6 := tP 0x80890ca21425a29a3953db41a49551555859861b f16
def t17 : X 419532825 4094 6 := tP 0x80c910a21025c30e38f3db41c51b55859c61b f16
def f17 : X 494260253 4094 9 := xx (sm t15 (sm t16 (sm t17 ee)))
def f18 : X 511305630 4092 10 := xx ee
def t18 : X 511303710 4094 9 := tP 0x130d4994d951a55b59c619 f17
def f19 : X 511305630 4094 10 := fin (sp 4032 f18 (zz (sm t18 ee)))
def t19 : X 1572870 4094 3 := tP 0x4908a2544d5516 f6
def t20 : X 83886085 4094 3 := tP 0x908a25a55859a f6
def t21 : X 201326604 4094 3 := tP 0x890ca25a29a55b59a69b f6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f20 : X 255590415 4094 8 := xx (sm t19 (sm t20 (sm t21 ee)))
def f21 : X 460175040 4089 9 := xx ee
def t22 : X 460064448 4093 8 := tP 0x604708a0c924a51669c f20
def f22 : X 460175040 4093 9 := fin (sp 258048 f21 (zz (sm t22 ee)))
def t23 : X 511305600 4093 9 := tP 0x1871c831935a3993db41c49a4d951a55b59c61965a f22
def f23 : X 511305630 4093 10 := fin (sp 63 f18 (zz (sm t23 ee)))
def f24 : X 7456540 3839 7 := xx ee
def f25 : X 7987230 3579 8 := xx ee
def f26 : X 486659933 3833 9 := xx ee
def t24 : X 486658077 3835 8 := tP 0x105c09b0da11830d35038f4d851a55b59c f25
def f27 : X 486659933 3835 9 := fin (sp 4032 f26 (zz (sm t24 ee)))
def t25 : X 83200 3839 3 := tP 0x20925028e395416 f6
def t26 : X 1572870 3839 3 := tP 0x4908a4d5516 f6
def t27 : X 3727374 3839 6 := tP 0x10930cd30d3954d851a55b f15
def t28 : X 7989150 3835 9 := tP 0x118730d4d851a55b59c f27
def f28 : X 7989150 3839 9 := fin (sp 258048 t28 (zz (sm t25 (sm t26 (sm t27 (sm f24 ee))))))
def f29 : X 511305630 4075 10 := xx ee
def t29 : X 7989150 4091 9 := tP 0x4908f11520d293414 f28
def f30 : X 511305630 4091 10 := fin (sp 1056964608 f29 (zz (sm t29 ee)))
def t30 : X 99840 3071 3 := tP 0x3d5416 f6
def t31 : X 4719744 3071 3 := tP 0x1c94d5 f6
def f31 : X 7989120 3071 8 := xx (sm t30 (sm t31 ee))
def f32 : X 469878528 3069 7 := xx ee
def f33 : X 469878556 3068 8 := xx ee
def f34 : X 469878556 3069 8 := fin (sp 63 f33 (zz (sm f32 ee)))
def f35 : X 486659933 3068 9 := xx ee
def t32 : X 486658077 3070 8 := tP 0x808e0da10e21025c28e31c38f3db41a61b69c f34
def f36 : X 486659933 3070 9 := fin (sp 4032 f35 (zz (sm t32 ee)))
def t33 : X 7989150 3070 9 := tP 0x118730d4d851a55b59c f36
def f37 : X 7989150 3071 9 := fin (sp 63 t33 (zz (sm f31 ee)))
def f38 : X 494262109 4071 10 := xx ee
def t34 : X 486659933 4079 9 := tP 0x104908f11b18720c29830d41a4d851a55b59c f37
def f39 : X 494262109 4079 10 := fin (sp 16515072 f38 (zz (sm t34 ee)))
def f40 : X 7989150 3455 9 := xx ee
def t35 : X 5858710 3967 8 := tP 0x704d0930cd1071cd21229535839941a4d955959b61965a69b f20
def f41 : X 7989150 3967 9 := fin (sp 8726282760 f40 (zz (sm t35 ee)))
def f42 : X 5857302 3067 6 := xx ee
def t36 : X 7341852 3837 6 := tP 0x4308420d24e29034e3904d5516 f42
def t37 : X 469763868 3837 6 := tP 0x4308420d24e29034e3904db51c59a69b6dc f42
def f43 : X 511182750 3837 9 := xx (sm t36 (sm t37 ee))
def f44 : X 511305630 3947 10 := xx ee
def t38 : X 511182750 3951 9 := tP 0x540930d61151da21925c29b f43
def f45 : X 511305630 3951 10 := fin (sp 258048 f44 (zz (sm t38 ee)))
def f46 : X 511305630 3967 10 := fin (sp 1056964608 f45 (zz (sm f41 ee)))
def f47 : X 7989120 3583 7 := xx ee
def f48 : X 116508 3067 7 := xx ee
def f49 : X 469878556 3051 8 := xx ee
def f50 : X 469878556 3067 8 := fin (sp 1056964608 f49 (zz (sm f48 ee)))
def f51 : X 486659933 3580 9 := xx ee
def t39 : X 486658077 3582 8 := tP 0x808e0da10e21025c28e31c38f3db41a61b69c f50
def f52 : X 486659933 3582 9 := fin (sp 4032 f51 (zz (sm t39 ee)))
def t40 : X 99840 3583 3 := tP 0x25028f3d5416 f6
def t41 : X 7341852 3583 6 := tP 0x8e0cf1102142562953d0 f16
def t42 : X 7454748 3583 6 := tP 0x160840d01163143963d641451855a59b61a f15
def t43 : X 7989150 3582 9 := tP 0x118730d4d851a55b59c f52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f53 : X 7989150 3583 9 := fin (sp 63 t43 (zz (sm t40 (sm t41 (sm t42 (sm f47 ee))))))
def f54 : X 511182720 2813 8 := xx ee
def t44 : X 443025024 3069 7 := tP 0x1c83933d541665a f32
def f55 : X 511182720 3069 8 := fin (sp 4363141380 f54 (zz (sm t44 ee)))
def f56 : X 511182750 3068 9 := xx ee
def f57 : X 511182750 3069 9 := fin (sp 63 f56 (zz (sm f55 ee)))
def f58 : X 511305630 3563 10 := xx ee
def t45 : X 511182750 3567 9 := tP 0x540930d61151da21925c29b f57
def f59 : X 511305630 3567 10 := fin (sp 258048 f58 (zz (sm t45 ee)))
def f60 : X 511305630 3583 10 := fin (sp 1056964608 f59 (zz (sm f53 ee)))
def f61 : X 374957440 3055 7 := xx ee
def f62 : X 469878528 3055 6 := xx ee
def t46 : X 443025024 3055 6 := tP 0x1c83933d541665a f62
def f63 : X 511305600 3055 9 := xx (sm t46 (sm f62 (sm f61 ee)))
def t47 : X 460062747 3071 8 := tP 0x70480c910a3523933d54164d851955b59c65b6dc f31
def t48 : X 460173339 3067 9 := tP 0x70480c910a30e3523933d54164944d851955b59c61a65a f63
def f64 : X 460173339 3071 9 := fin (sp 258048 t48 (zz (sm t47 ee)))
def f65 : X 511303710 3054 9 := xx ee
def t49 : X 7987230 3070 8 := tP 0x4808e0d410e21025628e35638f3d54144d551a55b59c69c f34
def f66 : X 511303710 3070 9 := fin (sp 1056964608 f65 (zz (sm t49 ee)))
def f67 : X 511305630 3068 10 := xx ee
def f68 : X 511305630 3070 10 := fin (sp 4032 f67 (zz (sm f66 ee)))
def t50 : X 511305600 3071 9 := tP 0x70480c910a31935a3993db41c49a4d951a55b59c61965a f64
def f69 : X 511305630 3071 10 := fin (sp 63 f68 (zz (sm t50 ee)))
def t51 : X 5858688 4095 5 := tP 0x704808a3523984194d851959a f11
def t52 : X 469878556 4095 7 := tP 0x51a55b59c f1
def t53 : X 7989150 4095 8 := tP 0x118730d4d851a55b59c f3
def t54 : X 511182750 4095 8 := tP 0x11874994d951a55b59c619 f5
def t55 : X 511303710 4095 8 := tP 0x130d4994d951a55b59c619 f9
def t56 : X 511305600 4095 8 := tP 0x1871c831935a3993db41c49a4d951a55b59c61965a f14
def t57 : X 511305630 4087 10 := tP 0x118730d4994d951a55b59c619 f39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f70 : X 511305630 4095 10 := fin (sp 17452565520 f69 (sp 8726282760 f60 (sp 2181570690 f46 (sp 16515072 t57 (sp 258048 f30 (sp 4032 f23 (sp 63 f19 (zz (sm t51 (sm t11 (sm t52 (sm t53 (sm t54 (sm t55 (sm t56 ee)))))))))))))))
def f71 : X 3727374 4095 5 := xx ee
def t58 : X 119304192 4095 5 := tP 0xc04d08e f11
def t59 : X 218157069 4095 5 := tP 0x130d4d851a55b f71
def f72 : X 255651855 4095 8 := xx (sm f71 (sm t58 (sm t59 ee)))
def f73 : X 255651840 4095 6 := xx ee
def f74 : X 391999511 4007 9 := xx ee
def t60 : X 385970199 4015 8 := tP 0x704808910a1dc21925a2983133543954164d851955a59c61b65c69c6dc f55
def f75 : X 391999511 4015 9 := fin (sp 16515072 f74 (zz (sm t60 ee)))
def f76 : X 352408896 3055 7 := xx ee
def f77 : X 357913920 3047 8 := xx ee
def f78 : X 357913920 3055 8 := fin (sp 16515072 f77 (zz (sm f76 ee)))
def f79 : X 391999511 3950 9 := xx ee
def t61 : X 391999488 3951 8 := tP 0x19220c29831435241a4964d451a59c61a65a69c f78
def f80 : X 391999511 3951 9 := fin (sp 63 f79 (zz (sm t61 ee)))
def f81 : X 391906775 3054 9 := xx ee
def t62 : X 391906752 3055 8 := tP 0x1cc21229839341959a f78
def f82 : X 391906775 3055 9 := fin (sp 63 f81 (zz (sm t62 ee)))
def f83 : X 391999511 2799 9 := xx ee
def t63 : X 323825683 3055 8 := tP 0x604810a31234e3934164d465a f78
def f84 : X 391999511 3055 9 := fin (sp 4363141380 f83 (zz (sm t63 ee)))
def t64 : X 285212689 4079 3 := tP 0x910a29855859c f6
def t65 : X 391999511 3823 9 := tP 0x8418c1cd21028e39051669c f82
def f85 : X 391999511 4079 9 := fin (sp 17452565520 f84 (sp 4363141380 t65 (sp 2181570690 f80 (sp 1090785345 f75 (zz (sm t64 ee))))))
def f86 : X 528347167 3519 10 := xx ee
def t66 : X 391999511 3967 9 := tP 0x1405a10e31635c4d8 f85
def t67 : X 528347167 3455 10 := tP 0x130d4994d851a55b59c f86
def f87 : X 528347167 3967 10 := fin (sp 8726282760 t67 (zz (sm t66 ee)))
def f88 : X 238608398 3834 8 := xx ee
def t68 : X 238551054 3838 7 := tP 0x480890ca24a3933d541451565c69c f32
def f89 : X 238608398 3838 8 := fin (sp 258048 f88 (zz (sm t68 ee)))
def f90 : X 511303710 2814 9 := xx ee
def f91 : X 511303710 3838 9 := fin (sp 17452565520 f90 (zz (sm f89 ee)))
def f92 : X 511303710 3819 9 := xx ee
def t69 : X 7987230 3835 8 := tP 0x560950d411335038f f25
def f93 : X 511303710 3835 9 := fin (sp 1056964608 f92 (zz (sm t69 ee)))
def f94 : X 494260253 3815 9 := xx ee
def t70 : X 486658077 3823 8 := tP 0x808f11b20c24c29841a f50
def f95 : X 494260253 3823 9 := fin (sp 16515072 f94 (zz (sm t70 ee)))
def f96 : X 335627520 3055 4 := xx ee
def f97 : X 402654720 3055 3 := xx ee
def t71 : X 201326604 3823 3 := tP 0x890ca24a69c f97
def t72 : X 102260736 3823 4 := tP 0x20d28e39341465c69c f96
def f98 : X 238608398 3823 8 := xx (sm t71 (sm t72 ee))
def f99 : X 511303710 2799 9 := xx ee
def f100 : X 511303710 3823 9 := fin (sp 17452565520 f99 (zz (sm f98 ee)))
def t73 : X 1597440 3839 3 := tP 0x24d28e4d5516 f6
def t74 : X 201326604 3839 3 := tP 0x890ca24a55b59a69b f6
def t75 : X 511303710 3831 9 := tP 0x130d4994d951a55b59c619 f95
def f101 : X 511303710 3839 9 := fin (sp 1056964608 f100 (sp 16515072 t75 (sp 258048 f93 (sp 63 f91 (zz (sm t73 (sm t74 ee)))))))
def f102 : X 528347167 3775 10 := xx ee
def f103 : X 528347167 3839 10 := fin (sp 1090785345 f102 (zz (sm f101 ee)))
def f104 : X 528347167 2815 10 := xx ee
def f105 : X 528347167 3071 10 := fin (sp 4363141380 f104 (zz (sm f64 ee)))
def t76 : X 323747859 4095 5 := tP 0x8451669c f11
def t77 : X 443023386 4095 5 := tP 0x8451669c f4
def t78 : X 7987230 4095 7 := tP 0x4808f11520d24d293414 f1
def t79 : X 460173339 4095 8 := tP 0x60470c910a f14
def t80 : X 528347167 4031 10 := tP 0x130d4994d851a55b59c f87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f106 : X 528347167 4095 10 := fin (sp 17452565520 f105 (sp 4363141380 f103 (sp 2181570690 f87 (sp 1090785345 t80 (zz (sm t58 (sm t76 (sm t77 (sm t78 (sm t1 (sm f73 (sm f72 (sm t79 ee)))))))))))))
def f107 : X 402654720 3069 3 := xx ee
def t81 : X 83200 3069 3 := tP 0x20939b41c f107
def t82 : X 4719744 3069 3 := tP 0x1c94db59c f107
def t83 : X 285213760 3069 3 := tP 0x18961b f107
def f108 : X 392000960 3069 9 := xx (sm t81 (sm t82 (sm t83 ee)))
def f109 : X 392000960 3051 9 := xx ee
def f110 : X 392000960 3055 9 := fin (sp 258048 f109 (zz (sm t62 ee)))
def t84 : X 285213760 3071 3 := tP 0x18955859c f6
def t85 : X 392000960 3067 9 := tP 0x1881c831435239341649a4d851959c f110
def t86 : X 392000960 3063 9 := tP 0x18730d4994d851a59c f110
def f111 : X 392000960 3071 9 := fin (sp 1056964608 f110 (sp 16515072 t86 (sp 258048 t85 (sp 4032 f108 (zz (sm t84 ee))))))
def f112 : X 528349120 3519 10 := xx ee
def t87 : X 392000960 3839 9 := tP 0x18c1cd21028e51669c f111
def t88 : X 528349120 3327 10 := tP 0x1881c83143523933d541649a4d851955b59c f112
def f113 : X 528349120 3839 10 := fin (sp 8726282760 t88 (zz (sm t87 ee)))
def f114 : X 255651840 3583 6 := xx ee
def f115 : X 255651840 3567 7 := xx ee
def f116 : X 352408917 3070 7 := xx ee
def t89 : X 460064448 3567 7 := tP 0x909511b1c921225529831539341949b4db59b69b f116
def t90 : X 486659904 3567 7 := tP 0x908f11b20c29841a f116
def f117 : X 528349120 3567 10 := xx (sm f115 (sm t89 (sm t90 ee)))
def t91 : X 460064448 3583 7 := tP 0x1881c83523933d54164d851955b59c65b6dc f47
def t92 : X 486659904 3583 7 := tP 0x18730d4d851a55b59c f47
def t93 : X 528349120 3579 10 := tP 0x1881c83143523933d541649a4d851955b59c f117
def t94 : X 528349120 3575 10 := tP 0x18730d4994d851a55b59c f117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f118 : X 528349120 3583 10 := fin (sp 1056964608 f117 (sp 16515072 t94 (sp 258048 t93 (zz (sm f47 (sm t91 (sm t92 (sm f114 ee))))))))
def f119 : X 528349120 3007 10 := xx ee
def f120 : X 528349120 3071 10 := fin (sp 1090785345 f119 (zz (sm t50 ee)))
def t95 : X 352408896 4095 5 := tP 0x604808a31239341465a69c f11
def t96 : X 494262080 4095 8 := tP 0x1c83123543943d54164d465a f14
def t97 : X 528349120 4031 10 := tP 0x1871c831935a3983db41c49a4d851955b59c f113
def t98 : X 528349120 3967 10 := tP 0x1c83123543933d541665a f113
abbrev QaP (k : ℕ) (s : St) : Bool := !QbO 528349120 374682560 153666560 0x7ffffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev QeK := Qcl 528349120 0x7ffffffffffffffffffffffffffffffffffffff 142971416741920
abbrev Qno : List St := ((Qb1 0x7ffffffffffffffffffffffffffffffffffffff (Qbv 528349120 374682560 [(5858688,6),(119304192,6),(323749056,6),(352408896,6),(255651840,7),(460175040,9),(494262080,9),(511305600,9)] (inpA 4095)) (fun l => Qb6 528349120 [1090785345,2181570690,4363141380,8726282760,17452565520] l && Qbk 0x7ffffffffffffffffffffffffffffffffffffff 142971416741920 147439307868452 10 l)).map (fun l => (⟨0, Nat.sub 147439307868452 (sumC l), l⟩ : St)))
abbrev Qqm : List W := [⟨1984, 0xfffffffffffffffffffffff, 0x1020408102040810204081ffffffffffffffff, 0xfdfbf7e0000000000000000, 0x102040810204081fdfbf7e0000000000000000, 16777280, 0, 16777280⟩, ⟨126976, 0x1fffff00000000000000000000000, 0x60c183060c183060c183060000000000000000, 0x1e7cf900000000000000000000000, 0x60c183060de7cf90c183060000000000000000, 4096, 0, 4096⟩, ⟨8126464, 0x3ffffe0000000000000000000000000000, 0x183060c183060c183060c180000000000000000, 0x33e7ce0000000000000000000000000000, 0x1830633e7ce60c183060c180000000000000000, 262144, 0, 262144⟩, ⟨520093696, 0x7ffffc000000000000000000000000000000000, 0x60c183060c183060c1830600000000000000000, 0x1f3e7c000000000000000000000000000000000, 0x1f3e7f060c183060c1830600000000000000000, 1, 0, 1⟩, ⟨17043520, 0xfe0007f000007fffffffffffffffff, 0x204081020408102040810200000000000000000, 0xbe0005f000005fffffffffffffffff, 0x204081020be8105f408105fffffffffffffffff, 4398046511105, 0, 4398046511105⟩, ⟨34087040, 0x1fc0000003f800003f800000000000000000, 0x81020408102040810204080000000000000000, 0x1dc0000003b800003b800000000000000000, 0x811dc4081023b881023b880000000000000000, 68719738880, 0, 68719738880⟩, ⟨68174080, 0xfe0007f000000001fc0000000000000000000, 0x20408102040810204081020000000000000000, 0xfa0007d000000001f40000000000000000000, 0x2fa0817d040810205f41020000000000000000, 1073745920, 0, 1073745920⟩, ⟨136348160, 0xfe000000000000000000000, 0x54a952a54a952a54a952a540000000000000000, 0x56000000000000000000000, 0x54a952a54a952a545752a540000000000000000, 266305, 0, 266305⟩, ⟨272696320, 0x7f0003f8001fc00000000000000000000000000, 0x1020408102040810204081ffffffffffffffff, 0x7e0003f0001f800000000000000000000000000, 0x7e0207f0103f80810204081ffffffffffffffff, 16777280, 0, 16777280⟩]
abbrev n121_R : List St := [503,507,509,510,511].map (QdE 147439307868452 Qqm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qqk : Qno = n121_R := by decide +kernel
abbrev Qpn : List St := (n121_R.take 1).flatMap (QeK 9)
def Qph : (Qpn).all (QaP 9) = true := by decide +kernel
def Qpi : (n121_R.take 1).all (QaP 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qph
abbrev Qpm : List St := ((n121_R.drop 1).take 1).flatMap (QeK 9)
def Qpf : (Qpm).all (QaP 9) = true := by decide +kernel
def Qpg : ((n121_R.drop 1).take 1).all (QaP 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qpf
abbrev Qpl : List St := ((n121_R.drop 2).take 1).flatMap (QeK 9)
def Qpd : (Qpl).all (QaP 9) = true := by decide +kernel
def Qpe : ((n121_R.drop 2).take 1).all (QaP 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qpd
abbrev Qpk : List St := ((n121_R.drop 3).take 1).flatMap (QeK 9)
def Qpb : (Qpk).all (QaP 9) = true := by decide +kernel
def Qpc : ((n121_R.drop 3).take 1).all (QaP 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) Qpb
abbrev n121_Y9 : List St := (n121_R.drop 4).flatMap (QeK 9)
def QmU : (n121_Y9.take 4).all (QaP 9) = true := by decide +kernel
def QmT : ((n121_Y9.drop 4).take 3).all (QaP 9) = true := by decide +kernel
def QmS : ((n121_Y9.drop 7).take 5).all (QaP 9) = true := by decide +kernel
def QmR : ((n121_Y9.drop 12).take 5).all (QaP 9) = true := by decide +kernel
def QmQ : ((n121_Y9.drop 17).take 5).all (QaP 9) = true := by decide +kernel
def QmP : ((n121_Y9.drop 22).take 6).all (QaP 9) = true := by decide +kernel
def QmO : ((n121_Y9.drop 28).take 9).all (QaP 9) = true := by decide +kernel
def QmN : ((n121_Y9.drop 37).take 1).all (QaP 9) = true := by decide +kernel
def QmM : ((n121_Y9.drop 38).take 3).all (QaP 9) = true := by decide +kernel
def QmL : ((n121_Y9.drop 41).take 27).all (QaP 9) = true := by decide +kernel
def QmK : (n121_Y9.drop 68).all (QaP 9) = true := by decide +kernel
def Qpa : (n121_R.drop 4).all (QaP 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n121_Y9 (QaP 9) 4 QmU (Qab n121_Y9 (QaP 9) 4 3 QmT (Qab n121_Y9 (QaP 9) 7 5 QmS (Qab n121_Y9 (QaP 9) 12 5 QmR (Qab n121_Y9 (QaP 9) 17 5 QmQ (Qab n121_Y9 (QaP 9) 22 6 QmP (Qab n121_Y9 (QaP 9) 28 9 QmO (Qab n121_Y9 (QaP 9) 37 1 QmN (Qab n121_Y9 (QaP 9) 38 3 QmM (Qab n121_Y9 (QaP 9) 41 27 QmL QmK))))))))))
def Qpj : (Qno).all (QaP 10) = true := Qbm Qqk (Qad n121_R (QaP 10) 1 Qpi (Qab n121_R (QaP 10) 1 1 Qpg (Qab n121_R (QaP 10) 2 1 Qpe (Qab n121_R (QaP 10) 3 1 Qpc Qpa))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qql : QaE 528349120 374682560 153666560 0x7ffffffffffffffffffffffffffffffffffffff 142971416741920 147439307868452 10 [(5858688,6),(119304192,6),(323749056,6),(352408896,6),(255651840,7),(460175040,9),(494262080,9),(511305600,9)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qqj : E 528349120 4095 10 [1090785345,2181570690,4363141380,8726282760,17452565520] := Qas Qql (sm t51 (sm t58 (sm t10 (sm t95 (sm f73 (sm f14 (sm t96 (sm t56 ee)))))))) (Qa1 Qpj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f121 : X 528349120 4095 10 := fin (sp 17452565520 f120 (sp 8726282760 f118 (sp 4363141380 f113 (sp 2181570690 t98 (sp 1090785345 t97 Qqj)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f122 : X 392000983 4095 9 := xx (sm t51 (sm f11 (sm t10 (sm t5 (sm t95 ee)))))
def f123 : X 218157901 4093 6 := xx ee
def f124 : X 238551950 4093 6 := xx ee
def t99 : X 167772160 3967 0 := tP 0x29b65b6dc f7
def t100 : X 124830 3967 6 := tP 0x904908f1061871cc20d29830d35a41b69b f123
def t101 : X 503439390 3967 6 := tP 0x1c05c0840d010619921c24d31a35c3993d941c61b65a69c6dc f123
def t102 : X 503441280 3967 6 := tP 0x5c08a0d01d921924d29c35c3903d34144db51c55b65a6dc f124
def f125 : X 503441310 3967 8 := xx (sm t99 (sm t100 (sm t101 (sm t102 ee))))
def t103 : X 7722845 4031 8 := tP 0x118730d49951a55b59c f125
def f126 : X 7722845 4095 8 := fin (sp 1090785345 t103 (zz (sm f1 ee)))
def f127 : X 3728270 4095 6 := xx ee
def f128 : X 5326080 3071 4 := xx ee
def t104 : X 443023386 3070 7 := tP 0x480c910a3933d541665a f32
def t105 : X 511182750 2814 9 := tP 0x5c08a0d61da2544db f56
def f129 : X 511182750 3070 9 := fin (sp 4032 f56 (sp 4363141380 t105 (zz (sm t104 ee))))
def t106 : X 402653208 3071 3 := tP 0xc910a55b59c f6
def t107 : X 306709632 3071 4 := tP 0x1c839341651959c65c f128
def t108 : X 443025024 3071 6 := tP 0x1c83933d541651955b59c65b6dc f16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f130 : X 511182750 3071 9 := fin (sp 4032 f57 (sp 63 f129 (zz (sm f6 (sm t106 (sm t107 (sm t108 ee)))))))
def f131 : X 528349151 4092 12 := xx ee
def f132 : X 528349151 4090 12 := xx ee
def f133 : X 528349151 4078 12 := xx ee
def f134 : X 425985600 3055 6 := xx ee
def t109 : X 323747859 3055 7 := tP 0x604810a31239341665a f76
def t110 : X 323749056 3055 7 := tP 0x1c831239341665a f76
def t111 : X 352322901 3055 6 := tP 0x909211521629849655659a69b f134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f135 : X 391906775 3055 10 := xx (sm t109 (sm t110 (sm t111 ee)))
def f136 : X 528347167 3518 11 := xx ee
def t112 : X 391999511 3966 10 := tP 0x1405a08e10e1961dc21028e31635c3904d851669c f135
def t113 : X 528347167 3454 11 := tP 0x130d4994d851a55b59c f136
def f137 : X 528347167 3966 11 := fin (sp 8726282760 t113 (zz (sm t112 ee)))
def f138 : X 528349151 3964 12 := xx ee
def f139 : X 528349151 3966 12 := fin (sp 4032 f138 (zz (sm f137 ee)))
def f140 : X 116508 3069 6 := xx ee
def f141 : X 116508 3070 6 := xx ee
def t114 : X 3727374 3838 6 := tP 0x4408f0cd10e20d24e28f3953d34144d5515 f140
def t115 : X 7454748 3838 6 := tP 0x8e0d410e21025628e38f3d5414556 f141
def t116 : X 218157069 3838 6 := tP 0x408f0cc10e20c24e28f39b3d841a61b69b f140
def t117 : X 469876764 3838 6 := tP 0x8e0da10e21025c28e38f3db41a6dc f141
def t118 : X 494260253 3838 9 := tP 0x130d4934d851a55b59c619 f91
abbrev QbK (k : ℕ) (s : St) : Bool := !QbO 528347167 374681611 153665556 0xffffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Qqf := Qcl 528347167 0xffffffffffffffffffffffffffffffffffffffff 34905131040
abbrev Qnn : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffff (Qbv 528347167 374681611 [(238551054,8),(3727374,7),(7454748,7),(218157069,7),(469876764,7),(494260253,10)] (inpA 3838)) (fun l => Qb6 528347167 [] l && Qbk 0xffffffffffffffffffffffffffffffffffffffff 34905131040 36047046947 11 l)).map (fun l => (⟨0, Nat.sub 36047046947 (sumC l), l⟩ : St)))
abbrev Qqi : List W := [⟨126976, 0xffffff000000e003801c00e00380, 0xc0c0c0c0c0c0c0c0c0c0c0cc000841d01c00084, 0xf3f3f30000002003000000200300, 0xc0c0c0c0c0cf3f3f30c0c0c2003040101200304, 1, 0, 1⟩, ⟨8126464, 0xffffff0000000000001e007003801e0070, 0x3030303030303030303030301601302242160130, 0xcfcfcf0000000000000800400180080040, 0x303030cfcfcf30303030303008014021c2080140, 17039360, 0, 17039360⟩, ⟨520093696, 0xffffff00000000000000000001c00e007801c00e, 0xc0c0c0c0c0c0c0c0c0c0c0c001c648001c01c648, 0x3f3f3f0000000000000000000000060060000006, 0x3f3f3fc0c0c0c0c0c0c0c0c00006460064000646, 4160, 0, 4160⟩, ⟨17043457, 0xff0000ff0000ff9022411204902241, 0x40404040404040404040404000c248000400c248, 0xbf0000bf0000bf9020011200902001, 0x4040404040bf4040bf4040bf90e009120090e009, 16781377, 0, 16781377⟩, ⟨34086914, 0xff00000000ff0000ff004111088842411108, 0x1010101010101010101010101001300042100130, 0xef00000000ef0000ef004110088800411008, 0x1010ef10101010ef1010ef105110388800511038, 1090785280, 0, 1090785280⟩, ⟨136347656, 0xff0000000c006001000c00, 0xa8a8a8a8a8a8a8a8a8a8a8a80704803a19070480, 0x5700000008004000000800, 0xa8a8a8a8a8a8a8a8a857a8a80708805a18070880, 0, 0, 0⟩, ⟨272695312, 0xff0000ff0000ff00000000002240920488224092, 0x202020202020202020202022038020080203802, 0xfd0000fd0000fd00000000000240900408024090, 0xfd0202fd0202fd02020202020278900408027890, 262209, 0, 262209⟩]
abbrev QjK : List St := [127].map (QdE 36047046947 Qqi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qqg : Qnn = QjK := by decide +kernel
abbrev n142_Y1 : List St := (QjK).flatMap (Qqf 10)
def Qo7 : (n142_Y1.take 1).all (QbK 10) = true := by decide +kernel
def Qo6 : ((n142_Y1.drop 1).take 4).all (QbK 10) = true := by decide +kernel
def Qo5 : ((n142_Y1.drop 5).take 1).all (QbK 10) = true := by decide +kernel
def Qo4 : ((n142_Y1.drop 6).take 3).all (QbK 10) = true := by decide +kernel
def Qo3 : ((n142_Y1.drop 9).take 4).all (QbK 10) = true := by decide +kernel
def Qo2 : ((n142_Y1.drop 13).take 1).all (QbK 10) = true := by decide +kernel
def Qo1 : ((n142_Y1.drop 14).take 4).all (QbK 10) = true := by decide +kernel
def Qo0 : (n142_Y1.drop 18).all (QbK 10) = true := by decide +kernel
def Qo8 : (QjK).all (QbK 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n142_Y1 (QbK 10) 1 Qo7 (Qab n142_Y1 (QbK 10) 1 4 Qo6 (Qab n142_Y1 (QbK 10) 5 1 Qo5 (Qab n142_Y1 (QbK 10) 6 3 Qo4 (Qab n142_Y1 (QbK 10) 9 4 Qo3 (Qab n142_Y1 (QbK 10) 13 1 Qo2 (Qab n142_Y1 (QbK 10) 14 4 Qo1 Qo0)))))))
def Qo9 : (Qnn).all (QbK 11) = true := Qbm Qqg Qo8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qqh : QaE 528347167 374681611 153665556 0xffffffffffffffffffffffffffffffffffffffff 34905131040 36047046947 11 [(238551054,8),(3727374,7),(7454748,7),(218157069,7),(469876764,7),(494260253,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qqe : E 528347167 3838 11 [] := Qas Qqh (sm t68 (sm t114 (sm t115 (sm t116 (sm t117 (sm t118 ee)))))) (Qa1 Qo9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f142 : X 528347167 3838 11 := fin Qqe
def f143 : X 528349151 3836 12 := xx ee
def f144 : X 528349151 3838 12 := fin (sp 4032 f143 (zz (sm f142 ee)))
def t119 : X 469876764 3582 7 := tP 0x8e0d010f21a25c29b6dc f48
def t120 : X 238551054 3582 6 := tP 0x460890ca19a2542944994d951655959a61b65b69c f134
def t121 : X 443023386 3582 6 := tP 0x460c910a19c2564994d955959c61b65b f134
def t122 : X 7987230 3582 8 := tP 0x4808e0d410e21025628e35638f3d54144d551a55b59c69c f50
def f145 : X 511303710 3582 10 := xx (sm t119 (sm t120 (sm t121 (sm t122 ee))))
def f146 : X 528347167 3582 11 := fin (sp 1090785345 f136 (zz (sm f145 ee)))
def f147 : X 528349151 3580 12 := xx ee
def f148 : X 528349151 3582 12 := fin (sp 4032 f147 (zz (sm f146 ee)))
def f149 : X 520220703 2942 9 := xx ee
def f150 : X 520220703 3070 9 := fin (sp 2181570690 f149 (zz (sm t32 ee)))
def f151 : X 391906775 3069 8 := xx ee
def t123 : X 425984025 3070 7 := tP 0x80c910a3983db41c49855b59c61a f32
def t124 : X 7454748 3070 6 := tP 0x8e0d410e21025628e38f3d5414556 f140
def t125 : X 469876764 3070 6 := tP 0x8e0da10e21025c28e38f3db41a6dc f140
def t126 : X 8253471 3070 9 := tP 0x130d4984d951a55b59c619 f150
def t127 : X 391999511 3070 8 := tP 0x1405a08e10e1961dc21028e31635c3904d851669c f151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f152 : X 528347167 3070 11 := xx (sm t123 (sm t104 (sm t124 (sm t125 (sm t126 (sm f150 (sm t127 ee)))))))
def f153 : X 528349151 3068 12 := xx ee
def f154 : X 528349151 3070 12 := fin (sp 4032 f153 (zz (sm f152 ee)))
def t128 : X 460062747 4094 8 := tP 0x8451669c f20
def t129 : X 5858710 4094 7 := tP 0x4908f11520d293414 f47
def t130 : X 7989150 4094 9 := tP 0x4908f11520d293414 f53
def t131 : X 486659933 4094 9 := tP 0x104908f11b18720c29830d41a4d851a55b59c f53
def t132 : X 494143325 4094 9 := tP 0x105608a0dc1871d425a4934d551a55b59c61965b f130
def t133 : X 511182750 4094 9 := tP 0x5c08a0d61da2544db f130
def t134 : X 528349151 4086 12 := tP 0x118730d4994d851a55b59c f133
def t135 : X 528349151 4030 12 := tP 0x118730d4994d851a55b59c f139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f155 : X 528349151 4094 12 := fin (sp 17452565520 f154 (sp 8726282760 f148 (sp 4363141380 f144 (sp 2181570690 f139 (sp 1090785345 t135 (sp 1056964608 f133 (sp 16515072 t134 (sp 258048 f132 (sp 4032 f131 (zz (sm f20 (sm t128 (sm t129 (sm t130 (sm t131 (sm t132 (sm f17 (sm t133 (sm t18 ee)))))))))))))))))))
def f156 : X 528349151 4089 12 := xx ee
def f157 : X 528349151 4077 12 := xx ee
def t136 : X 391999488 3055 7 := tP 0x1cc21229839341959a f61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f158 : X 392000960 3055 10 := xx (sm t110 (sm f76 (sm f61 (sm t136 ee))))
def f159 : X 392000983 3962 11 := xx ee
def t137 : X 392000960 3963 10 := tP 0x1941d221629331635439341249a4d851c599 f158
def f160 : X 392000983 3963 11 := fin (sp 63 f159 (zz (sm t137 ee)))
def f161 : X 528349151 3517 12 := xx ee
def t138 : X 392000983 3965 11 := tP 0x8418c1cd21028e51669c f160
def t139 : X 528349151 3453 12 := tP 0x118730d4994d851a55b59c f161
def f162 : X 528349151 3965 12 := fin (sp 8726282760 t139 (zz (sm t138 ee)))
def f163 : X 528349151 3325 12 := xx ee
def t140 : X 392000960 3837 10 := tP 0x1901cc20d28e31635239341449c4d851959a f158
def f164 : X 528349151 3837 12 := fin (sp 63 f143 (sp 8726282760 f163 (zz (sm t140 ee))))
def t141 : X 201326604 3582 3 := tP 0x890ca25a29b69c6dc f97
def f165 : X 255590415 3582 8 := xx (sm t141 ee)
def t142 : X 7989120 3581 8 := tP 0x704808a0c924a3523983d941a4d851a55959b65a69b f165
def t143 : X 460064448 3581 8 := tP 0x604708a0c924a51669c f165
def t144 : X 486659904 3581 8 := tP 0x604808a0c924a3123933d441551565a69c f165
def f166 : X 528349120 3581 11 := xx (sm t142 (sm t143 (sm t144 ee)))
def f167 : X 528349151 3581 12 := fin (sp 63 f147 (zz (sm f166 ee)))
def t145 : X 7190208 3069 8 := tP 0x1883143593da41b49c51c69c6dc f55
def t146 : X 7722816 3069 8 := tP 0x1871c83133993da41b49c4d951955a59b69c6dc f55
def t147 : X 453097152 3069 8 := tP 0x1881c83133543d54164d851955b59c61a65a f55
def t148 : X 494143296 3069 8 := tP 0x1874934d851a55b59c619 f55
def t149 : X 503441280 3069 8 := tP 0x1c83533943d54164d465a f55
def f168 : X 528349120 3069 11 := xx (sm t145 (sm t146 (sm t147 (sm t148 (sm t149 (sm f55 ee))))))
def f169 : X 528349151 3069 12 := fin (sp 63 f153 (zz (sm f168 ee)))
def t150 : X 7989150 4093 9 := tP 0x4908f11520d293414 f41
def t151 : X 392000960 4093 9 := tP 0x1901d621c352398519 f111
def t152 : X 486659933 4093 9 := tP 0x104908f11b18720c29830d41a4d851a55b59c f41
def t153 : X 494262080 4093 9 := tP 0x1c83123543943d54164d465a f22
def t154 : X 528349151 4085 12 := tP 0x118730d4994d851a55b59c f157
def t155 : X 528349151 4029 12 := tP 0x118730d4994d851a55b59c f162
abbrev QbW (k : ℕ) (s : St) : Bool := !QbO 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Qqa := Qcl 528349151 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040
abbrev Qnm : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffffffffffffffff (Qbv 528349151 374682571 [(460064448,9),(7989150,10),(392000960,10),(486659933,10),(494262080,10),(511305600,10)] (inpA 4093)) (fun l => Qb6 528349151 [63,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] l && Qbk 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 37086701731 12 l)).map (fun l => (⟨0, Nat.sub 37086701731 (sumC l), l⟩ : St)))
abbrev Qqd : List W := [⟨31, 0x7ffffff9240124012480249, 0x180c06030180c06030180c06030180c060312404081024a8449, 0x7f3f9fc8000124010000200, 0x180c06030180c06030180c060301ff3f9fc800052c110028600, 1090523137, 0, 1090523137⟩, ⟨126976, 0x3ffffff80000000000000004802490049000920, 0xc06030180c06030180c06030180c06030184822193060000120, 0x3cfe7f380000000000000000000400009000800, 0xc06030180c063cfe7f386030180c06030180020503029000800, 1, 0, 1⟩, ⟨8126464, 0x1ffffffc00000000000000000000000490049200924012, 0x30180c06030180c06030180c06030180c060a184060208904286, 0x19fcfe7c00000000000000000000000410009000020010, 0x30180c19fcfe7cc06030180c06030180c060a514029008020294, 262144, 0, 262144⟩, ⟨520093696, 0xffffffe000000000000000000000000000002009200924012480, 0xc06030180c06030180c06030180c060301800011204815213000, 0x3f9fcfe000000000000000000000000000002008000120000480, 0x3f9fcff80c06030180c06030180c060301802018004131201480, 64, 0, 64⟩, ⟨17043521, 0x7fc0000ff8000000ff80001ff0850814201085021, 0x4020100804020100804020100804020100800011004005011000, 0x5fc0000bf8000000bf800017f0840810200084021, 0x402010080405fd0080bfa010080bfa01017f0841810204094021, 1073741888, 0, 1073741888⟩, ⟨34087042, 0x3fe000000001ff0000001ff00003fe0062042a008c400188, 0x1008040201008040201008040201008040202084020008804082, 0x3be000000001df0000001df00003be004200280084400108, 0x10083be201008041df1008041df10083be204280280084c0410a, 17039360, 0, 17039360⟩, ⟨68174084, 0x7fc0000ff800000000003fe0000000000000a100142012a402, 0x482412090482412090482412090482412091260091060028449, 0x7d80000fb000000000003ec000000000000081000400102002, 0x4fd81209fb024120904827ec0904824120912c109044010204b, 1, 0, 1⟩, ⟨136348168, 0x7fc0000007fc00009100102012240244, 0xa8542a150a8542a150a8542a150a8542a150c902342a10302324, 0x2bc0000002bc00001000000002040040, 0xa8542a150a8542a150a82bea150a82bea1505802240a02142160, 4096, 0, 4096⟩, ⟨272696336, 0xff80001ff00003fe00000000000000000000040a448940810810, 0x30180c06030180c06030180c06030180c060408c085824c0810, 0xfc80001f900003f2000000000000000000000002040840810000, 0xfc8180df90301bf206030180c06030180c060002840cc2cd0000, 0, 0, 0⟩]
abbrev QjJ : List St := [511].map (QdE 37086701731 Qqd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qqb : Qnm = QjJ := by decide +kernel
abbrev n170_Y1 : List St := (QjJ).flatMap (Qqa 11)
def QoX : (n170_Y1.take 3).all (QbW 11) = true := by decide +kernel
def QoW : ((n170_Y1.drop 3).take 2).all (QbW 11) = true := by decide +kernel
def QoV : ((n170_Y1.drop 5).take 1).all (QbW 11) = true := by decide +kernel
def QoU : ((n170_Y1.drop 6).take 1).all (QbW 11) = true := by decide +kernel
def QoT : ((n170_Y1.drop 7).take 1).all (QbW 11) = true := by decide +kernel
def QoS : ((n170_Y1.drop 8).take 2).all (QbW 11) = true := by decide +kernel
def QoR : (n170_Y1.drop 10).all (QbW 11) = true := by decide +kernel
def QoY : (QjJ).all (QbW 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qad n170_Y1 (QbW 11) 3 QoX (Qab n170_Y1 (QbW 11) 3 2 QoW (Qab n170_Y1 (QbW 11) 5 1 QoV (Qab n170_Y1 (QbW 11) 6 1 QoU (Qab n170_Y1 (QbW 11) 7 1 QoT (Qab n170_Y1 (QbW 11) 8 2 QoS QoR))))))
def QoZ : (Qnm).all (QbW 12) = true := Qbm Qqb QoY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qqc : QaE 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 34905131040 37086701731 12 [(460064448,9),(7989150,10),(392000960,10),(486659933,10),(494262080,10),(511305600,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qp9 : E 528349151 4093 12 [63,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := Qas Qqc (sm t22 (sm t150 (sm t151 (sm t152 (sm t153 (sm t23 ee)))))) (Qa1 QoZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f170 : X 528349151 4093 12 := fin (sp 17452565520 f169 (sp 8726282760 f167 (sp 4363141380 f164 (sp 2181570690 f162 (sp 1090785345 t155 (sp 1056964608 f157 (sp 16515072 t154 (sp 258048 f156 (sp 63 f131 Qp9)))))))))
def f171 : X 255651855 4091 8 := xx ee
def t156 : X 285212689 3071 3 := tP 0x910a55859c f6
def f172 : X 391999511 3071 8 := xx (sm t156 ee)
def f173 : X 238608384 4079 4 := xx ee
def t157 : X 16781312 4091 0 := tP 0x29831861c f7
def t158 : X 104000 4091 4 := tP 0x18820924e28f31438f3d6516 f128
def t159 : X 108160 4091 4 := tP 0x1c820924e28f35438f3d6516 f128
def t160 : X 187478016 4091 4 := tP 0x30e3523933d54944d851955b61a65a f173
def f174 : X 460175040 4091 8 := xx (sm t157 (sm t158 (sm t159 (sm t160 ee))))
def f175 : X 7987230 3067 8 := xx ee
def f176 : X 520220703 2939 9 := xx ee
def t161 : X 486658077 3067 8 := tP 0x130d4d851a55b59c f175
def f177 : X 520220703 3067 9 := fin (sp 2181570690 f176 (zz (sm t161 ee)))
def f178 : X 528347167 3059 10 := xx ee
def f179 : X 528347167 3067 10 := fin (sp 16515072 f178 (zz (sm f177 ee)))
def t162 : X 1863680 4091 4 := tP 0x21428e31434e3934134934d6516 f128
def t163 : X 7987230 4091 7 := tP 0x4808f11520d24d293414 f24
def t164 : X 486658077 4091 7 := tP 0x808f11b20c24c29841a51a55b59c f24
def t165 : X 391999511 4091 8 := tP 0x1405a10e31635c4d8 f172
def t166 : X 460173339 4091 8 := tP 0x60470c910a f174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f180 : X 528347167 4091 10 := fin (sp 17452565520 f179 (zz (sm t162 (sm t163 (sm t164 (sm f171 (sm t165 (sm t166 ee))))))))
def f181 : X 255652815 4089 9 := xx ee
def f182 : X 255652815 4091 9 := fin (sp 4032 f181 (zz (sm f171 ee)))
def f183 : X 460175067 4090 9 := xx ee
def f184 : X 460175067 4091 9 := fin (sp 63 f183 (zz (sm f174 ee)))
def f185 : X 528349151 4075 12 := xx ee
def f186 : X 528349151 3515 12 := xx ee
def t167 : X 528349151 3451 12 := tP 0x118730d4994d851a55b59c f186
def f187 : X 528349151 3963 12 := fin (sp 8726282760 t167 (zz (sm f160 ee)))
def f188 : X 520220703 3451 9 := xx ee
def t168 : X 486658077 3579 8 := tP 0x130d4d851a55b59c f25
def f189 : X 520220703 3579 9 := fin (sp 2181570690 f188 (zz (sm t168 ee)))
def t169 : X 3727374 3835 6 := tP 0x4408f0cd10e20d24e28f3953d34144d5515 f141
def t170 : X 218157069 3835 6 := tP 0x408f0cc10e20c24e28f39b3d841a61b69b f141
def t171 : X 8253471 3835 9 := tP 0x160520950d411331035038f4984d951a55b59c61965c f189
def t172 : X 520220703 3835 9 := tP 0x1c05909b0da11831038f f189
def t173 : X 494260253 3835 9 := tP 0x130d4934d851a55b59c619 f93
def t174 : X 391999511 3835 8 := tP 0x8418c1cd21028e39051669c f151
abbrev Qak (k : ℕ) (s : St) : Bool := !QbO 528347167 374681611 153665556 0xffffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Qfk := Qcl 528347167 0xffffffffffffffffffffffffffffffffffffffff 2233928386592
abbrev Qnl : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffff (Qbv 528347167 374681611 [(3727374,7),(218157069,7),(8253471,10),(520220703,10),(494260253,10),(511303710,10),(391999511,9)] (inpA 3835)) (fun l => Qb6 528347167 [] l && Qbk 0xffffffffffffffffffffffffffffffffffffffff 2233928386592 2372458125604 11 l)).map (fun l => (⟨0, Nat.sub 2372458125604 (sumC l), l⟩ : St)))
abbrev Qp8 : List W := [⟨31, 0xffffff003c01e007003c01, 0x30303030303030303030303283803c0a0283803, 0xfcfcfc0004002007000400, 0x30303030303030303fcfcfc28040220a7280402, 0, 0, 0⟩, ⟨8126464, 0xffffff0000000000001e007003801e0070, 0x3030303030303030303030301601302242160130, 0xcfcfcf0000000000000800400180080040, 0x303030cfcfcf30303030303008014021c2080140, 262208, 0, 262208⟩, ⟨520093696, 0xffffff00000000000000000001c00e007801c00e, 0xc0c0c0c0c0c0c0c0c0c0c0c001c648001c01c648, 0x3f3f3f0000000000000000000000060060000006, 0x3f3f3fc0c0c0c0c0c0c0c0c00006460064000646, 4097, 0, 4097⟩, ⟨17043457, 0xff0000ff0000ff9022411204902241, 0x40404040404040404040404000c248000400c248, 0xbf0000bf0000bf9020011200902001, 0x4040404040bf4040bf4040bf90e009120090e009, 1073741825, 0, 1073741825⟩, ⟨34086914, 0xff00000000ff0000ff004111088842411108, 0x1010101010101010101010101001300042100130, 0xef00000000ef0000ef004110088800411008, 0x1010ef10101010ef1010ef105110388800511038, 16777280, 0, 16777280⟩, ⟨136347656, 0xff0000000c006001000c00, 0xa8a8a8a8a8a8a8a8a8a8a8a80704803a19070480, 0x5700000008004000000800, 0xa8a8a8a8a8a8a8a8a857a8a80708805a18070880, 68719476736, 0, 68719476736⟩, ⟨272695312, 0xff0000ff0000ff00000000002240920488224092, 0x202020202020202020202022038020080203802, 0xfd0000fd0000fd00000000000240900408024090, 0xfd0202fd0202fd02020202020278900408027890, 65, 0, 65⟩]
abbrev QjI : List St := [127].map (QdE 2372458125604 Qp8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qp6 : Qnl = QjI := by decide +kernel
abbrev n190_Y1 : List St := (QjI).flatMap (Qfk 10)
def QoO : (n190_Y1.take 1).all (Qak 10) = true := by decide +kernel
def QoN : ((n190_Y1.drop 1).take 2).all (Qak 10) = true := by decide +kernel
def QoM : ((n190_Y1.drop 3).take 2).all (Qak 10) = true := by decide +kernel
abbrev n190_Y5 : List St := ((n190_Y1.drop 5).take 1).flatMap (Qfk 9)
def QoK : (n190_Y5.take 3).all (Qak 9) = true := by decide +kernel
def QoJ : ((n190_Y5.drop 3).take 1).all (Qak 9) = true := by decide +kernel
def QoI : ((n190_Y5.drop 4).take 5).all (Qak 9) = true := by decide +kernel
def QoH : ((n190_Y5.drop 9).take 3).all (Qak 9) = true := by decide +kernel
def QmJ : ((n190_Y5.drop 12).take 1).all (Qak 9) = true := by decide +kernel
def QmI : ((n190_Y5.drop 13).take 4).all (Qak 9) = true := by decide +kernel
def QmH : ((n190_Y5.drop 17).take 5).all (Qak 9) = true := by decide +kernel
def QmG : (n190_Y5.drop 22).all (Qak 9) = true := by decide +kernel
def QoL : ((n190_Y1.drop 5).take 1).all (Qak 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n190_Y5 (Qak 9) 3 QoK (Qab n190_Y5 (Qak 9) 3 1 QoJ (Qab n190_Y5 (Qak 9) 4 5 QoI (Qab n190_Y5 (Qak 9) 9 3 QoH (Qab n190_Y5 (Qak 9) 12 1 QmJ (Qab n190_Y5 (Qak 9) 13 4 QmI (Qab n190_Y5 (Qak 9) 17 5 QmH QmG)))))))
abbrev n190_Y14 : List St := ((n190_Y1.drop 6).take 1).flatMap (Qfk 9)
def QmE : (n190_Y14.take 4).all (Qak 9) = true := by decide +kernel
def QmD : ((n190_Y14.drop 4).take 1).all (Qak 9) = true := by decide +kernel
def QmC : ((n190_Y14.drop 5).take 6).all (Qak 9) = true := by decide +kernel
def QmB : ((n190_Y14.drop 11).take 7).all (Qak 9) = true := by decide +kernel
def QmA : (n190_Y14.drop 18).all (Qak 9) = true := by decide +kernel
def QmF : ((n190_Y1.drop 6).take 1).all (Qak 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n190_Y14 (Qak 9) 4 QmE (Qab n190_Y14 (Qak 9) 4 1 QmD (Qab n190_Y14 (Qak 9) 5 6 QmC (Qab n190_Y14 (Qak 9) 11 7 QmB QmA))))
def Qmz : ((n190_Y1.drop 7).take 1).all (Qak 10) = true := by decide +kernel
def Qmy : ((n190_Y1.drop 8).take 1).all (Qak 10) = true := by decide +kernel
def Qmx : ((n190_Y1.drop 9).take 1).all (Qak 10) = true := by decide +kernel
def Qmw : ((n190_Y1.drop 10).take 3).all (Qak 10) = true := by decide +kernel
abbrev n190_Y24 : List St := ((n190_Y1.drop 13).take 1).flatMap (Qfk 9)
def Qmu : (n190_Y24.take 2).all (Qak 9) = true := by decide +kernel
def Qmt : ((n190_Y24.drop 2).take 1).all (Qak 9) = true := by decide +kernel
def Qms : ((n190_Y24.drop 3).take 6).all (Qak 9) = true := by decide +kernel
def Qmr : ((n190_Y24.drop 9).take 4).all (Qak 9) = true := by decide +kernel
def Qmq : ((n190_Y24.drop 13).take 8).all (Qak 9) = true := by decide +kernel
def Qmp : (n190_Y24.drop 21).all (Qak 9) = true := by decide +kernel
def Qmv : ((n190_Y1.drop 13).take 1).all (Qak 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n190_Y24 (Qak 9) 2 Qmu (Qab n190_Y24 (Qak 9) 2 1 Qmt (Qab n190_Y24 (Qak 9) 3 6 Qms (Qab n190_Y24 (Qak 9) 9 4 Qmr (Qab n190_Y24 (Qak 9) 13 8 Qmq Qmp)))))
def Qmo : ((n190_Y1.drop 14).take 1).all (Qak 10) = true := by decide +kernel
def Qmn : ((n190_Y1.drop 15).take 1).all (Qak 10) = true := by decide +kernel
def Qmm : ((n190_Y1.drop 16).take 1).all (Qak 10) = true := by decide +kernel
def Qml : ((n190_Y1.drop 17).take 1).all (Qak 10) = true := by decide +kernel
def Qmk : ((n190_Y1.drop 18).take 4).all (Qak 10) = true := by decide +kernel
def Qmj : (n190_Y1.drop 22).all (Qak 10) = true := by decide +kernel
def QoP : (QjI).all (Qak 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n190_Y1 (Qak 10) 1 QoO (Qab n190_Y1 (Qak 10) 1 2 QoN (Qab n190_Y1 (Qak 10) 3 2 QoM (Qab n190_Y1 (Qak 10) 5 1 QoL (Qab n190_Y1 (Qak 10) 6 1 QmF (Qab n190_Y1 (Qak 10) 7 1 Qmz (Qab n190_Y1 (Qak 10) 8 1 Qmy (Qab n190_Y1 (Qak 10) 9 1 Qmx (Qab n190_Y1 (Qak 10) 10 3 Qmw (Qab n190_Y1 (Qak 10) 13 1 Qmv (Qab n190_Y1 (Qak 10) 14 1 Qmo (Qab n190_Y1 (Qak 10) 15 1 Qmn (Qab n190_Y1 (Qak 10) 16 1 Qmm (Qab n190_Y1 (Qak 10) 17 1 Qml (Qab n190_Y1 (Qak 10) 18 4 Qmk Qmj)))))))))))))))
def QoQ : (Qnl).all (Qak 11) = true := Qbm Qp6 QoP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qp7 : QaE 528347167 374681611 153665556 0xffffffffffffffffffffffffffffffffffffffff 2233928386592 2372458125604 11 [(3727374,7),(218157069,7),(8253471,10),(520220703,10),(494260253,10),(511303710,10),(391999511,9)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qp5 : E 528347167 3835 11 [] := Qas Qp7 (sm t169 (sm t170 (sm t171 (sm t172 (sm t173 (sm f93 (sm t174 ee))))))) (Qa1 QoQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f190 : X 528347167 3835 11 := fin Qp5
def f191 : X 528349151 3833 12 := xx ee
def f192 : X 528349151 3835 12 := fin (sp 4032 f191 (zz (sm f190 ee)))
def f193 : X 3727374 3579 5 := xx ee
def t175 : X 218157069 3579 5 := tP 0x130d4d851a55b f193
def t176 : X 255651840 3579 7 := tP 0x3143523933d549a4d851955b f115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f194 : X 255651855 3579 9 := xx (sm f193 (sm t175 (sm t176 ee)))
def f195 : X 511303710 3563 9 := xx ee
def f196 : X 511303710 3579 9 := fin (sp 1056964608 f195 (zz (sm f25 ee)))
def f197 : X 511305600 3567 8 := xx ee
def t177 : X 8253471 3579 9 := tP 0x130d4984d951a55b59c619 f189
def t178 : X 494260253 3579 9 := tP 0x130d4934d851a55b59c619 f196
def t179 : X 460173339 3579 8 := tP 0x70480c910a30e3523933d54164944d851955b59c61a65a f197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f198 : X 528347167 3579 11 := xx (sm t176 (sm t177 (sm f189 (sm f194 (sm t178 (sm f196 (sm t179 ee)))))))
def f199 : X 528349151 3577 12 := xx ee
def f200 : X 528349151 3579 12 := fin (sp 4032 f199 (zz (sm f198 ee)))
def f201 : X 528349151 3066 12 := xx ee
def f202 : X 528349151 2555 12 := xx ee
def t180 : X 392000960 3067 10 := tP 0x1881c831435239341649a4d851959c f158
def f203 : X 528349151 3067 12 := fin (sp 63 f201 (sp 8726282760 f202 (zz (sm t180 ee))))
def t181 : X 87360 4091 4 := tP 0x19428e316 f128
def t182 : X 116508 4091 6 := tP 0x908a0c810920c25829a3983da41b61a69b f15
def t183 : X 392000960 4091 9 := tP 0x1881d421a28e31a35239841a49451959969c f111
def t184 : X 486659933 4091 9 := tP 0x104908f11b18720c29830d41a4d851a55b59c f28
def t185 : X 528349151 4083 12 := tP 0x118730d4994d851a55b59c f185
def t186 : X 528349151 4027 12 := tP 0x118730d4994d851a55b59c f187
abbrev QaA (k : ℕ) (s : St) : Bool := !QbO 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev QeJ := Qcl 528349151 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400
abbrev Qnk : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffffffffffffffff (Qbv 528349151 374682571 [(87360,5),(116508,7),(7987230,8),(486658077,8),(7989150,10),(392000960,10),(486659933,10),(528347167,11),(255652815,10),(460175067,10)] (inpA 4091)) (fun l => Qb6 528349151 [63,4032,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] l && Qbk 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 622207207614859623 12 l)).map (fun l => (⟨0, Nat.sub 622207207614859623 (sumC l), l⟩ : St)))
abbrev Qp4 : List W := [⟨31, 0x7ffffff9240124012480249, 0x180c06030180c06030180c06030180c060312404081024a8449, 0x7f3f9fc8000124010000200, 0x180c06030180c06030180c060301ff3f9fc800052c110028600, 1073741825, 0, 1073741825⟩, ⟨1984, 0x7ffffffff80000000124802480249004, 0x201008040201008040201008040201008040408800480040810, 0x7eff7fbfd80000000124002000209004, 0x20100804020100804027eff7fbfd8100804052c002000209814, 4398046777344, 0, 4398046777344⟩, ⟨8126464, 0x1ffffffc00000000000000000000000490049200924012, 0x30180c06030180c06030180c06030180c060a184060208904286, 0x19fcfe7c00000000000000000000000410009000020010, 0x30180c19fcfe7cc06030180c06030180c060a514029008020294, 68719738945, 0, 68719738945⟩, ⟨520093696, 0xffffffe000000000000000000000000000002009200924012480, 0xc06030180c06030180c06030180c060301800011204815213000, 0x3f9fcfe000000000000000000000000000002008000120000480, 0x3f9fcff80c06030180c06030180c060301802018004131201480, 16781377, 0, 16781377⟩, ⟨17043521, 0x7fc0000ff8000000ff80001ff0850814201085021, 0x4020100804020100804020100804020100800011004005011000, 0x5fc0000bf8000000bf800017f0840810200084021, 0x402010080405fd0080bfa010080bfa01017f0841810204094021, 16781376, 0, 16781376⟩, ⟨34087042, 0x3fe000000001ff0000001ff00003fe0062042a008c400188, 0x1008040201008040201008040201008040202084020008804082, 0x3be000000001df0000001df00003be004200280084400108, 0x10083be201008041df1008041df10083be204280280084c0410a, 68719738945, 0, 68719738945⟩, ⟨68174084, 0x7fc0000ff800000000003fe0000000000000a100142012a402, 0x482412090482412090482412090482412091260091060028449, 0x7d80000fb000000000003ec000000000000081000400102002, 0x4fd81209fb024120904827ec0904824120912c109044010204b, 18014398509481984, 0, 18014398509481984⟩, ⟨136348168, 0x7fc0000007fc00009100102012240244, 0xa8542a150a8542a150a8542a150a8542a150c902342a10302324, 0x2bc0000002bc00001000000002040040, 0xa8542a150a8542a150a82bea150a82bea1505802240a02142160, 1073741825, 0, 1073741825⟩, ⟨272696336, 0xff80001ff00003fe00000000000000000000040a448940810810, 0x30180c06030180c06030180c06030180c060408c085824c0810, 0xfc80001f900003f2000000000000000000000002040840810000, 0xfc8180df90301bf206030180c06030180c060002840cc2cd0000, 281474976710656, 0, 281474976710656⟩]
abbrev QjH : List St := [511].map (QdE 622207207614859623 Qp4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qp2 : Qnk = QjH := by decide +kernel
abbrev n204_Y1 : List St := (QjH).flatMap (QeJ 11)
abbrev n204_Y2 : List St := (n204_Y1.take 1).flatMap (QeJ 10)
def QoD : (n204_Y2.take 9).all (QaA 10) = true := by decide +kernel
def QoC : ((n204_Y2.drop 9).take 7).all (QaA 10) = true := by decide +kernel
def QoB : (n204_Y2.drop 16).all (QaA 10) = true := by decide +kernel
def QoE : (n204_Y1.take 1).all (QaA 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n204_Y2 (QaA 10) 9 QoD (Qab n204_Y2 (QaA 10) 9 7 QoC QoB))
def QoA : ((n204_Y1.drop 1).take 1).all (QaA 11) = true := by decide +kernel
def Qoz : ((n204_Y1.drop 2).take 1).all (QaA 11) = true := by decide +kernel
def Qoy : ((n204_Y1.drop 3).take 1).all (QaA 11) = true := by decide +kernel
abbrev n204_Y9 : List St := ((n204_Y1.drop 4).take 1).flatMap (QeJ 10)
def Qmi : (n204_Y9.take 3).all (QaA 10) = true := by decide +kernel
def Qmh : ((n204_Y9.drop 3).take 5).all (QaA 10) = true := by decide +kernel
def Qmg : ((n204_Y9.drop 8).take 6).all (QaA 10) = true := by decide +kernel
def Qmf : (n204_Y9.drop 14).all (QaA 10) = true := by decide +kernel
def Qox : ((n204_Y1.drop 4).take 1).all (QaA 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n204_Y9 (QaA 10) 3 Qmi (Qab n204_Y9 (QaA 10) 3 5 Qmh (Qab n204_Y9 (QaA 10) 8 6 Qmg Qmf)))
abbrev n204_Y14 : List St := ((n204_Y1.drop 5).take 1).flatMap (QeJ 10)
def Qmd : (n204_Y14.take 7).all (QaA 10) = true := by decide +kernel
def Qmc : ((n204_Y14.drop 7).take 6).all (QaA 10) = true := by decide +kernel
def Qmb : (n204_Y14.drop 13).all (QaA 10) = true := by decide +kernel
def Qme : ((n204_Y1.drop 5).take 1).all (QaA 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n204_Y14 (QaA 10) 7 Qmd (Qab n204_Y14 (QaA 10) 7 6 Qmc Qmb))
abbrev n204_Y18 : List St := ((n204_Y1.drop 6).take 1).flatMap (QeJ 10)
def Ql9 : (n204_Y18.take 9).all (QaA 10) = true := by decide +kernel
def Ql8 : (n204_Y18.drop 9).all (QaA 10) = true := by decide +kernel
def Qma : ((n204_Y1.drop 6).take 1).all (QaA 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n204_Y18 (QaA 10) 9 Ql9 Ql8)
def Ql7 : ((n204_Y1.drop 7).take 1).all (QaA 11) = true := by decide +kernel
def Ql6 : ((n204_Y1.drop 8).take 4).all (QaA 11) = true := by decide +kernel
def Ql5 : ((n204_Y1.drop 12).take 5).all (QaA 11) = true := by decide +kernel
def Ql4 : (n204_Y1.drop 17).all (QaA 11) = true := by decide +kernel
def QoF : (QjH).all (QaA 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qad n204_Y1 (QaA 11) 1 QoE (Qab n204_Y1 (QaA 11) 1 1 QoA (Qab n204_Y1 (QaA 11) 2 1 Qoz (Qab n204_Y1 (QaA 11) 3 1 Qoy (Qab n204_Y1 (QaA 11) 4 1 Qox (Qab n204_Y1 (QaA 11) 5 1 Qme (Qab n204_Y1 (QaA 11) 6 1 Qma (Qab n204_Y1 (QaA 11) 7 1 Ql7 (Qab n204_Y1 (QaA 11) 8 4 Ql6 (Qab n204_Y1 (QaA 11) 12 5 Ql5 Ql4))))))))))
def QoG : (Qnk).all (QaA 12) = true := Qbm Qp2 QoF
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Qp3 : QaE 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 622207207614859623 12 [(87360,5),(116508,7),(7987230,8),(486658077,8),(7989150,10),(392000960,10),(486659933,10),(528347167,11),(255652815,10),(460175067,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def Qp1 : E 528349151 4091 12 [63,4032,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := Qas Qp3 (sm t181 (sm t182 (sm t163 (sm t164 (sm t29 (sm t183 (sm t184 (sm f180 (sm f182 (sm f184 ee)))))))))) (Qa1 QoG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f204 : X 528349151 4091 12 := fin (sp 17452565520 f203 (sp 8726282760 f200 (sp 4363141380 f192 (sp 2181570690 f187 (sp 1090785345 t186 (sp 1056964608 f185 (sp 16515072 t185 (sp 4032 f156 (sp 63 f132 Qp1)))))))))
def t187 : X 6123543 3959 8 := tP 0x704808910a1d621225429331535939a41b49c51655659c65b69c6dc f55
def t188 : X 374867350 3959 8 := tP 0x4909511b21929351c55b f55
def t189 : X 374956054 3959 8 := tP 0x470881091cd21924d29335339541b4d551a55959a65b69c f55
def t190 : X 392000960 3959 9 := tP 0x1921d421629331235639341465a69c f108
abbrev QaZ (k : ℕ) (s : St) : Bool := !QbO 392000983 374682051 17318932 0xfffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev Qni := Qcl 392000983 0xfffffffffffffffffffffffffffffffffffff 8521760
abbrev Qnj : List St := ((Qb1 0xfffffffffffffffffffffffffffffffffffff (Qbv 392000983 374682051 [(6123543,9),(374867350,9),(374956054,9),(392000960,10)] (inpA 3959)) (fun l => Qb6 392000983 [] l && Qbk 0xfffffffffffffffffffffffffffffffffffff 8521760 8792226 11 l)).map (fun l => (⟨0, Nat.sub 8792226 (sumC l), l⟩ : St)))
abbrev Qp0 : List W := [⟨23, 0xfff000003f00000003f, 0xc30c30c30c30c30c30c3242041b24242041b, 0xf3c0000024000000024, 0xc30c30c30c30c30c3f3c2420424242420424, 262144, 0, 262144⟩, ⟨1472, 0x3ffff0000001fc0000001fc0, 0x1041041041041041041044040940404040940, 0x3befb0000001680000001680, 0x10410410410413befb1044041680404041680, 4097, 0, 4097⟩, ⟨94208, 0xffffc000000000fe0000000fe000, 0x208208208208208208208088b00008088b000, 0xdf7dc00000000074000000074000, 0x208208208df7dc82082080875000080875000, 64, 0, 64⟩, ⟨385875968, 0xffffc00000000000000000000000ff0000000, 0x8208208208208208208200204084920204084, 0x7df7c000000000000000000000006d0000000, 0x7df7e082082082082082002040846d0204084, 1, 0, 1⟩, ⟨17043521, 0x3f000fc003f03f03060c70003060c7, 0x8208208208208208208200204084920204084, 0x1f0007c001f01f0102043000102043, 0x82082081f8207e081f81f0102043920102043, 4160, 0, 4160⟩, ⟨68174084, 0x3f000fc000003f0000001c01c001c1c01c00, 0x2492492492492492492490c8b4090c0c8b409, 0x36000d800000360000001000800101000800, 0x276249d89249276249249108a80910108a809, 0, 0, 0⟩, ⟨272696336, 0xfc003f000fc0000000000e0e0000e0e0e0000, 0x1861861861861861861866060952606060952, 0xe40039000e400000000008080000808080000, 0xe461b9186e461861861868080952808080952, 0, 0, 0⟩]
abbrev QjG : List St := [127].map (QdE 8792226 Qp0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpY : Qnj = QjG := by decide +kernel
abbrev n205_Y1 : List St := (QjG).flatMap (Qni 10)
abbrev n205_Y2 : List St := (n205_Y1.take 1).flatMap (Qni 9)
def Qot : (n205_Y2.take 1).all (QaZ 9) = true := by decide +kernel
def Qos : ((n205_Y2.drop 1).take 3).all (QaZ 9) = true := by decide +kernel
def Qor : ((n205_Y2.drop 4).take 4).all (QaZ 9) = true := by decide +kernel
def Qoq : ((n205_Y2.drop 8).take 5).all (QaZ 9) = true := by decide +kernel
def Qop : (n205_Y2.drop 13).all (QaZ 9) = true := by decide +kernel
def Qou : (n205_Y1.take 1).all (QaZ 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n205_Y2 (QaZ 9) 1 Qot (Qab n205_Y2 (QaZ 9) 1 3 Qos (Qab n205_Y2 (QaZ 9) 4 4 Qor (Qab n205_Y2 (QaZ 9) 8 5 Qoq Qop))))
def Qoo : ((n205_Y1.drop 1).take 1).all (QaZ 10) = true := by decide +kernel
def Qon : ((n205_Y1.drop 2).take 1).all (QaZ 10) = true := by decide +kernel
def Ql3 : ((n205_Y1.drop 3).take 1).all (QaZ 10) = true := by decide +kernel
def Ql2 : ((n205_Y1.drop 4).take 1).all (QaZ 10) = true := by decide +kernel
def Ql1 : ((n205_Y1.drop 5).take 2).all (QaZ 10) = true := by decide +kernel
def Ql0 : ((n205_Y1.drop 7).take 2).all (QaZ 10) = true := by decide +kernel
def QlZ : ((n205_Y1.drop 9).take 2).all (QaZ 10) = true := by decide +kernel
def QlY : ((n205_Y1.drop 11).take 3).all (QaZ 10) = true := by decide +kernel
def QlX : (n205_Y1.drop 14).all (QaZ 10) = true := by decide +kernel
def Qov : (QjG).all (QaZ 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n205_Y1 (QaZ 10) 1 Qou (Qab n205_Y1 (QaZ 10) 1 1 Qoo (Qab n205_Y1 (QaZ 10) 2 1 Qon (Qab n205_Y1 (QaZ 10) 3 1 Ql3 (Qab n205_Y1 (QaZ 10) 4 1 Ql2 (Qab n205_Y1 (QaZ 10) 5 2 Ql1 (Qab n205_Y1 (QaZ 10) 7 2 Ql0 (Qab n205_Y1 (QaZ 10) 9 2 QlZ (Qab n205_Y1 (QaZ 10) 11 3 QlY QlX)))))))))
def Qow : (Qnj).all (QaZ 11) = true := Qbm QpY Qov
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpZ : QaE 392000983 374682051 17318932 0xfffffffffffffffffffffffffffffffffffff 8521760 8792226 11 [(6123543,9),(374867350,9),(374956054,9),(392000960,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QpX : E 392000983 3959 11 [] := Qas QpZ (sm t187 (sm t188 (sm t189 (sm t190 ee)))) (Qa1 Qow)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f205 : X 392000983 3959 11 := fin QpX
def f206 : X 385970199 3951 7 := xx ee
def t191 : X 119275527 3951 7 := tP 0x604808a19221429331239341465c f76
def t192 : X 119304192 3951 7 := tP 0x19221429335241249465c f76
def t193 : X 323747859 3951 7 := tP 0x604810a19221629331239341665a69c f76
def f207 : X 391999511 3951 10 := xx (sm t191 (sm t192 (sm t193 (sm f206 ee))))
def f208 : X 392000983 3949 11 := xx ee
def f209 : X 392000983 3951 11 := fin (sp 4032 f208 (zz (sm f207 ee)))
def f210 : X 392000983 3051 11 := xx ee
def f211 : X 392000983 3055 11 := fin (sp 258048 f210 (zz (sm f135 ee)))
def t194 : X 352322901 4079 6 := tP 0x908e10f19021029839841c51c55859a61c69c f16
def t195 : X 352407573 4079 6 := tP 0x808910a20c24c29830f41a51a55859c61a f16
def t196 : X 352408917 4079 8 := tP 0x708910d18f1cf20c24f29831335341a4d851a55859c61a f31
def t197 : X 391906775 4079 9 := tP 0x8418c1cd20e29039051669c f85
def t198 : X 392000960 4079 9 := tP 0x1cc21229839341959a f111
def t199 : X 392000983 4015 11 := tP 0x118730d4994d851a59c f205
def t200 : X 392000983 3823 11 := tP 0x8418c1cd21028e51669c f211
abbrev Qbx (k : ℕ) (s : St) : Bool := !QbO 392000983 374682051 17318932 0xfffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Qng := Qcl 392000983 0xfffffffffffffffffffffffffffffffffffff 34905131040
abbrev Qnh : List St := ((Qb1 0xfffffffffffffffffffffffffffffffffffff (Qbv 392000983 374682051 [(352322901,7),(352407573,7),(352408917,9),(391906775,10),(391999511,10),(392000960,10)] (inpA 4079)) (fun l => Qb6 392000983 [1090785345,2181570690,4363141380,17452565520] l && Qbk 0xfffffffffffffffffffffffffffffffffffff 34905131040 35995920676 11 l)).map (fun l => (⟨0, Nat.sub 35995920676 (sumC l), l⟩ : St)))
abbrev QpW : List W := [⟨23, 0xfff000003f00000003f, 0xc30c30c30c30c30c30c3242041b24242041b, 0xf3c0000024000000024, 0xc30c30c30c30c30c3f3c2420424242420424, 1073741824, 0, 1073741824⟩, ⟨1472, 0x3ffff0000001fc0000001fc0, 0x1041041041041041041044040940404040940, 0x3befb0000001680000001680, 0x10410410410413befb1044041680404041680, 16777280, 0, 16777280⟩, ⟨94208, 0xffffc000000000fe0000000fe000, 0x208208208208208208208088b00008088b000, 0xdf7dc00000000074000000074000, 0x208208208df7dc82082080875000080875000, 262145, 0, 262145⟩, ⟨6029312, 0x3ffff000000000000ff0000000ff00000, 0x4104104104104104104109110220019110220, 0x2fbef0000000000006e00000006e00000, 0x41042fbef4104104104106e10220016e10220, 4161, 0, 4161⟩, ⟨17043521, 0x3f000fc003f03f03060c70003060c7, 0x8208208208208208208200204084920204084, 0x1f0007c001f01f0102043000102043, 0x82082081f8207e081f81f0102043920102043, 0, 0, 0⟩, ⟨34087042, 0xfc000003f000fc0fc00018338030018338, 0x4104104104104104104109110220019110220, 0xbc000002f000bc0bc00008118020008118, 0x410bd041042f410bd0bd09108118029108118, 4161, 0, 4161⟩, ⟨68174084, 0x3f000fc000003f0000001c01c001c1c01c00, 0x2492492492492492492490c8b4090c0c8b409, 0x36000d800000360000001000800101000800, 0x276249d89249276249249108a80910108a809, 0, 0, 0⟩, ⟨272696336, 0xfc003f000fc0000000000e0e0000e0e0e0000, 0x1861861861861861861866060952606060952, 0xe40039000e400000000008080000808080000, 0xe461b9186e461861861868080952808080952, 0, 0, 0⟩]
abbrev QjF : List St := [255].map (QdE 35995920676 QpW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpU : Qnh = QjF := by decide +kernel
abbrev n212_Y1 : List St := (QjF).flatMap (Qng 10)
abbrev n212_Y2 : List St := (n212_Y1.take 1).flatMap (Qng 9)
def Qoj : (n212_Y2.take 14).all (Qbx 9) = true := by decide +kernel
def Qoi : (n212_Y2.drop 14).all (Qbx 9) = true := by decide +kernel
def Qok : (n212_Y1.take 1).all (Qbx 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n212_Y2 (Qbx 9) 14 Qoj Qoi)
def Qoh : ((n212_Y1.drop 1).take 1).all (Qbx 10) = true := by decide +kernel
def Qog : ((n212_Y1.drop 2).take 1).all (Qbx 10) = true := by decide +kernel
def Qof : ((n212_Y1.drop 3).take 1).all (Qbx 10) = true := by decide +kernel
def Qoe : ((n212_Y1.drop 4).take 1).all (Qbx 10) = true := by decide +kernel
def Qod : ((n212_Y1.drop 5).take 3).all (Qbx 10) = true := by decide +kernel
def QlW : ((n212_Y1.drop 8).take 5).all (Qbx 10) = true := by decide +kernel
def QlV : (n212_Y1.drop 13).all (Qbx 10) = true := by decide +kernel
def Qol : (QjF).all (Qbx 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n212_Y1 (Qbx 10) 1 Qok (Qab n212_Y1 (Qbx 10) 1 1 Qoh (Qab n212_Y1 (Qbx 10) 2 1 Qog (Qab n212_Y1 (Qbx 10) 3 1 Qof (Qab n212_Y1 (Qbx 10) 4 1 Qoe (Qab n212_Y1 (Qbx 10) 5 3 Qod (Qab n212_Y1 (Qbx 10) 8 5 QlW QlV)))))))
def Qom : (Qnh).all (Qbx 11) = true := Qbm QpU Qol
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpV : QaE 392000983 374682051 17318932 0xfffffffffffffffffffffffffffffffffffff 34905131040 35995920676 11 [(352322901,7),(352407573,7),(352408917,9),(391906775,10),(391999511,10),(392000960,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QpT : E 392000983 4079 11 [1090785345,2181570690,4363141380,17452565520] := Qas QpV (sm t194 (sm t195 (sm t196 (sm t197 (sm f85 (sm t198 ee)))))) (Qa1 Qom)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f212 : X 392000983 4079 11 := fin (sp 17452565520 f211 (sp 4363141380 t200 (sp 2181570690 f209 (sp 1090785345 t199 QpT))))
def t201 : X 218157069 3567 6 := tP 0x408f11b20c25b29841a61b69b f141
def f213 : X 255651855 3567 9 := xx (sm t201 (sm f115 ee))
def t202 : X 201326604 3567 3 := tP 0x890ca25a29b69c6dc f107
def t203 : X 402653208 3567 3 := tP 0xc910a25c29b f107
def f214 : X 494260253 3567 9 := xx (sm t202 (sm t203 ee))
def t204 : X 469876764 3567 6 := tP 0x8e0d010f21a25c29b6dc f140
def t205 : X 460062747 3567 7 := tP 0x30420950c611b2122983153934194d859861b69b f116
abbrev Qbo (k : ℕ) (s : St) : Bool := !QbO 528347167 374681611 153665556 0xffffffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Qne := Qcl 528347167 0xffffffffffffffffffffffffffffffffffffffff 545392672
abbrev Qnf : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffff (Qbv 528347167 374681611 [(469876764,7),(255651840,8),(460062747,8),(255651855,10),(494260253,10)] (inpA 3567)) (fun l => Qb6 528347167 [] l && Qbk 0xffffffffffffffffffffffffffffffffffffffff 545392672 562444516 11 l)).map (fun l => (⟨0, Nat.sub 562444516 (sumC l), l⟩ : St)))
abbrev QpS : List W := [⟨31, 0xffffff003c01e007003c01, 0x30303030303030303030303283803c0a0283803, 0xfcfcfc0004002007000400, 0x30303030303030303fcfcfc28040220a7280402, 64, 0, 64⟩, ⟨126976, 0xffffff000000e003801c00e00380, 0xc0c0c0c0c0c0c0c0c0c0c0cc000841d01c00084, 0xf3f3f30000002003000000200300, 0xc0c0c0c0c0cf3f3f30c0c0c2003040101200304, 4096, 0, 4096⟩, ⟨8126464, 0xffffff0000000000001e007003801e0070, 0x3030303030303030303030301601302242160130, 0xcfcfcf0000000000000800400180080040, 0x303030cfcfcf30303030303008014021c2080140, 1, 0, 1⟩, ⟨17043457, 0xff0000ff0000ff9022411204902241, 0x40404040404040404040404000c248000400c248, 0xbf0000bf0000bf9020011200902001, 0x4040404040bf4040bf4040bf90e009120090e009, 1, 0, 1⟩, ⟨34086914, 0xff00000000ff0000ff004111088842411108, 0x1010101010101010101010101001300042100130, 0xef00000000ef0000ef004110088800411008, 0x1010ef10101010ef1010ef105110388800511038, 16777217, 0, 16777217⟩, ⟨68173828, 0xff0000ff000000000000000c802401300c8024, 0x50505050505050505050505c80005c520c80005, 0xfa0000fa000000000000000480200010048020, 0x5fa0505fa05050505050505c48021c410c48021, 4096, 0, 4096⟩, ⟨272695312, 0xff0000ff0000ff00000000002240920488224092, 0x202020202020202020202022038020080203802, 0xfd0000fd0000fd00000000000240900408024090, 0xfd0202fd0202fd02020202020278900408027890, 262208, 0, 262208⟩]
abbrev QjE : List St := [127].map (QdE 562444516 QpS)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpQ : Qnf = QjE := by decide +kernel
abbrev n215_Y1 : List St := (QjE).flatMap (Qne 10)
def Qoa : (n215_Y1.take 1).all (Qbo 10) = true := by decide +kernel
def Qn9 : ((n215_Y1.drop 1).take 3).all (Qbo 10) = true := by decide +kernel
def Qn8 : ((n215_Y1.drop 4).take 2).all (Qbo 10) = true := by decide +kernel
def Qn7 : ((n215_Y1.drop 6).take 2).all (Qbo 10) = true := by decide +kernel
abbrev n215_Y6 : List St := ((n215_Y1.drop 8).take 1).flatMap (Qne 9)
def Qn5 : (n215_Y6.take 9).all (Qbo 9) = true := by decide +kernel
def Qn4 : (n215_Y6.drop 9).all (Qbo 9) = true := by decide +kernel
def Qn6 : ((n215_Y1.drop 8).take 1).all (Qbo 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n215_Y6 (Qbo 9) 9 Qn5 Qn4)
def Qn3 : ((n215_Y1.drop 9).take 3).all (Qbo 10) = true := by decide +kernel
def QlU : ((n215_Y1.drop 12).take 5).all (Qbo 10) = true := by decide +kernel
def QlT : ((n215_Y1.drop 17).take 4).all (Qbo 10) = true := by decide +kernel
def QlS : (n215_Y1.drop 21).all (Qbo 10) = true := by decide +kernel
def Qob : (QjE).all (Qbo 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n215_Y1 (Qbo 10) 1 Qoa (Qab n215_Y1 (Qbo 10) 1 3 Qn9 (Qab n215_Y1 (Qbo 10) 4 2 Qn8 (Qab n215_Y1 (Qbo 10) 6 2 Qn7 (Qab n215_Y1 (Qbo 10) 8 1 Qn6 (Qab n215_Y1 (Qbo 10) 9 3 Qn3 (Qab n215_Y1 (Qbo 10) 12 5 QlU (Qab n215_Y1 (Qbo 10) 17 4 QlT QlS))))))))
def Qoc : (Qnf).all (Qbo 11) = true := Qbm QpQ Qob
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpR : QaE 528347167 374681611 153665556 0xffffffffffffffffffffffffffffffffffffffff 545392672 562444516 11 [(469876764,7),(255651840,8),(460062747,8),(255651855,10),(494260253,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QpP : E 528347167 3567 11 [] := Qas QpR (sm t204 (sm f115 (sm t205 (sm f213 (sm f214 ee))))) (Qa1 Qoc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f215 : X 528347167 3567 11 := fin QpP
def f216 : X 528349151 3565 12 := xx ee
def f217 : X 528349151 3567 12 := fin (sp 4032 f216 (zz (sm f215 ee)))
def f218 : X 528349151 4079 12 := fin (sp 8726282760 f217 (zz (sm f212 ee)))
def t206 : X 392000983 3964 11 := tP 0x8418c1cd21028e51669c f159
def f219 : X 392000983 3966 11 := fin (sp 4032 t206 (zz (sm t112 ee)))
def t207 : X 5768598 3967 6 := tP 0x4908e10f1d02142562934164d5 f16
def t208 : X 5857302 3967 6 := tP 0x4808910a21625429334f3933d44164d5516 f16
def t209 : X 391906775 3967 9 := tP 0x1605c08410a18c1cd20e29031435a3904d851669c f85
def t210 : X 392000960 3967 9 := tP 0x1921d421629331235639341465a69c f111
abbrev QaH (k : ℕ) (s : St) : Bool := !QbO 392000983 374682051 17318932 0xfffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Qfj := Qcl 392000983 0xfffffffffffffffffffffffffffffffffffff 34905131040
abbrev Qnd : List St := ((Qb1 0xfffffffffffffffffffffffffffffffffffff (Qbv 392000983 374682051 [(5768598,7),(5857302,7),(5858710,9),(391906775,10),(391999511,10),(392000960,10)] (inpA 3967)) (fun l => Qb6 392000983 [63,4032,258048,16515072,1056964608] l && Qbk 0xfffffffffffffffffffffffffffffffffffff 34905131040 35995920676 11 l)).map (fun l => (⟨0, Nat.sub 35995920676 (sumC l), l⟩ : St)))
abbrev QpO : List W := [⟨23, 0xfff000003f00000003f, 0xc30c30c30c30c30c30c3242041b24242041b, 0xf3c0000024000000024, 0xc30c30c30c30c30c3f3c2420424242420424, 1073741824, 0, 1073741824⟩, ⟨1472, 0x3ffff0000001fc0000001fc0, 0x1041041041041041041044040940404040940, 0x3befb0000001680000001680, 0x10410410410413befb1044041680404041680, 16777280, 0, 16777280⟩, ⟨94208, 0xffffc000000000fe0000000fe000, 0x208208208208208208208088b00008088b000, 0xdf7dc00000000074000000074000, 0x208208208df7dc82082080875000080875000, 262145, 0, 262145⟩, ⟨6029312, 0x3ffff000000000000ff0000000ff00000, 0x4104104104104104104109110220019110220, 0x2fbef0000000000006e00000006e00000, 0x41042fbef4104104104106e10220016e10220, 0, 0, 0⟩, ⟨385875968, 0xffffc00000000000000000000000ff0000000, 0x8208208208208208208200204084920204084, 0x7df7c000000000000000000000006d0000000, 0x7df7e082082082082082002040846d0204084, 4161, 0, 4161⟩, ⟨17043521, 0x3f000fc003f03f03060c70003060c7, 0x8208208208208208208200204084920204084, 0x1f0007c001f01f0102043000102043, 0x82082081f8207e081f81f0102043920102043, 4161, 0, 4161⟩, ⟨68174084, 0x3f000fc000003f0000001c01c001c1c01c00, 0x2492492492492492492490c8b4090c0c8b409, 0x36000d800000360000001000800101000800, 0x276249d89249276249249108a80910108a809, 0, 0, 0⟩, ⟨272696336, 0xfc003f000fc0000000000e0e0000e0e0e0000, 0x1861861861861861861866060952606060952, 0xe40039000e400000000008080000808080000, 0xe461b9186e461861861868080952808080952, 0, 0, 0⟩]
abbrev QjD : List St := [255].map (QdE 35995920676 QpO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpM : Qnd = QjD := by decide +kernel
abbrev n220_Y1 : List St := (QjD).flatMap (Qfj 10)
def Qn0 : (n220_Y1.take 1).all (QaH 10) = true := by decide +kernel
abbrev n220_Y3 : List St := ((n220_Y1.drop 1).take 1).flatMap (Qfj 9)
def QnY : (n220_Y3.take 12).all (QaH 9) = true := by decide +kernel
def QnX : ((n220_Y3.drop 12).take 15).all (QaH 9) = true := by decide +kernel
def QnW : (n220_Y3.drop 27).all (QaH 9) = true := by decide +kernel
def QnZ : ((n220_Y1.drop 1).take 1).all (QaH 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n220_Y3 (QaH 9) 12 QnY (Qab n220_Y3 (QaH 9) 12 15 QnX QnW))
def QnV : ((n220_Y1.drop 2).take 3).all (QaH 10) = true := by decide +kernel
abbrev n220_Y8 : List St := ((n220_Y1.drop 5).take 1).flatMap (Qfj 9)
def QnT : (n220_Y8.take 14).all (QaH 9) = true := by decide +kernel
def QlR : (n220_Y8.drop 14).all (QaH 9) = true := by decide +kernel
def QnU : ((n220_Y1.drop 5).take 1).all (QaH 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n220_Y8 (QaH 9) 14 QnT QlR)
def QlQ : ((n220_Y1.drop 6).take 1).all (QaH 10) = true := by decide +kernel
def QlP : ((n220_Y1.drop 7).take 3).all (QaH 10) = true := by decide +kernel
abbrev n220_Y13 : List St := ((n220_Y1.drop 10).take 1).flatMap (Qfj 9)
def QlN : (n220_Y13.take 16).all (QaH 9) = true := by decide +kernel
def QlM : (n220_Y13.drop 16).all (QaH 9) = true := by decide +kernel
def QlO : ((n220_Y1.drop 10).take 1).all (QaH 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n220_Y13 (QaH 9) 16 QlN QlM)
def QlL : ((n220_Y1.drop 11).take 4).all (QaH 10) = true := by decide +kernel
def QlK : ((n220_Y1.drop 15).take 2).all (QaH 10) = true := by decide +kernel
def QlJ : ((n220_Y1.drop 17).take 3).all (QaH 10) = true := by decide +kernel
def QlI : ((n220_Y1.drop 20).take 5).all (QaH 10) = true := by decide +kernel
def QlH : ((n220_Y1.drop 25).take 5).all (QaH 10) = true := by decide +kernel
def QlG : (n220_Y1.drop 30).all (QaH 10) = true := by decide +kernel
def Qn1 : (QjD).all (QaH 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n220_Y1 (QaH 10) 1 Qn0 (Qab n220_Y1 (QaH 10) 1 1 QnZ (Qab n220_Y1 (QaH 10) 2 3 QnV (Qab n220_Y1 (QaH 10) 5 1 QnU (Qab n220_Y1 (QaH 10) 6 1 QlQ (Qab n220_Y1 (QaH 10) 7 3 QlP (Qab n220_Y1 (QaH 10) 10 1 QlO (Qab n220_Y1 (QaH 10) 11 4 QlL (Qab n220_Y1 (QaH 10) 15 2 QlK (Qab n220_Y1 (QaH 10) 17 3 QlJ (Qab n220_Y1 (QaH 10) 20 5 QlI (Qab n220_Y1 (QaH 10) 25 5 QlH QlG))))))))))))
def Qn2 : (Qnd).all (QaH 11) = true := Qbm QpM Qn1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpN : QaE 392000983 374682051 17318932 0xfffffffffffffffffffffffffffffffffffff 34905131040 35995920676 11 [(5768598,7),(5857302,7),(5858710,9),(391906775,10),(391999511,10),(392000960,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QpL : E 392000983 3967 11 [63,4032,258048,16515072,1056964608] := Qas QpN (sm t207 (sm t208 (sm t35 (sm t209 (sm t66 (sm t210 ee)))))) (Qa1 Qn2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f220 : X 392000983 3967 11 := fin (sp 1056964608 f209 (sp 16515072 f205 (sp 258048 f160 (sp 4032 t138 (sp 63 f219 QpL)))))
def f221 : X 528349151 3519 12 := xx ee
def t211 : X 528349151 3455 12 := tP 0x118730d4994d851a55b59c f221
def f222 : X 528349151 3967 12 := fin (sp 8726282760 t211 (zz (sm f220 ee)))
def f223 : X 520222687 3711 10 := xx ee
def t212 : X 486659933 3839 9 := tP 0x118730d4d851a55b59c f28
def f224 : X 520222687 3839 10 := fin (sp 2181570690 f223 (zz (sm t212 ee)))
def f225 : X 528349151 3311 12 := xx ee
def f226 : X 528349151 3823 12 := fin (sp 8726282760 f225 (zz (sm t200 ee)))
def f227 : X 528349151 3775 12 := xx ee
def f228 : X 528349151 3327 12 := xx ee
def f229 : X 528349151 2815 12 := xx ee
def t213 : X 255590415 3839 8 := tP 0x70480890ca24a3523933d54144d851955b59a65b69b f31
def t214 : X 494260253 3839 9 := tP 0x130d4934d851a55b59c619 f101
def t215 : X 8255455 3839 10 := tP 0x118730d4984d951a55b59c619 f224
def t216 : X 528349151 3831 12 := tP 0x118730d4994d851a55b59c f226
def t217 : X 528349151 3711 12 := tP 0x118730d4994d851a55b59c f227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f230 : X 528349151 3839 12 := fin (sp 17452565520 f229 (sp 8726282760 f228 (sp 2181570690 t217 (sp 1090785345 f227 (sp 1056964608 f226 (sp 16515072 t216 (sp 258048 f192 (sp 4032 f164 (sp 63 f144 (zz (sm t213 (sm t87 (sm t214 (sm f101 (sm t215 (sm f224 ee))))))))))))))))
def f231 : X 255651855 3578 9 := xx ee
def f232 : X 255651855 3582 9 := fin (sp 258048 f231 (zz (sm f165 ee)))
def t218 : X 3145740 3583 3 := tP 0x890ca254295516556 f6
def t219 : X 201326604 3583 3 := tP 0x890ca25a29b55a59b f6
def t220 : X 255590415 3583 7 := tP 0x70480890ca24a3523933d54144d851955b59a65b69b f47
def t221 : X 255651855 3575 9 := tP 0x130d4994d851a55b f213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f233 : X 255651855 3583 9 := fin (sp 1056964608 f213 (sp 16515072 t221 (sp 258048 f194 (sp 63 f232 (zz (sm t218 (sm t219 (sm t220 (sm f114 ee)))))))))
def t222 : X 460062747 3583 7 := tP 0x70480c910a3523933d54164d851955b59c65b6dc f47
def f234 : X 460173339 3583 8 := fin (sp 258048 t179 (zz (sm t222 ee)))
def f235 : X 528349151 2559 12 := xx ee
def t223 : X 486659933 3583 9 := tP 0x118730d4d851a55b59c f53
def t224 : X 494143325 3583 9 := tP 0x105a0980dc11b1871d42122562954934d851a55b59c619 f130
def t225 : X 460175040 3583 8 := tP 0x60470c910a f234
def t226 : X 528349151 3575 12 := tP 0x118730d4994d851a55b59c f217
abbrev Qbg (k : ℕ) (s : St) : Bool := !QbO 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev Qnb := Qcl 528349151 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912
abbrev Qnc : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffffffffffffffff (Qbv 528349151 374682571 [(7454748,7),(7989120,8),(460062747,8),(486659904,8),(7989150,10),(255651855,10),(486659933,10),(494143325,10),(460175040,9)] (inpA 3583)) (fun l => Qb6 528349151 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,17452565520] l && Qbk 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10003531315693861 12 l)).map (fun l => (⟨0, Nat.sub 10003531315693861 (sumC l), l⟩ : St)))
abbrev QpK : List W := [⟨31, 0x7ffffff9240124012480249, 0x180c06030180c06030180c06030180c060312404081024a8449, 0x7f3f9fc8000124010000200, 0x180c06030180c06030180c060301ff3f9fc800052c110028600, 281474976972864, 0, 281474976972864⟩, ⟨1984, 0x7ffffffff80000000124802480249004, 0x201008040201008040201008040201008040408800480040810, 0x7eff7fbfd80000000124002000209004, 0x20100804020100804027eff7fbfd8100804052c002000209814, 1073745921, 0, 1073745921⟩, ⟨126976, 0x3ffffff80000000000000004802490049000920, 0xc06030180c06030180c06030180c06030184822193060000120, 0x3cfe7f380000000000000000000400009000800, 0xc06030180c063cfe7f386030180c06030180020503029000800, 4398046515200, 0, 4398046515200⟩, ⟨8126464, 0x1ffffffc00000000000000000000000490049200924012, 0x30180c06030180c06030180c06030180c060a184060208904286, 0x19fcfe7c00000000000000000000000410009000020010, 0x30180c19fcfe7cc06030180c06030180c060a514029008020294, 68719738880, 0, 68719738880⟩, ⟨520093696, 0xffffffe000000000000000000000000000002009200924012480, 0xc06030180c06030180c06030180c060301800011204815213000, 0x3f9fcfe000000000000000000000000000002008000120000480, 0x3f9fcff80c06030180c06030180c060301802018004131201480, 16777281, 0, 16777281⟩, ⟨17043521, 0x7fc0000ff8000000ff80001ff0850814201085021, 0x4020100804020100804020100804020100800011004005011000, 0x5fc0000bf8000000bf800017f0840810200084021, 0x402010080405fd0080bfa010080bfa01017f0841810204094021, 16777281, 0, 16777281⟩, ⟨34087042, 0x3fe000000001ff0000001ff00003fe0062042a008c400188, 0x1008040201008040201008040201008040202084020008804082, 0x3be000000001df0000001df00003be004200280084400108, 0x10083be201008041df1008041df10083be204280280084c0410a, 4466766249985, 0, 4466766249985⟩, ⟨68174084, 0x7fc0000ff800000000003fe0000000000000a100142012a402, 0x482412090482412090482412090482412091260091060028449, 0x7d80000fb000000000003ec000000000000081000400102002, 0x4fd81209fb024120904827ec0904824120912c109044010204b, 281474976714752, 0, 281474976714752⟩, ⟨272696336, 0xff80001ff00003fe00000000000000000000040a448940810810, 0x30180c06030180c06030180c06030180c060408c085824c0810, 0xfc80001f900003f2000000000000000000000002040840810000, 0xfc8180df90301bf206030180c06030180c060002840cc2cd0000, 1073741824, 0, 1073741824⟩]
abbrev QjC : List St := [511].map (QdE 10003531315693861 QpK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpI : Qnc = QjC := by decide +kernel
abbrev n236_Y1 : List St := (QjC).flatMap (Qnb 11)
def QnQ : (n236_Y1.take 1).all (Qbg 11) = true := by decide +kernel
def QnP : ((n236_Y1.drop 1).take 3).all (Qbg 11) = true := by decide +kernel
def QnO : ((n236_Y1.drop 4).take 1).all (Qbg 11) = true := by decide +kernel
def QnN : ((n236_Y1.drop 5).take 1).all (Qbg 11) = true := by decide +kernel
def QnM : ((n236_Y1.drop 6).take 3).all (Qbg 11) = true := by decide +kernel
abbrev n236_Y7 : List St := ((n236_Y1.drop 9).take 1).flatMap (Qnb 10)
def QnK : (n236_Y7.take 8).all (Qbg 10) = true := by decide +kernel
def QnJ : (n236_Y7.drop 8).all (Qbg 10) = true := by decide +kernel
def QnL : ((n236_Y1.drop 9).take 1).all (Qbg 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n236_Y7 (Qbg 10) 8 QnK QnJ)
def QlF : ((n236_Y1.drop 10).take 1).all (Qbg 11) = true := by decide +kernel
def QlE : ((n236_Y1.drop 11).take 4).all (Qbg 11) = true := by decide +kernel
def QlD : ((n236_Y1.drop 15).take 4).all (Qbg 11) = true := by decide +kernel
def QlC : (n236_Y1.drop 19).all (Qbg 11) = true := by decide +kernel
def QnR : (QjC).all (Qbg 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qad n236_Y1 (Qbg 11) 1 QnQ (Qab n236_Y1 (Qbg 11) 1 3 QnP (Qab n236_Y1 (Qbg 11) 4 1 QnO (Qab n236_Y1 (Qbg 11) 5 1 QnN (Qab n236_Y1 (Qbg 11) 6 3 QnM (Qab n236_Y1 (Qbg 11) 9 1 QnL (Qab n236_Y1 (Qbg 11) 10 1 QlF (Qab n236_Y1 (Qbg 11) 11 4 QlE (Qab n236_Y1 (Qbg 11) 15 4 QlD QlC)))))))))
def QnS : (Qnc).all (Qbg 12) = true := Qbm QpI QnR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpJ : QaE 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10003531315693861 12 [(7454748,7),(7989120,8),(460062747,8),(486659904,8),(7989150,10),(255651855,10),(486659933,10),(494143325,10),(460175040,9)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QpH : E 528349151 3583 12 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,17452565520] := Qas QpJ (sm t42 (sm f47 (sm t222 (sm t92 (sm f53 (sm f233 (sm t223 (sm t224 (sm t225 ee))))))))) (Qa1 QnS)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f236 : X 528349151 3583 12 := fin (sp 17452565520 f235 (sp 4363141380 f228 (sp 2181570690 t211 (sp 1090785345 f221 (sp 1056964608 f217 (sp 16515072 t226 (sp 258048 f200 (sp 4032 f167 (sp 63 f148 QpH)))))))))
def f237 : X 528349151 2543 12 := xx ee
def f238 : X 528349151 3055 12 := fin (sp 8726282760 f237 (zz (sm f211 ee)))
def f239 : X 528349151 3007 12 := xx ee
def t227 : X 486659933 3071 9 := tP 0x118730d4d851a55b59c f37
def t228 : X 528349151 3063 12 := tP 0x118730d4994d851a55b59c f238
def t229 : X 528349151 2943 12 := tP 0x118730d4994d851a55b59c f239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f240 : X 528349151 3071 12 := fin (sp 8726282760 f235 (sp 4363141380 f229 (sp 2181570690 t229 (sp 1090785345 f239 (sp 1056964608 f238 (sp 16515072 t228 (sp 258048 f203 (sp 4032 f169 (sp 63 f154 (zz (sm t47 (sm f37 (sm f111 (sm t227 ee))))))))))))))
def t230 : X 116508 4095 5 := tP 0x4908a0c810920d2532943933d44154d4515 f71
def t231 : X 5768598 4095 5 := tP 0x540930d61161d521929a55659b69b f4
def t232 : X 5857302 4095 5 := tP 0x560930d411435539941a4d451655659b65a69b f4
def t233 : X 6922266 4095 5 := tP 0x843543d941a51659b65b f4
def t234 : X 6923904 4095 5 := tP 0x4708a0c924a3543d941a51659b65b f4
def t235 : X 7456512 4095 5 := tP 0x4808a0c924a3933d941a51a55959b65a69b f4
def t236 : X 419532825 4095 5 := tP 0x10843133d44154d851c55b61969b6dc f4
def t237 : X 6030807 4095 6 := tP 0x30470930c71091951d521225529949a4d951659b65a69b f10
def t238 : X 218157901 4095 6 := tP 0x118730d4d851a55b f127
def t239 : X 357827925 4095 6 := tP 0x105a0980dc11c1871d42122562964934d851a55c59c6196dc f10
def t240 : X 357912597 4095 6 := tP 0x105c0980da11a1d62122543163924144934da51c55859861965c69c6dc f10
def t241 : X 374956054 4095 6 := tP 0x560930d41141dc21925a35c39941a4d451655665a69c6dc f10
def t242 : X 385970199 4095 6 := tP 0x304c0981071cd21924c31935939341451a55865a69c6dc f10
def t243 : X 494143296 4095 6 := tP 0x5608a0dc1961d425a49c4d551a55b59a61b65c f10
def t244 : X 503441310 4095 8 := tP 0x118730d49951a55b59c f126
def t245 : X 494262109 4095 10 := tP 0x118730d4934d851a55b59c619 f70
def t246 : X 528349151 4087 12 := tP 0x118730d4994d851a55b59c f218
def t247 : X 528349151 4031 12 := tP 0x118730d4994d851a55b59c f222
abbrev Qaa (k : ℕ) (s : St) : Bool := !QbO 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev Qap := Qcl 528349151 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820
abbrev Qna : List St := ((Qb1 0xffffffffffffffffffffffffffffffffffffffffffffffffffff (Qbv 528349151 374682571 [(116508,6),(3727374,6),(5768598,6),(5857302,6),(5858688,6),(6922266,6),(6923904,6),(7341852,6),(7456512,6),(119275527,6),(119304192,6),(218157069,6),(221511693,6),(238551054,6),(323747859,6),(323749056,6),(352322901,6),(352408896,6),(419532825,6),(7987230,8),(486658077,8),(3728270,7),(6030807,7),(218157901,7),(255651840,7),(357827925,7),(357912597,7),(374956054,7),(385970199,7),(494143296,7),(7722845,9),(255651855,9),(460173339,9),(460175040,9),(494143325,9),(494262080,9),(503441310,9),(511182750,9),(511305600,9),(494262109,11),(511305630,11),(528347167,11),(528349120,11),(392000983,10)] (inpA 4095)) (fun l => Qb6 528349151 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] l && Qbk 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820 0x8a18618638e38e38e38e39659659659659649269a69a69a69a69a69a69a69a69a6 12 l)).map (fun l => (⟨0, Nat.sub 0x8a18618638e38e38e38e39659659659659649269a69a69a69a69a69a69a69a69a6 (sumC l), l⟩ : St)))
abbrev QpG : List W := [⟨31, 0x7ffffff9240124012480249, 0x180c06030180c06030180c06030180c060312404081024a8449, 0x7f3f9fc8000124010000200, 0x180c06030180c06030180c060301ff3f9fc800052c110028600, 0x1000001000040040000040000001000000000040040000001001001001000000, 0, 0x1000001000040040000040000001000000000040040000001001001001000000⟩, ⟨1984, 0x7ffffffff80000000124802480249004, 0x201008040201008040201008040201008040408800480040810, 0x7eff7fbfd80000000124002000209004, 0x20100804020100804027eff7fbfd8100804052c002000209814, 0x40000000000001040001041001000001041000001041041040000040040040, 0, 0x40000000000001040001041001000001041000001041041040000040040040⟩, ⟨126976, 0x3ffffff80000000000000004802490049000920, 0xc06030180c06030180c06030180c06030184822193060000120, 0x3cfe7f380000000000000000000400009000800, 0xc06030180c063cfe7f386030180c06030180020503029000800, 0x40001000000040000040001000000001041041000040040000001000, 0, 0x40001000000040000040001000000001041041000040040000001000⟩, ⟨8126464, 0x1ffffffc00000000000000000000000490049200924012, 0x30180c06030180c06030180c06030180c060a184060208904286, 0x19fcfe7c00000000000000000000000410009000020010, 0x30180c19fcfe7cc06030180c06030180c060a514029008020294, 0x1000000000001000000040001001041000000040000000000000001, 0, 0x1000000000001000000040001001041000000040000000000000001⟩, ⟨520093696, 0xffffffe000000000000000000000000000002009200924012480, 0xc06030180c06030180c06030180c060301800011204815213000, 0x3f9fcfe000000000000000000000000000002008000120000480, 0x3f9fcff80c06030180c06030180c060301802018004131201480, 0x1000000000001040040000000000000001041041041041, 0, 0x1000000000001040040000000000000001041041041041⟩, ⟨17043521, 0x7fc0000ff8000000ff80001ff0850814201085021, 0x4020100804020100804020100804020100800011004005011000, 0x5fc0000bf8000000bf800017f0840810200084021, 0x402010080405fd0080bfa010080bfa01017f0841810204094021, 0x1001041000000000000040000000040040000000040000001041041041041, 0, 0x1001041000000000000040000000040040000000040000001041041041041⟩, ⟨34087042, 0x3fe000000001ff0000001ff00003fe0062042a008c400188, 0x1008040201008040201008040201008040202084020008804082, 0x3be000000001df0000001df00003be004200280084400108, 0x10083be201008041df1008041df10083be204280280084c0410a, 0x40000041000001040001040040001001041000001040001040000000001, 0, 0x40000041000001040001040040001001041000001040001040000000001⟩, ⟨68174084, 0x7fc0000ff800000000003fe0000000000000a100142012a402, 0x482412090482412090482412090482412091260091060028449, 0x7d80000fb000000000003ec000000000000081000400102002, 0x4fd81209fb024120904827ec0904824120912c109044010204b, 0x41000000000000000000001000041000000000001040000000, 0, 0x41000000000000000000001000041000000000001040000000⟩, ⟨136348168, 0x7fc0000007fc00009100102012240244, 0xa8542a150a8542a150a8542a150a8542a150c902342a10302324, 0x2bc0000002bc00001000000002040040, 0xa8542a150a8542a150a82bea150a82bea1505802240a02142160, 0x40000000000000000000001041040001000000041041000001040000001041000, 0, 0x40000000000000000000001041040001000000041041000001040000001041000⟩, ⟨272696336, 0xff80001ff00003fe00000000000000000000040a448940810810, 0x30180c06030180c06030180c06030180c060408c085824c0810, 0xfc80001f900003f2000000000000000000000002040840810000, 0xfc8180df90301bf206030180c06030180c060002840cc2cd0000, 0x40000000001040040000000000041041040000000000040, 0, 0x40000000001040040000000000041041040000000000040⟩]
abbrev QjB : List St := [1023].map (QdE 0x8a18618638e38e38e38e39659659659659649269a69a69a69a69a69a69a69a69a6 QpG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpE : Qna = QjB := by decide +kernel
abbrev n241_Y1 : List St := (QjB).flatMap (Qap 11)
abbrev n241_Y2 : List St := (n241_Y1.take 1).flatMap (Qap 10)
def QnF : (n241_Y2.take 12).all (Qaa 10) = true := by decide +kernel
def QnE : ((n241_Y2.drop 12).take 8).all (Qaa 10) = true := by decide +kernel
def QnD : (n241_Y2.drop 20).all (Qaa 10) = true := by decide +kernel
def QnG : (n241_Y1.take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y2 (Qaa 10) 12 QnF (Qab n241_Y2 (Qaa 10) 12 8 QnE QnD))
def QnC : ((n241_Y1.drop 1).take 1).all (Qaa 11) = true := by decide +kernel
def QnB : ((n241_Y1.drop 2).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y8 : List St := ((n241_Y1.drop 3).take 1).flatMap (Qap 10)
abbrev n241_Y9 : List St := (n241_Y8.take 1).flatMap (Qap 9)
def QlB : (n241_Y9.take 15).all (Qaa 9) = true := by decide +kernel
def QlA : (n241_Y9.drop 15).all (Qaa 9) = true := by decide +kernel
def Qnz : (n241_Y8.take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y9 (Qaa 9) 15 QlB QlA)
def Qlz : ((n241_Y8.drop 1).take 8).all (Qaa 10) = true := by decide +kernel
def Qly : ((n241_Y8.drop 9).take 9).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y14 : List St := ((n241_Y8.drop 18).take 1).flatMap (Qap 9)
def Qlw : (n241_Y14.take 36).all (Qaa 9) = true := by decide +kernel
def Qlv : ((n241_Y14.drop 36).take 31).all (Qaa 9) = true := by decide +kernel
def Qlu : (n241_Y14.drop 67).all (Qaa 9) = true := by decide +kernel
def Qlx : ((n241_Y8.drop 18).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y14 (Qaa 9) 36 Qlw (Qab n241_Y14 (Qaa 9) 36 31 Qlv Qlu))
def Qlt : ((n241_Y8.drop 19).take 1).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y19 : List St := ((n241_Y8.drop 20).take 1).flatMap (Qap 9)
def Qlr : (n241_Y19.take 36).all (Qaa 9) = true := by decide +kernel
def Qlq : (n241_Y19.drop 36).all (Qaa 9) = true := by decide +kernel
def Qls : ((n241_Y8.drop 20).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y19 (Qaa 9) 36 Qlr Qlq)
def Qlp : ((n241_Y8.drop 21).take 5).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y23 : List St := ((n241_Y8.drop 26).take 1).flatMap (Qap 9)
def Qln : (n241_Y23.take 35).all (Qaa 9) = true := by decide +kernel
def Qlm : (n241_Y23.drop 35).all (Qaa 9) = true := by decide +kernel
def Qlo : ((n241_Y8.drop 26).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y23 (Qaa 9) 35 Qln Qlm)
def Qll : ((n241_Y8.drop 27).take 10).all (Qaa 10) = true := by decide +kernel
def Qlk : ((n241_Y8.drop 37).take 13).all (Qaa 10) = true := by decide +kernel
def Qlj : ((n241_Y8.drop 50).take 11).all (Qaa 10) = true := by decide +kernel
def Qli : ((n241_Y8.drop 61).take 5).all (Qaa 10) = true := by decide +kernel
def Qlh : ((n241_Y8.drop 66).take 11).all (Qaa 10) = true := by decide +kernel
def Qlg : (n241_Y8.drop 77).all (Qaa 10) = true := by decide +kernel
def QnA : ((n241_Y1.drop 3).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y8 (Qaa 10) 1 Qnz (Qab n241_Y8 (Qaa 10) 1 8 Qlz (Qab n241_Y8 (Qaa 10) 9 9 Qly (Qab n241_Y8 (Qaa 10) 18 1 Qlx (Qab n241_Y8 (Qaa 10) 19 1 Qlt (Qab n241_Y8 (Qaa 10) 20 1 Qls (Qab n241_Y8 (Qaa 10) 21 5 Qlp (Qab n241_Y8 (Qaa 10) 26 1 Qlo (Qab n241_Y8 (Qaa 10) 27 10 Qll (Qab n241_Y8 (Qaa 10) 37 13 Qlk (Qab n241_Y8 (Qaa 10) 50 11 Qlj (Qab n241_Y8 (Qaa 10) 61 5 Qli (Qab n241_Y8 (Qaa 10) 66 11 Qlh Qlg)))))))))))))
abbrev n241_Y32 : List St := ((n241_Y1.drop 4).take 1).flatMap (Qap 10)
abbrev n241_Y33 : List St := (n241_Y32.take 1).flatMap (Qap 9)
def Qld : (n241_Y33.take 15).all (Qaa 9) = true := by decide +kernel
def Qlc : (n241_Y33.drop 15).all (Qaa 9) = true := by decide +kernel
def Qle : (n241_Y32.take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y33 (Qaa 9) 15 Qld Qlc)
def Qlb : ((n241_Y32.drop 1).take 11).all (Qaa 10) = true := by decide +kernel
def Qla : ((n241_Y32.drop 12).take 7).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y38 : List St := ((n241_Y32.drop 19).take 1).flatMap (Qap 9)
def Qk8 : (n241_Y38.take 32).all (Qaa 9) = true := by decide +kernel
def Qk7 : (n241_Y38.drop 32).all (Qaa 9) = true := by decide +kernel
def Qk9 : ((n241_Y32.drop 19).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y38 (Qaa 9) 32 Qk8 Qk7)
def Qk6 : ((n241_Y32.drop 20).take 10).all (Qaa 10) = true := by decide +kernel
def Qk5 : ((n241_Y32.drop 30).take 8).all (Qaa 10) = true := by decide +kernel
def Qk4 : ((n241_Y32.drop 38).take 1).all (Qaa 10) = true := by decide +kernel
def Qk3 : ((n241_Y32.drop 39).take 6).all (Qaa 10) = true := by decide +kernel
def Qk2 : ((n241_Y32.drop 45).take 9).all (Qaa 10) = true := by decide +kernel
def Qk1 : ((n241_Y32.drop 54).take 10).all (Qaa 10) = true := by decide +kernel
def Qk0 : (n241_Y32.drop 64).all (Qaa 10) = true := by decide +kernel
def Qlf : ((n241_Y1.drop 4).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y32 (Qaa 10) 1 Qle (Qab n241_Y32 (Qaa 10) 1 11 Qlb (Qab n241_Y32 (Qaa 10) 12 7 Qla (Qab n241_Y32 (Qaa 10) 19 1 Qk9 (Qab n241_Y32 (Qaa 10) 20 10 Qk6 (Qab n241_Y32 (Qaa 10) 30 8 Qk5 (Qab n241_Y32 (Qaa 10) 38 1 Qk4 (Qab n241_Y32 (Qaa 10) 39 6 Qk3 (Qab n241_Y32 (Qaa 10) 45 9 Qk2 (Qab n241_Y32 (Qaa 10) 54 10 Qk1 Qk0))))))))))
abbrev n241_Y48 : List St := ((n241_Y1.drop 5).take 1).flatMap (Qap 10)
def QkY : (n241_Y48.take 19).all (Qaa 10) = true := by decide +kernel
def QkX : ((n241_Y48.drop 19).take 10).all (Qaa 10) = true := by decide +kernel
def QkW : ((n241_Y48.drop 29).take 2).all (Qaa 10) = true := by decide +kernel
def QkV : ((n241_Y48.drop 31).take 10).all (Qaa 10) = true := by decide +kernel
def QkU : (n241_Y48.drop 41).all (Qaa 10) = true := by decide +kernel
def QkZ : ((n241_Y1.drop 5).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y48 (Qaa 10) 19 QkY (Qab n241_Y48 (Qaa 10) 19 10 QkX (Qab n241_Y48 (Qaa 10) 29 2 QkW (Qab n241_Y48 (Qaa 10) 31 10 QkV QkU))))
abbrev n241_Y54 : List St := ((n241_Y1.drop 6).take 1).flatMap (Qap 10)
def QkS : (n241_Y54.take 6).all (Qaa 10) = true := by decide +kernel
def QkR : ((n241_Y54.drop 6).take 10).all (Qaa 10) = true := by decide +kernel
def QkQ : ((n241_Y54.drop 16).take 23).all (Qaa 10) = true := by decide +kernel
def QkP : (n241_Y54.drop 39).all (Qaa 10) = true := by decide +kernel
def QkT : ((n241_Y1.drop 6).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y54 (Qaa 10) 6 QkS (Qab n241_Y54 (Qaa 10) 6 10 QkR (Qab n241_Y54 (Qaa 10) 16 23 QkQ QkP)))
abbrev n241_Y59 : List St := ((n241_Y1.drop 7).take 1).flatMap (Qap 10)
def QkN : (n241_Y59.take 1).all (Qaa 10) = true := by decide +kernel
def QkM : ((n241_Y59.drop 1).take 10).all (Qaa 10) = true := by decide +kernel
def QkL : ((n241_Y59.drop 11).take 12).all (Qaa 10) = true := by decide +kernel
def QkK : ((n241_Y59.drop 23).take 7).all (Qaa 10) = true := by decide +kernel
def QkJ : ((n241_Y59.drop 30).take 2).all (Qaa 10) = true := by decide +kernel
def QkI : ((n241_Y59.drop 32).take 8).all (Qaa 10) = true := by decide +kernel
def QkH : (n241_Y59.drop 40).all (Qaa 10) = true := by decide +kernel
def QkO : ((n241_Y1.drop 7).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y59 (Qaa 10) 1 QkN (Qab n241_Y59 (Qaa 10) 1 10 QkM (Qab n241_Y59 (Qaa 10) 11 12 QkL (Qab n241_Y59 (Qaa 10) 23 7 QkK (Qab n241_Y59 (Qaa 10) 30 2 QkJ (Qab n241_Y59 (Qaa 10) 32 8 QkI QkH))))))
abbrev n241_Y67 : List St := ((n241_Y1.drop 8).take 1).flatMap (Qap 10)
def QkF : (n241_Y67.take 7).all (Qaa 10) = true := by decide +kernel
def QkE : ((n241_Y67.drop 7).take 8).all (Qaa 10) = true := by decide +kernel
def QkD : ((n241_Y67.drop 15).take 2).all (Qaa 10) = true := by decide +kernel
def QkC : (n241_Y67.drop 17).all (Qaa 10) = true := by decide +kernel
def QkG : ((n241_Y1.drop 8).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y67 (Qaa 10) 7 QkF (Qab n241_Y67 (Qaa 10) 7 8 QkE (Qab n241_Y67 (Qaa 10) 15 2 QkD QkC)))
abbrev n241_Y72 : List St := ((n241_Y1.drop 9).take 1).flatMap (Qap 10)
def QkA : (n241_Y72.take 22).all (Qaa 10) = true := by decide +kernel
def Qkz : ((n241_Y72.drop 22).take 11).all (Qaa 10) = true := by decide +kernel
def Qky : (n241_Y72.drop 33).all (Qaa 10) = true := by decide +kernel
def QkB : ((n241_Y1.drop 9).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y72 (Qaa 10) 22 QkA (Qab n241_Y72 (Qaa 10) 22 11 Qkz Qky))
def Qkx : ((n241_Y1.drop 10).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y77 : List St := ((n241_Y1.drop 11).take 1).flatMap (Qap 10)
def Qkv : (n241_Y77.take 11).all (Qaa 10) = true := by decide +kernel
def Qku : ((n241_Y77.drop 11).take 14).all (Qaa 10) = true := by decide +kernel
def Qkt : (n241_Y77.drop 25).all (Qaa 10) = true := by decide +kernel
def Qkw : ((n241_Y1.drop 11).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y77 (Qaa 10) 11 Qkv (Qab n241_Y77 (Qaa 10) 11 14 Qku Qkt))
abbrev n241_Y81 : List St := ((n241_Y1.drop 12).take 1).flatMap (Qap 10)
def Qkr : (n241_Y81.take 11).all (Qaa 10) = true := by decide +kernel
def Qkq : (n241_Y81.drop 11).all (Qaa 10) = true := by decide +kernel
def Qks : ((n241_Y1.drop 12).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y81 (Qaa 10) 11 Qkr Qkq)
def Qkp : ((n241_Y1.drop 13).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y85 : List St := ((n241_Y1.drop 14).take 1).flatMap (Qap 10)
def Qkn : (n241_Y85.take 2).all (Qaa 10) = true := by decide +kernel
def Qkm : ((n241_Y85.drop 2).take 7).all (Qaa 10) = true := by decide +kernel
def Qkl : ((n241_Y85.drop 9).take 9).all (Qaa 10) = true := by decide +kernel
def Qkk : ((n241_Y85.drop 18).take 1).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y90 : List St := ((n241_Y85.drop 19).take 1).flatMap (Qap 9)
def Qki : (n241_Y90.take 37).all (Qaa 9) = true := by decide +kernel
def Qkh : ((n241_Y90.drop 37).take 8).all (Qaa 9) = true := by decide +kernel
def Qkg : (n241_Y90.drop 45).all (Qaa 9) = true := by decide +kernel
def Qkj : ((n241_Y85.drop 19).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y90 (Qaa 9) 37 Qki (Qab n241_Y90 (Qaa 9) 37 8 Qkh Qkg))
def Qkf : ((n241_Y85.drop 20).take 2).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y95 : List St := ((n241_Y85.drop 22).take 1).flatMap (Qap 9)
def Qkd : (n241_Y95.take 35).all (Qaa 9) = true := by decide +kernel
def Qkc : (n241_Y95.drop 35).all (Qaa 9) = true := by decide +kernel
def Qke : ((n241_Y85.drop 22).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y95 (Qaa 9) 35 Qkd Qkc)
def Qkb : ((n241_Y85.drop 23).take 5).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y99 : List St := ((n241_Y85.drop 28).take 1).flatMap (Qap 9)
def QjA : (n241_Y99.take 32).all (Qaa 9) = true := by decide +kernel
def Qjz : ((n241_Y99.drop 32).take 2).all (Qaa 9) = true := by decide +kernel
def Qjy : ((n241_Y99.drop 34).take 29).all (Qaa 9) = true := by decide +kernel
def Qjx : (n241_Y99.drop 63).all (Qaa 9) = true := by decide +kernel
def Qka : ((n241_Y85.drop 28).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y99 (Qaa 9) 32 QjA (Qab n241_Y99 (Qaa 9) 32 2 Qjz (Qab n241_Y99 (Qaa 9) 34 29 Qjy Qjx)))
def Qjw : ((n241_Y85.drop 29).take 6).all (Qaa 10) = true := by decide +kernel
def Qjv : ((n241_Y85.drop 35).take 11).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y106 : List St := ((n241_Y85.drop 46).take 1).flatMap (Qap 9)
def Qjt : (n241_Y106.take 23).all (Qaa 9) = true := by decide +kernel
def Qjs : ((n241_Y106.drop 23).take 1).all (Qaa 9) = true := by decide +kernel
def Qjr : ((n241_Y106.drop 24).take 20).all (Qaa 9) = true := by decide +kernel
def Qjq : (n241_Y106.drop 44).all (Qaa 9) = true := by decide +kernel
def Qju : ((n241_Y85.drop 46).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y106 (Qaa 9) 23 Qjt (Qab n241_Y106 (Qaa 9) 23 1 Qjs (Qab n241_Y106 (Qaa 9) 24 20 Qjr Qjq)))
def Qjp : ((n241_Y85.drop 47).take 3).all (Qaa 10) = true := by decide +kernel
def Qjo : ((n241_Y85.drop 50).take 14).all (Qaa 10) = true := by decide +kernel
def Qjn : ((n241_Y85.drop 64).take 3).all (Qaa 10) = true := by decide +kernel
def Qjm : ((n241_Y85.drop 67).take 13).all (Qaa 10) = true := by decide +kernel
def Qjl : (n241_Y85.drop 80).all (Qaa 10) = true := by decide +kernel
def Qko : ((n241_Y1.drop 14).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y85 (Qaa 10) 2 Qkn (Qab n241_Y85 (Qaa 10) 2 7 Qkm (Qab n241_Y85 (Qaa 10) 9 9 Qkl (Qab n241_Y85 (Qaa 10) 18 1 Qkk (Qab n241_Y85 (Qaa 10) 19 1 Qkj (Qab n241_Y85 (Qaa 10) 20 2 Qkf (Qab n241_Y85 (Qaa 10) 22 1 Qke (Qab n241_Y85 (Qaa 10) 23 5 Qkb (Qab n241_Y85 (Qaa 10) 28 1 Qka (Qab n241_Y85 (Qaa 10) 29 6 Qjw (Qab n241_Y85 (Qaa 10) 35 11 Qjv (Qab n241_Y85 (Qaa 10) 46 1 Qju (Qab n241_Y85 (Qaa 10) 47 3 Qjp (Qab n241_Y85 (Qaa 10) 50 14 Qjo (Qab n241_Y85 (Qaa 10) 64 3 Qjn (Qab n241_Y85 (Qaa 10) 67 13 Qjm Qjl))))))))))))))))
abbrev n241_Y116 : List St := ((n241_Y1.drop 15).take 1).flatMap (Qap 10)
def Qjj : (n241_Y116.take 9).all (Qaa 10) = true := by decide +kernel
def Qji : ((n241_Y116.drop 9).take 5).all (Qaa 10) = true := by decide +kernel
def Qjh : ((n241_Y116.drop 14).take 7).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y120 : List St := ((n241_Y116.drop 21).take 1).flatMap (Qap 9)
def Qjf : (n241_Y120.take 30).all (Qaa 9) = true := by decide +kernel
def Qje : ((n241_Y120.drop 30).take 7).all (Qaa 9) = true := by decide +kernel
def Qjd : (n241_Y120.drop 37).all (Qaa 9) = true := by decide +kernel
def Qjg : ((n241_Y116.drop 21).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y120 (Qaa 9) 30 Qjf (Qab n241_Y120 (Qaa 9) 30 7 Qje Qjd))
def Qjc : ((n241_Y116.drop 22).take 5).all (Qaa 10) = true := by decide +kernel
def Qjb : ((n241_Y116.drop 27).take 9).all (Qaa 10) = true := by decide +kernel
def Qja : ((n241_Y116.drop 36).take 11).all (Qaa 10) = true := by decide +kernel
def Qi9 : ((n241_Y116.drop 47).take 1).all (Qaa 10) = true := by decide +kernel
def Qi8 : ((n241_Y116.drop 48).take 6).all (Qaa 10) = true := by decide +kernel
def Qi7 : ((n241_Y116.drop 54).take 13).all (Qaa 10) = true := by decide +kernel
def Qi6 : ((n241_Y116.drop 67).take 5).all (Qaa 10) = true := by decide +kernel
def Qi5 : (n241_Y116.drop 72).all (Qaa 10) = true := by decide +kernel
def Qjk : ((n241_Y1.drop 15).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y116 (Qaa 10) 9 Qjj (Qab n241_Y116 (Qaa 10) 9 5 Qji (Qab n241_Y116 (Qaa 10) 14 7 Qjh (Qab n241_Y116 (Qaa 10) 21 1 Qjg (Qab n241_Y116 (Qaa 10) 22 5 Qjc (Qab n241_Y116 (Qaa 10) 27 9 Qjb (Qab n241_Y116 (Qaa 10) 36 11 Qja (Qab n241_Y116 (Qaa 10) 47 1 Qi9 (Qab n241_Y116 (Qaa 10) 48 6 Qi8 (Qab n241_Y116 (Qaa 10) 54 13 Qi7 (Qab n241_Y116 (Qaa 10) 67 5 Qi6 Qi5)))))))))))
abbrev n241_Y132 : List St := ((n241_Y1.drop 16).take 1).flatMap (Qap 10)
def Qi3 : (n241_Y132.take 17).all (Qaa 10) = true := by decide +kernel
def Qi2 : ((n241_Y132.drop 17).take 9).all (Qaa 10) = true := by decide +kernel
def Qi1 : ((n241_Y132.drop 26).take 15).all (Qaa 10) = true := by decide +kernel
def Qi0 : ((n241_Y132.drop 41).take 12).all (Qaa 10) = true := by decide +kernel
def QiZ : (n241_Y132.drop 53).all (Qaa 10) = true := by decide +kernel
def Qi4 : ((n241_Y1.drop 16).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y132 (Qaa 10) 17 Qi3 (Qab n241_Y132 (Qaa 10) 17 9 Qi2 (Qab n241_Y132 (Qaa 10) 26 15 Qi1 (Qab n241_Y132 (Qaa 10) 41 12 Qi0 QiZ))))
abbrev n241_Y138 : List St := ((n241_Y1.drop 17).take 1).flatMap (Qap 10)
def QiX : (n241_Y138.take 7).all (Qaa 10) = true := by decide +kernel
def QiW : ((n241_Y138.drop 7).take 10).all (Qaa 10) = true := by decide +kernel
def QiV : (n241_Y138.drop 17).all (Qaa 10) = true := by decide +kernel
def QiY : ((n241_Y1.drop 17).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y138 (Qaa 10) 7 QiX (Qab n241_Y138 (Qaa 10) 7 10 QiW QiV))
abbrev n241_Y142 : List St := ((n241_Y1.drop 18).take 1).flatMap (Qap 10)
def QiT : (n241_Y142.take 10).all (Qaa 10) = true := by decide +kernel
def QiS : ((n241_Y142.drop 10).take 1).all (Qaa 10) = true := by decide +kernel
def QiR : ((n241_Y142.drop 11).take 13).all (Qaa 10) = true := by decide +kernel
def QiQ : ((n241_Y142.drop 24).take 7).all (Qaa 10) = true := by decide +kernel
def QiP : ((n241_Y142.drop 31).take 9).all (Qaa 10) = true := by decide +kernel
def QiO : (n241_Y142.drop 40).all (Qaa 10) = true := by decide +kernel
def QiU : ((n241_Y1.drop 18).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y142 (Qaa 10) 10 QiT (Qab n241_Y142 (Qaa 10) 10 1 QiS (Qab n241_Y142 (Qaa 10) 11 13 QiR (Qab n241_Y142 (Qaa 10) 24 7 QiQ (Qab n241_Y142 (Qaa 10) 31 9 QiP QiO)))))
abbrev n241_Y149 : List St := ((n241_Y1.drop 19).take 1).flatMap (Qap 10)
def QiM : (n241_Y149.take 15).all (Qaa 10) = true := by decide +kernel
def QiL : ((n241_Y149.drop 15).take 1).all (Qaa 10) = true := by decide +kernel
def QiK : ((n241_Y149.drop 16).take 8).all (Qaa 10) = true := by decide +kernel
def QiJ : (n241_Y149.drop 24).all (Qaa 10) = true := by decide +kernel
def QiN : ((n241_Y1.drop 19).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y149 (Qaa 10) 15 QiM (Qab n241_Y149 (Qaa 10) 15 1 QiL (Qab n241_Y149 (Qaa 10) 16 8 QiK QiJ)))
abbrev n241_Y154 : List St := ((n241_Y1.drop 20).take 1).flatMap (Qap 10)
def QiH : (n241_Y154.take 18).all (Qaa 10) = true := by decide +kernel
def QiG : ((n241_Y154.drop 18).take 12).all (Qaa 10) = true := by decide +kernel
def QiF : (n241_Y154.drop 30).all (Qaa 10) = true := by decide +kernel
def QiI : ((n241_Y1.drop 20).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y154 (Qaa 10) 18 QiH (Qab n241_Y154 (Qaa 10) 18 12 QiG QiF))
def QiE : ((n241_Y1.drop 21).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y159 : List St := ((n241_Y1.drop 22).take 1).flatMap (Qap 10)
def QiC : (n241_Y159.take 13).all (Qaa 10) = true := by decide +kernel
def QiB : (n241_Y159.drop 13).all (Qaa 10) = true := by decide +kernel
def QiD : ((n241_Y1.drop 22).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y159 (Qaa 10) 13 QiC QiB)
abbrev n241_Y162 : List St := ((n241_Y1.drop 23).take 1).flatMap (Qap 10)
def Qiz : (n241_Y162.take 13).all (Qaa 10) = true := by decide +kernel
def Qiy : (n241_Y162.drop 13).all (Qaa 10) = true := by decide +kernel
def QiA : ((n241_Y1.drop 23).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y162 (Qaa 10) 13 Qiz Qiy)
abbrev n241_Y165 : List St := ((n241_Y1.drop 24).take 1).flatMap (Qap 10)
def Qiw : (n241_Y165.take 16).all (Qaa 10) = true := by decide +kernel
def Qiv : (n241_Y165.drop 16).all (Qaa 10) = true := by decide +kernel
def Qix : ((n241_Y1.drop 24).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y165 (Qaa 10) 16 Qiw Qiv)
def Qiu : ((n241_Y1.drop 25).take 3).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y169 : List St := ((n241_Y1.drop 28).take 1).flatMap (Qap 10)
def Qis : (n241_Y169.take 7).all (Qaa 10) = true := by decide +kernel
def Qir : ((n241_Y169.drop 7).take 9).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y172 : List St := ((n241_Y169.drop 16).take 1).flatMap (Qap 9)
def Qip : (n241_Y172.take 27).all (Qaa 9) = true := by decide +kernel
def Qio : ((n241_Y172.drop 27).take 26).all (Qaa 9) = true := by decide +kernel
def Qin : (n241_Y172.drop 53).all (Qaa 9) = true := by decide +kernel
def Qiq : ((n241_Y169.drop 16).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y172 (Qaa 9) 27 Qip (Qab n241_Y172 (Qaa 9) 27 26 Qio Qin))
def Qim : ((n241_Y169.drop 17).take 5).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y177 : List St := ((n241_Y169.drop 22).take 1).flatMap (Qap 9)
def Qik : (n241_Y177.take 30).all (Qaa 9) = true := by decide +kernel
def Qij : ((n241_Y177.drop 30).take 13).all (Qaa 9) = true := by decide +kernel
def Qii : (n241_Y177.drop 43).all (Qaa 9) = true := by decide +kernel
def Qil : ((n241_Y169.drop 22).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y177 (Qaa 9) 30 Qik (Qab n241_Y177 (Qaa 9) 30 13 Qij Qii))
def Qih : ((n241_Y169.drop 23).take 7).all (Qaa 10) = true := by decide +kernel
def Qig : ((n241_Y169.drop 30).take 8).all (Qaa 10) = true := by decide +kernel
def Qif : ((n241_Y169.drop 38).take 5).all (Qaa 10) = true := by decide +kernel
def Qie : ((n241_Y169.drop 43).take 12).all (Qaa 10) = true := by decide +kernel
def Qid : ((n241_Y169.drop 55).take 14).all (Qaa 10) = true := by decide +kernel
def Qic : (n241_Y169.drop 69).all (Qaa 10) = true := by decide +kernel
def Qit : ((n241_Y1.drop 28).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y169 (Qaa 10) 7 Qis (Qab n241_Y169 (Qaa 10) 7 9 Qir (Qab n241_Y169 (Qaa 10) 16 1 Qiq (Qab n241_Y169 (Qaa 10) 17 5 Qim (Qab n241_Y169 (Qaa 10) 22 1 Qil (Qab n241_Y169 (Qaa 10) 23 7 Qih (Qab n241_Y169 (Qaa 10) 30 8 Qig (Qab n241_Y169 (Qaa 10) 38 5 Qif (Qab n241_Y169 (Qaa 10) 43 12 Qie (Qab n241_Y169 (Qaa 10) 55 14 Qid Qic))))))))))
abbrev n241_Y187 : List St := ((n241_Y1.drop 29).take 1).flatMap (Qap 10)
def Qia : (n241_Y187.take 7).all (Qaa 10) = true := by decide +kernel
def Qh9 : ((n241_Y187.drop 7).take 3).all (Qaa 10) = true := by decide +kernel
def Qh8 : ((n241_Y187.drop 10).take 5).all (Qaa 10) = true := by decide +kernel
def Qh7 : ((n241_Y187.drop 15).take 5).all (Qaa 10) = true := by decide +kernel
def Qh6 : ((n241_Y187.drop 20).take 16).all (Qaa 10) = true := by decide +kernel
def Qh5 : (n241_Y187.drop 36).all (Qaa 10) = true := by decide +kernel
def Qib : ((n241_Y1.drop 29).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y187 (Qaa 10) 7 Qia (Qab n241_Y187 (Qaa 10) 7 3 Qh9 (Qab n241_Y187 (Qaa 10) 10 5 Qh8 (Qab n241_Y187 (Qaa 10) 15 5 Qh7 (Qab n241_Y187 (Qaa 10) 20 16 Qh6 Qh5)))))
abbrev n241_Y194 : List St := ((n241_Y1.drop 30).take 1).flatMap (Qap 10)
def Qh3 : (n241_Y194.take 17).all (Qaa 10) = true := by decide +kernel
def Qh2 : ((n241_Y194.drop 17).take 5).all (Qaa 10) = true := by decide +kernel
def Qh1 : ((n241_Y194.drop 22).take 6).all (Qaa 10) = true := by decide +kernel
def Qh0 : ((n241_Y194.drop 28).take 1).all (Qaa 10) = true := by decide +kernel
def QhZ : ((n241_Y194.drop 29).take 12).all (Qaa 10) = true := by decide +kernel
def QhY : ((n241_Y194.drop 41).take 12).all (Qaa 10) = true := by decide +kernel
def QhX : (n241_Y194.drop 53).all (Qaa 10) = true := by decide +kernel
def Qh4 : ((n241_Y1.drop 30).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y194 (Qaa 10) 17 Qh3 (Qab n241_Y194 (Qaa 10) 17 5 Qh2 (Qab n241_Y194 (Qaa 10) 22 6 Qh1 (Qab n241_Y194 (Qaa 10) 28 1 Qh0 (Qab n241_Y194 (Qaa 10) 29 12 QhZ (Qab n241_Y194 (Qaa 10) 41 12 QhY QhX))))))
abbrev n241_Y202 : List St := ((n241_Y1.drop 31).take 1).flatMap (Qap 10)
def QhV : (n241_Y202.take 16).all (Qaa 10) = true := by decide +kernel
def QhU : ((n241_Y202.drop 16).take 14).all (Qaa 10) = true := by decide +kernel
def QhT : (n241_Y202.drop 30).all (Qaa 10) = true := by decide +kernel
def QhW : ((n241_Y1.drop 31).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y202 (Qaa 10) 16 QhV (Qab n241_Y202 (Qaa 10) 16 14 QhU QhT))
def QhS : ((n241_Y1.drop 32).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y207 : List St := ((n241_Y1.drop 33).take 1).flatMap (Qap 10)
def QhQ : (n241_Y207.take 20).all (Qaa 10) = true := by decide +kernel
def QhP : ((n241_Y207.drop 20).take 1).all (Qaa 10) = true := by decide +kernel
def QhO : ((n241_Y207.drop 21).take 9).all (Qaa 10) = true := by decide +kernel
def QhN : ((n241_Y207.drop 30).take 19).all (Qaa 10) = true := by decide +kernel
def QhM : (n241_Y207.drop 49).all (Qaa 10) = true := by decide +kernel
def QhR : ((n241_Y1.drop 33).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y207 (Qaa 10) 20 QhQ (Qab n241_Y207 (Qaa 10) 20 1 QhP (Qab n241_Y207 (Qaa 10) 21 9 QhO (Qab n241_Y207 (Qaa 10) 30 19 QhN QhM))))
abbrev n241_Y213 : List St := ((n241_Y1.drop 34).take 1).flatMap (Qap 10)
def QhK : (n241_Y213.take 20).all (Qaa 10) = true := by decide +kernel
def QhJ : ((n241_Y213.drop 20).take 23).all (Qaa 10) = true := by decide +kernel
def QhI : (n241_Y213.drop 43).all (Qaa 10) = true := by decide +kernel
def QhL : ((n241_Y1.drop 34).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y213 (Qaa 10) 20 QhK (Qab n241_Y213 (Qaa 10) 20 23 QhJ QhI))
abbrev n241_Y217 : List St := ((n241_Y1.drop 35).take 1).flatMap (Qap 10)
def QhG : (n241_Y217.take 23).all (Qaa 10) = true := by decide +kernel
def QhF : ((n241_Y217.drop 23).take 10).all (Qaa 10) = true := by decide +kernel
def QhE : (n241_Y217.drop 33).all (Qaa 10) = true := by decide +kernel
def QhH : ((n241_Y1.drop 35).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y217 (Qaa 10) 23 QhG (Qab n241_Y217 (Qaa 10) 23 10 QhF QhE))
def QhD : ((n241_Y1.drop 36).take 1).all (Qaa 11) = true := by decide +kernel
def QhC : ((n241_Y1.drop 37).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y223 : List St := ((n241_Y1.drop 38).take 1).flatMap (Qap 10)
def QhA : (n241_Y223.take 16).all (Qaa 10) = true := by decide +kernel
def Qhz : ((n241_Y223.drop 16).take 3).all (Qaa 10) = true := by decide +kernel
def Qhy : ((n241_Y223.drop 19).take 23).all (Qaa 10) = true := by decide +kernel
def Qhx : (n241_Y223.drop 42).all (Qaa 10) = true := by decide +kernel
def QhB : ((n241_Y1.drop 38).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y223 (Qaa 10) 16 QhA (Qab n241_Y223 (Qaa 10) 16 3 Qhz (Qab n241_Y223 (Qaa 10) 19 23 Qhy Qhx)))
def Qhw : ((n241_Y1.drop 39).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y229 : List St := ((n241_Y1.drop 40).take 1).flatMap (Qap 10)
def Qhu : (n241_Y229.take 18).all (Qaa 10) = true := by decide +kernel
def Qht : (n241_Y229.drop 18).all (Qaa 10) = true := by decide +kernel
def Qhv : ((n241_Y1.drop 40).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y229 (Qaa 10) 18 Qhu Qht)
def Qhs : ((n241_Y1.drop 41).take 2).all (Qaa 11) = true := by decide +kernel
def Qhr : ((n241_Y1.drop 43).take 1).all (Qaa 11) = true := by decide +kernel
def Qhq : ((n241_Y1.drop 44).take 1).all (Qaa 11) = true := by decide +kernel
def Qhp : ((n241_Y1.drop 45).take 1).all (Qaa 11) = true := by decide +kernel
def Qho : ((n241_Y1.drop 46).take 4).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y237 : List St := ((n241_Y1.drop 50).take 1).flatMap (Qap 10)
def Qhm : (n241_Y237.take 12).all (Qaa 10) = true := by decide +kernel
def Qhl : ((n241_Y237.drop 12).take 10).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y240 : List St := ((n241_Y237.drop 22).take 1).flatMap (Qap 9)
def Qhj : (n241_Y240.take 31).all (Qaa 9) = true := by decide +kernel
def Qhi : ((n241_Y240.drop 31).take 13).all (Qaa 9) = true := by decide +kernel
def Qhh : (n241_Y240.drop 44).all (Qaa 9) = true := by decide +kernel
def Qhk : ((n241_Y237.drop 22).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y240 (Qaa 9) 31 Qhj (Qab n241_Y240 (Qaa 9) 31 13 Qhi Qhh))
def Qhg : ((n241_Y237.drop 23).take 7).all (Qaa 10) = true := by decide +kernel
def Qhf : ((n241_Y237.drop 30).take 8).all (Qaa 10) = true := by decide +kernel
def Qhe : ((n241_Y237.drop 38).take 4).all (Qaa 10) = true := by decide +kernel
def Qhd : ((n241_Y237.drop 42).take 13).all (Qaa 10) = true := by decide +kernel
def Qhc : (n241_Y237.drop 55).all (Qaa 10) = true := by decide +kernel
def Qhn : ((n241_Y1.drop 50).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y237 (Qaa 10) 12 Qhm (Qab n241_Y237 (Qaa 10) 12 10 Qhl (Qab n241_Y237 (Qaa 10) 22 1 Qhk (Qab n241_Y237 (Qaa 10) 23 7 Qhg (Qab n241_Y237 (Qaa 10) 30 8 Qhf (Qab n241_Y237 (Qaa 10) 38 4 Qhe (Qab n241_Y237 (Qaa 10) 42 13 Qhd Qhc)))))))
abbrev n241_Y249 : List St := ((n241_Y1.drop 51).take 1).flatMap (Qap 10)
def Qha : (n241_Y249.take 7).all (Qaa 10) = true := by decide +kernel
def Qg9 : ((n241_Y249.drop 7).take 5).all (Qaa 10) = true := by decide +kernel
def Qg8 : ((n241_Y249.drop 12).take 8).all (Qaa 10) = true := by decide +kernel
def Qg7 : ((n241_Y249.drop 20).take 13).all (Qaa 10) = true := by decide +kernel
def Qg6 : (n241_Y249.drop 33).all (Qaa 10) = true := by decide +kernel
def Qhb : ((n241_Y1.drop 51).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y249 (Qaa 10) 7 Qha (Qab n241_Y249 (Qaa 10) 7 5 Qg9 (Qab n241_Y249 (Qaa 10) 12 8 Qg8 (Qab n241_Y249 (Qaa 10) 20 13 Qg7 Qg6))))
abbrev n241_Y255 : List St := ((n241_Y1.drop 52).take 1).flatMap (Qap 10)
def Qg4 : (n241_Y255.take 6).all (Qaa 10) = true := by decide +kernel
def Qg3 : ((n241_Y255.drop 6).take 6).all (Qaa 10) = true := by decide +kernel
def Qg2 : ((n241_Y255.drop 12).take 1).all (Qaa 10) = true := by decide +kernel
def Qg1 : ((n241_Y255.drop 13).take 1).all (Qaa 10) = true := by decide +kernel
def Qg0 : ((n241_Y255.drop 14).take 1).all (Qaa 10) = true := by decide +kernel
def QgZ : ((n241_Y255.drop 15).take 1).all (Qaa 10) = true := by decide +kernel
def QgY : ((n241_Y255.drop 16).take 5).all (Qaa 10) = true := by decide +kernel
def QgX : ((n241_Y255.drop 21).take 1).all (Qaa 10) = true := by decide +kernel
def QgW : ((n241_Y255.drop 22).take 4).all (Qaa 10) = true := by decide +kernel
abbrev n241_Y265 : List St := ((n241_Y255.drop 26).take 1).flatMap (Qap 9)
def QgU : (n241_Y265.take 20).all (Qaa 9) = true := by decide +kernel
def QgT : ((n241_Y265.drop 20).take 4).all (Qaa 9) = true := by decide +kernel
def QgS : (n241_Y265.drop 24).all (Qaa 9) = true := by decide +kernel
def QgV : ((n241_Y255.drop 26).take 1).all (Qaa 10) = true := Qac _ _ _ _ _ 7 _ (by decide +kernel) (Qad n241_Y265 (Qaa 9) 20 QgU (Qab n241_Y265 (Qaa 9) 20 4 QgT QgS))
def QgR : ((n241_Y255.drop 27).take 1).all (Qaa 10) = true := by decide +kernel
def QgQ : ((n241_Y255.drop 28).take 1).all (Qaa 10) = true := by decide +kernel
def QgP : ((n241_Y255.drop 29).take 2).all (Qaa 10) = true := by decide +kernel
def QgO : ((n241_Y255.drop 31).take 6).all (Qaa 10) = true := by decide +kernel
def QgN : ((n241_Y255.drop 37).take 13).all (Qaa 10) = true := by decide +kernel
def QgM : ((n241_Y255.drop 50).take 14).all (Qaa 10) = true := by decide +kernel
def QgL : (n241_Y255.drop 64).all (Qaa 10) = true := by decide +kernel
def Qg5 : ((n241_Y1.drop 52).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y255 (Qaa 10) 6 Qg4 (Qab n241_Y255 (Qaa 10) 6 6 Qg3 (Qab n241_Y255 (Qaa 10) 12 1 Qg2 (Qab n241_Y255 (Qaa 10) 13 1 Qg1 (Qab n241_Y255 (Qaa 10) 14 1 Qg0 (Qab n241_Y255 (Qaa 10) 15 1 QgZ (Qab n241_Y255 (Qaa 10) 16 5 QgY (Qab n241_Y255 (Qaa 10) 21 1 QgX (Qab n241_Y255 (Qaa 10) 22 4 QgW (Qab n241_Y255 (Qaa 10) 26 1 QgV (Qab n241_Y255 (Qaa 10) 27 1 QgR (Qab n241_Y255 (Qaa 10) 28 1 QgQ (Qab n241_Y255 (Qaa 10) 29 2 QgP (Qab n241_Y255 (Qaa 10) 31 6 QgO (Qab n241_Y255 (Qaa 10) 37 13 QgN (Qab n241_Y255 (Qaa 10) 50 14 QgM QgL))))))))))))))))
abbrev n241_Y276 : List St := ((n241_Y1.drop 53).take 1).flatMap (Qap 10)
def QgJ : (n241_Y276.take 10).all (Qaa 10) = true := by decide +kernel
def QgI : ((n241_Y276.drop 10).take 4).all (Qaa 10) = true := by decide +kernel
def QgH : ((n241_Y276.drop 14).take 9).all (Qaa 10) = true := by decide +kernel
def QgG : ((n241_Y276.drop 23).take 1).all (Qaa 10) = true := by decide +kernel
def QgF : ((n241_Y276.drop 24).take 10).all (Qaa 10) = true := by decide +kernel
def QgE : (n241_Y276.drop 34).all (Qaa 10) = true := by decide +kernel
def QgK : ((n241_Y1.drop 53).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y276 (Qaa 10) 10 QgJ (Qab n241_Y276 (Qaa 10) 10 4 QgI (Qab n241_Y276 (Qaa 10) 14 9 QgH (Qab n241_Y276 (Qaa 10) 23 1 QgG (Qab n241_Y276 (Qaa 10) 24 10 QgF QgE)))))
def QgD : ((n241_Y1.drop 54).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y284 : List St := ((n241_Y1.drop 55).take 1).flatMap (Qap 10)
def QgB : (n241_Y284.take 17).all (Qaa 10) = true := by decide +kernel
def QgA : ((n241_Y284.drop 17).take 1).all (Qaa 10) = true := by decide +kernel
def Qgz : ((n241_Y284.drop 18).take 5).all (Qaa 10) = true := by decide +kernel
def Qgy : ((n241_Y284.drop 23).take 22).all (Qaa 10) = true := by decide +kernel
def Qgx : (n241_Y284.drop 45).all (Qaa 10) = true := by decide +kernel
def QgC : ((n241_Y1.drop 55).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y284 (Qaa 10) 17 QgB (Qab n241_Y284 (Qaa 10) 17 1 QgA (Qab n241_Y284 (Qaa 10) 18 5 Qgz (Qab n241_Y284 (Qaa 10) 23 22 Qgy Qgx))))
abbrev n241_Y290 : List St := ((n241_Y1.drop 56).take 1).flatMap (Qap 10)
def Qgv : (n241_Y290.take 25).all (Qaa 10) = true := by decide +kernel
def Qgu : (n241_Y290.drop 25).all (Qaa 10) = true := by decide +kernel
def Qgw : ((n241_Y1.drop 56).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y290 (Qaa 10) 25 Qgv Qgu)
abbrev n241_Y293 : List St := ((n241_Y1.drop 57).take 1).flatMap (Qap 10)
def Qgs : (n241_Y293.take 17).all (Qaa 10) = true := by decide +kernel
def Qgr : ((n241_Y293.drop 17).take 4).all (Qaa 10) = true := by decide +kernel
def Qgq : (n241_Y293.drop 21).all (Qaa 10) = true := by decide +kernel
def Qgt : ((n241_Y1.drop 57).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y293 (Qaa 10) 17 Qgs (Qab n241_Y293 (Qaa 10) 17 4 Qgr Qgq))
def Qgp : ((n241_Y1.drop 58).take 2).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y298 : List St := ((n241_Y1.drop 60).take 1).flatMap (Qap 10)
def Qgn : (n241_Y298.take 16).all (Qaa 10) = true := by decide +kernel
def Qgm : ((n241_Y298.drop 16).take 3).all (Qaa 10) = true := by decide +kernel
def Qgl : ((n241_Y298.drop 19).take 21).all (Qaa 10) = true := by decide +kernel
def Qgk : (n241_Y298.drop 40).all (Qaa 10) = true := by decide +kernel
def Qgo : ((n241_Y1.drop 60).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y298 (Qaa 10) 16 Qgn (Qab n241_Y298 (Qaa 10) 16 3 Qgm (Qab n241_Y298 (Qaa 10) 19 21 Qgl Qgk)))
def Qgj : ((n241_Y1.drop 61).take 1).all (Qaa 11) = true := by decide +kernel
def Qgi : ((n241_Y1.drop 62).take 1).all (Qaa 11) = true := by decide +kernel
def Qgh : ((n241_Y1.drop 63).take 2).all (Qaa 11) = true := by decide +kernel
def Qgg : ((n241_Y1.drop 65).take 1).all (Qaa 11) = true := by decide +kernel
def Qgf : ((n241_Y1.drop 66).take 1).all (Qaa 11) = true := by decide +kernel
def Qge : ((n241_Y1.drop 67).take 2).all (Qaa 11) = true := by decide +kernel
def Qgd : ((n241_Y1.drop 69).take 2).all (Qaa 11) = true := by decide +kernel
def Qgc : ((n241_Y1.drop 71).take 2).all (Qaa 11) = true := by decide +kernel
def Qgb : ((n241_Y1.drop 73).take 1).all (Qaa 11) = true := by decide +kernel
def Qga : ((n241_Y1.drop 74).take 1).all (Qaa 11) = true := by decide +kernel
def Qf9 : ((n241_Y1.drop 75).take 4).all (Qaa 11) = true := by decide +kernel
def Qf8 : ((n241_Y1.drop 79).take 2).all (Qaa 11) = true := by decide +kernel
def Qf7 : ((n241_Y1.drop 81).take 3).all (Qaa 11) = true := by decide +kernel
def Qf6 : ((n241_Y1.drop 84).take 1).all (Qaa 11) = true := by decide +kernel
def Qf5 : ((n241_Y1.drop 85).take 3).all (Qaa 11) = true := by decide +kernel
def Qf4 : ((n241_Y1.drop 88).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y319 : List St := ((n241_Y1.drop 89).take 1).flatMap (Qap 10)
def Qf2 : (n241_Y319.take 10).all (Qaa 10) = true := by decide +kernel
def Qf1 : ((n241_Y319.drop 10).take 8).all (Qaa 10) = true := by decide +kernel
def Qf0 : ((n241_Y319.drop 18).take 24).all (Qaa 10) = true := by decide +kernel
def QfZ : (n241_Y319.drop 42).all (Qaa 10) = true := by decide +kernel
def Qf3 : ((n241_Y1.drop 89).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y319 (Qaa 10) 10 Qf2 (Qab n241_Y319 (Qaa 10) 10 8 Qf1 (Qab n241_Y319 (Qaa 10) 18 24 Qf0 QfZ)))
def QfY : ((n241_Y1.drop 90).take 1).all (Qaa 11) = true := by decide +kernel
def QfX : ((n241_Y1.drop 91).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y326 : List St := ((n241_Y1.drop 92).take 1).flatMap (Qap 10)
def QfV : (n241_Y326.take 7).all (Qaa 10) = true := by decide +kernel
def QfU : ((n241_Y326.drop 7).take 8).all (Qaa 10) = true := by decide +kernel
def QfT : (n241_Y326.drop 15).all (Qaa 10) = true := by decide +kernel
def QfW : ((n241_Y1.drop 92).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y326 (Qaa 10) 7 QfV (Qab n241_Y326 (Qaa 10) 7 8 QfU QfT))
def QfS : ((n241_Y1.drop 93).take 3).all (Qaa 11) = true := by decide +kernel
def QfR : ((n241_Y1.drop 96).take 3).all (Qaa 11) = true := by decide +kernel
def QfQ : ((n241_Y1.drop 99).take 6).all (Qaa 11) = true := by decide +kernel
abbrev n241_Y333 : List St := ((n241_Y1.drop 105).take 1).flatMap (Qap 10)
def QfO : (n241_Y333.take 11).all (Qaa 10) = true := by decide +kernel
def QfN : ((n241_Y333.drop 11).take 8).all (Qaa 10) = true := by decide +kernel
def QfM : ((n241_Y333.drop 19).take 14).all (Qaa 10) = true := by decide +kernel
def QfL : (n241_Y333.drop 33).all (Qaa 10) = true := by decide +kernel
def QfP : ((n241_Y1.drop 105).take 1).all (Qaa 11) = true := Qac _ _ _ _ _ 8 _ (by decide +kernel) (Qad n241_Y333 (Qaa 10) 11 QfO (Qab n241_Y333 (Qaa 10) 11 8 QfN (Qab n241_Y333 (Qaa 10) 19 14 QfM QfL)))
def QfK : (n241_Y1.drop 106).all (Qaa 11) = true := by decide +kernel
def QnH : (QjB).all (Qaa 12) = true := Qac _ _ _ _ _ 9 _ (by decide +kernel) (Qad n241_Y1 (Qaa 11) 1 QnG (Qab n241_Y1 (Qaa 11) 1 1 QnC (Qab n241_Y1 (Qaa 11) 2 1 QnB (Qab n241_Y1 (Qaa 11) 3 1 QnA (Qab n241_Y1 (Qaa 11) 4 1 Qlf (Qab n241_Y1 (Qaa 11) 5 1 QkZ (Qab n241_Y1 (Qaa 11) 6 1 QkT (Qab n241_Y1 (Qaa 11) 7 1 QkO (Qab n241_Y1 (Qaa 11) 8 1 QkG (Qab n241_Y1 (Qaa 11) 9 1 QkB (Qab n241_Y1 (Qaa 11) 10 1 Qkx (Qab n241_Y1 (Qaa 11) 11 1 Qkw (Qab n241_Y1 (Qaa 11) 12 1 Qks (Qab n241_Y1 (Qaa 11) 13 1 Qkp (Qab n241_Y1 (Qaa 11) 14 1 Qko (Qab n241_Y1 (Qaa 11) 15 1 Qjk (Qab n241_Y1 (Qaa 11) 16 1 Qi4 (Qab n241_Y1 (Qaa 11) 17 1 QiY (Qab n241_Y1 (Qaa 11) 18 1 QiU (Qab n241_Y1 (Qaa 11) 19 1 QiN (Qab n241_Y1 (Qaa 11) 20 1 QiI (Qab n241_Y1 (Qaa 11) 21 1 QiE (Qab n241_Y1 (Qaa 11) 22 1 QiD (Qab n241_Y1 (Qaa 11) 23 1 QiA (Qab n241_Y1 (Qaa 11) 24 1 Qix (Qab n241_Y1 (Qaa 11) 25 3 Qiu (Qab n241_Y1 (Qaa 11) 28 1 Qit (Qab n241_Y1 (Qaa 11) 29 1 Qib (Qab n241_Y1 (Qaa 11) 30 1 Qh4 (Qab n241_Y1 (Qaa 11) 31 1 QhW (Qab n241_Y1 (Qaa 11) 32 1 QhS (Qab n241_Y1 (Qaa 11) 33 1 QhR (Qab n241_Y1 (Qaa 11) 34 1 QhL (Qab n241_Y1 (Qaa 11) 35 1 QhH (Qab n241_Y1 (Qaa 11) 36 1 QhD (Qab n241_Y1 (Qaa 11) 37 1 QhC (Qab n241_Y1 (Qaa 11) 38 1 QhB (Qab n241_Y1 (Qaa 11) 39 1 Qhw (Qab n241_Y1 (Qaa 11) 40 1 Qhv (Qab n241_Y1 (Qaa 11) 41 2 Qhs (Qab n241_Y1 (Qaa 11) 43 1 Qhr (Qab n241_Y1 (Qaa 11) 44 1 Qhq (Qab n241_Y1 (Qaa 11) 45 1 Qhp (Qab n241_Y1 (Qaa 11) 46 4 Qho (Qab n241_Y1 (Qaa 11) 50 1 Qhn (Qab n241_Y1 (Qaa 11) 51 1 Qhb (Qab n241_Y1 (Qaa 11) 52 1 Qg5 (Qab n241_Y1 (Qaa 11) 53 1 QgK (Qab n241_Y1 (Qaa 11) 54 1 QgD (Qab n241_Y1 (Qaa 11) 55 1 QgC (Qab n241_Y1 (Qaa 11) 56 1 Qgw (Qab n241_Y1 (Qaa 11) 57 1 Qgt (Qab n241_Y1 (Qaa 11) 58 2 Qgp (Qab n241_Y1 (Qaa 11) 60 1 Qgo (Qab n241_Y1 (Qaa 11) 61 1 Qgj (Qab n241_Y1 (Qaa 11) 62 1 Qgi (Qab n241_Y1 (Qaa 11) 63 2 Qgh (Qab n241_Y1 (Qaa 11) 65 1 Qgg (Qab n241_Y1 (Qaa 11) 66 1 Qgf (Qab n241_Y1 (Qaa 11) 67 2 Qge (Qab n241_Y1 (Qaa 11) 69 2 Qgd (Qab n241_Y1 (Qaa 11) 71 2 Qgc (Qab n241_Y1 (Qaa 11) 73 1 Qgb (Qab n241_Y1 (Qaa 11) 74 1 Qga (Qab n241_Y1 (Qaa 11) 75 4 Qf9 (Qab n241_Y1 (Qaa 11) 79 2 Qf8 (Qab n241_Y1 (Qaa 11) 81 3 Qf7 (Qab n241_Y1 (Qaa 11) 84 1 Qf6 (Qab n241_Y1 (Qaa 11) 85 3 Qf5 (Qab n241_Y1 (Qaa 11) 88 1 Qf4 (Qab n241_Y1 (Qaa 11) 89 1 Qf3 (Qab n241_Y1 (Qaa 11) 90 1 QfY (Qab n241_Y1 (Qaa 11) 91 1 QfX (Qab n241_Y1 (Qaa 11) 92 1 QfW (Qab n241_Y1 (Qaa 11) 93 3 QfS (Qab n241_Y1 (Qaa 11) 96 3 QfR (Qab n241_Y1 (Qaa 11) 99 6 QfQ (Qab n241_Y1 (Qaa 11) 105 1 QfP QfK))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def QnI : (Qna).all (Qaa 12) = true := Qbm QpE QnH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QpF : QaE 528349151 374682571 153666580 0xffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820 0x8a18618638e38e38e38e39659659659659649269a69a69a69a69a69a69a69a69a6 12 [(116508,6),(3727374,6),(5768598,6),(5857302,6),(5858688,6),(6922266,6),(6923904,6),(7341852,6),(7456512,6),(119275527,6),(119304192,6),(218157069,6),(221511693,6),(238551054,6),(323747859,6),(323749056,6),(352322901,6),(352408896,6),(419532825,6),(7987230,8),(486658077,8),(3728270,7),(6030807,7),(218157901,7),(255651840,7),(357827925,7),(357912597,7),(374956054,7),(385970199,7),(494143296,7),(7722845,9),(255651855,9),(460173339,9),(460175040,9),(494143325,9),(494262080,9),(503441310,9),(511182750,9),(511305600,9),(494262109,11),(511305630,11),(528347167,11),(528349120,11),(392000983,10)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QpD : E 528349151 4095 12 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := Qas QpF (sm t230 (sm f71 (sm t231 (sm t232 (sm t51 (sm t233 (sm t234 (sm t3 (sm t235 (sm f11 (sm t58 (sm t59 (sm t4 (sm f4 (sm t76 (sm t10 (sm t5 (sm t95 (sm t236 (sm t78 (sm t1 (sm f127 (sm t237 (sm t238 (sm f73 (sm t239 (sm t240 (sm t241 (sm t242 (sm t243 (sm f126 (sm f72 (sm t79 (sm f14 (sm f5 (sm t96 (sm t244 (sm t54 (sm t56 (sm t245 (sm f70 (sm f106 (sm f121 (sm f122 ee)))))))))))))))))))))))))))))))))))))))))))) (Qa1 QnI)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f241 : X 528349151 4095 12 := fin (sp 17452565520 f240 (sp 8726282760 f236 (sp 4363141380 f230 (sp 2181570690 f222 (sp 1090785345 t247 (sp 1056964608 f218 (sp 16515072 t246 (sp 258048 f204 (sp 4032 f170 (sp 63 f155 QpD))))))))))
theorem main_refute : Qaq 528349151 (inpA 2015) 12 := f241
def W5 : List (List Bool) :=
  (List.range 36).map fun r => (List.range 10).map fun i => Nat.beq (if i < 5 then r / 6 else r % 6 + 5) i
lemma Qqz : W5.length = NM := by decide +kernel
lemma Qj2 : ∀ w ∈ W5, w.length = 10 := by decide +kernel
lemma QqA : (List.range 10).all (fun i => (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains (beh W5 i)) = true := by decide +kernel
lemma Qqy : ∀ u v : Fin 5, W5[6 * u.val + v.val]? = some (PEqualNP.Represents.oneEach u v) := by decide +kernel
lemma QqB : ∀ r < 36, (528349151 : ℕ).testBit r = true → ∃ u v : Fin 5, r = 6 * u.val + v.val := by decide +kernel
lemma T5_eq : ∀ u v : Fin 5, (23776747 : ℕ).testBit (5 * u.val + v.val) = TARGET_FULL.testBit (6 * u.val + v.val) := by decide +kernel
lemma Qj3 : TARGET_FULL &&& 528349151 ≠ 0 ∧ TARGET_FULL &&& 528349151 ≠ 528349151 ∧ 528349151 &&& CELL_FULL = 528349151 ∧
    (INP_ALL.all fun u => Nat.beq (Nat.land u 528349151) 0 || (inpA 2015).contains u) = true := by decide +kernel
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, Qe3 g) (hs : C.size ≤ 12)
    (jq : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (23776747 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  obtain ⟨p0, p1, p2, p3⟩ := Qj3
  have ax : ∀ i, Qaw CELL_FULL (avM CELL_FULL) (beh W5 i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp QqA i (List.mem_range.mpr h)
      rw [List.contains_iff_mem] at hm
      by_cases ev : beh W5 i = 0
      · exact Or.inl ev
      · by_cases i1 : beh W5 i = CELL_FULL
        · exact Or.inr (Or.inl i1)
        · obtain ⟨u, hu, aZ⟩ := List.mem_map.mp hm
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, aZ⟩), ev, i1⟩))
    · exact Or.inl (Qfz Qj2 (Nat.le_of_not_lt h))
  obtain ⟨t, ht⟩ : ∃ t, beh (QdB C.gates W5) C.output = t := ⟨_, rfl⟩
  have hM : t &&& 528349151 = TARGET_FULL &&& 528349151 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_land, Nat.testBit_land]
    cases hr : (528349151 : ℕ).testBit r
    · rw [Bool.and_false, Bool.and_false]
    · have h36 : r < 36 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 528349151 < 2 ^ 36) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hc)))] at hr
        exact Bool.noConfusion hr
      obtain ⟨u, v, rfl⟩ := QqB r h36 hr
      have e : (W5.map (fun w => C.gates.foldl step w)).getD (6 * u.val + v.val) [] = C.gates.foldl step (PEqualNP.Represents.oneEach u v) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, Qqy u v]; rfl
      rw [← T5_eq u v, ← ht, QaS, Qfq, e]
      exact congrArg (· && true) (jq u v)
  have h0 : t &&& 528349151 ≠ 0 := hM ▸ p0
  have h1 : t &&& 528349151 ≠ 528349151 := hM ▸ p1
  have hb := QfC C.gates hF (t := t) (fun e => h0 (by rw [e, Nat.zero_and])) (fun e => h1 (by rw [e, Nat.and_comm]; exact p2))
    10 W5 (avM CELL_FULL) Qj2 Qqz ax C.output ht
  obtain ⟨zs, bu, s, a6, bw⟩ := Qca hb
  obtain ⟨m, hm, fh⟩ := QbL p2 h0 h1 zs s (avMA 528349151 (inpA 2015)) bw (by
    intro w hw
    obtain ⟨hw1, _, _⟩ := Finset.mem_filter.mp (a6 hw)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw1)
    have e : u &&& CELL_FULL &&& 528349151 = u &&& 528349151 := by
      rw [Nat.and_assoc, Nat.and_comm CELL_FULL, p2]
    rw [e]
    have p4 := List.all_eq_true.mp p3 u hu
    rw [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at p4
    by_cases a0 : u &&& 528349151 = 0
    · exact Or.inl a0
    · by_cases a1 : u &&& 528349151 = 528349151
      · exact Or.inr (Or.inl a1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, p4.resolve_left a0, rfl⟩), a0, a1⟩)))
  rw [hM] at fh
  exact main_refute (Qdi fh (by have : C.gates.length = C.size := rfl; omega))
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
 ⟨[⟨GateOp.or, [1, 2]⟩,
 ⟨GateOp.and, [10, 7]⟩,
 ⟨GateOp.or, [5, 3]⟩,
 ⟨GateOp.or, [12, 2]⟩,
 ⟨GateOp.or, [11, 8]⟩,
 ⟨GateOp.or, [4, 6]⟩,
 ⟨GateOp.and, [15, 12]⟩,
 ⟨GateOp.or, [16, 14]⟩,
 ⟨GateOp.or, [13, 15]⟩,
 ⟨GateOp.and, [17, 18]⟩,
 ⟨GateOp.or, [17, 18]⟩,
 ⟨GateOp.not, [19]⟩,
 ⟨GateOp.and, [20, 21]⟩], 22⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_124001__k13_aux
theorem PEqualNP.Outside.V_meta_124001__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776747 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776747 (5 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124001__k13_aux.wit, PEqualNP.Outside.V_meta_124001__k13_aux.legal, PEqualNP.Outside.V_meta_124001__k13_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124001__k13_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
