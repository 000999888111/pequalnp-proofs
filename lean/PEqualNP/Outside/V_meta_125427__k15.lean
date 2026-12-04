import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125427__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def QbF : ℕ → Finset α → Prop
 | 0, av => goal ∈ av
 | k + 1, av => QbF k av ∨
   (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, QbF k (insert z av)) ∨
   (∃ a ∈ av, ∃ z ∈ uop a, QbF k (insert z av))
def QaV : ℕ → Finset α → Finset α → Prop
 | 0, av0, av => av ⊆ av0
 | u + 1, av0, av => QaV u av0 av ∨
   (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, QaV u (insert z av0) av) ∨
   (∃ a ∈ av0, ∃ z ∈ uop a, QaV u (insert z av0) av)
def QlZ (A : Finset α) (z : α) : Prop :=
 (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def Qbk (s : Finset α) (z : α) (s' : Finset α) : Prop :=
 ∃ A rest : Finset α, QlZ bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def Qan : List α → Finset α → Prop
 | [], s => s = {goal}
 | z :: zs, s => ∃ s', Qbk bop uop s z s' ∧ Qan zs s'
variable {bop uop goal}
theorem Qc8 {k n : ℕ} {av : Finset α} (h : QbF bop uop goal k av) (hle : k ≤ n) :
  QbF bop uop goal n av := by
 induction hle with
 | refl => exact h
 | step _ ih => exact Or.inl ih
theorem Qbo {k : ℕ} {av1 av2 : Finset α} (h : QbF bop uop goal k av1) (hsub : av1 ⊆ av2) :
  QbF bop uop goal k av2 := by
 induction k generalizing av1 av2 with
 | zero => exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip hsub)
  ·exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
  ·exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem Qbg {u : ℕ} {av0 av1 av2 : Finset α}
  (h : QaV bop uop u av0 av1) (hsub : av2 ⊆ av1) : QaV bop uop u av0 av2 := by
 induction u generalizing av0 with
 | zero => exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem QcK {u m : ℕ} {av0 av : Finset α}
  (hr : QaV bop uop u av0 av) (hb : QbF bop uop goal m av) :
  QbF bop uop goal (u + m) av0 := by
 induction u generalizing av0 with
 | zero => simpa using Qbo hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem Qb1 {u : ℕ} {av0 av : Finset α} (h : QaV bop uop u av0 av) :
  QaV bop uop (u + 1) av0 av := Or.inl h
theorem Qca {u : ℕ} {av0 av : Finset α} (h : QaV bop uop u av0 av)
  {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
  QaV bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qb9 {u : ℕ} {av0 av : Finset α} (h : QaV bop uop u av0 av)
  {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
  QaV bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem Qdj {u : ℕ} {av0 s s' : Finset α} {z : α}
  (hr : QaV bop uop u av0 s) (hs : Qbk bop uop s z s') :
  QaV bop uop (u + 1) av0 s' := by
 rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
 have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
 ·have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact Qbg (Qca hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 ·have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact Qbg (Qb9 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem Qcv {k : ℕ} {av : Finset α} (h : QbF bop uop goal k av) :
  ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, Qan bop uop goal zs s := by
 induction k generalizing av with
 | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
   exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
  ·obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
   by_cases sub : t ⊆ av
   ·exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
   ·have hzmem : z ∈ t := by
     by_contra hn; apply sub; intro u hu
     rcases Finset.mem_insert.mp (ht hu) with rfl | ok
     ·exact False.elim (hn hu)
     ·exact ok
    have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
    let rest := t.erase z
    have hrest : rest ⊆ av := by
     intro u hu; have hu' := Finset.mem_erase.mp hu
     exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
    let s : Finset α := ({a, b} : Finset α) ∪ rest
    have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
    refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
     ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
    simpa [rest, Finset.insert_erase hzmem] using htr
  ·obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
   by_cases sub : t ⊆ av
   ·exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
   ·have hzmem : z ∈ t := by
     by_contra hn; apply sub; intro u hu
     rcases Finset.mem_insert.mp (ht hu) with rfl | ok
     ·exact False.elim (hn hu)
     ·exact ok
    have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
    let rest := t.erase z
    have hrest : rest ⊆ av := by
     intro u hu; have hu' := Finset.mem_erase.mp hu
     exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
    let s : Finset α := {a} ∪ rest
    have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
    refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
     ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
    simpa [rest, Finset.insert_erase hzmem] using htr
theorem QbQ {zs : List α} {s : Finset α} (h : Qan bop uop goal zs s) :
  QbF bop uop goal zs.length s := by
 induction zs generalizing s with
 | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
  have hb := ih htl
  have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
    b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, Qbo hb hsub⟩)
  ·exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, Qbo hb hsub⟩)
theorem QaA {zs : List α} {s : Finset α} (h : Qan bop uop goal zs s) :
  s.card ≤ zs.length + 1 := by
 induction zs generalizing s with
 | nil => change s = {goal} at h; simp [h]
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
  have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
  have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
  have hu := Finset.card_union_le A rest
  rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
  ·have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
   simp only [List.length_cons]; omega
  ·simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem Qcz (D : α → Prop) (hd : D goal)
  (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
  {zs : List α} {s : Finset α} (h : Qan bop uop goal zs s) : ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
  obtain ⟨w, hw, hD⟩ := ih htl
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
   ·rcases hbop a b w hz hD with ha | hb
    ·exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
    ·exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
   ·exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
  ·exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem Qbp (D : α → Prop) (hd : D goal)
  (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  {zs : List α} {s : Finset α} (h : Qan bop uop goal zs s) (hc : s.card = zs.length + 1) :
  ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
  have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
  have ht := QaA htl; rw [Finset.card_insert_of_notMem hzr] at ht
  have hu := Finset.card_union_le A rest
  rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
  ·have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
   have hcard' : (insert z rest).card = zs.length + 1 := by
    rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
   obtain ⟨w, hw, hD⟩ := ih htl hcard'
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·rcases hbop a b w hz hD with ha | hb
    ·exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
    ·exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
   ·exact ⟨w, Finset.mem_union_right _ hw, hD⟩
  ·simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def QcA (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
 ∃ A rest : Finset ℕ, QlZ bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
  z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def QbV : ℕ → List ℕ → Finset ℕ → Prop
 | _, [], s => s = {goal}
 | ls, z :: zs, s => ∃ s', QcA bop uop ls s z s' ∧ QbV z zs s'
variable {bop uop goal}
theorem QaF {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : QbV bop uop goal ls zs s) :
  Qan bop uop goal zs s := by
 induction zs generalizing ls s with
 | nil => exact h
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
  exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma Qds {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
  (h1 : Qbk bop uop s0 z1 s1) (h2 : Qbk bop uop s1 z2 s2)
  (hnot : ¬ QcA bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0, Qbk bop uop s' z1 s2) ∨
  (z2 < z1 ∧ ∃ sm, Qbk bop uop s0 z2 sm ∧ Qbk bop uop sm z1 s2) := by
 rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
 rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
 have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
  hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
 have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
 have hlt : z2 < z1 := by
  have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2 : z1 ∈ r2 := by
  have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q := r2.erase z1
 have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
 have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
 have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq : r1 = A2 ∪ Q := by
  ext x
  have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
   have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
   rw [this, Finset.union_insert]
  by_cases hx : x = z1
  ·subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
  ·simpa [Finset.mem_insert, hx] using hmem
 by_cases hz2_0 : z2 ∈ s0
 ·left
  have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
  have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
  refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
  ·rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
  ·intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
  ·ext x; simp only [Finset.mem_union, Finset.mem_insert]
   constructor
   ·rintro (h | h)
    ·exact Or.inl h
    ·exact Or.inr (Or.inr h)
   ·rintro (h | rfl | h)
    ·exact Or.inl h
    ·exact Or.inl hz2_A1
    ·exact Or.inr h
  ·rw [hs2, hr2_eq, Finset.insert_comm]
 ·right
  refine ⟨hlt, insert z2 (A1 ∪ Q),
   ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
   ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
  ·rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
  ·intro hm; rcases Finset.mem_insert.mp hm with he | hm'
   ·exact hne he
   ·exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
  ·rw [Finset.union_insert]
  ·rw [hs2, hr2_eq, Finset.insert_comm]
def Qc5 : List ℕ → List ℕ → Prop
 | [], [] => False
 | a :: xs, b :: ys => a < b ∨ (a = b ∧ Qc5 xs ys)
 | _, _ => False
lemma QcB (pfx : List ℕ) {xs ys : List ℕ} (h : Qc5 xs ys) :
  Qc5 (pfx ++ xs) (pfx ++ ys) := by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma Qd1 : ∀ (t : ℕ) (P : List ℕ → Prop),
  (∃ xs, xs.length = t ∧ P xs) →
  ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ Qc5 ys xs := by
 intro t; induction t with
 | zero =>
  intro P ⟨xs, hlen, hP⟩
  have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
  subst hx
  exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
   rcases hex with ⟨xs, hlen, hP⟩
   cases xs with
   | nil => simp at hlen
   | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
  let a0 := Nat.find hex_hd
  have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
  obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
  refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
  cases ys with
  | nil => simp at hly
  | cons b yt =>
   rcases hlex with hlt | ⟨rfl, hlex'⟩
   ·exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
   ·exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def QaC (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
 | [], s0, s => s = s0
 | z :: zs, s0, s => ∃ sm, Qbk bop uop s0 z sm ∧ QaC bop uop zs sm s
lemma QcU {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
  (h1 : QaC bop uop p s0 s1) (h2 : QaC bop uop q s1 s2) :
  QaC bop uop (p ++ q) s0 s2 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, htr⟩
  exact ⟨sm, hs, ih htr⟩
lemma Qdr {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
  (h1 : QaC bop uop p s0 s1) (h2 : Qbk bop uop s1 z s2) :
  QaC bop uop (p ++ [z]) s0 s2 :=
 QcU h1 ⟨s2, h2, rfl⟩
lemma Qb4 {p q : List ℕ} {s0 s1 : Finset ℕ}
  (h1 : QaC bop uop p s0 s1) (h2 : Qan bop uop goal q s1) :
  Qan bop uop goal (p ++ q) s0 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, htr⟩
  exact ⟨sm, hs, ih htr⟩
lemma QcG {p : List ℕ} {av0 s0 s : Finset ℕ}
  (hsub : s0 ⊆ av0) (h : QaC bop uop p s0 s) :
  QaV bop uop p.length av0 s := by
 have h0 : QaV bop uop 0 av0 s0 := hsub
 have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
   QaV bop uop u av0 s1 → QaC bop uop p s1 s2 → QaV bop uop (u + p.length) av0 s2 := by
  intro p; induction p with
  | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm, hst, htr⟩
   have hr' := Qdj hr hst
   have res := ih (u + 1) sm s2 hr' htr
   simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma QcV {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
  (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qan bop uop goal zs s)
  (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, Qan bop uop goal ys s') → ¬ Qc5 ys full_zs) :
  ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
   pfx ++ sfx = full_zs →
   full_zs.length = t →
   QaC bop uop pfx s0 s →
   Qan bop uop goal sfx s →
   QbV bop uop goal (pfx.getLastD 0) sfx s := by
 intro sfx; induction sfx with
 | nil => intro pfx s _ _ _ htr; exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next, hst2, htr_tl⟩
  have hpor2 : QcA bop uop (pfx.getLastD 0) s z2 s_next := by
   cases hpeq : pfx.reverse with
   | nil =>
    have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
    subst hp
    rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
    exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
   | cons z1 prev_rev =>
    have hp : pfx = prev_rev.reverse ++ [z1] := by
     have := congrArg List.reverse hpeq; simpa using this
    have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
    rw [hlast]
    by_contra hnot
    have hsplit : ∃ s_prev, QaC bop uop prev_rev.reverse s0 s_prev ∧ Qbk bop uop s_prev z1 s := by
     rw [hp] at hreach
     have go : ∀ L s_cur, QaC bop uop (L ++ [z1]) s_cur s →
       ∃ s_prev, QaC bop uop L s_cur s_prev ∧ Qbk bop uop s_prev z1 s := by
      intro L; induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold QaC at hr
       rcases hr with ⟨sm, hs1, hsm⟩
       unfold QaC at hsm; subst hsm
       exact ⟨s_cur, rfl, hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm, Qbk bop uop s_cur u sm ∧ QaC bop uop (us ++ [z1]) sm s at hr
       rcases hr with ⟨sm, hsu, htr_u⟩
       obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
       exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
    rcases Qds hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
    ·have hr_av : QaV bop uop prev_rev.reverse.length av0 s' :=
      Qbg (QcG hs0 hr_prev) hs'sub
     have htr_short : Qan bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
     have hb_tl : QbF bop uop goal (1 + sfx.length) s' := by
      simpa [Nat.add_comm] using QbQ htr_short
     have hb_all : QbF bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
      QcK hr_av hb_tl
     obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := Qcv hb_all
     have hlt_t : zs'.length < t := by
      rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
     exact hmin_len zs' hlt_t s_w hs_w htr_w
    ·let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
     have htr_ys : Qan bop uop goal ys s0 :=
      Qb4 hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
     have hlen_ys : ys.length = t := by
      rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
     have hlex : Qc5 ys full_zs := by
      have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
      rw [heq]; exact QcB prev_rev.reverse (Or.inl hlt)
     exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
  have hreach' : QaC bop uop (pfx ++ [z2]) s0 s_next := Qdr hreach hst2
  have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
  have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
  have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next, hpor2, htl_por⟩
theorem Qd0 {k : ℕ} {av0 : Finset ℕ} (h : QbF bop uop goal k av0) :
  ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, QbV bop uop goal 0 zs s := by
 classical
 obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := Qcv h
 have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qan bop uop goal zs s :=
  ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
 let t := Nat.find hex
 have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
 have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, Qan bop uop goal zs s := Nat.find_spec hex
 have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ Qan bop uop goal zs s := by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
 obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
  Qd1 t (fun xs => ∃ s ⊆ av0, Qan bop uop goal xs s) ht_spec
 refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
 have hpor := QcV hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem Qae {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
  (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
 rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem Qab {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
  (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
  (L.drop s).all f = true := by
 have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem QlV {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem Qix {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem Qba {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
  (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
  ∃ a, ws = [a] ∧ f a = goal := by
 have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
  cases ws with
  | nil => exact ⟨w, rfl, by simpa using hs⟩
  | cons => simp at hc
lemma Qeu {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
  ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
 induction ws with
 | nil => simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  ·rcases hb with rfl | hb'
   ·exact absurd rfl hab
   ·obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
    exact ⟨[], l1, post, Or.inl rfl⟩
  ·rcases hb with rfl | hb'
   ·obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
    exact ⟨[], l1, post, Or.inr rfl⟩
   ·obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
    ·exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
    ·exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma Qa6 (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma QaO (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma Qd4 (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
  (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
 cases c <;> rfl
def Qag (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma Qcn (x l : ℕ) : Qag x l = (x / 64 ^ l) % 64 := by
 unfold Qag
 have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
 have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma Qay (x : ℕ) : Qag x 0 = x % 64 := by rw [Qcn]; simp
lemma Qaz (x l : ℕ) : Qag x (l + 1) = Qag (x / 64) l := by
 rw [Qcn, Qcn, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma Qa4 (x y l : ℕ) : Qag (x &&& y) l = Qag x l &&& Qag y l := by
 unfold Qag
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbL (x y l : ℕ) : Qag (x ||| y) l = Qag x l ||| Qag y l := by
 unfold Qag
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma QbR : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qag x l + Qag y l < 64) →
  x + y < 64 ^ L ∧ ∀ l < L, Qag (x + y) l = Qag x l + Qag y l := by
 intro L; induction L with
 | zero =>
  intro x y hx hy _
  have hx0 : x = 0 := by simp at hx; omega
  have hy0 : y = 0 := by simp at hy; omega
  subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
 | succ L ih =>
  intro x y hx hy hsum
  have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
  have h0 : x % 64 + y % 64 < 64 := by simpa [Qay] using hsum 0 (Nat.zero_lt_succ L)
  have htail : ∀ l < L, Qag (x / 64) l + Qag (y / 64) l < 64 := fun l hl => by
   simpa [Qaz] using hsum (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
  have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
  have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
  refine ⟨?_, fun l hl => ?_⟩
  ·have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
   omega
  ·cases l with
   | zero => rw [Qay, Qay, Qay, hmod]
   | succ l => rw [Qaz, Qaz, Qaz, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma Qak : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, Qag y l ≤ Qag x l) →
  x - y < 64 ^ L ∧ ∀ l < L, Qag (x - y) l = Qag x l - Qag y l := by
 intro L; induction L with
 | zero =>
  intro x y hx hy _
  have hx0 : x = 0 := by simp at hx; omega
  have hy0 : y = 0 := by simp at hy; omega
  subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
 | succ L ih =>
  intro x y hx hy hle
  have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
  have h0 : y % 64 ≤ x % 64 := by simpa [Qay] using hle 0 (Nat.zero_lt_succ L)
  have htail : ∀ l < L, Qag (y / 64) l ≤ Qag (x / 64) l := fun l hl => by
   simpa [Qaz] using hle (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
  have hge_div : y / 64 ≤ x / 64 := by
   by_contra hlt
   have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
   have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, Qag b l ≤ Qag a l) → b ≤ a := by
    intro k; induction k with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ k ihk =>
     intro a b ha hb h
     have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
     have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
     have hhd : b % 64 ≤ a % 64 := by simpa [Qay] using h 0 (Nat.zero_lt_succ k)
     have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [Qaz] using h (l + 1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
  have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
  cases l with
  | zero => rw [Qay, Qay, Qay, hmod]
  | succ l => rw [Qaz, Qaz, Qaz, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def Qap : ℕ → ℕ
 | 0 => 0
 | L + 1 => 32 + 64 * Qap L
def QaM (K : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (_, lb) :: rest => (32 + K - lb) + 64 * QaM K rest
lemma QaQ : ∀ (L x : ℕ), x < 64 ^ L →
  (x &&& Qap L = Qap L ↔ ∀ l < L, 32 ≤ Qag x l) := by
 intro L; induction L with
 | zero =>
  intro x hx
  have hx0 : x = 0 := by simp at hx; omega
  subst hx0; simp [Qap]
 | succ L ih =>
  intro x hx
  have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
  have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
   intro a b
   constructor
   ·intro h; constructor
    ·apply Nat.eq_of_testBit_eq; intro r
     have h64 : (64 : ℕ) = 2 ^ 6 := by decide
     rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
     by_cases hr : r < 6
     ·simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
     ·simp [hr]
    ·apply Nat.eq_of_testBit_eq; intro r
     have h64 : (64 : ℕ) = 2 ^ 6 := by decide
     rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
   ·rintro ⟨hlo, hhi⟩
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 6
    ·have h64 : (64 : ℕ) = 2 ^ 6 := by decide
     have h1 := congrArg (fun n => n.testBit r) hlo
     rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
     simp only [hr, decide_true, Bool.true_and] at h1
     rw [Nat.testBit_land]; exact h1
    ·have h64 : (64 : ℕ) = 2 ^ 6 := by decide
     have hr' : r = (r - 6) + 6 := by omega
     have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
     rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
     rw [hr', Nat.testBit_land]; exact h1
  rw [hsplit]
  unfold Qap
  have hm : (32 + 64 * Qap L) % 64 = 32 := by omega
  have hd : (32 + 64 * Qap L) / 64 = Qap L := by omega
  rw [hm, hd, ih (x / 64) hx']
  have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  ·rintro ⟨h0, htl⟩ l hl
   cases l with
   | zero => rw [Qay]; exact h0
   | succ l => rw [Qaz]; exact htl l (Nat.lt_of_succ_lt_succ hl)
  ·intro h; exact ⟨by simpa [Qay] using h 0 (Nat.zero_lt_succ L),
    fun l hl => by simpa [Qaz] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma Qc1 (K : ℕ) (lanes : List (ℕ × ℕ))
  (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
  QaM K lanes < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qag (QaM K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
 induction lanes with
 | nil => exact ⟨by simp [QaM], fun l hl => by simp at hl⟩
 | cons p rest ih =>
  have hp := hLb p (by simp)
  obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
  have hval : 32 + K - p.2 < 64 := by omega
  unfold QaM
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
  ·cases l with
   | zero => rw [Qay]; simp only [List.getD_cons_zero]; omega
   | succ l =>
    rw [Qaz]
    have hdiv : ((32 + K - p.2) + 64 * QaM K rest) / 64 = QaM K rest := by omega
    rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma QaT {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Qeq {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma QdM {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma Qes {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
  (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
  (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qdk {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma QdL {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma Qer {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u ||| x) ||| (v &&& y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma QeK {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u &&& x) ||| (v ||| y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma Qa5 {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
 have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def Qaw (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma QeI (M a b : ℕ) : bopM M a b = bopM M b a := by
 simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma Qax (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma QaH (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma Qby {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) hsub
 simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma Qa3 {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) h
 simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma Qb0 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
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
    rcases ha with ha0 | ha1 | ham
    ·simp [ha0] at h0
    ·left; rw [ha1, Nat.and_comm, Qax]; simpa [Nat.and_self] using hb
    ·rcases hb with hb0 | hb1 | hbm
     ·simp [hb0] at h0
     ·left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
   ·rw [QaH] at h0 h1 ⊢
    rcases ha with ha0 | ha1 | ham
    ·left; rw [ha0, Nat.zero_or]; exact hb
    ·rw [ha1, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])] at h1
     exact absurd rfl h1
    ·rcases hb with hb0 | hb1 | hbm
     ·left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
     ·rw [hb1, Qa3 (by rw [Nat.and_assoc, Nat.and_self])] at h1
      exact absurd rfl h1
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma QbZ {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
  (ha : Qaw M' av (a &&& M')) (hz : z ∈ uopM M a) :
  Qaw M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 rw [Qby hsub]
 rcases ha with ha0 | ha1 | ham
 ·left; right; left; simp [ha0]
 ·left; left; simp [ha1]
 ·by_cases h0 : M' ^^^ (a &&& M') = 0
  ·exact Or.inl (Or.inl h0)
  ·by_cases h1 : M' ^^^ (a &&& M') = M'
   ·exact Or.inl (Or.inr (Or.inl h1))
   ·exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def Qai (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma QaG (M' w : ℕ) : Qai M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
 unfold Qai; simp
theorem Qci {M M' target : ℕ} (hsub : M' &&& M = M')
  (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
  ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
   Qan (bopM M) (uopM M) target zs s →
   (∀ w ∈ s, Qaw M' av (w &&& M')) →
   ∃ m, m + (s.filter (fun w => Qai M' w = true)).card ≤ zs.length ∧
    QbF (bopM M') (uopM M') (target &&& M') m av := by
 intro zs; induction zs with
 | nil =>
  intro s av htr hinv
  change s = {target} at htr; subst htr
  have hnf : Qai M' target = false := by
   cases h : Qai M' target
   ·rfl
   ·rcases (QaG M' target).mp h with h0 | h1
    ·exact absurd h0 ht0
    ·exact absurd h1 ht1
  have hfc : ({target} : Finset ℕ).filter (fun w => Qai M' w = true) = ∅ := by
   ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
   rintro rfl; simp [hnf]
  refine ⟨0, by simp [hfc], ?_⟩
  rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
  ·exact absurd h0 ht0
  ·exact absurd h1 ht1
  ·exact hm
 | cons z zs ih =>
  intro s av htr hinv
  rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
  have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
  have hinv_rest : ∀ w ∈ rest, Qaw M' av (w &&& M') := fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ha_inv := hinv a ha_mem
   have hb_inv := hinv b hb_mem
   have hcard_s : (s.filter (fun w => Qai M' w = true)).card ≤
     (rest.filter (fun w => Qai M' w = true)).card +
     (if Qai M' a = true then 1 else 0) + (if Qai M' b = true then 1 else 0) := by
    rw [hs, Finset.filter_union]
    have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => Qai M' w = true))
     (rest.filter (fun w => Qai M' w = true))
    have hpair : (({a, b} : Finset ℕ).filter (fun w => Qai M' w = true)).card ≤
      (if Qai M' a = true then 1 else 0) + (if Qai M' b = true then 1 else 0) := by
     rw [Finset.filter_insert, Finset.filter_singleton]
     split_ifs
     ·exact le_trans (Finset.card_insert_le _ _) (by simp)
     ·simp
     ·simp
     ·simp
    omega
   have hcard_s' : ((insert z rest).filter (fun w => Qai M' w = true)).card =
     (rest.filter (fun w => Qai M' w = true)).card + (if Qai M' z = true then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
    ·simp
   have hboth_flat : Qai M' a = true → Qai M' b = true → Qai M' z = true := by
    intro hfa hfb
    rw [QaG] at hfa hfb ⊢
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    ·rw [Qax]
     rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
    ·rw [QaH]
     rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
   by_cases htriv : Qai M' a = true ∨ Qai M' b = true ∨ Qai M' z = true
   ·have hz_in : Qaw M' av (z &&& M') := by
     rcases htriv with hfa | hfb | hfz
     ·rcases (QaG M' a).mp hfa with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaH, h0, Nat.zero_or]; exact hb_inv
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
       ·rw [QaH, h1, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaG M' b).mp hfb with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h0]; left; simp
       ·rw [QaH, h0, Nat.or_zero]; exact ha_inv
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
       ·rw [QaH, h1, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (QaG M' z).mp hfz with h0 | h1
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
    have hinv' : ∀ w ∈ insert z rest, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
    refine ⟨m', ?_, hb'⟩
    simp only [List.length_cons]
    cases hfa : Qai M' a <;> cases hfb : Qai M' b
    ·simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
    ·simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
    ·simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
    ·have hfz := hboth_flat hfa hfb
     simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
   ·push Not at htriv
    obtain ⟨hfa, hfb, hfz⟩ := htriv
    have hfa' : Qai M' a = false := Bool.eq_false_iff.mpr hfa
    have hfb' : Qai M' b = false := Bool.eq_false_iff.mpr hfb
    have hfz' : Qai M' z = false := Bool.eq_false_iff.mpr hfz
    simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
    rcases Qb0 av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
    ·have hinv' : ∀ w ∈ insert z rest, Qaw M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
     obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
     exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
    ·have hinv' : ∀ w ∈ insert z rest, Qaw M' (insert (z &&& M') av) (w &&& M') := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      ·rcases hinv_rest w hw' with h0 | h1 | hm
       ·exact Or.inl h0
       ·exact Or.inr (Or.inl h1)
       ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
     exact ⟨m' + 1, by simp only [List.length_cons]; omega,
      Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
  ·have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ha_inv := hinv a ha_mem
   have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
   have hflat_eq : Qai M' z = Qai M' a := by
    rw [hzeq, Bool.eq_iff_iff, QaG, QaG, Qby hsub]
    constructor
    ·rintro (h0 | h1)
     ·right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
     ·left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
    ·rintro (h0 | h1)
     ·right; simp [h0]
     ·left; simp [h1]
   have hcard_s : (s.filter (fun w => Qai M' w = true)).card ≤
     (rest.filter (fun w => Qai M' w = true)).card + (if Qai M' a = true then 1 else 0) := by
    rw [hs, Finset.filter_union, Finset.filter_singleton]
    have hu := Finset.card_union_le (if Qai M' a = true then {a} else ∅)
     (rest.filter (fun w => Qai M' w = true))
    split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
   have hcard_s' : ((insert z rest).filter (fun w => Qai M' w = true)).card =
     (rest.filter (fun w => Qai M' w = true)).card + (if Qai M' a = true then 1 else 0) := by
    rw [Finset.filter_insert, hflat_eq]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
    ·simp
   by_cases hfa : Qai M' a = true
   ·have hz_in : Qaw M' av (z &&& M') := by
     rcases (QaG M' z).mp (hflat_eq ▸ hfa) with h0 | h1
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
    have hinv' : ∀ w ∈ insert z rest, Qaw M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
    exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
   ·rcases QbZ hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
    ·have hinv' : ∀ w ∈ insert z rest, Qaw M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
     obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
     exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
    ·have hinv' : ∀ w ∈ insert z rest, Qaw M' (insert (z &&& M') av) (w &&& M') := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      ·rcases hinv_rest w hw' with h0 | h1 | hm
       ·exact Or.inl h0
       ·exact Or.inr (Or.inl h1)
       ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
     exact ⟨m' + 1, by simp only [List.length_cons]; omega,
      Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
 | [] => 0
 | b :: l => b.toNat + 2 * enc l
theorem Qcw (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma QcR {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
  (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < l.length
 ·simp [h]
 ·simp [h]
lemma Qar (pairs : List (ℕ × ℕ)) (w r : ℕ) :
  (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
 rw [loOf, Qcw, QcR]
lemma Qas (pairs : List (ℕ × ℕ)) (w r : ℕ) :
  (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
 rw [hiOf, Qcw, QcR]
lemma QlJ (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qar, Qar, Qar]
 split_ifs <;> simp
lemma QmB (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qar, Qar, Qar]
 split_ifs <;> simp
lemma QlN (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, Qas, Qas, Qas]
 split_ifs <;> simp
lemma QmC (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, Qas, Qas, Qas]
 split_ifs <;> simp
lemma QlI {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
  loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qar, Qar]
 by_cases hr : r < pairs.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
lemma QlM {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
  hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qas, Qas]
 by_cases hr : r < pairs.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
def QaE (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
 (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
  (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
 | [], _ => []
 | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * 37) % h.length) 0
def QbU (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def QaN (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
 QbU (QaE M target cells) ++ QaE M target cells
lemma Qiq (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
 | [], s, h => by simp [hdL] at h
 | x :: l, s, h => by
  simp only [hdL, List.length_cons] at h ⊢
  cases hx : hdP x
  ·rw [hx] at h; have := Qiq r l (s + 1) h; omega
  ·rw [hx] at h
   rcases List.mem_cons.mp h with rfl | h
   ·omega
   ·have := Qiq r l (s + 1) h; omega
lemma Qip {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
 unfold ixH at h
 split_ifs at h with hl
 ·simp at h
 ·obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  by_cases hb : t * 37 % (hdL P 0).length < (hdL P 0).length
  ·rw [List.getD_eq_getElem _ _ hb]
   have := Qiq _ P 0 (List.getElem_mem hb); omega
  ·rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma QeB (P : List (ℕ × ℕ)) : (QbU P).length = if P.length ≤ 64 then 0 else 64 := by
 unfold QbU ixH; split_ifs <;> simp
lemma Qim {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ QbU P) : x ∈ P := by
 unfold QbU at h
 obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
 rw [List.getD_eq_getElem _ _ (Qip hr)]
 exact List.getElem_mem _
lemma Qcu (M target : ℕ) (cells : List ℕ) :
  ∀ pq ∈ QaE M target cells,
   M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
 intro pq hpq
 simp only [QaE, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
 exact ⟨hMp, htp, hMq, htq⟩
lemma Qea (M target : ℕ) (cells : List ℕ) :
  ∀ pq ∈ QaN M target cells,
   M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
 intro pq hpq
 rcases List.mem_append.mp hpq with h | h
 ·exact Qcu M target cells pq (Qim h)
 ·exact Qcu M target cells pq h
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
theorem QcJ (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem QaZ {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem QbC (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def QcZ (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def QdE (ls a s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem QiH (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : QcZ ls a b s = true := by
 unfold QcZ; simp only [brec]
 rcases h with rfl | h | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·subst h; simp [Nat.beq_eq]
 ·have hble : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
theorem Qfw (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : QdE ls a s = true := by
 unfold QdE; simp only [brec]
 rcases h with rfl | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·have hble : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def Qau (d : Bool) (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem Qb2 (d : Bool) : Qau d [] = 0 := rfl
theorem Qa1 (d : Bool) (w : W) (ws : List W) : Qau d (w :: ws) = (wsep d w) ||| Qau d ws := rfl
theorem Qda (d : Bool) (l1 l2 : List W) : Qau d (l1 ++ l2) = Qau d l1 ||| Qau d l2 := by
 induction l1 with
 | nil => simp [Qb2]
 | cons x xs ih => simp [Qa1, ih, Nat.or_assoc]
theorem QbD (d : Bool) (ws : List W) (r : ℕ) :
  (Qau d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
 induction ws with
 | nil => simp [Qb2]
 | cons w ws ih => simp [Qa1, ih]
def QbH (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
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
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def Qcq (m60 : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) (QbH m60 ws 0 0) true (Nat.beq (Qau false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
  ws
theorem QmA (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
  change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
  rw [brec, ih, List.map_cons, List.contains_cons]
  have hq : Nat.beq z x.tt = (z == x.tt) := rfl
  rw [hq]; cases z == x.tt <;> simp
def Qbf (cell z : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem QcQ {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
  Qbf cell z ws = true := by
 unfold Qbf; simp only [brec, QmA]
 have b0 : Nat.beq z 0 = false := by
  cases h : Nat.beq z 0
  ·rfl
  ·exact absurd (Nat.beq_eq.mp h) h0
 have b1 : Nat.beq z cell = false := by
  cases h : Nat.beq z cell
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
theorem QeP (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def Qcj (target : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem Qd7 (target : ℕ) (ws : List W) : Qcj target ws = (ws.map W.tt == [target]) := by
 cases ws with
 | nil => rfl
 | cons a t =>
  cases t with
  | nil => simp [Qcj]; rfl
  | cons _ _ => simp [Qcj]
def QbI (target ngoal : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool)
   (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _ => List.rec (motive := fun _ => Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _ => false) t2)
   t)
  ws
def Qcy (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem QdI (ws : List W) : lenW ws = ws.length := by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def Qck (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Qcq m60 c)) chkS)
  (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (Qau false c) m60))
  chkT
def QlX (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (a b : W) (sa sb : ℕ) (pre mid post : List W) (tt pz0 : ℕ) (z : W) (baseZ : ℕ) : Bool :=
  revK mid post fun m => revK pre m fun r =>
   orB
    (Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
      (Qck m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qck m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (Qck m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive := fun _ => Bool) false
       (Qck m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext))))
def QlY (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (Qau d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    QlX m60 guard d maxNext sz next a b sa sb pre mid post tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ baseZ)
def QlW (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (QlY m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (Qbf cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (QlW cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (QcZ ls a.tt b.tt tt)

def QdD (ls a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) true
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) (Nat.beq ls 0) true (Nat.beq a ls)) true (Nat.beq b ls))
  (Nat.ble (Nat.lor a b) ls)

def Qe8 (m60 guard maxNext sz : ℕ) (a b : W) (sa sb pz0 baseZ : ℕ) : Bool :=
 orB (Nat.beq (Nat.lor baseZ sa) m60) (orB (Nat.beq (Nat.lor baseZ sb) m60) (orB (Nat.beq baseZ m60)
  (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) guard) guard)
   (Nat.ble (Nat.succ sz) maxNext))))
theorem QdN {m60 guard : ℕ} {d : Bool} {maxNext sz : ℕ} {next : ℕ → ℕ → List W → Bool}
  {a b : W} {sa sb : ℕ} {pre mid post : List W} {tt pz0 : ℕ} {z : W} {baseZ : ℕ}
  (h : Qe8 m60 guard maxNext sz a b sa sb pz0 baseZ = false) :
  QlX m60 guard d maxNext sz next a b sa sb pre mid post tt pz0 z baseZ = false := by
 unfold Qe8 at h
 simp only [QbC, brec, Bool.or_eq_false_iff] at h
 obtain ⟨h1, h2, h3, h4⟩ := h
 unfold QlX
 simp only [QcJ, brec, QeP, QbC, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_or]
 cases h5 : Nat.ble (Nat.succ sz) maxNext
 ·rfl
 ·rw [h5] at h4; simp only [↓reduceIte] at h4; rw [h4]; rfl

def preA (m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (a b : W) (sa sb pmCut : ℕ) (post : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qe8 m60 guard maxNext sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b)))
    (Nat.lor (Nat.lor pmCut (Qau d post))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard))
  (QcZ ls a.tt b.tt (Nat.land a.tt b.tt))

def preO (m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (a b : W) (sa sb pmCut : ℕ) (post : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (Bool.rec (motive := fun _ => Bool) false
   (Qe8 m60 guard maxNext sz a b sa sb (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b)))
    (Nat.lor (Nat.lor pmCut (Qau d post))
     (Bool.rec (motive := fun _ => ℕ) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)) d)))
   (Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard))
  (QcZ ls a.tt b.tt (Nat.lor a.tt b.tt))
theorem Qfa {p g f k q : Bool} (h : (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false q g) p) = false)
  (hk : q = false → k = false) :
  (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false k f) g) p) = false := by
 cases p
 ·rfl
 ·cases g
  ·rfl
  ·cases f
   ·rfl
   ·exact hk h
theorem Qmc (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) :
  Bool.rec (motive := fun _ => Bool) false (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)
   (preA m60 guard d maxNext sz ls pz a b sa sb pmCut post) =
  bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false := by
 cases h : preA m60 guard d maxNext sz ls pz a b sa sb pmCut post
 ·unfold preA at h
  unfold bOne QlW QlY
  simp only [QcJ]
  exact (Qfa h fun hq => QdN hq).symm
 ·rfl
theorem Qmb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) :
  Bool.rec (motive := fun _ => Bool) false (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true)
   (preO m60 guard d maxNext sz ls pz a b sa sb pmCut post) =
  bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true := by
 cases h : preO m60 guard d maxNext sz ls pz a b sa sb pmCut post
 ·unfold preO at h
  unfold bOne QlW QlY
  simp only [QcJ]
  exact (Qfa h fun hq => QdN hq).symm
 ·rfl
def bIn2 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (b : W) (post : List W) (ih : List W → ℕ → Bool) (mid : List W) (pmCut : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut (wsep d b))) true
   (Bool.rec (motive := fun _ => Bool) false (bOne cell m60 guard d maxNext sz ls pz next ws a b sa (wsep d b) pmCut pre mid post true)
    (preO m60 guard d maxNext sz ls pz a b sa (wsep d b) pmCut post)))
  true
  (Bool.rec (motive := fun _ => Bool) false (bOne cell m60 guard d maxNext sz ls pz next ws a b sa (wsep d b) pmCut pre mid post false)
   (preA m60 guard d maxNext sz ls pz a b sa (wsep d b) pmCut post))
def QdO (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut (wsep d b)))
    (bIn2 cell m60 guard d maxNext sz ls pz next ws a sa pre b post ih mid pmCut) (QdD ls a.tt b.tt))
  rem mid pmCut
def Qfc (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (preCut : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a rest ih pre preCut =>
   st (wsep d a) fun sa =>
    Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
     (QdO cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def QmI (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (Qau d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (Qck m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Qck m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def QmH (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (QmI m60 guard d maxNext sz next a preCut pre post tt pz0)
    (Qbf cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
 st (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (QmH cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
   (QdE ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (preCut : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a post ih pre preCut =>
   Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
    (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def Qfr (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (Qcj target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (Qfc cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (Qfc cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (Qau false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def Qbu (step source packed n : ℕ) : Prop :=
 ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def QbS (s x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => QbS s x n ||| (x >>> (n*s))
def Qco (s x : ℕ) : ℕ → ℕ → ℕ
 | 0, n => QbS s x n
 | f+1, n =>
  if n ≤ 1 then QbS s x n else
  let h := n/2
  let a := Qco s x f h
  let b := a ||| (a >>> (h*s))
  if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def Qin (step n x : ℕ) : ℕ := Qco step x 5 n
def Qaf (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => Qaf d n ||| 2 ^ (n*d)
def QbA (rowStarts d x : ℕ) : ℕ := rowStarts &&& Qin 1 d x
def QbB (n d x : ℕ) : ℕ := (2^d-1) &&& Qin d n x
def Qav (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def Qbd (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b
def QaX (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b
def Qao : List W → ℕ × ℕ
 | [] => (0,0)
 | w :: rest =>
  let c := Qao rest
  (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def Qbc (dup : ℕ) (w : W) : ℕ × ℕ :=
 let u := w.s1 ^^^ (w.s1 &&& dup)
 let p := u &&& w.s0
 (p,u ^^^ p)
def QcY (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def QeS (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def Qa8 (dup : ℕ) : List W → ℕ × ℕ
 | [] => (0,0)
 | w::ws =>
  let x := Qbc dup w
  let tail := Qa8 dup ws
  if x.1 == 0 || x.2 == 0 then tail else QeS x tail
def Qbt (ws : List W) := Qa8 (Qao ws).2 ws
def QbG (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
 w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def Qc6 (n d rowStarts : ℕ) (ws : List W) : Bool :=
 let a := Qbt ws
 (QbA rowStarts d a.1 &&& QbA rowStarts d a.2 == 0) &&
 (QbB n d a.1 &&& QbB n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem Qcf {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def Qa9 (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def Qbl (dup : ℕ) (ws : List W) : ℕ × ℕ :=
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
def Qdo (d L H cm full : ℕ) (ws : List W) : Bool :=
 stP (Qa9 ws) fun _ dp => stT dp fun dup =>
  stP (Qbl dup ws) fun a1 a2 => stT (Nat.land a1 full) fun x => stT (Nat.land a2 full) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)
def QaD (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (Qaf d n) (Nat.pow 2 d)) 1
def Qal (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
 List.rec (motive := fun _ => List W) []
  (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def Qbr (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
      (Nat.ble B p)) ws
def Qcp (d L H cm full D : ℕ) (ws : List W) : Bool :=
 stP (Qa9 ws) fun _ dp => stT dp fun dup =>
  stP (Qbr (Nat.pow 2 D) dup ws) fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) full) fun x => stT (Nat.land (Nat.shiftRight a2 D) full) fun y =>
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
def vR2 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m g : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false
  (vR3 d L H cm RS ih vs A B C E a b (ndf full (Nat.lor m c1)) (ndf full (Nat.lor p c1)) (ndf full (Nat.lor g c2)))
  (Nat.beq (ndf full (Nat.lor g c1)) 0)
def vR1 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m : ℕ) : Bool :=
 vR2 d L H cm full RS ih vs A B C E a b c1 c2 p m (Nat.lor p m)
def vR0 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 : ℕ) : Bool :=
 vR1 d L H cm full RS ih vs A B C E a b c1 c2 (ndf a (Nat.lor B C)) (ndf b (Nat.lor A E))
def Qe2 (d L H cm full RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
 Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
  (fun _ ih vs A B C E => vAcc (vR0 d L H cm full RS ih vs A B C E) vs 0 0 0 0)
def Qft (fuel d L H cm full RS D : ℕ) (ws : List W) : Bool :=
 stP (Qa9 ws) fun u1 u2 =>
   vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => Qe2 d L H cm full RS fuel vs 0 0 0 0) ws []
def Qdn (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (Qbd cell target (List.range 36)).length fun n =>
     stT (QaX cell target (List.range 36)).length fun d =>
     stT (QaD n d) fun H => stT (Qal n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (Qaf d n) fun RS => Qft 4 d L H cm full RS D ws) (Nat.ble 1 d))
       (Qcp d L H cm full D ws))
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
def rEnd (d L H cm full RS : ℕ) (xs : List ℕ) (a b : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool) false (stT (ndf a b) fun U => hDis d L H cm RS U xs 0) (Nat.beq a full)
def gPos (D : ℕ) (w : W) : ℕ := Nat.shiftRight w.s0 D
def gAll (D : ℕ) (w : W) : ℕ := Nat.shiftRight w.s1 D
def gCol (D U : ℕ) (w : W) : ℕ := vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U
def Qe7 (d L H cm full RS D : ℕ) (ws : List W) : Bool := covK (gPos D) (rEnd d L H cm full RS) ws [] 0 0

def gNx (D V : ℕ) (g : W → ℕ) (w : W) : ℕ :=
 stT (g w) fun x => vCol (Nat.land x (Nat.shiftRight w.s0 D)) (Nat.land x (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V
def Qe6 (d L H cm full RS D : ℕ) (ws : List W) : Bool :=
 covK (gAll D) (fun _ a b => stT (ndf a b) fun U =>
  Bool.rec (motive := fun _ => Bool) false
   (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd d L H cm full RS) ws [] 0 0) ws [] 0 0)
   (covK (gCol D U) (rEnd d L H cm full RS) ws [] 0 0)) ws [] 0 0
def rrG (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (cell target : ℕ) (ws : List W) : Bool :=
 stT (Qbd cell target (List.range 36)).length fun n =>
 stT (QaX cell target (List.range 36)).length fun d =>
 stT (QaD n d) fun H => stT (Qal n d) fun full => stT (Nat.xor full H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qaf d n) fun RS =>
 Bool.rec (motive := fun _ => Bool) true (T d L H cm full RS D ws) (Nat.ble 1 d)

def Qdm (m60 cell target k : ℕ) (ws : List W) : Bool :=
 stT (lenW ws) fun l =>
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (Qdn cell target k ws)
   (Bool.rec (motive := fun _ => Bool) (rrG Qe6 cell target ws) true (Nat.beq (Qau false ws) m60))
   (Nat.beq k l))
  (rrG Qe7 cell target ws)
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
theorem Qiw (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (a b : ℕ), covL k ws a b =
  k (Nat.lor a (Qa9 ws).1) (Nat.lor b (Nat.lor (Qa9 ws).2 (Nat.land a (Qa9 ws).1)))
 | [], a, b => by
  show k a b = k (a ||| 0) (b ||| (0 ||| (a &&& 0)))
  simp
 | w :: ws, a, b => by
  have e : Qa9 (w :: ws) = (Nat.lor w.s1 (Qa9 ws).1, Nat.lor (Nat.land w.s1 (Qa9 ws).1) (Qa9 ws).2) := by
   have h : Qa9 (w :: ws) = stP (Qa9 ws) fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd) := rfl
   rw [h, Qcf, QaZ, QaZ]
  show covL k ws (Nat.lor a w.s1) (Nat.lor b (Nat.land a w.s1)) = _
  rw [Qiw k ws, e]
  congr 1 <;> apply Nat.eq_of_testBit_eq <;> intro i
  ·show ((a ||| w.s1) ||| (Qa9 ws).1).testBit i = (a ||| (w.s1 ||| (Qa9 ws).1)).testBit i
   rw [Nat.or_assoc]
  ·show ((b ||| (a &&& w.s1)) ||| ((Qa9 ws).2 ||| ((a ||| w.s1) &&& (Qa9 ws).1))).testBit i =
    (b ||| (((w.s1 &&& (Qa9 ws).1) ||| (Qa9 ws).2) ||| (a &&& (w.s1 ||| (Qa9 ws).1)))).testBit i
   simp only [Nat.testBit_lor, Nat.testBit_land]
   cases a.testBit i <;> cases b.testBit i <;> cases w.s1.testBit i <;> cases (Qa9 ws).1.testBit i <;>
    cases (Qa9 ws).2.testBit i <;> rfl
theorem Qel (B dup : ℕ) (k : ℕ → ℕ → Bool) : ∀ (ws : List W) (x y : ℕ), frcL B dup k ws x y =
  k (Nat.lor x (Qbr B dup ws).1) (Nat.lor y (Qbr B dup ws).2)
 | [], x, y => by
  show k x y = k (x ||| 0) (y ||| 0)
  simp
 | w :: ws, x, y => by
  have e : Qbr B dup (w :: ws) = Bool.rec (motive := fun _ => ℕ × ℕ) ((Qbr B dup ws).1, (Qbr B dup ws).2)
    (Bool.rec (motive := fun _ => ℕ × ℕ) ((Qbr B dup ws).1, (Qbr B dup ws).2)
     (Nat.lor (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0) (Qbr B dup ws).1,
      Nat.lor (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) (Qbr B dup ws).2)
     (Nat.ble B (Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0))))
    (Nat.ble B (Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0)) := by
   have h : Qbr B dup (w :: ws) = stP (Qbr B dup ws) fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u => stT (Nat.land u w.s0) fun p => stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q)) (Nat.ble B p) := rfl
   rw [h, Qcf]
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
  ·exact Qel B dup k ws x y
  ·cases Nat.ble B q
   ·exact Qel B dup k ws x y
   ·show frcL B dup k ws (Nat.lor x p) (Nat.lor y q) = k (Nat.lor x (Nat.lor p (Qbr B dup ws).1)) (Nat.lor y (Nat.lor q (Qbr B dup ws).2))
    rw [Qel B dup k ws]
    have o : ∀ a b c : ℕ, Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.or_assoc
    rw [o, o]
def Qej (d L H cm full D : ℕ) (ws : List W) : Bool :=
 covL (fun _ b => stT b fun dup => frcL (Nat.pow 2 D) dup (fun a1 a2 =>
  stT (Nat.land (Nat.shiftRight a1 D) full) fun x => stT (Nat.land (Nat.shiftRight a2 D) full) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)) ws 0 0) ws 0 0
theorem QeZ (d L H cm full D : ℕ) (ws : List W) : Qej d L H cm full D ws = Qcp d L H cm full D ws := by
 have z : ∀ x : ℕ, Nat.lor 0 x = x := Nat.zero_or
 have z2 : ∀ x : ℕ, Nat.lor x 0 = x := Nat.or_zero
 have z3 : ∀ x : ℕ, Nat.land 0 x = 0 := Nat.zero_and
 unfold Qej Qcp
 rw [Qiw, Qcf]
 simp only [QaZ, Qcf, Qel, z, z2, z3]

structure KC where
 d : ℕ
 L : ℕ
 H : ℕ
 cm : ℕ
 full : ℕ
 RS : ℕ
 D : ℕ
def Qm3 (cell target : ℕ) : KC :=
 stT (Qbd cell target (List.range 36)).length fun n =>
 stT (QaX cell target (List.range 36)).length fun d =>
 stT (QaD n d) fun H => stT (Qal n d) fun full => stT (Nat.xor full H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (Qaf d n) fun RS => ⟨d, L, H, cm, full, RS, D⟩
def Qeg (m60 cell target k : ℕ) (ws : List W) : Bool :=
 match Qm3 cell target with
 | ⟨d, L, H, cm, full, RS, D⟩ =>
  stT (lenW ws) fun l =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (Qft 4 d L H cm full RS D ws) (Nat.ble 1 d))
       (Qej d L H cm full D ws))
      (Nat.beq k (Nat.succ l)))
     (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true (Qe6 d L H cm full RS D ws) (Nat.ble 1 d)) true (Nat.beq (Qau false ws) m60))
     (Nat.beq k l))
    (Bool.rec (motive := fun _ => Bool) true (Qe7 d L H cm full RS D ws) (Nat.ble 1 d))
    (Nat.beq (Nat.succ k) l)
theorem QeW (m60 cell target k : ℕ) (ws : List W) : Qeg m60 cell target k ws = Qdm m60 cell target k ws := by
 unfold Qeg Qm3 Qdm Qdn rrG
 simp only [QaZ, QeZ]
def Qeh (m60 cell target k : ℕ) (ws : List W) : Bool := Qeg m60 cell target k ws
lemma Qio (c w : Bool) (h : !w = true) : !(c && w) = true := by
 cases c <;> simp_all
def Qct (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
  (fun _ _ ws => Qcj target ws)
  (fun k ih =>
   Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => QbI target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
      (fun _ _ ws => Qcy cell target ngoal ws)
      (fun k2 _ ls pz ws => Qeh m60 cell target (k2+3) ws && Qfr cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
      k1)
    k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def QbW (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
 if chkT then (if Nat.beq (Qau false c) m60 then [⟨ls, pz, c⟩] else [])
 else if chkS then (if Qcq m60 c then [⟨ls, pz, c⟩] else [])
 else [⟨ls, pz, c⟩]
theorem Qd9 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
  Qck m60 chkT chkS next ls pz c = (QbW m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
 unfold Qck QbW; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (Qau false c) m60 <;> cases Qcq m60 c <;> simp
def Qa0 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !QcZ ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !Qbf cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (Qau d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then QbW m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then QbW m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then QbW m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then QbW m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def Qbe (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  List W → List W → ℕ → List St
 | [], _, _ => []
 | b :: post, mid, pmCut =>
  let sb := wsep d b
  let r := rOfW pre mid post
  Qa0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  Qa0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  Qbe cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def Qa2 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: rest, pre, preCut =>
  let sa := wsep d a
  Qbe cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  Qa2 cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def Qb7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !QdE ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !Qbf cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (Qau d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then QbW m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then QbW m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def Qek (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: post, pre, preCut =>
  Qb7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
  Qek cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def QdZ (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
 let sz := lenW st0.ws
 let maxNext := Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (Qau false st0.ws) m60 then Qa2 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  Qa2 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  Qek cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma QcE {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
  (if c = true then l else []).any f = (c && l.any f) := by
 cases c <;> simp
theorem Qiz (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
  bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (Qa0 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold bOne QlW QlY QlX Qa0 rOfW
 simp only [QcJ, brec, QeP, QbC, Qd9]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·cases QcZ ls a.tt b.tt (Nat.land a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbf cell (Nat.land a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcE, hd, Bool.and_assoc]
 ·cases QcZ ls a.tt b.tt (Nat.lor a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Qbf cell (Nat.lor a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      QcE, hd, Bool.and_assoc]
theorem Qed {ls a b : ℕ} (h : QdD ls a b = false) :
  QcZ ls a b (Nat.land a b) = false ∧ QcZ ls a b (Nat.lor a b) = false := by
 unfold QdD at h
 simp only [brec] at h
 have hle : Nat.ble (Nat.lor a b) ls = true := by
  cases h0 : Nat.ble (Nat.lor a b) ls
  ·rw [h0] at h; exact Bool.noConfusion h
  ·rfl
 have hle2 : Nat.ble (Nat.land a b) ls = true :=
  Nat.ble_eq.mpr (le_trans (le_trans Nat.and_le_left Nat.left_le_or) (Nat.ble_eq.mp hle))
 rw [hle] at h
 cases h1 : Nat.beq b ls
 ·cases h2 : Nat.beq a ls
  ·rw [h1, h2] at h
   simp only [↓reduceIte, Bool.false_eq_true] at h
   unfold QcZ
   rw [hle, hle2, h1, h2, h]
   exact ⟨rfl, rfl⟩
  ·rw [h1, h2] at h; exact absurd h (by simp)
 ·rw [h1] at h; exact absurd h (by simp)
theorem QiA (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  ∀ rem mid pmCut,
   QdO cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (Qbe cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive := fun _ => Bool)
   (QdO cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut (wsep d b)))
   (bIn2 cell m60 guard d maxNext sz ls pz next ws a sa pre b post (QdO cell m60 guard d maxNext sz ls pz next ws a sa pre post) mid pmCut)
   (QdD ls a.tt b.tt) = _
  cases hp : QdD ls a.tt b.tt
  ·show QdO cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut (wsep d b)) = _
   rw [ih]
   obtain ⟨h1, h2⟩ := Qed hp
   have k1 : Qa0 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false = [] := by
    unfold Qa0; simp only [Bool.false_eq_true, ↓reduceIte, h1, Bool.not_false]
   have k2 : Qa0 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true = [] := by
    unfold Qa0; simp only [↓reduceIte, h2, Bool.not_false]
   simp only [Qbe, k1, k2, List.nil_append]
  show bIn2 cell m60 guard d maxNext sz ls pz next ws a sa pre b post (QdO cell m60 guard d maxNext sz ls pz next ws a sa pre post) mid pmCut = _
  unfold bIn2
  rw [Qmc, Qmb, brec, brec, ih, Qiz, Qiz]
  simp only [Qbe, List.any_append]
  cases (Qa0 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
  cases (Qa0 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qiy (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre preCut,
   Qfc cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (Qa2 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a rest ih =>
  intro pre preCut
  change st (wsep d a) (fun sa =>
   Bool.rec (motive := fun _ => Bool)
    (Qfc cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
    (QdO cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
  rw [QcJ, brec, ih, QiA]
  simp only [Qa2, List.any_append]
  cases (Qbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Ql8 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
  uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
   (Qb7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold uOne QmH QmI Qb7
 simp only [QcJ, brec, QeP, QbC, Qd9]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases QdE ls a.tt (Nat.xor cell a.tt)
 ·simp
 ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Qbf cell (Nat.xor cell a.tt) ws
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, QcE, hd, Bool.and_assoc]
theorem Ql9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre preCut,
   uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (Qek cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive := fun _ => Bool)
   (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
   (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
  rw [brec, ih, Ql8]
  simp only [Qek, List.any_append]
  cases (Qb7 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem Qe5 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
  Qfr cell target m60 guard nk next st0.ls st0.pz st0.ws =
   (Qcj target st0.ws || (QdZ cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
 unfold Qfr QdZ
 simp only [QcJ, QbC, brec, Qiy, Ql9]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 ·simp [List.any_append]
 ·cases Nat.beq (Qau false st0.ws) m60 <;> simp
theorem Qad (cell target ngoal m60 guard k : ℕ) (L : List St)
  (h1 : L.all (fun s => !Qcj target s.ws) = true)
  (h2 : (L.flatMap (QdZ cell m60 guard (k + 2))).all
   (fun s => !Qct cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
  L.all (fun s => !Qct cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
 rw [List.all_eq_true]; intro s hs
 change !(Qeh m60 cell target (k+3) s.ws && Qfr cell target m60 guard (k + 2) (Qct cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
 apply Qio
 rw [Qe5]
 have hng : Qcj target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
 rw [hng, Bool.false_or, Bool.not_eq_true']
 cases h : (QdZ cell m60 guard (k + 2) s).any (fun c => Qct cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
 ·rfl
 ·exfalso
  obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
  have hm : c ∈ L.flatMap (QdZ cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
  have := List.all_eq_true.mp h2 c hm
  simp [hnc] at this
def sumC (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def QbP (m60 guard binit k : ℕ) (l : List W) : Bool :=
 !l.isEmpty && Nat.ble l.length (k + 1) &&
 Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
 Nat.beq (Qau (!Nat.beq l.length (k + 1)) l) m60 &&
 (if Nat.beq l.length k then Qcq m60 l else true)
end FastEval
section Soundness
def QdK (x L : ℕ) (P : ℕ → Prop) : Prop :=
 x < 64 ^ L ∧ ∀ l < L, Qag x l ≤ 1 ∧ (Qag x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
 sub : w.tt &&& M = w.tt
 hlo : w.lo = loOf pairs w.tt
 hhi : w.hi = hiOf pairs w.tt
 hs1 : w.s1 = w.lo ^^^ w.hi
 hs0 : w.s0 = w.lo &&& w.s1
 ha : QdK w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
 hb : QdK w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
 hc : w.c = w.a ||| w.b
lemma QaP {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) :
  QdK w.c lanes.length (fun l => Qai (lanes.getD l (0, 0)).1 w.tt = true) := by
 refine ⟨hw.hc ▸ Qa5 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
 rw [hw.hc, QbL]
 have ⟨ha1, haP⟩ := hw.ha.2 l hl
 have ⟨hb1, hbP⟩ := hw.hb.2 l hl
 obtain ⟨h1, h2⟩ := Qeq ha1 hb1
 refine ⟨h1, fun he => (QaG _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 ·exact Or.inl (haP ha)
 ·exact Or.inr (hbP hb)
lemma QaB {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) (r : ℕ) :
  w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
 rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qar, Qas]
 split_ifs with hr
 ·cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 ·rfl
lemma Qbw {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) (r : ℕ) :
  (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, Qar, Qas]
 split_ifs with hr
 ·cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 ·rfl
lemma QaJ {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) (r : ℕ) :
  w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, Qar, Qas]
 split_ifs with hr
 ·cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 ·rfl
lemma QmF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
  let tt := a.tt &&& b.tt
  let lo := a.lo &&& b.lo
  let hi := a.hi &&& b.hi
  let s1 := lo ^^^ hi
  let s0 := lo &&& s1
  let xa := a.a ||| b.a
  let xb := a.b &&& b.b
  WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
 refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
 ·rw [Qax, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, QlJ]
 ·rw [ha.hhi, hb.hhi, QlN]
 ·refine ⟨Qa5 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
  rw [QbL]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := Qeq u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax]
  rcases h2 he with h | h
  ·rw [uP h, Nat.zero_and]
  ·rw [vP h, Nat.and_zero]
 ·refine ⟨QaT ha.hb.1, fun l hl => ?_⟩
  rw [Qa4]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := QdM u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [Qax, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma Qna {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
  let tt := a.tt ||| b.tt
  let lo := a.lo ||| b.lo
  let hi := a.hi ||| b.hi
  let s1 := lo ^^^ hi
  let s0 := lo &&& s1
  let xa := a.a &&& b.a
  let xb := a.b ||| b.b
  WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
 refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
 ·rw [QaH, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, QmB]
 ·rw [ha.hhi, hb.hhi, QmC]
 ·refine ⟨QaT ha.ha.1, fun l hl => ?_⟩
  rw [Qa4]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := QdM u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaH, uP (h2 he).1, vP (h2 he).2]; rfl
 ·refine ⟨Qa5 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
  rw [QbL]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := Qeq u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [QaH]
  rcases h2 he with h | h
  ·rw [uP h, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]
  ·rw [vP h, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]
lemma QmE {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
  (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
  (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
  (ha : WWF M pairs lanes a) :
  let m60 := 2 ^ pairs.length - 1
  let lo := m60 ^^^ a.lo
  let hi := m60 ^^^ a.hi
  WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·apply Nat.eq_of_testBit_eq; intro r
  have hsub := congrArg (fun n => n.testBit r) ha.sub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
  revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
 ·rw [ha.hlo, QlI (fun pq h => (hM_p pq h).1)]
 ·rw [ha.hhi, QlM (fun pq h => (hM_p pq h).2)]
 ·rw [ha.hs1]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_xor]
  cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 ·rw [ha.hs1, ha.hlo, ha.hhi]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Qar, Qas]
  by_cases hr : r < pairs.length
  ·simp only [hr, ↓reduceDIte, decide_true]
   cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
  ·simp [hr]
 ·refine ⟨ha.hb.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.hb.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [Qby (hL_sub _ hmem), hP he, Nat.xor_self]
 ·refine ⟨ha.ha.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.ha.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [Qby (hL_sub _ hmem), hP he, Nat.xor_zero]
 ·rw [ha.hc, Nat.or_comm]
lemma QcS {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
  ∀ l < lanes.length,
   let za := if isOr then a.a &&& b.a else a.a ||| b.a
   let zb := if isOr then a.b ||| b.b else a.b &&& b.b
   let zc := za ||| zb
   Qag (a.c &&& b.c) l ≤ Qag zc l := by
 intro l hl
 have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
 have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
 rw [ha.hc, hb.hc]
 cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, Qa4, QbL]
 ·exact Qdk h1 h2 h3 h4
 ·exact QdL h1 h2 h3 h4
lemma QlT (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qe3 (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
  (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 revert hd; simp only [Nat.testBit_xor, hp, hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma Qcs (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = true ∧ z.testBit q = false) :
  (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma QeJ (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = false ∧ z.testBit q = true) :
  (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qbi {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (h : Qan (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
  Qau true ws = 2 ^ pairs.length - 1 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbD, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < pairs.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have hpr := hp _ (List.getElem_mem hr)
  have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
  obtain ⟨t, ht, hd⟩ := Qcz (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
   hgd (QlT M pairs[r].1 pairs[r].2) (Qe3 M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s1.testBit r = true
  rw [QaJ (hwf w hw)]; simp [hr, hd]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep true w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
   change w.s1.testBit r = true at hwr
   rw [QaJ (hwf w hw)] at hwr; simp [hr] at hwr
lemma Qbj {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
  (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (h : Qan (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
  (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
  Qau false ws = 2 ^ pairs.length - 1 := by
 have hcard_le := QaA h
 rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
 have hzeq : zs.length = k := by omega
 apply Nat.eq_of_testBit_eq; intro r
 rw [QbD, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < pairs.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have hpr := hp _ (List.getElem_mem hr)
  have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
  obtain ⟨t, ht, hd⟩ := Qbp (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
   hgd (Qcs M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s0.testBit r = true
  rw [QaB (hwf w hw)]; simp [hr, hd.1, hd.2]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep false w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
   change w.s0.testBit r = true at hwr
   rw [QaB (hwf w hw)] at hwr; simp [hr] at hwr
theorem Qbs {M target : ℕ} {pairs : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
  ∀ (zs : List ℕ) (s : Finset ℕ), Qan (bopM M) (uopM M) target zs s → s.card = zs.length →
  ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
   ∀ r (hr : r < pairs.length),
    (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
    (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
 intro zs; induction zs with
 | nil => intro s h hc; change s = {target} at h; simp [h] at hc
 | cons z zs ih =>
  intro s htr hc
  rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
  have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
  have htcard := QaA htl; rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
   by_cases hreuse : a ∈ rest ∨ b ∈ rest
   ·have hrc : rest.card ≥ zs.length := by
     rw [hs'] at hc; simp only [List.length_cons] at hc
     rcases hreuse with ha' | hb'
     ·rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
      have := Finset.card_insert_le b rest; omega
     ·rw [Finset.insert_eq_of_mem hb'] at hc
      have := Finset.card_insert_le a rest; omega
    have ht_eq : (insert z rest).card = zs.length + 1 := by
     rw [Finset.card_insert_of_notMem hzr]; omega
    refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
    have hpr := hp _ (List.getElem_mem hr)
    obtain ⟨w, hw, hd⟩ := Qbp (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
     ⟨hpr.2.1, hpr.2.2.2⟩ (Qcs M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    ·rcases Qcs M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
     ·exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
     ·exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
    ·exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
   ·push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
    have hsc : s.card = rest.card + 2 := by
     rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
    have ht_eq : (insert z rest).card = zs.length := by
     rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
    obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
    have hsubR : R'.erase z ⊆ rest := fun u hu =>
     (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have hsubS : S'.erase z ⊆ rest := fun u hu =>
     (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    by_cases hzR : z ∈ R'
    ·have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
     have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
     refine ⟨insert a (insert b (R'.erase z)), S',
      hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
      hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
     ·rw [Finset.disjoint_left]; intro u hu huS
      rcases Finset.mem_insert.mp hu with rfl | hu1
      ·exact ha_nr (hSrest huS)
      ·rcases Finset.mem_insert.mp hu1 with rfl | hu2
       ·exact hb_nr (hSrest huS)
       ·exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
     ·rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
      ·by_cases hwz : w = z
       ·subst hwz
        rcases Qcs M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
        ·exact Or.inl ⟨a, by simp, h1⟩
        ·exact Or.inl ⟨b, by simp, h2⟩
       ·exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
      ·exact Or.inr ⟨w, hw, hwA⟩
    ·by_cases hzS : z ∈ S'
     ·have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
      refine ⟨R', insert a (insert b (S'.erase z)),
       hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
       hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
      ·rw [Finset.disjoint_right]; intro u hu huR
       rcases Finset.mem_insert.mp hu with rfl | hu1
       ·exact ha_nr (hRrest huR)
       ·rcases Finset.mem_insert.mp hu1 with rfl | hu2
        ·exact hb_nr (hRrest huR)
        ·exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
      ·rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
       ·exact Or.inl ⟨w, hw, hw0⟩
       ·by_cases hwz : w = z
        ·subst hwz
         rcases QeJ M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
         ·exact Or.inr ⟨a, by simp, h1⟩
         ·exact Or.inr ⟨b, by simp, h2⟩
        ·exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
     ·have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
      have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
      exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
  ·have hs' : s = insert a rest := by rw [hs]; ext x; simp
   have ha_nr : a ∉ rest := by
    intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
   have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
   have ht_eq : (insert z rest).card = zs.length + 1 := by
    rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
   have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
   refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
    Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
   have hpr := hp _ (List.getElem_mem hr)
   obtain ⟨w, hw, hd⟩ := Qbp (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
    ⟨hpr.2.1, hpr.2.2.2⟩ (Qcs M pairs[r].1 pairs[r].2) htl ht_eq
   rcases Finset.mem_insert.mp hw with rfl | hw'
   ·right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
    rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
    cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
   ·exact Or.inl ⟨w, hw', hd⟩
lemma Qcm {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
  (R S : Finset ℕ) (r0 sA : ℕ)
  (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
  (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
   (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
   (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
  (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (Qau true rest)) (2 ^ pairs.length - 1) = true := by
 rw [Nat.beq_eq, QaO, QaO]
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Nat.testBit_lor, QbD, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < pairs.length
 ·simp only [hr, decide_true, Bool.or_eq_true]
  rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
  ·exact Or.inl (Or.inl h1)
  ·exact Or.inl (Or.inr h2)
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaJ (hwf w hw)]; simp [hr, hu1, hu2]
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [QaJ (hwf w hw)]; simp [hr, hu1, hu2]
 ·simp only [hr, decide_false]
  have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
  have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
   cases hq : rest.any (fun w => (wsep true w).testBit r)
   ·rfl
   ·exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
    change w.s1.testBit r = true at hwr
    rw [QaJ (hwf w hw)] at hwr; simp [hr] at hwr
  simp [h1, h2, h3]
lemma QcF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
  ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
  ∀ (R S : Finset ℕ) (r0 sA : ℕ),
   R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
   (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
    (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
    (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
   (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
   QbH (2 ^ pairs.length - 1) ws r0 sA = true := by
 intro ws; induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
  have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
  rw [Nat.beq_eq, QaO]; apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  ·simp only [hr, decide_true, Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
   ·exact Or.inl h1
   ·exact Or.inr h2
   ·simp at hw
   ·simp at hw
  ·simp only [hr, decide_false]
   have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
 | cons w rest ih =>
  intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
  have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
  have hwf_w := hwf w (by simp)
  have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
  change (stT (Nat.land w.hi w.s1) (fun wA => stT (Qau true rest) (fun suf =>
   fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (orB
     (Bool.rec false (QbH (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
     (Bool.rec false (QbH (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
     (Bool.rec false (QbH (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (QbH (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
  simp only [QaZ, QcJ, brec]
  by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
  ·simp only [hdone, ↓reduceIte]
  ·simp only [hdone, Bool.false_eq_true, ↓reduceIte]
   have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
    intro A hA u hu
    have hu' := Finset.mem_erase.mp hu
    have hm := List.mem_toFinset.mp (hA hu'.2)
    exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
   have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < pairs.length := by omega
    rw [QaO, Nat.testBit_lor, QaB hwf_w]; simp [h1, h2, hlt]
   have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < pairs.length := by omega
    rw [QaO, Nat.testBit_lor, Qa6, Qbw hwf_w]; simp [h1, h2, hlt]
   have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
     (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
     (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
    intro hwS r hr
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; rw [QaO, Nat.testBit_lor, h1]; rfl
    ·right; left; exact h2
    ·by_cases huw : u = w.tt
     ·subst huw; left; rw [QaO, Nat.testBit_lor, QaB hwf_w]; simp [hr, hu1, hu2]
     ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    ·right; right; right; exact ⟨u, hu, hu1, hu2⟩
   have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
     (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
     (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
    intro hwR r hr
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; exact h1
    ·right; left; rw [QaO, Nat.testBit_lor, h2]; rfl
    ·right; right; left; exact ⟨u, hu, hu1, hu2⟩
    ·by_cases huw : u = w.tt
     ·subst huw; right; left; rw [QaO, Nat.testBit_lor, Qa6, Qbw hwf_w]; simp [hr, hu1, hu2]
     ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
   by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
   ·simp only [hr1, ↓reduceIte]
    have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
    have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
      (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
     intro r hr
     rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
     ·left; exact h1
     ·right; left; rw [QaO, Nat.testBit_lor, h2]; rfl
     ·by_cases huw : u = w.tt
      ·subst huw; left; rw [← heq_r, QaO, Nat.testBit_lor, QaB hwf_w]; simp [hr, hu1, hu2]
      ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     ·by_cases huw : u = w.tt
      ·subst huw; right; left; rw [QaO, Nat.testBit_lor, Qa6, Qbw hwf_w]; simp [hr, hu1, hu2]
      ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    have hsuf := Qcm rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
     (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
    simp only [hsuf, ↓reduceIte]
    exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
     (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
   ·simp only [hr1, Bool.false_eq_true, ↓reduceIte]
    by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
    ·simp only [hs1, ↓reduceIte]
     have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
     have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
       (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
       (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
      intro r hr
      rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
      ·left; rw [QaO, Nat.testBit_lor, h1]; rfl
      ·right; left; exact h2
      ·by_cases huw : u = w.tt
       ·subst huw; left; rw [QaO, Nat.testBit_lor, QaB hwf_w]; simp [hr, hu1, hu2]
       ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      ·by_cases huw : u = w.tt
       ·subst huw; right; left; rw [← heq_s, QaO, Nat.testBit_lor, Qa6, Qbw hwf_w]; simp [hr, hu1, hu2]
       ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     have hsuf := Qcm rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
     simp only [hsuf, ↓reduceIte]
     exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
    ·simp only [hs1, Bool.false_eq_true, ↓reduceIte, QbC, Bool.or_eq_true]
     by_cases hwS : w.tt ∈ S
     ·right
      have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
      have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
      have hsuf := Qcm rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
      simp only [hsuf, ↓reduceIte]
      exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
     ·left
      have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
      have hsuf := Qcm rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
      simp only [hsuf, ↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
       (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma Qce {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
  (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (h : Qan (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
  (hle : zs.length ≤ k) (hc : ws.length = k) :
  Qcq (2 ^ pairs.length - 1) ws = true := by
 unfold Qcq; rw [brec]
 by_cases h0 : Nat.beq (Qau false ws) (2 ^ pairs.length - 1) = true
 ·simp only [h0, ↓reduceIte]
 ·simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have hcard_le := QaA h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  by_cases htight : zs.length + 1 = k
  ·exfalso
   have hcut0 := Qbj hp hnd hwf h (Nat.le_refl _) (by omega)
   simp [hcut0] at h0
  ·have hzeq : zs.length = k := by omega
   obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
    Qbs hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
   exact QcF ws hnd hwf R S 0 0 hR hS hdisj
    (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma Qcb {M target : ℕ} {zs : List ℕ} {ws : List W}
  (hnd : (ws.map W.tt).Nodup)
  (h : Qan (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
  QbI target (M ^^^ target) ws = true := by
 cases zs with
 | nil =>
  obtain ⟨a, rfl, ha⟩ := Qba hnd h
  simp [QbI, QbC, ha]
 | cons z zs =>
  have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
  subst hz0
  rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
  change insert z rest = {target} at htl
  have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
  have hr0 : rest = ∅ := by
   have hc := congrArg Finset.card htl
   rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst hr0
  have hzg : z = target := Finset.singleton_injective (by simpa using htl)
  subst hzg
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
   have hlen : ws.length = 2 := by
    rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
   match ws, hlen, hs' with
   | [x, y], _, hs' =>
    have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
    have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
     have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
     have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
     simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
     have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
     rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
      first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    ·rcases hz.1 with he | he <;> simp [QbI, QbC, h1, h2, ← he]
    ·rcases hz.1 with he | he
     ·simp only [QbI, QbC, Bool.or_eq_true, Nat.beq_eq, Qa6]; left; rw [h1, h2, Nat.and_comm, ← he]
     ·simp only [QbI, QbC, Bool.or_eq_true, Nat.beq_eq, QaO]; right; rw [h1, h2, Nat.or_comm, ← he]
  ·have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
   obtain ⟨x, rfl, hx⟩ := Qba hnd hs'
   simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
   have hae : a = M ^^^ z := by
    have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
   simp [QbI, QbC, hx, hae]
lemma Qdf {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : Qan (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    Qcy M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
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
  · have hr1 := Qcb hnd h h1
    cases ws with
    | nil => simp [QbI] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [Qcy, QbI] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [QbI, QbC, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [Qcy, QcJ, QbC, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [QbI] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := QaA h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [Qcy, QbC, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [Qcy, QcJ, QbC, Bool.or_eq_true, Nat.beq_eq, Qa6, QaO, Qd4]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [Qcy, QcJ, QbC, Bool.or_eq_true, Nat.beq_eq, Qa6, QaO]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def Qam (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => Qag w.c l).sum
lemma QcI {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  {l : ℕ} (hl : l < lanes.length) :
  Qam ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => Qai (lanes.getD l (0, 0)).1 t = true)).card := by
 induction ws with
 | nil => simp [Qam]
 | cons w rest ih =>
  have hnd' := List.nodup_cons.mp hnd
  have hwf_w := hwf w (by simp)
  have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
  have iht := ih hnd'.2 hwf_r
  have ⟨hc1, hcP⟩ := (QaP hwf_w).2 l hl
  simp only [Qam, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
  have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => Qai (lanes.getD l (0, 0)).1 t = true) :=
   fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf : Qai (lanes.getD l (0, 0)).1 w.tt = true
  ·simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold Qam at iht; omega
  ·have hc0 : Qag w.c l = 0 := by
    by_contra hne; exact hf (hcP (by omega))
   simp only [hf, hc0, Nat.zero_add]; exact iht
def QbM (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
 pz < 64 ^ lanes.length ∧
 ∀ l < lanes.length,
  let M_l := (lanes.getD l (0, 0)).1
  let lb_l := (lanes.getD l (0, 0)).2
  Qag pz l ≤ 62 ∧
  ∃ u : ℕ, ∃ av : Finset ℕ,
   QaV (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
   (∀ w ∈ ws, Qaw M_l av (w.tt &&& M_l)) ∧
   Qag pz l + lb_l + Qam ws l = 32 + u + k
lemma QbE {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbF (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
  {k pz : ℕ} {zs : List ℕ} {ws : List W}
  (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (hinv : QbM avM_fn lanes k pz ws)
  (htr : Qan (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
  pz &&& Qap lanes.length = Qap lanes.length := by
 rw [QaQ lanes.length pz hinv.1]
 intro l hl
 have hmem : lanes.getD l (0, 0) ∈ lanes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
 obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
 obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
 have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, Qaw (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
  intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
 obtain ⟨m, hm_le, hb_m⟩ := Qci hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
 have hb_all := QcK hr_av hb_m
 have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
  by_contra hlt
  exact hno (Qc8 hb_all (by omega))
 have hfc := QcI hnd hwf hl
 omega
lemma QcO {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ Qa0 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (Qau d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ Qa0 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (Qau d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ Qbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, Qbe, List.mem_append, List.reverse_nil, Qb2, QaO, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, Qbe, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, Qa1, QaO, Nat.or_assoc] using hc
lemma QcN {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ Qa0 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ Qa0 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (Qau d l0)) (Qau d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ Qa2 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, Qa2, List.mem_append, List.reverse_nil, Qb2, QaO, Nat.or_zero] at hc ⊢
    left; exact QcO l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, Qa2, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, Qa1, QaO, Nat.or_assoc] using hc
lemma Qee {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
  ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
   c ∈ Qb7 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (Qau d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
   c ∈ Qek cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
 intro l0; induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append, Qek, List.mem_append, List.reverse_nil, Qb2, QaO, Nat.or_zero] at hc ⊢
  left; exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append, Qek, List.mem_append]; right
  apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
  simpa [List.reverse_cons, List.append_assoc, Qa1, QaO, Nat.or_assoc] using hc
lemma QcH {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : Qam l1 l = Qam l2 l :=
 (hp.map _).sum_eq
lemma QcC {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
  (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
  (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
  (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
  (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
  (hperm : ws.Perm (a :: b :: r))
  (hinv : QbM avM_fn lanes (k + 1) pz ws)
  (hge32 : ∀ l < lanes.length, 32 ≤ Qag pz l)
  (keepA keepB : Bool) :
  let pz0 := (pz + (a.c &&& b.c)) - nw.c
  let pz' := match keepA, keepB with
   | false, false => pz0
   | true, false => pz0 - a.c
   | false, true => pz0 - b.c
   | true, true => (pz0 - a.c) - b.c
  let cws := match keepA, keepB with
   | false, false => nw :: r
   | true, false => nw :: a :: r
   | false, true => nw :: b :: r
   | true, true => nw :: a :: b :: r
  QbM avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qag pz0 l ≤ 62 ∧
   Qag pz0 l + Qag nw.c l = Qag pz l + Qag (a.c &&& b.c) l) := by
 have hac_bl := QaP hwf_a
 have hbc_bl := QaP hwf_b
 have habc_lt : a.c &&& b.c < 64 ^ lanes.length := QaT hac_bl.1
 have hzc_lt : nw.c < 64 ^ lanes.length := by
  rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  ·exact Qa5 (Qa5 hwf_a.ha.1 hwf_b.ha.1) (QaT hwf_a.hb.1)
  ·exact Qa5 (QaT hwf_a.ha.1) (Qa5 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1 : ∀ l < lanes.length, Qag nw.c l ≤ 1 := by
  intro l hl; rw [hnw_c]
  have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
  have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, Qa4, QbL]
  ·exact Qer h1 h2 h3 h4
  ·exact QeK h1 h2 h3 h4
 have habc_le1 : ∀ l < lanes.length, Qag (a.c &&& b.c) l ≤ 1 := by
  intro l hl; rw [Qa4]
  have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
  exact (QdM h1 h2).1
 have hadd := QbR lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
  have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
 have hsub0 := Qak lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
  rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
 have hcl := QcS hwf_a hwf_b isOr
 have hpz0_props : ∀ l < lanes.length, Qag ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
   31 ≤ Qag ((pz + (a.c &&& b.c)) - nw.c) l ∧
   Qag ((pz + (a.c &&& b.c)) - nw.c) l + Qag nw.c l = Qag pz l + Qag (a.c &&& b.c) l := by
  intro l hl
  rw [hsub0.2 l hl, hadd.2 l hl]
  have h62 := (hinv.2 l hl).1
  have h32 := hge32 l hl
  have hcz := hzc_le1 l hl
  have hle_cz : Qag (a.c &&& b.c) l ≤ Qag nw.c l := by rw [hnw_c]; exact hcl l hl
  omega
 have hstep_lane : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaV (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: b :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qag ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + Qam (nw :: r) l = 32 + u' + k := by
  intro l hl
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
  have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
  have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws : Qam ws l = Qag a.c l + Qag b.c l + Qam r l := by
   rw [QcH hperm l]; simp only [Qam, List.map_cons, List.sum_cons]; omega
  have hsum_nwr : Qam (nw :: r) l = Qag nw.c l + Qam r l := by
   simp only [Qam, List.map_cons, List.sum_cons]
  have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
  have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
  by_cases hboth0 : Qag a.c l = 0 ∧ Qag b.c l = 0
  ·rcases Qb0 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
   ·refine ⟨u + 1, av, Qb1 hr_av, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact hz_in
     ·rw [hwa]; exact hav_ws a ha_in
     ·rw [hwb]; exact hav_ws b hb_in
     ·exact hav_ws w (hr_in w hrw)
    ·have hab0 : Qag (a.c &&& b.c) l = 0 := by rw [Qa4, hboth0.1, hboth0.2]; rfl
     omega
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qca hr_av ha' hb' hab' hz', ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     ·rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
      ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     ·rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
      ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
     ·rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
      ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    ·have hab0 : Qag (a.c &&& b.c) l = 0 := by rw [Qa4, hboth0.1, hboth0.2]; rfl
     omega
  ·have hone : Qag a.c l = 1 ∨ Qag b.c l = 1 := by omega
   have hz_in : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rcases hone with hca | hcb
    ·rcases (QaG _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaH, h0, Nat.zero_or]; exact hav_ws b hb_in
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
      ·rw [QaH, h1, Nat.or_comm, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
    ·rcases (QaG _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h0]; left; simp
      ·rw [QaH, h0, Nat.or_zero]; exact hav_ws a ha_in
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [Qax, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
      ·rw [QaH, h1, Qa3 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
   refine ⟨u, av, hr_av, ?_, ?_⟩
   ·intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hwb | hrw
    ·exact hz_in
    ·rw [hwa]; exact hav_ws a ha_in
    ·rw [hwb]; exact hav_ws b hb_in
    ·exact hav_ws w (hr_in w hrw)
   ·have hrel := (Qes hca1 hcb1).2 hone
    rw [Qa4] at hpz0_eq
    omega
 refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 ·refine ⟨hsub0.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
 ·have hsb := Qak lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
   (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
  refine ⟨hsb.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
  rw [hsb.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have hsc : Qam (nw :: b :: r) l = Qag b.c l + Qam (nw :: r) l := by
   simp only [Qam, List.map_cons, List.sum_cons]; omega
  dsimp only at heq' ⊢; rw [hsc]; omega
 ·have hsa := Qak lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
   (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
  refine ⟨hsa.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
  rw [hsa.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have hsc : Qam (nw :: a :: r) l = Qag a.c l + Qam (nw :: r) l := by
   simp only [Qam, List.map_cons, List.sum_cons]; omega
  dsimp only at heq' ⊢; rw [hsc]; omega
 ·have hsa := Qak lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
   (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
  have hsab := Qak lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
   (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
  refine ⟨hsab.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
  have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
  rw [hsab.2 l hl, hsa.2 l hl]
  refine ⟨by omega, u', av', hr', hav', ?_⟩
  have hsc : Qam (nw :: a :: b :: r) l = Qag a.c l + Qag b.c l + Qam (nw :: r) l := by
   simp only [Qam, List.map_cons, List.sum_cons]; omega
  dsimp only at heq' ⊢; rw [hsc]; omega
lemma QcP {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
  {k pz : ℕ} {ws r : List W} {a nw : W}
  (hwf_a : WWF M pairs lanes a)
  (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
  (hz_uop : nw.tt ∈ uopM M a.tt)
  (hperm : ws.Perm (a :: r))
  (hinv : QbM avM_fn lanes (k + 1) pz ws)
  (hge32 : ∀ l < lanes.length, 32 ≤ Qag pz l)
  (keepA : Bool) :
  let pz0 := pz - a.c
  let pz' := if keepA then pz0 - a.c else pz0
  let cws := if keepA then nw :: a :: r else nw :: r
  QbM avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, Qag pz0 l ≤ 62 ∧ Qag pz0 l = Qag pz l - Qag a.c l) := by
 have hac_bl := QaP hwf_a
 have hsub0 := Qak lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
  have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
 have hstep_lane : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    QaV (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: r), Qaw M_l av' (w.tt &&& M_l)) ∧
    Qag (pz - a.c) l + lb_l + Qam (nw :: r) l = 32 + u' + k := by
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
  have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws : Qam ws l = Qag a.c l + Qam r l := by
   rw [QcH hperm l]; simp only [Qam, List.map_cons, List.sum_cons]
  have hsum_nwr : Qam (nw :: r) l = Qag a.c l + Qam r l := by
   simp only [Qam, List.map_cons, List.sum_cons, hnw_c]
  have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0 : Qag a.c l = 0
  ·rcases QbZ (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
   ·refine ⟨u + 1, av, Qb1 hr_av, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact hz_in
    ·rw [hwa]; exact hav_ws a ha_in
    ·exact hav_ws w (hr_in w hrw)
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, Qb9 hr_av ha' hz', ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    ·rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  ·have hca1' : Qag a.c l = 1 := by omega
   have hz_in : Qaw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rw [hnw_tt, Qby (hL_sub _ hmem)]
    rcases (QaG _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
    ·right; left; rw [h0, Nat.xor_zero]
    ·left; rw [h1, Nat.xor_self]
   refine ⟨u, av, hr_av, ?_, by omega⟩
   intro w hw; simp only [List.mem_cons] at hw
   rcases hw with rfl | hwa | hrw
   ·exact hz_in
   ·rw [hwa]; exact hav_ws a ha_in
   ·exact hav_ws w (hr_in w hrw)
 refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·refine ⟨hsub0.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
   fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
 ·have hsa := Qak lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
   (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  refine ⟨hsa.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
  rw [hsa.2 l hl, hsub0.2 l hl]
  refine ⟨by omega, u', av', hr', hav', ?_⟩
  have hsc : Qam (nw :: a :: r) l = Qag a.c l + Qam (nw :: r) l := by
   simp only [Qam, List.map_cons, List.sum_cons]; omega
  rw [hsub0.2 l hl] at heq'
  omega
lemma Qff {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ QbF (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : QbM avM_fn lanes (k + 3) pz ws)
    (hpor : QbV (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ QdZ M (2 ^ pairs.length - 1) (Qap lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        QbM avM_fn lanes (k + 2) c.pz c.ws ∧
        QbV (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := QaF hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := Qba hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := QaF htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := QaA htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ Qag pz l :=
      (QaQ lanes.length pz hinv.1).mp (QbE hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := Qap lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ QbW m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold QbW; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := Qce hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := Qbj hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → Qau d cws = m60) →
          ∃ c ∈ Qa2 M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              QbM avM_fn lanes (k + 2) c.pz c.ws ∧
              QbV (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : Qbf M z ws = true :=
          QcQ hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : QcZ ls a.tt b.tt z = true := QiH ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact QmF hwf_a hwf_b
          · subst hz_eq; exact Qna hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := QcC (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : QbM avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := QbE hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [QaQ lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (QaQ lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : Qag cpz l ≤ Qag pz0 l := by
            rw [hcpz_eq]
            have hac_bl := QaP hwf_a; have hbc_bl := QaP hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ Qag pz0 j := by
              intro j hj
              have hq : Qag pz0 j + Qag nw.c j = Qag pz j + Qag (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (QaP hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(Qak lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(Qak lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := Qak lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := Qak lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : Qau d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d post) = Qau d r := by
          simp [r, Qda, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ Qa0 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) r post isOr := by
          unfold Qa0
          have hpor' : QcZ ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [Qa6, QaO, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, Qa6, QaO, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : Qbf M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [Qa6, QaO, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d post)) (if d then zs1 else zs0) =
              wsep d nw ||| Qau d r := by
            rw [hbase_cut, QaO, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Qau d l0)) (Qau d l1)) (Qau d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| Qau d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, Qa6, QaO, Qd4] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| Qau d r) m60 = true := by simpa [Nat.beq_eq, Qa1] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, QaO, ← hcut, Qa1, Qa1]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qau d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| Qau d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, QaO, ← hcut, Qa1, Qa1]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (Qau d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ Qa2 M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ Qa2 M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply QcN l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold QdZ; simp only [QdI]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → Qau false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact Qbj hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := Qeu hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (QeI M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := Qbj hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := Qeu hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => Qbi hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (QeI M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => Qbi hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : Qbf M z ws = true :=
        QcQ hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : QdE ls a.tt z = true := Qfw ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact QmE (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := QcP (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := QbE hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [QaQ lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (QaQ lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := QaP hwf_a
          have hsa := Qak lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : Qau true cws = m60 := Qbi hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true post) = Qau true r := by
        simp [r, Qda]
      have hun : ⟨z, cpz, cws⟩ ∈ Qb7 M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (Qau true l0)) r post := by
        unfold Qb7
        have hpor' : QdE ls a.tt (Nat.xor M a.tt) = true := by simpa [Qd4, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : Qbf M (Nat.xor M a.tt) ws = true := by simpa [Qd4, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (Qau true l0)) (Qau true post)) a.s1 = wsep true nw ||| Qau true r := by
          rw [hbase_cut, QaO, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| Qau true r) m60 = true := by simpa [Nat.beq_eq, Qa1] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ Qek M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ Qek M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply Qee l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold QdZ; simp only [QdI]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem Qfk (step source : ℕ) : Qbu step source 0 0 := by
 intro r
 simp
theorem QeD (step source : ℕ) : Qbu step source source 1 := by
 intro r
 simp
theorem QcD {step src a b n m : ℕ}
  (ha : Qbu step src a n) (hb : Qbu step src b m) :
  Qbu step src (a ||| (b >>> (n * step))) (n + m) := by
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
theorem Qb3 (s x n : ℕ) : Qbu s x (QbS s x n) n := by
 induction n with
 | zero => exact Qfk _ _
 | succ n ih => exact QcD ih (QeD _ _)
theorem QdJ (s x f n : ℕ) : Qbu s x (Qco s x f n) n := by
 induction f generalizing n with
 | zero => exact Qb3 _ _ _
 | succ f ih =>
  simp only [Qco]
  split
  ·exact Qb3 _ _ _
  ·have h := QcD (ih (n/2)) (ih (n/2))
   split
   ·rename_i hn
    have hn' : n/2+n/2 = n := by omega
    rwa [hn'] at h
   ·rename_i hn
    have hn' : n/2+n/2+1 = n := by omega
    have hh := QcD h (QeD s x)
    rwa [hn'] at hh
theorem Qbv (step n x r : ℕ) :
  (Qin step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
 QdJ step x 5 n r
theorem Qbq (d n r : ℕ) :
  (Qaf d n).testBit r = true ↔ ∃ i < n, r=i*d := by
 induction n with
 | zero => simp [Qaf]
 | succ n ih =>
  rw [Qaf, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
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
theorem QdX {n d x y : ℕ}
  (h : QbA (Qaf d n) d x &&& QbA (Qaf d n) d y ≠ 0) :
  ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbA, Nat.testBit_land, Bool.and_eq_true, Qbq, Qbv, Nat.mul_one] at hr
 obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
 subst r
 exact ⟨i,hi,hx,hy⟩
theorem QdY {n d x y : ℕ}
  (h : QbB n d x &&& QbB n d y ≠ 0) :
  ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [QbB, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Qbv] at hr
 obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
 exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem QaI (ps ns : List ℕ) : (Qav ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [Qav]
  | cons p ps ih => change (ns.map _ ++ Qav ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Qcd {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  i * ns.length + j < (Qav ps ns).length := by
 rw [QaI]
 calc
  _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
  _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem Qb6 {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  (Qav ps ns)[i * ns.length + j]'(Qcd hi hj) = (ps[i],ns[j]) := by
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
structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
 word : ℕ
 color : ℕ → Option Bool
 mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
 covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
  ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QeN (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
 ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j
theorem Qdz {ps s sg} (h : QeN ps s sg) : Nonempty (Q2Fact ps s) := by
 refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
 ·intro i j hh; simp [QDir] at hh
 ·intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem Qdx {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
 obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem Qdl {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
  QDir d a i j ∨ QDir d b i j := by
 cases d
 ·exact QeJ M i j a b z hz h
 ·exact Qcs M i j a b z hz h
theorem Qma {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
  (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
  Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let color := fun w => if w = a ∨ w = b then old.color z else old.color w
 have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
   (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases Qdl hz hd with ha | hb
   ·exact ⟨a,by simp,by simp [color,hc],ha⟩
   ·exact ⟨b,by simp,by simp [color,hc],hb⟩
  ·have hna : w ≠ a := fun e => na (e ▸ hw)
   have hnb : w ≠ b := fun e => nb (e ▸ hw)
   exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
 refine ⟨⟨old.word,color,?_,?_⟩⟩
 ·intro i j hq
  obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
  exact move hw hc hd
 ·intro i j hij; rcases old.covers i j hij with hq | ⟨w,hw,d,hc,hd⟩
  ·exact Or.inl hq
  ·obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩
theorem QiG {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
  (hz : z ∈ uopM M a) (old : QeN ps (insert z r) sg) :
  Nonempty (Q2Fact ps (insert a r)) := by
 let c := fun v => if v = a then none else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·exact Or.inl (Qe3 M i j (hm _ hij).1 (hm _ hij).2 a v hz (Qdx hd))
 ·by_cases eq : v = a
  ·exact Or.inl (eq ▸ Qdx hd)
  ·exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem Qdy {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
  (old : QeN ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·rcases Qdl hz hd with ha | hb'
  ·exact Or.inl (Qdx ha)
  ·exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
 ·by_cases ea : v = a
  ·exact Or.inl (ea ▸ Qdx hd)
  ·refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
   by_cases eb : v = b
   ·subst v; simp [c,Ne.symm hab,hb hv]
   ·simp [c,ea,eb]
theorem Qc9 {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
  (h : Qan (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
  QeN ps s (fun _ => true) := by
 intro i j him
 exact Qbp (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => Qdl hz h) h hc
theorem Qbz {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  (h : Qan (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QeN ps s sg := by
 have card := QaA h
 by_cases eq : s.card = zs.length+1
 ·exact ⟨_,Qc9 (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
 ·obtain ⟨R,S,hR,hS,hd,hc'⟩ := Qbs hp zs s h (by omega)
  refine ⟨fun w => decide (w ∈ R),?_⟩
  intro i j hm
  obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
  rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
  ·exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
  ·have nr := Finset.disjoint_right.mp hd hw
   exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩
theorem QeT {M target : ℕ} {ps : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {zs : List ℕ} {s : Finset ℕ}
  (h : Qan (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
  Nonempty (Q2Fact ps s) := by
 induction zs generalizing s with
 | nil =>
  obtain ⟨sg,hs⟩ := Qbz hp h (by simp); exact Qdz hs
 | cons z zs ih =>
  by_cases small : (z::zs).length ≤ s.card
  ·obtain ⟨sg,hs⟩ := Qbz hp h small; exact Qdz hs
  have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
  rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
  have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
  have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  ·have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
   rw [hset] at exactCard ⊢
   by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
   ·have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
    exact Qdy hab hz (fun _ => rfl) (Qc9 (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
    obtain ⟨sg,hsg⟩ := Qbz hp ht (by omega)
    exact Qdy hab hz (fun h => (hb h).elim) hsg
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
    obtain ⟨sg,hsg⟩ := Qbz hp ht (by omega)
    have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
    rw [Finset.insert_comm a b]
    exact Qdy (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
   ·have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
    obtain ⟨ft⟩ := ih ht (by omega)
    exact Qma ha hb hz ft
  ·have hset : s = insert a r := by rw [hs]; ext; simp
   rw [hset] at exactCard ⊢
   have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
   obtain ⟨sg,hsg⟩ := Qbz hp ht (by omega)
   exact QiG (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg
def QiC (s : Finset ℕ) (w i j : ℕ) : Prop :=
 ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem QeQ {ps s w i j} (q : Q2Fact ps s) (hu : QiC s w i j)
  (diff : q.word.testBit i ≠ q.word.testBit j) :
  q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
 cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
  have eq := hu v hv (by simp [v0,v1])
  subst w; exact ⟨vc,v0.symm,v1.symm⟩
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
  have eq := hu v hv (by simp [v1,v0])
  subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem Qdw {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QiC s w i j) :
  (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
  (∃ d, q.color w = some d ∧ QDir d w i j) := by
 rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
 ·exact Or.inl (QeQ q hu hd)
 ·have eq := hu v hv (Qdx vd)
  subst w; exact Or.inr ⟨d,vc,vd⟩
theorem QdQ {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
  (hu : QiC s w i j) (hu' : QiC s w i' j') (opp : w.testBit i ≠ w.testBit i') :
  q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
 rcases Qdw q hp hu with hh | ⟨d,hd,hi,_⟩
 ·exact hh.2
 ·rcases Qdw q hp' hu' with hh | ⟨d',hd',hi',_⟩
  ·simp [hd] at hh
  ·have he : d = d' := Option.some.inj (hd.symm.trans hd')
   exact (opp (hi.trans (he.trans hi'.symm))).elim
theorem Qd5 {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
  (Qao ws).1.testBit r = true := by
 induction ws with
 | nil => simp at hm
 | cons a t ih =>
  rw [Qao, Nat.testBit_lor, Bool.or_eq_true]
  rcases List.mem_cons.mp hm with he | ht
  ·subst w; exact Or.inl hw
  ·exact Or.inr (ih ht)
theorem QcL {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
  (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (Qao ws).2.testBit r = true := by
 induction ws with
 | nil => simp at ha
 | cons w t ih =>
  rw [Qao, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
  rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
  ·exact False.elim (hne (e1.trans e2.symm))
  ·subst a; exact Or.inl ⟨h1,Qd5 t2 h2⟩
  ·subst b; exact Or.inl ⟨h2,Qd5 t1 h1⟩
  ·exact Or.inr (ih t1 t2)
theorem Qex {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (QcY d (Qbc dup w)).testBit r = true) :
  w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
 cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
  simp_all [QcY,Qbc,Nat.testBit_xor]
theorem QiE (d : Bool) (a b : ℕ × ℕ) :
  QcY d (QeS a b) = QcY d a ||| QcY d b := by cases d <;> rfl
theorem QdT {dup r : ℕ} {ws : List W} {d : Bool} :
  (QcY d (Qa8 dup ws)).testBit r = true →
  ∃ w ∈ ws, (QcY d (Qbc dup w)).testBit r = true ∧ QcY (!d) (Qbc dup w) ≠ 0 := by
 induction ws with
 | nil => cases d <;> simp [Qa8,QcY]
 | cons w t ih =>
  intro h
  simp only [Qa8] at h
  split at h
  ·obtain ⟨u,ht,hb,hm⟩ := ih h
   exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
  ·rename_i hn
   rw [QiE,Nat.testBit_lor,Bool.or_eq_true] at h
   rcases h with hw | ht
   ·refine ⟨w,List.mem_cons_self,hw,?_⟩
    cases d <;> simp_all [QcY,Bool.or_eq_true]
   ·obtain ⟨u,hu,hb,hm⟩ := ih ht
    exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem Qcg {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
  (h : (QcY d (Qbc (Qao ws).2 w)).testBit r = true) : QbG ws w r d := by
 obtain ⟨hw,hd,h0⟩ := Qex h
 refine ⟨hm,hw,h0,?_⟩
 intro u hu hb
 by_contra hn
 have hh := QcL hu hm hn hb hw
 simp_all
theorem QdR {ws : List W} {r : ℕ} {d : Bool}
  (h : (QcY d (Qbt ws)).testBit r = true) :
  ∃ w, QbG ws w r d ∧ ∃ s, QbG ws w s (!d) := by
 obtain ⟨w,hm,hw,hn⟩ := QdT h
 obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
 exact ⟨w,Qcg hm hw,s,Qcg hm hs⟩
theorem Qei {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
  (hp : ∀ i < n, ∀ j < d, (Qbt ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
  (hn : ∀ i < n, ∀ j < d, (Qbt ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
  Qc6 n d (Qaf d n) ws = true := by
 simp only [Qc6,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·by_contra h
  obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := QdX h
  have := (hp i hi j hj h1).1
  have := (hn i hi j' hj' h2).1
  simp_all
 ·by_contra h
  obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := QdY h
  have := (hp i hi j hj h1).2
  have := (hn i' hi' j hj h2).2
  simp_all
theorem QbJ {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
  (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QbG ws w r d) :
  ∃ hr : r < ps.length,
   QiC (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
 obtain ⟨hm,h1,h0,hu⟩ := hp
 rw [QaJ (hf w hm)] at h1
 by_cases hr : r < ps.length
 ·rw [dite_eq_left hr] at h1
  rw [QaB (hf w hm),dite_eq_left hr] at h0
  refine ⟨hr,?_,?_⟩
  ·intro v hv hne
   obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
   have hot : u.s1.testBit r = true := by
    rw [QaJ (hf u hmu),dite_eq_left hr]
    simpa using hne
   exact congrArg W.tt (hu u hmu hot)
  ·unfold QDir
   cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
 ·simp [hr] at h1
theorem Qcc {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (Qav ps ns) lanes v)
  {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
  (h : (QcY d (Qbt ws)).testBit (i*ns.length+j) = true) :
  q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
 obtain ⟨v,pv,r,pr⟩ := QdR h
 obtain ⟨_,u1,d1⟩ := QbJ hf pv
 obtain ⟨hr,u2,d2⟩ := QbJ hf pr
 rw [Qb6 hi hj] at u1 d1
 have hm : (ps[i],ns[j]) ∈ Qav ps ns := Qb6 hi hj ▸ List.getElem_mem (Qcd hi hj)
 have hm' := List.getElem_mem hr
 have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (Qav ps ns)[r].1 := by
  rw [d1.1, d2.1]; cases d <;> decide
 obtain ⟨hpos,hneg⟩ := QdQ q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
 exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩
theorem QdS {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaE M t cells) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaE M t cells) lanes v) :
  Qc6 (Qbd M t cells).length (QaX M t cells).length
   (Qaf (QaX M t cells).length (Qbd M t cells).length) ws = true := by
 let ps := Qbd M t cells; let ns := QaX M t cells
 let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
 let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
 apply Qei rows cols
 ·intro i hi j hj h
  have hh := Qcc (ps := ps) (ns := ns) (d := true) q hf hi hj h
  have hi' : i < ps.length := hi
  have hj' : j < ns.length := hj
  simpa [rows,cols,hi',hj'] using hh
 ·intro i hi j hj h
  have hh := Qcc (ps := ps) (ns := ns) (d := false) q hf hi hj h
  have hi' : i < ps.length := hi
  have hj' : j < ns.length := hj
  simpa [rows,cols,hi',hj'] using hh
theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
 by_cases h : a = 0
 ·subst h; rfl
 ·have h1 : Nat.beq a 0 = false := by
   cases hh : Nat.beq a 0
   ·rfl
   ·exact absurd (Nat.eq_of_beq_eq_true hh) h
  rw [h1]; symm; simpa using h
theorem Qe9 (ws : List W) : Qa9 ws = Qao ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qa9 (w :: ws) = stP (Qa9 ws)
   (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
  rw [e, Qcf, ih]
  simp only [QaZ, Qao]
  rfl
theorem QdU (dup : ℕ) (ws : List W) : Qbl dup ws = Qa8 dup ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : Qbl dup (w :: ws) = stP (Qbl dup ws)
   (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := rfl
  rw [e, Qcf, ih]
  simp only [QaZ, Qa8, Qbc, QeS, nbeq0]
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
theorem QmD {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
 have h' : (a ||| (a >>> s)).testBit r = true := h
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
 exact h'
theorem QeH {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
  ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
 intro r h
 rcases QmD h with h | h
 ·exact ha r h
 ·obtain ⟨t, ht⟩ := ha _ h
  refine ⟨c + t, ?_⟩
  have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
   show r + (c + t) * d = r + c * d + t * d
   rw [Nat.add_mul]; omega
  rw [e]; exact ht
theorem Qen {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
 QeH (QeH (QeH (QeH (QeH (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem Qeb {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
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
  ·have hm0 : m = 0 := by rw [← hm, h0]; simp
   have : (x &&& L) % 2 ^ (m + d) < 2 ^ 0 := Nat.lt_pow_two_of_testBit _ (fun r hr => hA r (by omega))
   have e : (2:ℕ) ^ 0 = 1 := rfl
   omega
  ·have hprev : L.testBit (m - 1) = false := by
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
    ·rw [e, Nat.testBit_mod_two_pow, Nat.testBit_land, hprev]; simp
    ·exact hA r (by omega)
   have hlo : (L % 2 ^ (m + d)) % 2 ^ m < 2 ^ (m - 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases e : r = m - 1
    ·rw [e, hprev]; simp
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
   have hmul : 2 ^ m * ((L % 2 ^ (m + d)) / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hhi
   rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
   omega
 have hlt : ((x &&& L) + L) % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
  rw [Nat.add_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) key
 have hf := Nat.testBit_lt_two_pow hlt
 rw [Nat.testBit_mod_two_pow] at hf
 have : m + (d - 1) < m + d := by omega
 simp [this, h'] at hf
theorem kwTop_bit {n d r : ℕ} : (QaD n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
 have e : QaD n d = (Qaf d n * 2 ^ d) >>> 1 := rfl
 rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, Qbq]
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
theorem Qe0 {n d : ℕ} {ws : List W} (h : Qc6 n d (Qaf d n) ws = true) :
  Qdo d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) ws = true := by
 unfold Qdo
 simp only [Qcf, QaZ, Qe9, QdU]
 unfold Qc6 Qbt at h
 dsimp only at h
 rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
 obtain ⟨hr, hc⟩ := h
 generalize (Qa8 (Qao ws).2 ws).1 = a1 at *
 generalize (Qa8 (Qao ws).2 ws).2 = a2 at *
 have hfull : ∀ a q : ℕ, (Nat.land a (Qal n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
  intro a q hq
  have hq' : (a &&& Qal n d).testBit q = true := hq
  rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at hq'
  exact hq'
 have hrow : Nat.land (QaD n d) (Nat.land (rowT (Nat.xor (Qal n d) (QaD n d)) (Nat.land a1 (Qal n d)))
   (rowT (Nat.xor (Qal n d) (QaD n d)) (Nat.land a2 (Qal n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have hne' : (QaD n d &&& (rowT (Nat.xor (Qal n d) (QaD n d)) (Nat.land a1 (Qal n d)) &&&
   rowT (Nat.xor (Qal n d) (QaD n d)) (Nat.land a2 (Qal n d)))).testBit r = true := hne
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at hne'
  obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := hne'
  have hL : ∀ i < n, (Nat.xor (Qal n d) (QaD n d)).testBit (i * d + (d - 1)) = false := by
   intro i hi
   have e : (Nat.xor (Qal n d) (QaD n d)) = Qal n d ^^^ QaD n d := rfl
   have hlt : i * d + (d - 1) < n * d := by
    have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at this; omega
   rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  obtain ⟨j1, hj1, hx⟩ := Qeb hd hL hi h1
  obtain ⟨j2, hj2, hy⟩ := Qeb hd hL hi h2
  have b : (QbA (Qaf d n) d a1 &&& QbA (Qaf d n) d a2).testBit (i * d) = true := by
   simp only [QbA, Nat.testBit_land, Bool.and_eq_true, Qbq, Qbv, Nat.mul_one]
   exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (hfull _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (hfull _ _ hy).1⟩
  rw [hr] at b; simp at b
 have hcol : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (Qal n d))) (colT d (Nat.land a2 (Qal n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have hne' : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (Qal n d)) &&& colT d (Nat.land a2 (Qal n d)))).testBit r = true := hne
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hne'
  obtain ⟨hrd, h1, h2⟩ := hne'
  obtain ⟨t1, hx⟩ := Qen h1
  obtain ⟨t2, hy⟩ := Qen h2
  have tn : ∀ t, r + t * d < n * d → t < n := by
   intro t ht
   exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
  have b : (QbB n d a1 &&& QbB n d a2).testBit r = true := by
   simp only [QbB, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Qbv]
   exact ⟨⟨hrd, t1, tn _ (hfull _ _ hx).2, (hfull _ _ hx).1⟩, hrd, t2, tn _ (hfull _ _ hy).2, (hfull _ _ hy).1⟩
  rw [hc] at b; simp at b
 rw [hrow, hcol]
 cases Nat.beq (Nat.land a1 (Qal n d)) 0 <;> cases Nat.beq (Nat.land a2 (Qal n d)) 0 <;> rfl
theorem QmL (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
  (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e, ih]; rfl
theorem QdC (M t : ℕ) (cells : List ℕ) :
  preD (Qbd M t cells).length (QaX M t cells).length = (QbU (QaE M t cells)).length := by
 have e : QaE M t cells = Qav (Qbd M t cells) (QaX M t cells) := rfl
 rw [QeB, e, QaI]
 unfold preD
 cases h : Nat.ble (Nat.mul (Qbd M t cells).length (QaX M t cells).length) 64
 ·have : ¬ (Qbd M t cells).length * (QaX M t cells).length ≤ 64 := fun hh => by
   rw [← Nat.ble_eq] at hh
   exact Bool.false_ne_true (h.symm.trans hh)
  rw [if_neg this]
 ·have hh : (Qbd M t cells).length * (QaX M t cells).length ≤ 64 := Nat.ble_eq.mp h
  rw [if_pos hh]
theorem Qfj (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qar, Qar]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qfl (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, Qas, Qas]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem Qcl {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
  WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
 sub := h.sub
 hlo := by show w.lo >>> A.length = _; rw [h.hlo, Qfj]
 hhi := by show w.hi >>> A.length = _; rw [h.hhi, Qfl]
 hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
 hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
 ha := h.ha
 hb := h.hb
 hc := h.hc
theorem Qey {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (QaN M t cells) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (QaN M t cells) lanes v) :
  Qc6 (Qbd M t cells).length (QaX M t cells).length
   (Qaf (QaX M t cells).length (Qbd M t cells).length)
   (shW (preD (Qbd M t cells).length (QaX M t cells).length) ws) = true := by
 rw [QdC, QmL]
 have e : (ws.map fun w => (⟨w.tt, w.lo >>> (QbU (QaE M t cells)).length, w.hi >>> (QbU (QaE M t cells)).length,
   w.s0 >>> (QbU (QaE M t cells)).length, w.s1 >>> (QbU (QaE M t cells)).length, w.a, w.b, w.c⟩ : W)).map W.tt
   = ws.map W.tt := by
  rw [List.map_map]; rfl
 refine QdS (lanes := lanes) ?_ ?_
 ·rw [e]
  exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
 ·intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact Qcl (hf u hu)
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
theorem QiF (D : ℕ) (ws : List W) :
  Qa9 (shW D ws) = (Nat.shiftRight (Qa9 ws).1 D, Nat.shiftRight (Qa9 ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e1 : ∀ (v : W) (vs : List W), Qa9 (v :: vs) =
    (v.s1 ||| (Qa9 vs).1, (v.s1 &&& (Qa9 vs).1) ||| (Qa9 vs).2) := by
   intro v vs
   have h : Qa9 (v :: vs) = stP (Qa9 vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
   rw [h]; simp only [Qcf, QaZ]; rfl
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e2, e1, e1, ih]
  refine Prod.ext ?_ ?_
  ·exact (Nat.shiftRight_or_distrib).symm
  ·change ((w.s1 >>> D) &&& ((Qa9 ws).1 >>> D)) ||| ((Qa9 ws).2 >>> D) = ((w.s1 &&& (Qa9 ws).1) ||| (Qa9 ws).2) >>> D
   rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem Qfu (D dup : ℕ) (ws : List W) :
  Qbl (Nat.shiftRight dup D) (shW D ws) =
   (Nat.shiftRight (Qbr (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (Qbr (Nat.pow 2 D) dup ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), Qbl dp (v :: vs) =
    stP (Qbl dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
  have f2 : ∀ (v : W) (vs : List W), Qbr (Nat.pow 2 D) dup (v :: vs) =
    stP (Qbr (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
      (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
  rw [e2, f1, f2, ih]
  simp only [Qcf, QaZ, bleS]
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
theorem QeY (d L H cm full D : ℕ) (ws : List W) :
  Qcp d L H cm full D ws = Qdo d L H cm full (shW D ws) := by
 unfold Qcp Qdo
 simp only [Qcf, QaZ]
 rw [QiF]
 simp only [Qfu]

def QmP (I : List W) : ℕ → List W :=
 List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
  (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def QmN (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (QmP I m)), QmP I m⟩
theorem QeL {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
 subst e; exact h
theorem QbN (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
 have e : ndf x y = x ^^^ (x &&& y) := rfl
 rw [e, Nat.testBit_xor, Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> rfl
theorem QaY (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem QaK (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem Qe4 (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem QbY (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
 apply Nat.exists_testBit_of_ne_zero
 intro e; subst e; exact Bool.noConfusion h
theorem QmZ {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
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
  have hlow : z % 2 ^ d ≤ 1 := by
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
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hb : z % 2 ^ d * (2 ^ d - 1) < 2 ^ d := by
   calc _ ≤ 1 * (2 ^ d - 1) := Nat.mul_le_mul_right _ hlow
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
    ·rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add]; rwa [Nat.sub_add_cancel hdn]
    ·have : z < 2 ^ d := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega))
     rw [Nat.div_eq_of_lt this]; exact Nat.two_pow_pos _
   have h3 := ih (n - d) (by omega) (z / 2 ^ d) hlt (by
    intro k hk2
    rw [Nat.testBit_div_two_pow] at hk2
    have := hk _ hk2
    rwa [Nat.add_mod_right] at this) (r - d) hr
   rw [Nat.testBit_div_two_pow] at h3
   have e2 : (r - d) / d * d + d = r / d * d := by
    have : r / d = (r - d) / d + 1 := by
     conv_lhs => rw [show r = (r - d) + d by omega]
     exact Nat.add_div_right _ hd
    rw [this, Nat.add_mul, Nat.one_mul]
   rwa [e2] at h3
theorem Qec {n d x r : ℕ} (hd : 0 < d)
  (h : (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
 have hL : ∀ i < n, (Nat.xor (Qal n d) (QaD n d)).testBit (i * d + (d - 1)) = false := by
  intro i hi
  have hlt : i * d + (d - 1) < n * d := by
   have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
   rw [Nat.add_mul] at this; omega
  rw [Qe4, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
 generalize hz : Nat.shiftRight (Nat.land (QaD n d) (rowT (Nat.xor (Qal n d) (QaD n d)) x)) (Nat.pred d) = z at *
 have hzb : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
  intro k hk
  rw [← hz, QbY, QaK, Bool.and_eq_true, kwTop_bit] at hk
  obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
  have e' : d - 1 + k = i * d + (d - 1) := e
  refine ⟨i, hi, by omega, ?_⟩
  have h2' : (rowT (Nat.xor (Qal n d) (QaD n d)) x).testBit (d - 1 + k) = true := h2
  rw [e'] at h2'
  exact Qeb hd hL hi h2'
 have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
 have h1 := QmZ hd z z Nat.lt_two_pow_self (fun k hk => by
  obtain ⟨i, _, e, _⟩ := hzb k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
 obtain ⟨i, hi, e, j, hj, hx⟩ := hzb _ h1
 have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
 refine ⟨?_, i * d + j, ?_, hx⟩
 ·rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
 ·rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem Qm0 {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * Qaf d n < 2 ^ (n * d) ∧
  ∀ r, (c * Qaf d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
 intro n
 induction n with
 | zero => exact ⟨by simp [Qaf], fun r h => by simp [Qaf] at h⟩
 | succ n ih =>
  have hlt : Qaf d n < 2 ^ (n * d) := by
   apply Nat.lt_pow_two_of_testBit
   intro i hi
   cases hb : (Qaf d n).testBit i
   ·rfl
   ·obtain ⟨j, hj, e⟩ := (Qbq d n i).mp hb
    have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
    omega
  have e0 : Qaf d (n + 1) = 2 ^ (n * d) * 1 + Qaf d n := by
   rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
  have e : c * Qaf d (n + 1) = 2 ^ (n * d) * c + c * Qaf d n := by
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
    have hrd : r - n * d < d := by
     by_contra hge
     have : c < 2 ^ (r - n * d) := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
     rw [Nat.testBit_lt_two_pow this] at hr; exact Bool.noConfusion hr
    refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
    have : r % d = r - n * d := by
     conv_lhs => rw [show r = (r - n * d) + n * d by omega]
     rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrd]
    rwa [this]
theorem Qeo {n d x r : ℕ} (hd : 0 < d)
  (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
 have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [QaK]
  have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
   have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
   rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [this]; rfl
 obtain ⟨h1, h2⟩ := (Qm0 hd hc n).2 r h
 refine ⟨h1, ?_⟩
 rw [QaK, Bool.and_eq_true] at h2
 obtain ⟨t, ht⟩ := Qen h2.2
 exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem Ql6 (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
 induction ws with
 | nil => intro acc; rfl
 | cons w ws ih =>
  intro acc
  have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
  rw [e, ih]; simp
theorem Ql4 (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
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
theorem Ql7 (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
  vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
 induction vs with
 | nil => intros; rfl
 | cons v vs ih =>
  intro a b c e
  have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
  rw [h, ih]; rfl
theorem QeU (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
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

theorem QlS {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
  e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
  ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
 induction L with
 | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
 | cons z L ih =>
  intro c e h
  obtain ⟨h1, h2, h3⟩ := ih _ _ h
  rw [QaY, QaK, Bool.or_eq_false_iff] at h1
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
theorem Ql5 {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
  (hon : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
   ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
  VOk q (vUp1 on v) t := by
 unfold vUp1
 cases hz : Nat.beq (Nat.land v.c on) 0
 ·show VOk q (vFix v (Nat.land v.c on)) t
  unfold vFix
  have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
   intro r hr
   rw [QaK, QaK, Bool.and_eq_true, Bool.and_eq_true] at hr
   obtain ⟨⟨hc, ho⟩, hp⟩ := hr
   obtain ⟨hN, hk⟩ := hon r ho hc
   rcases hv.1 with he | ⟨he, _⟩
   ·refine ⟨?_, fun r hr => (he r hr).1⟩
    rcases hk with hk | hk
    ·exact hk.1
    ·have := (he r hN).1; rw [hp] at this
     exact (q.hx t r this.symm hk.2).elim
   ·rw [(he r).1] at hp; exact Bool.noConfusion hp
  have um : ∀ r, (Nat.land (Nat.land v.c on) v.m).testBit r = true → q.kap t = some false ∧ ∀ r < N, v.m.testBit r = q.sm t r := by
   intro r hr
   rw [QaK, QaK, Bool.and_eq_true, Bool.and_eq_true] at hr
   obtain ⟨⟨hc, ho⟩, hp⟩ := hr
   obtain ⟨hN, hk⟩ := hon r ho hc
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
    rw [QaK, hv.2.1 hk r hr hs, b r hr, hs]; rfl
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
  ·obtain ⟨r, hr⟩ := bne0 hm
   obtain ⟨a, b⟩ := um r hr
   refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
   ·intro hk r hr hs
    show (Nat.land v.c v.m).testBit r = true
    rw [QaK, hv.2.2 hk r hr hs, b r hr, hs]; rfl
  ·exact hv
 ·exact hv
theorem Qet {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
  (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
  (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
  (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
  (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
  (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
  Qe2 d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qaf d n)
   fuel (L.map Prod.fst) A B C E = true := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro L A B C E hL hT hA hB hC hE
  have e : Qe2 d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qaf d n)
   (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qaf d n)
   (Qe2 d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qaf d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
  rw [e, Ql7]
  have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact QeU _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
   ·exact (he hk).elim
  have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact QeU _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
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
   exact QeU _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
  have gu := fun r => QlS (r := r) L 0 0
  generalize orF V.p (L.map Prod.fst) 0 = a at *
  generalize orF V.m (L.map Prod.fst) 0 = b at *
  generalize orF V.c (L.map Prod.fst) 0 = c1 at *
  generalize dupF (L.map Prod.fst) 0 0 = c2 at *
  unfold vR0 vR1 vR2
  have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
   intro r hr h1 h2
   rw [QbN, QaY, ga r hr h1 h2]
   cases hb : B.testBit r
   ·cases hc : C.testBit r
    ·rfl
    ·rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
  have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
   intro r hr h1 h2
   rw [QbN, QaY, gb r hr h1 h2]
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
    rw [QbN, QaY, QaY, Bool.and_eq_true, kwFull_bit] at hr
    obtain ⟨hN, hr⟩ := hr
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rfl
  rw [cov]
  show vR3 d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) _ _ A B C E a b _ _ _ = true
  have ffp : ∀ r, (ndf (Qal n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
   intro r hr
   rw [QbN, QaY, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rw [gm r hN h1 h2] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have ffn : ∀ r, (ndf (Qal n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
   intro r hr
   rw [QbN, QaY, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gp r hN h1 h2] at hr; simp at hr
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have fon : ∀ r, (ndf (Qal n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
   intro r hr
   rw [QbN, QaY, QaY, Bool.and_eq_true, kwFull_bit] at hr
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
  have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = true := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hA r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qec hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbN, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.1
    ·obtain ⟨hN', hcol⟩ := hC r' hx
     cases h1 : q.row (r' / d)
     ·rw [gb r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
     ·rfl
  have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = false := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hB r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qec hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbN, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.1
    ·obtain ⟨hN', hcol⟩ := hE r' hx
     cases h1 : q.row (r' / d)
     ·rfl
     ·rw [ga r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
  have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) (Nat.lor fn (ndf A a)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = true := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hC r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qeo hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbN, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.2
    ·obtain ⟨hN', hrow⟩ := hA r' hx
     cases h1 : q.col (r' % d)
     ·rw [ga r' hN' hrow h1] at hb; exact Bool.noConfusion hb
     ·rfl
  have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) (Nat.lor fp (ndf B b)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = false := by
   intro r hr
   rw [QaY, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hE r hr
   ·obtain ⟨hN, r', er, hx⟩ := Qeo hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [QaY, Bool.or_eq_true, QbN, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.2
    ·obtain ⟨hN', hrow⟩ := hB r' hx
     cases h1 : q.col (r' % d)
     ·rfl
     ·rw [gb r' hN' hrow h1] at hb; exact Bool.noConfusion hb
  generalize Nat.lor A (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
  generalize Nat.lor B (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
  generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) (Nat.lor fn (ndf A a))) = C' at *
  generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) (Nat.lor fp (ndf B b))) = E' at *
  unfold vR4
  have z1 : Nat.beq (Nat.land A' B') 0 = true := by
   cases h : Nat.beq (Nat.land A' B') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaK, Bool.and_eq_true] at hr
    have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  have z2 : Nat.beq (Nat.land C' E') 0 = true := by
   cases h : Nat.beq (Nat.land C' E') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [QaK, Bool.and_eq_true] at hr
    have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  rw [z1, z2]
  cases hon : Nat.beq on 0
  ·show vUpd on _ (L.map Prod.fst) [] = true
   rw [Ql4, List.append_nil]
   have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map, List.map_map]; rfl
   rw [e2]
   apply ih
   ·intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply Ql5 (hL x hx)
    intro r ho hc
    obtain ⟨hN, heq, hd2⟩ := fon r ho
    obtain ⟨y, hy, hyc, hyk⟩ := gc0 r hN heq
    have := (gu r hd2).2.2 x hx y hy hc hyc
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
theorem QeR {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
  (q : Q2Fact (Qav ps ns) (ws.map W.tt).toFinset)
  (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 != w.tt.testBit (Qav ps ns)[r].2) else false)
  (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (Qav ps ns).length then
   (w.tt.testBit (Qav ps ns)[r].1 && !w.tt.testBit (Qav ps ns)[r].2) else false) :
  Qft fuel ns.length (Nat.xor (Qal ps.length ns.length) (QaD ps.length ns.length)) (QaD ps.length ns.length)
   (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qaf ns.length ps.length) D ws = true := by
 have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
   (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
  intro r hr
  have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have b : r % ns.length < ns.length := Nat.mod_lt _ hd
  have e := Qb6 a b
  have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
  refine ⟨by rw [QaI]; exact hr, ?_⟩
  rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
  congr 1; exact er.symm
 have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [QbY, h0 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaI]; exact hc)] at hr; exact Bool.noConfusion hr
 have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [QbY, Qe4, h0 w hw, h1 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [QaI]; exact hc), dite_eq_right (by rw [QaI]; exact hc)] at hr; exact Bool.noConfusion hr
 have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := hpair r hr
  rw [QbY, h0 w hw, dite_eq_left h, e]; rfl
 have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := hpair r hr
  rw [QbY, Qe4, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
  show _ = (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0))
  cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> rfl
 have es : ∀ w ∈ ws, ∀ r, ((qdOf q).sp w.tt r = true ∨ (qdOf q).sm w.tt r = true) → r < ps.length * ns.length → w.s1.testBit (D + r) = true := by
  intro w hw r hr hN
  obtain ⟨h, e⟩ := hpair r hN
  rw [h1 w hw, dite_eq_left h, e]
  rcases hr with hr | hr
  ·have hr' : (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
   revert hr'
   cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
  ·have hr' : (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
   revert hr'
   cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
 unfold Qft
 rw [Qcf, Ql6, Qe9, List.append_nil]

 have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
   (Nat.shiftRight (ndf (Qao ws).1 (Qao ws).2) D).testBit r = true →
   (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
    ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
  intro w hw r hN hs hU
  rw [QbY, QbN, Bool.and_eq_true] at hU
  have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
   intro t ht hb
   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
   by_contra hne
   have := QcL hu hw (fun e => hne (by rw [e])) (es u hu r hb hN) hs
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
 generalize Nat.shiftRight (ndf (Qao ws).1 (Qao ws).2) D = U at *
 have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
  rw [List.map_reverse, List.map_map]; rfl
 rw [eL]
 apply Qet hd (qdOf q)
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
     rw [QaK, Bool.and_eq_true] at hr'
     have hN := bm w hw r' hr'.1
     have hsm := (em w hw r' hN).symm.trans hr'.1
     rcases uq w hw r' hN (es w hw r' (Or.inr hsm) hN) hr'.2 with hh | hh | hh
     ·rw [hk] at hh; exact absurd hh (by simp)
     ·exact ((qdOf q).hx _ _ hh.2 hsm).elim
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
     rw [QaK, Bool.and_eq_true] at hr'
     have hN := bp w hw r' hr'.1
     have hsm := (ep w hw r' hN).symm.trans hr'.1
     rcases uq w hw r' hN (es w hw r' (Or.inl hsm) hN) hr'.2 with hh | hh | hh
     ·rw [hk] at hh; exact absurd hh (by simp)
     ·rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
     ·exact ((qdOf q).hx _ _ hsm hh.2).elim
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
theorem QeX {M target k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (hf : ∀ v ∈ ws, WWF M (QaN M target (List.range 36)) lanes v)
  (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaN M target (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdn M target k ws = true := by
 unfold Qdn
 simp only [QaZ]
 cases hb : Nat.beq k (Nat.succ (lenW ws))
 ·rfl
 ·obtain ⟨q⟩ := h hb
  have e1 : Qcp (QaX M target (List.range 36)).length
    (Nat.xor (Qal (Qbd M target (List.range 36)).length (QaX M target (List.range 36)).length) (QaD (Qbd M target (List.range 36)).length (QaX M target (List.range 36)).length))
    (QaD (Qbd M target (List.range 36)).length (QaX M target (List.range 36)).length) (Nat.sub (Nat.pow 2 (QaX M target (List.range 36)).length) 1)
    (Qal (Qbd M target (List.range 36)).length (QaX M target (List.range 36)).length)
    (preD (Qbd M target (List.range 36)).length (QaX M target (List.range 36)).length) ws = true := by
   rw [QeY]; exact Qe0 (Qey q hf)
  rw [e1]
  cases hd : Nat.ble 1 (QaX M target (List.range 36)).length
  ·rfl
  replace hd := Nat.ble_eq.mp hd
  show Qft 4 _ _ _ _ _ _ _ ws = true
  have e0 : QaE M target (List.range 36) = Qav (Qbd M target (List.range 36)) (QaX M target (List.range 36)) := rfl
  have q' : Q2Fact (Qav (Qbd M target (List.range 36)) (QaX M target (List.range 36))) (ws.map W.tt).toFinset :=
   ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
  refine QeR (ps := Qbd M target (List.range 36)) (ns := QaX M target (List.range 36)) hd 4 q' ?_ ?_
  ·intro w hw r
   have := QaJ (Qcl (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdC] at this
   exact this
  ·intro w hw r
   have := QaB (Qcl (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← QdC] at this
   exact this

def PQ (M t p q : ℕ) : Prop := M.testBit p = true ∧ t.testBit p = true ∧ M.testBit q = true ∧ t.testBit q = false

structure Own (M t : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (pol : ℕ → Bool) : Prop where
 mem : ∀ p q, PQ M t p q → f p q ∈ s ∧ QDir (pol (f p q)) (f p q) p q
 rect : ∀ p q p' q', PQ M t p q → PQ M t p' q' → f p q = f p' q' → f p q' = f p q
theorem Qmd {M a b z : ℕ} (hz : z ∈ bopM M a b) (e : Bool) :
  ∃ D : ℕ → ℕ → Bool, (∀ p q, QDir e z p q → (D p q = true → QDir e a p q) ∧ (D p q = false → QDir e b p q)) ∧
   ∀ p q p' q', D p q = D p' q' → D p q' = D p q := by
 have hz' : z = a &&& b ∨ z = a ||| b := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.1
 rcases hz' with rfl | rfl <;> cases e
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
theorem Qez {M t a b z : ℕ} {r : Finset ℕ} {f' : ℕ → ℕ → ℕ} {pol' : ℕ → Bool}
  (na : a ∉ r) (nb : b ∉ r) (hab : a ≠ b) (hz : z ∈ bopM M a b) (old : Own M t (insert z r) f' pol') :
  ∃ f, Own M t (insert a (insert b r)) f (fun w => if w = a ∨ w = b then pol' z else pol' w) := by
 obtain ⟨D, hD, hc⟩ := Qmd hz (pol' z)
 have hr : ∀ p q, PQ M t p q → f' p q ≠ z → f' p q ∈ r := fun p q h hne =>
  (Finset.mem_insert.mp (old.mem p q h).1).resolve_left hne
 have hra : ∀ p q, PQ M t p q → f' p q ≠ z → f' p q ≠ a ∧ f' p q ≠ b := fun p q h hne =>
  ⟨fun e => na (e ▸ hr p q h hne), fun e => nb (e ▸ hr p q h hne)⟩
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
  ·obtain ⟨n1, n2⟩ := hra p q h e
   simp only [e, if_false]
   refine ⟨by simp [hr p q h e], ?_⟩
   have : ¬ (f' p q = a ∨ f' p q = b) := by rintro (h | h); exacts [n1 h, n2 h]
   simp only [this, if_false]
   exact (old.mem p q h).2
 ·intro p q p' q' h h' heq
  have hx : PQ M t p q' := ⟨h.1, h.2.1, h'.2.2⟩
  by_cases e1 : f' p q = z <;> by_cases e2 : f' p' q' = z
  ·have e3 : f' p q' = z := (old.rect p q p' q' h h' (e1.trans e2.symm)).trans e1
   simp only [e1, e2, e3, if_true] at heq ⊢
   have hdd : D p q = D p' q' := by
    cases hd1 : D p q <;> cases hd2 : D p' q' <;> simp only [hd1, hd2, if_true, if_false, Bool.false_eq_true] at heq ⊢
    ·exact absurd heq.symm hab
    ·exact absurd heq hab
   rw [hc p q p' q' hdd]
  ·exfalso
   obtain ⟨n1, n2⟩ := hra p' q' h' e2
   simp only [e1, e2, if_true, if_false] at heq
   cases hd : D p q <;> simp only [hd, if_true, if_false, Bool.false_eq_true] at heq
   ·exact n2 heq.symm
   ·exact n1 heq.symm
  ·exfalso
   obtain ⟨n1, n2⟩ := hra p q h e1
   simp only [e1, e2, if_true, if_false] at heq
   cases hd : D p' q' <;> simp only [hd, if_true, if_false, Bool.false_eq_true] at heq
   ·exact n2 heq
   ·exact n1 heq
  ·simp only [e1, e2, if_false] at heq ⊢
   have e3 := old.rect p q p' q' h h' heq
   have : ¬ f' p q' = z := fun e => e1 (e3.symm.trans e)
   simp only [this, if_false]
   exact e3
theorem own0 {M t : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : Qan (bopM M) (uopM M) t zs s)
  (hc : s.card = zs.length + 1) : ∃ f, Own M t s f (fun _ => true) := by
 induction zs generalizing s with
 | nil =>
  change s = {t} at h; subst h
  exact ⟨fun _ _ => t, fun p q hd => ⟨by simp, hd.2.1, hd.2.2.2⟩, fun _ _ _ _ _ _ _ => rfl⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, hok, hout, hs, rfl⟩, ht⟩
  have hzr : z ∉ r := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
  have hc' := QaA ht
  have hi := Finset.card_insert_of_notMem hzr
  rw [hi] at hc'
  rw [List.length_cons] at hc
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hb1 := Finset.card_insert_le b r
   have ha1 := Finset.card_insert_le a (insert b r)
   rw [← hset] at ha1
   have na : a ∉ r := fun ha => by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at hset; rw [hset] at hc; omega
   have nb : b ∉ r := fun hb => by
    rw [Finset.insert_eq_of_mem hb] at hset; have := Finset.card_insert_le a r; rw [hset] at hc; omega
   obtain ⟨f', hf'⟩ := ih ht (by rw [hi]; omega)
   obtain ⟨f, hf⟩ := Qez na nb hab hz hf'
   rw [hset]
   exact ⟨f, by simpa using hf⟩
  ·have hset : s = insert a r := by rw [hs]; ext; simp
   have := Finset.card_insert_le a r
   rw [← hset] at this; omega
theorem own1 {M t p0 q0 : ℕ} (hd0 : PQ M t p0 q0) {zs : List ℕ} {s : Finset ℕ}
  (h : Qan (bopM M) (uopM M) t zs s) (hc : s.card = zs.length)
  (hm : ∀ w ∈ s, ¬ QDir true w p0 q0) : ∃ f pol, Own M t s f pol := by
 induction zs generalizing s with
 | nil => change s = {t} at h; subst h; simp at hc
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, hok, hout, hs, rfl⟩, ht⟩
  have hzr : z ∉ r := fun hx => hout (hs ▸ Finset.mem_union_right _ hx)
  have hc' := QaA ht
  have hi := Finset.card_insert_of_notMem hzr
  rw [hi] at hc'
  rw [List.length_cons] at hc
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hm' : ∀ w ∈ insert z r, ¬ QDir true w p0 q0 := by
    intro w hw hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    ·rcases Qdl hz hq with h | h
     ·exact hm a (by rw [hset]; simp) h
     ·exact hm b (by rw [hset]; simp) h
    ·exact hm w (by rw [hset]; simp [hw]) hq
   have tight : r.card = zs.length → False := fun e => by
    obtain ⟨f, hf⟩ := own0 ht (by rw [hi, e])
    obtain ⟨h1, h2⟩ := hf.mem p0 q0 hd0
    exact hm' _ h1 h2
   by_cases ha : a ∈ r
   ·have hb1 := Finset.card_insert_le b r
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at hset
    rw [hset] at hc; exact (tight (by omega)).elim
   ·by_cases hb : b ∈ r
    ·have ha1 := Finset.card_insert_le a r
     rw [Finset.insert_eq_of_mem hb] at hset
     rw [hset] at hc; exact (tight (by omega)).elim
    ·have e2 : s.card = r.card + 2 := by
      rw [hset, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]
     obtain ⟨f', pol', hf'⟩ := ih ht (by rw [hi]; omega) hm'
     obtain ⟨f, hf⟩ := Qez ha hb hab hz hf'
     rw [hset]
     exact ⟨f, _, hf⟩
  ·have hset : s = insert a r := by rw [hs]; ext; simp
   have ha1 := Finset.card_insert_le a r
   have ha : a ∉ r := fun ha => by
    rw [Finset.insert_eq_of_mem ha] at hset; rw [hset] at hc; omega
   obtain ⟨f', hf'⟩ := own0 ht (by rw [hi]; rw [hset] at hc; omega)
   have hr : ∀ p q, PQ M t p q → f' p q ≠ z → f' p q ∈ r := fun p q h hne =>
    (Finset.mem_insert.mp (hf'.mem p q h).1).resolve_left hne
   rw [hset]
   refine ⟨fun p q => if f' p q = z then a else f' p q, fun w => !decide (w = a), ?_, ?_⟩
   ·intro p q h
    have h2 := (hf'.mem p q h).2
    by_cases e : f' p q = z
    ·simp only [e, if_true]
     refine ⟨by simp, ?_⟩
     rw [e] at h2
     have hz' : z = M ^^^ a := by
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz.1
     simp only [QDir, hz', Nat.testBit_xor, h.1, h.2.2.1] at h2 ⊢
     cases h1 : a.testBit p <;> cases h3 : a.testBit q <;> simp_all
    ·have hne : f' p q ≠ a := fun ee => ha (ee ▸ hr p q h e)
     simp only [e, if_false]
     refine ⟨by simp [hr p q h e], ?_⟩
     simp only [hne, decide_false, Bool.not_false]
     exact h2
   ·intro p q p' q' h h' heq
    by_cases e1 : f' p q = z <;> by_cases e2 : f' p' q' = z
    ·have e3 : f' p q' = z := (hf'.rect p q p' q' h h' (e1.trans e2.symm)).trans e1
     simp only [e1, e3, if_true]
    ·exfalso; simp only [e1, e2, if_true, if_false] at heq
     exact ha (heq ▸ hr p' q' h' e2)
    ·exfalso; simp only [e1, e2, if_true, if_false] at heq
     exact ha (heq ▸ hr p q h e1)
    ·simp only [e1, e2, if_false] at heq ⊢
     have e3 := hf'.rect p q p' q' h h' heq
     have : ¬ f' p q' = z := fun e => e1 (e3.symm.trans e)
     simp only [this, if_false]
     exact e3
theorem Qdq (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) : ∀ (ws : List W) (acc : List ℕ) (a b : ℕ), ∃ A B,
  covK g k ws acc a b = k ((ws.map g).reverse ++ acc) A B ∧
  (∀ r, A.testBit r = true ↔ a.testBit r = true ∨ ∃ w ∈ ws, (g w).testBit r = true) ∧
  (∀ r, B.testBit r = false → b.testBit r = false ∧ (a.testBit r = true → ∀ w ∈ ws, (g w).testBit r = false) ∧
   ∀ w ∈ ws, ∀ w' ∈ ws, (g w).testBit r = true → (g w').testBit r = true → w = w')
 | [], acc, a, b => ⟨a, b, rfl, by simp, by simp⟩
 | w :: ws, acc, a, b => by
  obtain ⟨A, B, h1, h2, h3⟩ := Qdq g k ws (g w :: acc) (Nat.lor a (g w)) (Nat.lor b (Nat.land a (g w)))
  refine ⟨A, B, ?_, ?_, ?_⟩
  ·have e : covK g k (w :: ws) acc a b = stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' =>
    stT (Nat.lor a x) fun a' => covK g k ws (x :: acc) a' b' := rfl
   rw [e, QaZ, QaZ, QaZ, h1]; simp
  ·intro r
   rw [h2, QaY, Bool.or_eq_true]
   simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  ·intro r hr
   obtain ⟨g1, g2, g3⟩ := h3 r hr
   rw [QaY, Bool.or_eq_false_iff, QaK] at g1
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
theorem Qc7 {n d U : ℕ} (hd : 0 < d) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r) :
  ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), (xs.map Prod.fst).Nodup →
   (∀ p ∈ xs, ∀ r, p.2.testBit r = true → U.testBit r = true → r < n * d ∧ F r = p.1) →
   (∀ p ∈ xs, ∀ r, acc.testBit r = true → F r ≠ p.1) →
   hDis d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) U (xs.map Prod.snd) acc = true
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
   have hh : ∀ r, (Nat.land (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) (Nat.land p.2 U))).testBit r = true → F r = p.1 := by
    intro r h
    rw [QaK, Bool.and_eq_true] at h
    obtain ⟨_, r1, e1, b1⟩ := Qec hd h.1
    obtain ⟨_, r2, e2, b2⟩ := Qeo hd h.2
    rw [QaK, Bool.and_eq_true] at b1 b2
    obtain ⟨l1, f1⟩ := h1 p List.mem_cons_self r1 b1.1 b1.2
    obtain ⟨l2, f2⟩ := h1 p List.mem_cons_self r2 b2.1 b2.2
    have := hr r1 r2 l1 l2 (f1.trans f2.symm)
    rw [e1, e2, Nat.mul_comm, Nat.div_add_mod] at this
    exact this.trans f1
   have hz : Nat.beq (Nat.land acc (Nat.land (rowS d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (Qaf d n) (Nat.land p.2 U)))) 0 = true := by
    by_contra hc
    obtain ⟨r, hr'⟩ := bne0 (Bool.eq_false_iff.mpr hc)
    rw [QaK, Bool.and_eq_true] at hr'
    exact h2 p List.mem_cons_self r hr'.1 (hh r hr'.2)
   rw [hz]
   show stT _ _ = true
   rw [QaZ]
   refine Qc7 hd F hr xs _ hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
   intro q hq r h
   rw [QaY, Bool.or_eq_true] at h
   rcases h with h | h
   ·exact h2 q (List.mem_cons_of_mem _ hq) r h
   ·intro he
    exact hn.1 (List.mem_map.mpr ⟨q, hq, by rw [← he, hh r h]⟩)
  ·exact Qc7 hd F hr xs acc hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
theorem QcX {n d : ℕ} (hd : 0 < d) {ws : List W} {g : W → ℕ} (hnd : (ws.map W.tt).Nodup) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r)
  (hB : ∀ w ∈ ws, ∀ r, (g w).testBit r = true → r < n * d)
  (hO : ∀ r < n * d, ∃ w ∈ ws, w.tt = F r ∧ (g w).testBit r = true) :
  covK g (rEnd d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1) (Qal n d) (Qaf d n)) ws [] 0 0 = true := by
 obtain ⟨A, B, h1, h2, h3⟩ := Qdq g (rEnd d (Nat.xor (Qal n d) (QaD n d)) (QaD n d) (Nat.sub (Nat.pow 2 d) 1)
  (Qal n d) (Qaf d n)) ws [] 0 0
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
 apply Qc7 hd F hr
 ·rw [List.map_reverse, List.nodup_reverse]; simpa [Function.comp_def] using hnd
 ·intro p hp r h hU
  rw [List.mem_reverse, List.mem_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hl := hB w hw r h
  rw [QbN, Bool.and_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨w0, hw0, e0, b0⟩ := hO r hl
  have := (h3 r hU.2).2.2 w hw w0 hw0 h b0
  exact ⟨hl, by rw [← e0, this]⟩
 ·intro p _ r h; simp at h
theorem Qm9 {D U : ℕ} (w : W) (r : ℕ) : (gCol D U w).testBit r =
    (((gPos D w).testBit r && !((Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) != 0)) ||
     ((Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r && !((Nat.land (gPos D w) U) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gCol vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not]
  cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 <;> simp [QaY]
theorem Qit {D V : ℕ} (g : W → ℕ) (w : W) (r : ℕ) : (gNx D V g w).testBit r =
    ((((g w).testBit r && (gPos D w).testBit r) && !((Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) != 0)) ||
     (((g w).testBit r && (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r) && !((Nat.land (Nat.land (g w) (gPos D w)) V) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gNx vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not, QaZ, ← QaK, ← QaK]
  cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight w.s0 D)) V) 0 <;>
    cases Nat.beq (Nat.land (Nat.land (g w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) V) 0 <;> simp [QaY]
theorem rr_of {M t k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W} {zs : List ℕ} (hnd : (ws.map W.tt).Nodup)
  (hf : ∀ v ∈ ws, WWF M (QaN M t (List.range 36)) lanes v)
  (hp : ∀ pq ∈ QaN M t (List.range 36), PQ M t pq.1 pq.2)
  (h : Qan (bopM M) (uopM M) t zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k)
  (hQ : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (QaN M t (List.range 36)) (ws.map W.tt).toFinset)) :
  Qdm (2 ^ (QaN M t (List.range 36)).length - 1) M t k ws = true := by
 have hcard : (ws.map W.tt).toFinset.card = ws.length := by
  rw [List.toFinset_card_of_nodup hnd, List.length_map]
 have hc := QaA h
 rw [hcard] at hc
 have e0 : QaE M t (List.range 36) = Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36)) := rfl
 have b1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (preD (Qbd M t (List.range 36)).length (QaX M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36)))[r].1 !=
    w.tt.testBit (Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaJ (Qcl (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdC] at this
  exact this
 have b0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (preD (Qbd M t (List.range 36)).length (QaX M t (List.range 36)).length + r) =
   if h : r < (Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36))).length then
   (w.tt.testBit (Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36)))[r].1 &&
    !w.tt.testBit (Qav (Qbd M t (List.range 36)) (QaX M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := QaB (Qcl (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← QdC] at this
  exact this
 have pq : ∀ p ∈ Qbd M t (List.range 36), ∀ q ∈ QaX M t (List.range 36), PQ M t p q := by
  intro p hp q hq
  simp only [Qbd, QaX, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp hq
  exact ⟨hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩
 generalize hD : preD (Qbd M t (List.range 36)).length (QaX M t (List.range 36)).length = D at b1 b0

 have key : 0 < (QaX M t (List.range 36)).length → ∀ f pol, Own M t (ws.map W.tt).toFinset f pol →
   ((∀ w, pol w = true) → rrG Qe7 M t ws = true) ∧ rrG Qe6 M t ws = true := by
  intro hd f pol ho
  have hb : Nat.ble 1 (QaX M t (List.range 36)).length = true := Nat.ble_eq.mpr hd
  unfold rrG Qe7 Qe6
  simp only [QaZ]
  rw [hb, hD]
  generalize hps : Qbd M t (List.range 36) = ps at b1 b0 pq hd
  generalize hns : QaX M t (List.range 36) = ns at b1 b0 pq hd
  have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (Qav ps ns).length,
    (Qav ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∧
    PQ M t (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
   have b : r % ns.length < ns.length := Nat.mod_lt _ hd
   have e := Qb6 a b
   have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
   rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
   exact ⟨by rw [QaI]; exact hr, by congr 1; exact er.symm, pq _ (List.getElem_mem a) _ (List.getElem_mem b)⟩
  have lt0 : ∀ w ∈ ws, ∀ r, (gPos D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gPos, QbY, b0 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaI]; exact hc)] at hr; exact Bool.noConfusion hr
  have lt1 : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gAll, QbY, b1 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [QaI]; exact hc)] at hr; exact Bool.noConfusion hr
  have e0 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gPos D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := hpair r hr
   rw [gPos, QbY, b0 w hw, dite_eq_left h, e]
  have e1 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gAll D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) != w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := hpair r hr
   rw [gAll, QbY, b1 w hw, dite_eq_left h, e]
  have em : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = ((gAll D w).testBit r ^^ (gPos D w).testBit r) := by
   intro w _ r; rw [QbY, Qe4, gAll, gPos, QbY, QbY]
  have hrect : ∀ r r', r < ps.length * ns.length → r' < ps.length * ns.length →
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
   exact ho.rect _ _ _ _ (hpair r h).choose_spec.2 (hpair r' h').choose_spec.2 e
  have own : ∀ r < ps.length * ns.length, ∃ w ∈ ws, w.tt = f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) ∧
    QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   obtain ⟨m, q⟩ := ho.mem _ _ (hpair r hr).choose_spec.2
   rw [List.mem_toFinset, List.mem_map] at m
   obtain ⟨w, hw, e⟩ := m
   exact ⟨w, hw, e, by rw [e]; exact q⟩
  constructor
  ·intro hpol
   refine QcX hd hnd (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) hrect lt0 ?_
   intro r hr
   obtain ⟨w, hw, e, q⟩ := own r hr
   refine ⟨w, hw, e, ?_⟩
   rw [hpol] at q
   rw [e0 w hw r hr, q.1, q.2]; rfl
  ·obtain ⟨A, B, c1, c2, c3⟩ := Qdq (gAll D) (fun _ a b => stT (ndf a b) fun U =>
    Bool.rec (motive := fun _ => Bool) false
     (covK (gCol D U) (fun _ a b => stT (ndf a b) fun V => covK (gNx D V (gCol D U)) (rEnd ns.length (Nat.xor (Qal ps.length ns.length) (QaD ps.length ns.length)) (QaD ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qaf ns.length ps.length)) ws [] 0 0) ws [] 0 0)
     (covK (gCol D U) (rEnd ns.length (Nat.xor (Qal ps.length ns.length) (QaD ps.length ns.length)) (QaD ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qaf ns.length ps.length)) ws [] 0 0)) ws [] 0 0
   show covK (gAll D) _ ws [] 0 0 = true
   simp only [QaZ] at c1 ⊢
   rw [c1]
   have un : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → (ndf A B).testBit r = true →
     r < ps.length * ns.length ∧ QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    have hl := lt1 w hw r h
    rw [QbN, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, hw0, _, q⟩ := own r hl
    have b : (gAll D w0).testBit r = true := by
     rw [e1 w0 hw0 r hl, q.1, q.2]; cases pol w0.tt <;> rfl
    rw [(c3 r hU.2).2.2 w hw w0 hw0 h b]
    exact ⟨hl, q⟩
   have nz : ∀ x : ℕ, (x != 0) = true → ∃ r, x.testBit r = true := fun x hx =>
    Nat.exists_testBit_of_ne_zero (by simpa using hx)
   have hb2 : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → r < ps.length * ns.length := by
    intro w hw r h
    rw [Qm9, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    ·exact lt0 w hw r h.1
    ·rw [em w hw] at h
     cases h1 : (gAll D w).testBit r
     ·rw [h1, Bool.false_xor] at h; exact lt0 w hw r h.1
     ·exact lt1 w hw r h1
   have ho2 : ∀ r < ps.length * ns.length, ∃ w ∈ ws, w.tt = f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) ∧
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) ∧ (gCol D (ndf A B) w).testBit r = true := by
    intro r hr
    obtain ⟨w, hw, e, q⟩ := own r hr
    refine ⟨w, hw, e, q, ?_⟩
    rw [Qm9]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (gPos D w) (ndf A B) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaK, Bool.and_eq_true] at h1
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
      rw [QaK, Bool.and_eq_true, em w hw] at h1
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
   have g2 := QcX hd hnd (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) hrect hb2 (fun r hr => by
    obtain ⟨w, hw, e, _, b⟩ := ho2 r hr; exact ⟨w, hw, e, b⟩)
   rw [g2]
   obtain ⟨A', B', c1', _, c3'⟩ := Qdq (gCol D (ndf A B)) (fun _ a b => stT (ndf a b) fun V =>
    covK (gNx D V (gCol D (ndf A B))) (rEnd ns.length (Nat.xor (Qal ps.length ns.length) (QaD ps.length ns.length)) (QaD ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (Qal ps.length ns.length) (Qaf ns.length ps.length)) ws [] 0 0) ws [] 0 0
   show covK (gCol D (ndf A B)) _ ws [] 0 0 = true
   simp only [QaZ] at c1' ⊢
   rw [c1']
   have un' : ∀ w ∈ ws, ∀ r, (gCol D (ndf A B) w).testBit r = true → (ndf A' B').testBit r = true →
     QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    rw [QbN, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, hw0, _, q, b⟩ := ho2 r (hb2 w hw r h)
    rw [(c3' r hU.2).2.2 w hw w0 hw0 h b]
    exact q
   refine QcX hd hnd (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) hrect ?_ ?_
   ·intro w hw r h
    rw [Qit, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h <;> exact hb2 w hw r h.1.1
   ·intro r hr
    obtain ⟨w, hw, e, q, b⟩ := ho2 r hr
    refine ⟨w, hw, e, ?_⟩
    rw [Qit, b, Bool.true_and, Bool.true_and]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (gPos D w)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaK, QaK, Bool.and_eq_true, Bool.and_eq_true] at h1
      have s0 := h1.1.2
      rw [e0 w hw r1 (hb2 w hw r1 h1.1.1), Bool.and_eq_true, Bool.not_eq_true'] at s0
      have := (un' w hw r1 h1.1.1 h1.2).1
      rw [hq, s0.1] at this; exact Bool.noConfusion this
     rw [z, em w hw, e1 w hw r hr, e0 w hw r hr, q.1, q.2]; simp
    ·rw [hq] at q
     have z : (Nat.land (Nat.land (gCol D (ndf A B) w) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)) (ndf A' B') != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [QaK, QaK, Bool.and_eq_true, Bool.and_eq_true, em w hw] at h1
      have l1 := hb2 w hw r1 h1.1.1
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
 unfold Qdm
 rw [QaZ]
 cases h0 : Nat.beq (Nat.succ k) (lenW ws)
 ·cases h1 : Nat.beq k (lenW ws)
  ·exact QeX hf hQ
  ·cases h2 : Nat.beq (Qau false ws) (2 ^ (QaN M t (List.range 36)).length - 1)
   ·apply nd; intro hd
    rw [QdI, Nat.beq_eq] at h1

    have ex : ∃ pq ∈ QaN M t (List.range 36), ∀ w ∈ ws, ¬ QDir true w.tt pq.1 pq.2 := by
     by_contra hc
     push_neg at hc
     have : Qau false ws = 2 ^ (QaN M t (List.range 36)).length - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [QbD, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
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
    obtain ⟨pq', hpq, hno⟩ := ex
    have hm : ∀ w ∈ (ws.map W.tt).toFinset, ¬ QDir true w pq'.1 pq'.2 := by
     intro w hw
     rw [List.mem_toFinset, List.mem_map] at hw
     obtain ⟨u, hu, rfl⟩ := hw
     exact hno u hu
    by_cases hz : zs.length = k
    ·obtain ⟨f, pol, ho⟩ := own1 (hp _ hpq) h (by rw [hcard]; omega) hm
     exact (key hd f pol ho).2
    ·obtain ⟨f, ho⟩ := own0 h (by rw [hcard]; omega)
     obtain ⟨m, q⟩ := ho.mem _ _ (hp _ hpq)
     exact (hm _ m q).elim
   ·rfl
 ·rw [QdI, Nat.beq_eq] at h0
  apply nd; intro hd
  obtain ⟨f, ho⟩ := own0 h (by rw [hcard]; omega)
  exact (key hd f _ ho).1 (fun _ => rfl)
theorem QdW {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (ht0 : target ≠ 0) (ht1 : target ≠ M)
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  (hpLayout : pairs = QaN M target (List.range 36))
  (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbF (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
   (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
   QbM avM_fn lanes k pz ws →
   QbV (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k →
   Qct M target (M ^^^ target) (2 ^ pairs.length - 1) (Qap lanes.length) k ls pz ws = true := by
 intro k; induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x, rfl, hx⟩ := Qba hnd hpor
  simp [Qct, Qd7, hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   exact Qcb hnd (QaF hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    exact Qdf hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (QaF hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    change (Qeh (2 ^ pairs.length - 1) M target (k + 3) ws && Qfr M target (2 ^ pairs.length - 1) (Qap lanes.length) (k + 2)
     (Qct M target (M ^^^ target) (2 ^ pairs.length - 1) (Qap lanes.length) (k + 2)) ls pz ws) = true
    rw [Bool.and_eq_true]
    constructor
    ·have hcard : (ws.map W.tt).toFinset.card = ws.length := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
     subst hpLayout
     refine (QeW _ _ _ _ _).trans (rr_of hnd hwf hp (QaF hpor) hle fun hq => ?_)
     rw [QdI, Nat.beq_eq] at hq
     exact QeT hp (QaF hpor) (by omega)
    ·have hst := Qe5 M target (2 ^ pairs.length - 1) (Qap lanes.length) (k + 2)
      (Qct M target (M ^^^ target) (2 ^ pairs.length - 1) (Qap lanes.length) (k + 2)) ⟨ls, pz, ws⟩
     rw [hst, Bool.or_eq_true]
     by_cases hg : ws.map W.tt = [target]
     ·left; simp [Qd7, hg]
     ·right; rw [List.any_eq_true]
      obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := Qff hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def QaS (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * QaS tt rest
def QaR (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * QaR tt rest
lemma Qc3 (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdK (QaS tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
 induction lanes with
 | nil => exact ⟨by simp [QaS], fun l hl => by simp at hl⟩
 | cons p rest ih =>
  unfold QaS
  have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qay]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaS tt rest) % 64 =
      (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
    rw [hm]; refine ⟨hbit, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa6] using he
   | succ l =>
    rw [Qaz]
    have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * QaS tt rest) / 64 =
      QaS tt rest := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qc2 (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  QdK (QaR tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
 induction lanes with
 | nil => exact ⟨by simp [QaR], fun l hl => by simp at hl⟩
 | cons p rest ih =>
  unfold QaR
  have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [Qay]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaR tt rest) % 64 =
      (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
    rw [hm]; refine ⟨hbit, fun he => ?_⟩
    simpa [Nat.beq_eq, Qa6] using he
   | succ l =>
    rw [Qaz]
    have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * QaR tt rest) / 64 =
      QaR tt rest := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Qfe {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
  sumC ws < 64 ^ lanes.length ∧
  ∀ l < lanes.length, Qag (sumC ws) l = Qam ws l ∧ Qam ws l ≤ ws.length := by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, Qam, Qcn], by simp [Qam]⟩⟩
 | cons w rest ih =>
  have hwf_w := hwf w (by simp)
  have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
  have hc_bl := QaP hwf_w
  have hadd := QbR lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
   have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
   simp only [List.length_cons] at hlen; omega)
  refine ⟨hadd.1, fun l hl => ?_⟩
  change Qag (w.c + sumC rest) l = Qag w.c l + Qam rest l ∧
   Qag w.c l + Qam rest l ≤ rest.length + 1
  rw [hadd.2 l hl, (hl_r l hl).1]
  have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
  exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def Qah : ℕ := 13850747026
lemma Qis : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma Qbm (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
 rw [Qis, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def QmQ (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map QmQ
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def QeM (M k : ℕ) : Prop := ¬ QbF (bopM M) (uopM M) (Qah &&& M) k (avM M)
def Qd8 (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
 Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
 Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (QaS w.tt lanes) && Nat.beq w.b (QaR w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOf pairs w
 let hi := hiOf pairs w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaS w lanes
 let b := QaR w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def Qbb : List ℕ → List ℕ → List ℕ
 | [], acc => acc.reverse
 | x :: xs, acc => if acc.contains x then Qbb xs acc else Qbb xs (x :: acc)
lemma Qfo {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (h : Qd8 M pairs lanes w = true) : WWF M pairs lanes w := by
 unfold Qd8 at h
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Qa6, QaO, Qd4] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
 refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
 ·rw [ha]; exact Qc3 w.tt lanes
 ·rw [hb]; exact Qc2 w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem QeG (W : List (List Bool)) (i r : ℕ) :
  (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem QaU (W : List (List Bool)) (i r : ℕ) :
  (beh W i).testBit r = (W.getD r []).getD i false := by
 rw [beh, Qcw, QeG]
theorem Qdu {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
 exact List.getElem_mem h
theorem Qdv {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
 simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem QeE {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
  (step w g).getD i false = w.getD i false := by
 simp only [step, List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 ·rw [List.getElem?_append_left h]
 ·rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem QeF {w : List Bool} {g : Gate} :
  (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
 simp [step, List.getD_eq_getElem?_getD]
theorem QdH (W : List (List Bool)) (g : Gate) (r : ℕ) :
  (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < W.length
 ·simp [h]
 ·simp [h]
theorem Qe1 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
  (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaU, QaU, QdH]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]; rw [QeE (by rw [hl _ (Qdu h)]; exact hi)]
 ·simp only [h, ↓reduceIte]; rw [Qdv (Nat.le_of_not_lt h)]
theorem Qfp {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
  (hi : L ≤ i) : beh W i = 0 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaU, Nat.zero_testBit]
 by_cases h : r < W.length
 ·exact List.getD_eq_default _ _ (by rw [hl _ (Qdu h)]; exact hi)
 ·rw [Qdv (Nat.le_of_not_lt h)]; rfl
theorem QlU {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
  (beh W i).testBit r = false := by
 rw [QaU, Qdv (by omega)]; rfl
lemma QeC {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_land, Qbm]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma Qfb {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Qbm]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def QeV (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem Qb8 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (g : Gate) (z : ℕ)
  (hz : ∀ r, (r < NM → z.testBit r =
    g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
   (NM ≤ r → z.testBit r = false)) :
  beh (W.map (fun w => step w g)) L = z := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [QaU, QdH]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]
  have := QeF (w := W.getD r []) (g := g)
  rw [hl _ (Qdu h)] at this
  rw [this, (hz r).1 (hN ▸ h)]
 ·simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem Qfm {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, Qaw CELL_FULL av (beh W i))
  (g : Gate) (hg : QeV g) :
  ∃ z, (Qaw CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
    (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
   beh (W.map (fun w => step w g)) L = z := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨hop, hlen⟩ := hg
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi := QlU hN
 have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [Qbm]; simp; omega
 have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [Qbm]; simp; omega
 match inputs, hlen with
 | [], _ =>
  rcases hop with rfl | rfl | rfl
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qb8 hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  ·refine ⟨0, Or.inl (Or.inl rfl), Qb8 hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), Qb8 hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
 | [i], _ =>
  rcases hop with rfl | rfl | rfl
  ·refine ⟨beh W i, Or.inl (hinv i), Qb8 hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], hi i r⟩
  ·refine ⟨beh W i, Or.inl (hinv i), Qb8 hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], hi i r⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qb8 hl hN _ _ ?_⟩
   ·rcases hinv i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases hz0 : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl hz0)
     ·by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl hz1))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, QaU, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
 | [i, j], _ =>
  rcases hop with rfl | rfl | rfl
  ·refine ⟨beh W i &&& beh W j, ?_, Qb8 hl hN _ _ ?_⟩
   ·by_cases hz0 : beh W i &&& beh W j = 0
    ·exact Or.inl (Or.inl hz0)
    ·by_cases hz1 : beh W i &&& beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl hz1))
     ·rcases hinv i with hi0 | hi1 | him
      ·simp [hi0] at hz0
      ·left; rw [hi1, Nat.and_comm, QeC (hi j)]; exact hinv j
      ·rcases hinv j with hj0 | hj1 | hjm
       ·simp [hj0] at hz0
       ·left; rw [hj1, QeC (hi i)]; exact hinv i
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.and_self]; exact hinv j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], fun hr => by simp [hi i r hr]⟩
  ·refine ⟨beh W i ||| beh W j, ?_, Qb8 hl hN _ _ ?_⟩
   ·by_cases hz0 : beh W i ||| beh W j = 0
    ·exact Or.inl (Or.inl hz0)
    ·by_cases hz1 : beh W i ||| beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl hz1))
     ·rcases hinv i with hi0 | hi1 | him
      ·left; rw [hi0, Nat.zero_or]; exact hinv j
      ·rw [hi1, Nat.or_comm, Qfb (hi j)] at hz1; exact absurd rfl hz1
      ·rcases hinv j with hj0 | hj1 | hjm
       ·left; rw [hj0, Nat.or_zero]; exact hinv i
       ·rw [hj1, Qfb (hi i)] at hz1; exact absurd rfl hz1
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.or_self]; exact hinv j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [QaU, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, Qb8 hl hN _ _ ?_⟩
   ·rcases hinv i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases hz0 : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl hz0)
     ·by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl hz1))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, QaU, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
 | _ :: _ :: _ :: _, h => simp at h
def Qdt (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem Qfg (gs : List Gate) :
  ∀ W, Qdt gs W = W.map (fun w => gs.foldl step w) := by
 induction gs with
 | nil => intro W; simp [Qdt]
 | cons g gs ih => intro W; show Qdt gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem Qfq (gs : List Gate) (hg : ∀ g ∈ gs, QeV g)
  (ht0 : Qah ≠ 0) (ht1 : Qah ≠ CELL_FULL) :
  ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
   (∀ i, Qaw CELL_FULL av (beh W i)) → ∀ o, beh (Qdt gs W) o = Qah →
   QbF (bopM CELL_FULL) (uopM CELL_FULL) Qah gs.length av := by
 induction gs with
 | nil =>
  intro L W av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  ·exact absurd h0 ht0
  ·exact absurd h1 ht1
  ·exact hmem
 | cons g gs ih =>
  intro L W av hl hN hinv o ho
  obtain ⟨z, hz, hbz⟩ := Qfm hl hN av hinv g (hg g (by simp))
  have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
   intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
  have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
  ·have hinv' : ∀ i, Qaw CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [hbz]; exact hin
    ·rw [Qe1 hl g hi]; exact hinv i
   exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
  ·have hinv' : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe1 hl g hi]
     rcases hinv i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
    ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
  ·have hinv' : ∀ i, Qaw CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [Qe1 hl g hi]
     rcases hinv i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inr ⟨a, ha, z, hz,
    ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Qm7 : X_FULL.length = NM := by decide +kernel
lemma Qir : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma QbX : Qah ≠ 0 ∧ Qah ≠ CELL_FULL ∧ Qah &&& CELL_FULL = Qah := by decide +kernel
lemma QlQ : (List.range 12).all (fun i =>
  let x := beh X_FULL i
  Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma QlR : enc (allCells.map (fun p => (13850747026 : ℕ).testBit (6 * p.1.val + p.2.val))) = Qah := by decide +kernel
def QaL (i j w : Nat) : Nat :=
 if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem Qdc (i j w k : Nat) :
  (QaL i j w).testBit k = w.testBit (Equiv.swap i j k) := by
 by_cases eqij : i = j
 ·subst j
  simp [QaL]
 by_cases ki : k = i
 ·subst k
  simp only [Equiv.swap_apply_left]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaL, if_pos h] using h
  ·simp only [QaL, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.true_or]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 by_cases kj : k = j
 ·subst k
  simp only [Equiv.swap_apply_right]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [QaL, if_pos h] using h.symm
  ·simp only [QaL, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.or_true]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 ·rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  unfold QaL
  split
  ·rfl
  ·simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
    Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def Qaj : List (Nat × Nat) → Nat → Nat
 | [], w => w
 | (i,j)::xs, w => QaL i j (Qaj xs w)
def Qb5 : List (Nat × Nat) → Equiv.Perm Nat
 | [] => Equiv.refl _
 | (i,j)::xs => (Equiv.swap i j).trans (Qb5 xs)
theorem Qa7 (xs : List (Nat × Nat)) (w k : Nat) :
  (Qaj xs w).testBit k = w.testBit (Qb5 xs k) := by
 induction xs generalizing k with
 | nil => rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Qdc i j _ k).trans (ih _)
theorem Qdh (xs : List (Nat × Nat)) : Function.Injective (Qaj xs) := by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩ := (Qb5 xs).surjective k
 simpa only [Qa7] using congrArg (fun z : Nat => z.testBit j) eq
theorem Qdi (xs : List (Nat × Nat)) (a b : Nat) :
  Qaj xs (a &&& b) = Qaj xs a &&& Qaj xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa7, Nat.testBit_land]
theorem QdF (xs : List (Nat × Nat)) (a b : Nat) :
  Qaj xs (a ||| b) = Qaj xs a ||| Qaj xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa7, Nat.testBit_lor]
theorem Qdg (xs : List (Nat × Nat)) (a b : Nat) :
  Qaj xs (a ^^^ b) = Qaj xs a ^^^ Qaj xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [Qa7, Nat.testBit_xor]
theorem Qc0 (xs : List (Nat × Nat)) : Qaj xs 0 = 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [Qa7]
theorem QcM (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
  QbF (bopM m) (uopM m) g k s →
  QbF (bopM (Qaj xs m)) (uopM (Qaj xs m))
   (Qaj xs g) k (s.image (Qaj xs)) := by
 let f := Qaj xs
 have fi : Function.Injective f := Qdh xs
 have z0 : f 0 = 0 := Qc0 xs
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
    ·exact Finset.mem_insert.mpr (Or.inl (Qdi xs a b))
    ·rcases Finset.mem_singleton.mp h with rfl
     exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (QdF xs a b)))
   ·simpa only [Finset.image_insert] using ih _ next
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
    ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_singleton.mp member with rfl
    exact Finset.mem_singleton.mpr (Qdg xs m a)
   ·simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Qaq (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
 ¬ QbF (bopM M) (uopM M) (Qah &&& M) k (avMA M A)
def Qef : List ℕ → ℕ → List ℕ
 | [], _ => []
 | x :: xs, am => if am % 2 = 1 then x :: Qef xs (am / 2) else Qef xs (am / 2)
def inpA (am : ℕ) : List ℕ := Qef INP_ALL am
theorem Qdd {M k : ℕ} (h : Qaq M INP_ALL k) : QeM M k := h
theorem QiB {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
 intro x hx
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
 exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem Qcx {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
  (h' : Qaq M A' k) : Qaq M A k :=
 fun hb => h' (Qbo hb (QiB h))
theorem QbO {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
  (h' : Qaq M A' k) : Qaq M A k :=
 Qcx (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def Qbx (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
 ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
  ¬ QbV (bopM M) (uopM M) (Qah &&& M) 0 zs S
theorem Qbh {M K : ℕ} {A : List ℕ} (h : Qbx M A K []) :
  Qaq M A K := by
 intro hb
 obtain ⟨zs, hle, S, hS, hpor⟩ := Qd0 hb
 exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem QdP (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
  (hA : A.all (fun a => a == w || A'.contains a) = true)
  (h1 : Qbx M A' K req) (h2 : Qbx M A K (w :: req)) : Qbx M A K req := by
 intro zs S hle hS hreq hpor
 by_cases hw : w &&& M ∈ S
 ·refine h2 zs S hle hS ?_ hpor
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr'
  ·exact hw
  ·exact hreq r hr'
 ·refine h1 zs S hle ?_ hreq hpor
  intro x hx
  have hxA := hS hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
  refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
  have hb := List.all_eq_true.mp hA a ha
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
  rcases hb with rfl | hmem
  ·exact absurd hx hw
  ·exact hmem
def Qde (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def Qch (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let pairs := QaN M target (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbb raw []).map (mkW pairs lanes)
def Qcr (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) : Bool :=
 let pairs := QaN M target (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq target (Nat.land Qah M) && !Nat.beq target 0 && !Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2 ^ pairs.length - 1) &&
 Nat.beq guard (Qap lanes.length) &&
 Nat.beq binit (QaM K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qah p.1) 0 && !Nat.beq (Nat.land Qah p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (Qd8 M pairs lanes) &&
 A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem QdV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
  {A req : List ℕ}
  (hchk : Qcr M target ngoal m60 guard binit K lanes inpw A = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (hRoots : ((inpw.sublists.filter (fun l => Qde M req l && QbP m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun s => !Qct M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
  Qbx M A K req := by
 unfold Qcr at hchk
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, Qa6, Qd4,
  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
  hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
 have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
 have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
 let pairs := QaN M target (List.range NM)
 have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ target.testBit pq.2 = false := Qea M target (List.range NM)
 have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ QbF (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
  have htp_eq : target &&& p.1 = Qah &&& p.1 := by
   rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
  refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
  ·rw [htp_eq]; intro he; simp [he] at htp0
  ·rw [htp_eq]; intro he; simp [he] at htp1
  ·rw [htp_eq]; exact hL p hp
 have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
  intro p hp
  have hc := hL_chk p hp
  exact ⟨hc.1.2, hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l := inpw.filter (fun w => decide (w.tt ∈ S))
 have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
 have hl_nd : (l.map W.tt).Nodup := by
  have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
  Qfo (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs : (l.map W.tt).toFinset = S := by
  ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  ·rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
  ·intro hxS
   have hx_av := hS_sub hxS
   simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
   rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
   rcases hcov_inpw u hu_in with (h0 | h1) | hmem
   ·exact absurd h0 hx0
   ·exact absurd h1 hx1
   ·obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
    exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
 have hpor' : QbV (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
 have htr' := QaF hpor'
 have hcard_l : l.length ≤ K + 1 := by
  have := QaA htr'
  rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
 have hbi := Qc1 K lanes (by omega)
  (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
 have hsc := Qfe hwf_l (by omega)
 have hsub_bi := Qak lanes.length (QaM K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
  have := hL_bnd _ hmem
  rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
 have hinv_l : QbM (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
  rw [hbinit]
  refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
  have hlp := hL_props _ hmem
  have hlb := hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
  have hsl := (hsc.2 idx hidx).2
  refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
  intro w hw
  have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
  obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
   rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
  rw [hwm]
  by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
  ·exact Or.inl h0
  ·by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
   ·exact Or.inr (Or.inl h1)
   ·exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
 have hgd_l : (binit - sumC l) &&& guard = guard := by
  rw [hguard]
  exact QbE (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne : l.isEmpty = false := by
  cases hl : l
  ·exfalso
   have h1 := Qbi hpairs hwf_l htr'
   rw [hl, Qb2] at h1
   have hp_pos : 0 < pairs.length := by
    have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
     by_contra hall; push Not at hall
     apply ht0; apply Nat.eq_of_testBit_eq; intro b
     rw [Nat.zero_testBit]
     by_cases hb' : b < NM
     ·by_cases hMb : M.testBit b = true
      ·exact Bool.eq_false_iff.mpr (hall b hb' hMb)
      ·have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
       rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
     ·have hMb : M.testBit b = false := by
       have := congrArg (fun n => n.testBit b) hM_sub
       rw [Nat.testBit_land, Qbm] at this; simp [hb'] at this; exact this
      rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
    have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
     by_contra hall; push Not at hall
     apply ht1; apply Nat.eq_of_testBit_eq; intro b
     by_cases hb' : b < NM
     ·by_cases hMb : M.testBit b = true
      ·have htb : target.testBit b = true := by
        cases h : target.testBit b
        ·exact absurd h (hall b hb' hMb)
        ·rfl
       rw [htb, hMb]
      ·have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
       rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
     ·have hMb : M.testBit b = false := by
       have := congrArg (fun n => n.testBit b) hM_sub
       rw [Nat.testBit_land, Qbm] at this; simp [hb'] at this; exact this
      rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
    obtain ⟨p, hp1, hp2, hp3⟩ := hpos
    obtain ⟨q, hq1, hq2, hq3⟩ := hneg
    have hmem : (p, q) ∈ pairs := by
     simp only [pairs, QaN, List.mem_append]
     right
     simp only [QaE, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true']
     exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
    exact List.length_pos_of_mem hmem
   have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
   omega
  ·rfl
 have hok : QbP m60 guard binit K l = true := by
  unfold QbP
  simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Qa6]
  refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
  ·rw [hm60]
   cases hlen : Nat.beq l.length (K + 1)
   ·simp only [Bool.not_false]; exact Qbi hpairs hwf_l htr'
   ·simp only [Bool.not_true]; exact Qbj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  ·split_ifs with h
   ·rw [hm60]; exact Qce hpairs hl_nd hwf_l htr' hzs_le h
   ·rfl
 have hreq_l : Qde M req l = true := by
  simp only [Qde, List.all_eq_true, Qa6, List.contains_iff_mem]
  intro r hr
  have hrS := hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root : l ∈ inpw.sublists.filter (fun l => Qde M req l && QbP m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
 have h1 := QdW (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
  (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal, ← hm60, ← hguard] at h1
 have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
 change !Qct M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
 cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
  (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem QmK (i j w : ℕ) : swF i j w = QaL i j w := by
 have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
  intro a
  change 1 &&& (w >>> a) = _
  rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
 unfold swF QaL
 rw [key i, key j]
 cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Ql1 (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = Qaj xs w := by
 induction xs with
 | nil => rfl
 | cons p xs ih =>
  obtain ⟨i, j⟩ := p
  change swF i j (pgF xs w) = QaL i j (Qaj xs w)
  rw [QmK, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
 !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
 Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land Qah M)) (Nat.land Qah M') &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem Qfd (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
  (hc : tbC xs M M' A A' = true) (h : Qaq M' A' k) : Qaq M A k := by
 intro hb
 simp only [tbC, Bool.and_eq_true, Nat.beq_eq, Ql1, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := QcM xs M (Qah &&& M) k (avMA M A) hb
 have hT' : Qaj xs (Qah &&& M) = Qah &&& M' := hT
 rw [hM, hT'] at hb'
 refine h (Qbo hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, Ql1] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (Qaj xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (Qaj xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def Qbn (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
 let pairs := QaN M target (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq target (Nat.land Qah M) && !Nat.beq target 0 && !Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2 ^ pairs.length - 1) &&
 Nat.beq guard (Qap lanes.length) &&
 Nat.beq binit (QaM K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land Qah p.1) 0 && !Nat.beq (Nat.land Qah p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem Qd3 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) :
  Qcr M target ngoal m60 guard binit K lanes inpw A =
   (Qbn M target ngoal m60 guard binit K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (Qd8 M (QaN M target (List.range NM)) lanes) &&
   A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
   inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem Qdb : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ Qbb xs acc ↔ y ∈ xs ∨ y ∈ acc := by
 intro xs
 induction xs with
 | nil => intro acc y; simp [Qbb]
 | cons x xs ih =>
  intro acc y
  by_cases hc : acc.contains x = true
  ·have hx : x ∈ acc := List.contains_iff_mem.mp hc
   rw [Qbb, if_pos hc, ih, List.mem_cons]
   constructor
   ·rintro (h | h)
    ·exact Or.inl (Or.inr h)
    ·exact Or.inr h
   ·rintro ((rfl | h) | h)
    ·exact Or.inr hx
    ·exact Or.inl h
    ·exact Or.inr h
  ·rw [Qbb, if_neg hc, ih, List.mem_cons, List.mem_cons]
   tauto
theorem Qd2 : ∀ (xs acc : List ℕ), acc.Nodup → (Qbb xs acc).Nodup := by
 intro xs
 induction xs with
 | nil => intro acc h; rw [Qbb]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc : acc.contains x = true
  ·rw [Qbb, if_pos hc]; exact ih acc h
  ·rw [Qbb, if_neg hc]
   exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem Qm1 (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem Qfi (pairs lanes : List (ℕ × ℕ)) :
  ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons, ih, Qm1]
theorem Qd6 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  (Qch M target lanes A).map W.tt =
   Qbb ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
 Qfi _ _ _
theorem Qfn {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
  (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
  Qd8 M pairs lanes (mkW pairs lanes y) = true := by
 have e : Qd8 M pairs lanes (mkW pairs lanes y) =
   (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
   Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
   Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
   Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
    (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
   Nat.beq (QaS y lanes) (QaS y lanes) && Nat.beq (QaR y lanes) (QaR y lanes) &&
   Nat.beq (Nat.lor (QaS y lanes) (QaR y lanes))
    (Nat.lor (QaS y lanes) (QaR y lanes))) := rfl
 rw [e, hy, h0, h1]
 simp [Nat.beq_refl]
theorem QdG {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
  (hw : w ∈ Qch M target lanes A) :
  ∃ x ∈ A, w = mkW (QaN M target (List.range NM)) lanes (Nat.land x M) ∧
   Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
 simp only [Qch, List.mem_map] at hw
 obtain ⟨y, hy, rfl⟩ := hw
 have h := (Qdb _ [] y).mp hy
 simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
 exact ⟨x, hx, rfl, h0, h1⟩
theorem Qep {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
  (h : Qbn M target ngoal m60 guard binit K lanes = true) :
  Qcr M target ngoal m60 guard binit K lanes (Qch M target lanes A) A = true := by
 rw [Qd3, h, Bool.true_and]
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
 refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
 ·rw [Qd6]; exact Qd2 _ _ List.nodup_nil
 ·intro w hw
  obtain ⟨x, _, rfl, h0, h1⟩ := QdG hw
  exact Qfn (by rw [Qa6, Qa6, Nat.and_assoc, Nat.and_self]) h0 h1
 ·intro x hx
  show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
   ((Qch M target lanes A).map W.tt).contains (Nat.land x M)) = true
  rw [Qd6]
  cases h0 : Nat.beq (Nat.land x M) 0
  ·cases h1 : Nat.beq (Nat.land x M) M
   ·simp only [Bool.false_or]
    apply List.contains_iff_mem.mpr
    apply (Qdb _ _ _).mpr
    left
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
   ·simp
  ·simp
 ·intro w hw
  obtain ⟨x, hx, rfl, _, _⟩ := QdG hw
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem QdA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (hchk : Qbn M target ngoal m60 guard binit K lanes = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (hRoots : (((Qch M target lanes A).sublists.filter
   (fun l => Qde M req l && QbP m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun s => !Qct M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
  Qbx M A K req :=
 QdV (Qep hchk) hL hRoots
lemma QiD (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
 show (w.testBit i).toNat = (w >>> i) &&& 1
 rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
 rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def QlL (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) pairs
def QlP (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) pairs
theorem QlK (pairs : List (ℕ × ℕ)) (w : ℕ) : QlL pairs w = loOf pairs w := by
 unfold loOf
 induction pairs with
 | nil => rfl
 | cons pq t ih =>
  have e : QlL (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (QlL t w)) := rfl
  rw [e, ih, ← QiD]; rfl
theorem QlO (pairs : List (ℕ × ℕ)) (w : ℕ) : QlP pairs w = hiOf pairs w := by
 unfold hiOf
 induction pairs with
 | nil => rfl
 | cons pq t ih =>
  have e : QlP (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (QlP t w)) := rfl
  rw [e, ih, ← QiD]; rfl
def mkWS (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := QlL pairs w
 let hi := QlP pairs w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := QaS w lanes
 let b := QaR w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem Qil (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS pairs lanes = mkW pairs lanes := by
 funext w; unfold mkWS mkW; simp only [QlK, QlO]
def Qc4 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let pairs := QaN M target (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (Qbb raw []).map (mkWS pairs lanes)
theorem Qfh (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  Qc4 M target lanes A = Qch M target lanes A := by
 unfold Qc4 Qch; simp only [Qil]
theorem QbK {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (hchk : Qbn M target ngoal m60 guard binit K lanes = true)
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1))
  (hRoots : (((Qc4 M target lanes A).sublists.filter
   (fun l => Qde M req l && QbP m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun s => !Qct M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
  Qbx M A K req :=
 QdA hchk hL (by rw [← Qfh]; exact hRoots)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := Qix ha hl
theorem QbT {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : Qaq M A K) :
  Qbx M A K req := by
 intro zs S hle hS _ hpor
 exact h (Qbo (Qc8 (QbQ (QaF hpor)) hle) hS)
abbrev X (m a k : ℕ) := Qaq m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := Qbx m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (m60 : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
 List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
  (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60))
  (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem Ql0 (m60 : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq m60 [] acc X out =
  Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60) := rfl
theorem QeO (m60 : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq m60 (w :: rem) acc X out =
  rq m60 rem acc X (rq m60 rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
 have h : rq m60 (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
  (fun Y => rq m60 rem acc X (rq m60 rem (w :: acc) Y out)) := rfl
 rw [h, QaZ]
theorem Qfs (m60 : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
  l ∈ out → l ∈ rq m60 rem acc X out
 | [], acc, X, out, h => by
  rw [Ql0]
  cases Nat.beq (Nat.land X m60) m60
  ·exact h
  ·exact List.mem_cons_of_mem _ h
 | w :: rem, acc, X, out, h => by
  rw [QeO]
  exact Qfs m60 l rem _ _ _ (Qfs m60 l rem _ _ _ h)
theorem QmM (m60 : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
  (∀ b, m60.testBit b = true → X.testBit b = true ∨ ∃ w ∈ t, (w.s0 ||| w.s1).testBit b = true) →
  t.reverse ++ acc ∈ rq m60 rem acc X out := by
 induction h with
 | slnil =>
  intro acc X out cov
  have e : Nat.land X m60 = m60 := by
   apply Nat.eq_of_testBit_eq; intro b
   have e1 : (Nat.land X m60).testBit b = (X.testBit b && m60.testBit b) := Nat.testBit_land X m60 b
   rw [e1]
   cases hb : m60.testBit b
   ·exact Bool.and_false _
   ·rcases cov b hb with h | ⟨w, hw, _⟩
    ·rw [h]; rfl
    ·exact absurd hw List.not_mem_nil
  rw [Ql0, Nat.beq_eq.mpr e]
  exact List.mem_cons_self
 | cons a _ ih =>
  intro acc X out cov
  rw [QeO]
  exact ih acc X _ cov
 | cons_cons a _ ih =>
  intro acc X out cov
  rw [QeO, List.reverse_cons, List.append_assoc]
  refine Qfs m60 _ _ _ _ _ (ih (a :: acc) _ out ?_)
  intro b hb
  have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
   Nat.testBit_lor X (a.s0 ||| a.s1) b
  rw [e1]
  rcases cov b hb with h | ⟨w, hw, h⟩
  ·left; rw [h]; rfl
  ·rcases List.mem_cons.mp hw with rfl | hw
   ·left; rw [h, Bool.or_true]
   ·exact Or.inr ⟨w, hw, h⟩
theorem QeA (d : Bool) (b : ℕ) : ∀ l : List W, (Qau d l).testBit b = true →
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
  ·obtain ⟨v, hv, h2⟩ := QeA d b l h
   exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def Qew (m60 : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq m60 I.reverse [] 0 []).filter p
theorem QcW {M m60 guard binit K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
  (h : ((Qew m60 I (fun l => Qde M req l && QbP m60 guard binit K l)).map g).all f = true) :
  ((I.sublists.filter (fun l => Qde M req l && QbP m60 guard binit K l)).map g).all f = true := by
 rw [List.all_eq_true] at h ⊢
 intro s hs
 obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
 obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
 refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, hl2⟩, rfl⟩)
 have hsub : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
 have hok : QbP m60 guard binit K l = true := by
  rw [Bool.and_eq_true] at hl2; exact hl2.2
 have hc : ∃ d, Qau d l = m60 := by
  unfold QbP at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨_, Nat.beq_eq.mp hok.1.2⟩
 obtain ⟨d, hd⟩ := hc
 have := QmM m60 hsub [] 0 [] (by
  intro b hb
  rw [← hd] at hb
  obtain ⟨w, hw, h2⟩ := QeA d b l hb
  exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
 rwa [List.reverse_reverse, List.append_nil] at this
def Qdp (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 let target := Qah &&& M
 let ngoal := M ^^^ target
 let m60 := 2 ^ (QaN M target (List.range NM)).length - 1
 let guard := Qap lanes.length
 let binit := QaM K lanes
 let inpw := Qc4 M target lanes A
 Qbn M target ngoal m60 guard binit K lanes &&
  (((Qew m60 inpw (fun l => Qde M req l && QbP m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qct M target ngoal m60 guard K s.ls s.pz s.ws))
theorem Qev {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
  (hL : ∀ p ∈ lanes, Qaq p.1 A (p.2 - 1)) (h : Qdp M K lanes A req = true)
  : Qbx M A K req := by
 simp only [Qdp, Bool.and_eq_true] at h
 exact QbK h.1 hL (QcW h.2)
theorem Qem (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
 induction a with
 | nil => simp [enc]
 | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem Qiu (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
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
theorem Qiv (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
 induction L with
 | nil => rfl
 | cons c L ih =>
  have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
  rw [e, ih, ← QiD]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem Qm2 (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
   Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
  have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
   unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qem, Qiu, ih, ← QiD, List.length_map]; rfl
theorem Qm4 (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
  have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
   unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, Qem, ih, Qiv, List.length_map]; rfl
theorem QdB (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
  (QbU P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
 unfold QbU; rw [List.map_map]
 apply List.map_congr_left; intro r hr
 simp only [Function.comp]
 rw [hx, dif_pos (Qip hr), List.getD_eq_getElem _ _ (Qip hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) k
  (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem Qm5 (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
 induction Z with
 | nil => intro s; rfl
 | cons q Z ih =>
  intro s
  have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
   (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
  rw [e, QaZ, ih, List.map_cons, List.cons_append, hdL]
  cases hdP (p, q) <;> rfl
theorem Qm6 (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
 induction P with
 | nil => funext s; rfl
 | cons p P ih =>
  have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
  funext s; rw [e, ih, Qm5]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (QbU P ++ P) w =
  cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
 rw [Qiv, ← QdB P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qar P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbU P).map fun pq => w.testBit pq.1).length := by
  rw [QdB P (fun pq => w.testBit pq.1) (loOf P w) (fun r => Qar P w r), List.length_map]
 rw [this]; show enc ((QbU P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qem]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (QbU P ++ P) w =
  cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
 rw [Qiv, ← QdB P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qas P w r)]
 have : (ixH P.length (hdL P 0)).length = ((QbU P).map fun pq => w.testBit pq.2).length := by
  rw [QdB P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => Qas P w r), List.length_map]
 rw [this]; show enc ((QbU P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, Qem]
def szK (M t : ℕ) (cells : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
  (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) cells k
theorem QmJ (M t : ℕ) (cells : List ℕ) : ∀ k, szK M t cells k =
  k (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := by
 induction cells with
 | nil => intro k; rfl
 | cons c cells ih =>
  intro k
  have e : szK M t (c :: cells) k = szK M t cells fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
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
  rw [e, ih, QcJ]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
 st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
 st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
 st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (QaS x lanes) fun a => st (QaR x lanes) fun b =>
 st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem QmO (M t : ℕ) (cells : List ℕ) : QaE M t cells =
  pr0 (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem Qfv (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
 unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
  wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
   k (mkW (QbU (pr0 P Z) ++ pr0 P Z) lanes x) := by
 unfold wK mkW
 simp only [QcJ, Qm2, Qm4]
 rw [loPre, hiPre, Qfv]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem QmG (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
  wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
   k (xs.map (mkW (QbU (pr0 P Z) ++ pr0 P Z) lanes)) := by
 induction xs with
 | nil => intro k; rfl
 | cons x xs ih =>
  intro k
  have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
   wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
    fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
     fun w => k (w :: L) := rfl
  rw [e, ih, wK_eq]; rfl
def QcT (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 st (Nat.land Qah M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
 lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
 st (2 ^ (IX.length + n) - 1) fun m60 => st (Qap lanes.length) fun guard => st (QaM K lanes) fun binit =>
 st (Nat.xor M t) fun ng =>
 lK (Qbb ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
 wsK P Z IX B F E lanes xs fun I =>
 (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land Qah p.1) 0 && !Nat.beq (Nat.land Qah p.1) p.1 &&
   Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
  (((Qew m60 I (fun l => Qde M req l && QbP m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun (s : St) => !Qct M t ng m60 guard K s.ls s.pz s.ws))
theorem Qfx (M t : ℕ) : (ixH (QaE M t (List.range NM)).length (hdL (QaE M t (List.range NM)) 0)).length + (QaE M t (List.range NM)).length =
  (QaN M t (List.range NM)).length := by
 have h := congrArg List.length (QdB (QaE M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (QaE M t (List.range NM)) 0)
  (fun r => Qar _ 0 r))
 rw [List.length_map, List.length_map] at h
 unfold QaN; rw [List.length_append, h]
theorem Qm8 {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : QcT M K lanes A req = true) :
  Qdp M K lanes A req = true := by
 unfold QcT at h
 simp only [QcJ, QmJ, lK_eq, Qm6, QmG] at h
 rw [← Qfv, ← QmO, Qfx] at h
 have e : QbU (QaE M (Nat.land Qah M) (List.range NM)) ++ QaE M (Nat.land Qah M) (List.range NM) =
  QaN M (Nat.land Qah M) (List.range NM) := rfl
 rw [e, ← Qil] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
 have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
 unfold Qdp Qbn
 simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := QlV
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  D a ((m,k+1)::ls) := cc (QbO hx h) t
theorem xx {m a k ls} (h : D a ls) (v : QcT m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
 Qbh (Qev h (Qm8 v))
theorem zz {m a k q ls} (h : D a ls) (v : QcT m k ls (inpA a) q = true := by decide +kernel) : E m a k q := Qev h (Qm8 v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
 QdP w hA (QbT _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := Qbh h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : Qaq M' A' k)
  (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : Qaq M A k := Qfd (uT n) hc h
def f0 : X 374956032 4095 5 := xx ee
def f1 : X 318846144 4095 5 := xx ee
def t0 : X 3728256 4095 5 := tP 0x1d021625934f3da41a4d555c59c69c f0
def t1 : X 15032443776 4095 5 := tP 0x18824a30e3d062065f7217e0 f1
def t2 : X 15036056448 4095 5 := tP 0x1cd20e25036139f4204e052155659f65f6a0721 f0
def t3 : X 15036112896 4095 5 := tP 0x1931d429531f3603933d44214d551f56162066171f7e0821 f1
def f2 : X 15036113792 4095 7 := xx (sm t0 (sm t1 (sm t2 (sm t3 ee))))
def f3 : X 385971648 4093 6 := xx ee
def f4 : X 12779520 2047 3 := xx ee
def t4 : X 5324800 3071 3 := tP 0x391414456517 f4
def t5 : X 30072227584 3071 6 := tP 0x1961d020a2562a231534f3963d04215155615986216616a2720821862 f3
def f5 : X 32220243840 3071 8 := xx (sm t4 (sm t5 ee))
def f6 : X 32220243840 4095 8 := fin (sp 17452565520 f5 (zz (sm f2 ee)))
def t6 : X 6442475520 4091 3 := tP 0x35039142059f5e0 f4
def f7 : X 32715694110 4091 8 := xx (sm t6 ee)
def t7 : X 32715571230 4095 7 := tP 0x470880c910d21f2593a23dc4df52055a66269c6df7207e2821862 f2
def f8 : X 32715694110 4095 8 := fin (sp 258048 f7 (zz (sm t7 ee)))
def f9 : X 20719940800 4063 6 := xx ee
def t8 : X 323826880 4087 6 := tP 0x49e4df5a2 f9
def f10 : X 323826880 4095 6 := fin (sp 16515072 t8 (zz (sm f1 ee)))
def f11 : X 27917395610 4095 6 := xx ee
def f12 : X 23991508992 3807 7 := xx ee
def f13 : X 852176000 2023 8 := xx ee
def t9 : X 13315200 2039 7 := tP 0x1ce2992da35039145c4df5a05e27e0822 f12
def f14 : X 852176000 2039 8 := fin (sp 1056964608 f13 (zz (sm t9 ee)))
def f15 : X 32715694110 3962 9 := xx ee
def t10 : X 32715571230 3966 8 := tP 0x4708a0cb10d1e029a2da36141b45a4df5995e066269b761822862 f14
def f16 : X 32715694110 3966 9 := fin (sp 258048 f15 (zz (sm t10 ee)))
def f17 : X 12888096768 3807 4 := xx ee
def f18 : X 6442475520 3807 3 := xx ee
def t11 : X 13089374208 3807 4 := tP 0x39a3db f17
def f19 : X 15270993920 3807 8 := xx (sm f18 (sm t11 ee))
def f20 : X 988520506 3066 9 := xx ee
def t12 : X 988282938 3070 8 := tP 0x4d0ce10f1543573943dd51755959a5df69f720761821 f19
def f21 : X 988520506 3070 9 := fin (sp 258048 f20 (zz (sm t12 ee)))
def f22 : X 42960158720 2015 3 := xx ee
def t13 : X 39258685440 2015 3 := tP 0x55a5dd821 f22
def f23 : X 56720834560 2015 8 := xx (sm t13 ee)
def f24 : X 988520506 2558 9 := xx ee
def t14 : X 715825194 3582 8 := tP 0x4e0d01543563933da4174554dc5165605a05da6626a26e371d7638238a3 f23
def f25 : X 988520506 3582 9 := fin (sp 17452565520 f24 (zz (sm t14 ee)))
def f26 : X 15032443776 3935 7 := xx ee
def f27 : X 31625052189 2975 8 := xx ee
def t15 : X 30534533148 3039 7 := tP 0x870c81091c920935c39a3db69c6dc7e2 f26
def f28 : X 31625052189 3039 8 := fin (sp 1090785345 f27 (zz (sm t15 ee)))
def f29 : X 988520506 2042 9 := xx ee
def t16 : X 988282938 2046 8 := tP 0x150550930d61171534d855a59e5e061b6616a16dc71d762821 f28
def f30 : X 988520506 2046 9 := fin (sp 258048 f29 (zz (sm t16 ee)))
def t17 : X 167772170 3967 3 := tP 0x500d141b4595995db f4
def t18 : X 6442475520 3967 3 := tP 0x35039142045f59f5e0 f4
def t19 : X 32715694110 3963 9 := tP 0x850d910d15f3913dc4624df55a5a25e069f761822862 f21
def t20 : X 32715694110 3951 9 := tP 0x850d910d15f3913dc4624df55a5a25e069f761822862 f25
def t21 : X 32715694110 3935 9 := tP 0x850d910d15f3913dc4624df55a5a25e069f761822862 f30
def f31 : X 32715694110 3967 9 := fin (sp 67645734912 t21 (sp 1056964608 t20 (sp 258048 t19 (sp 63 f16 (zz (sm t17 (sm t18 ee)))))))
def f32 : X 988524218 4092 10 := xx ee
def t22 : X 988520506 4094 9 := tP 0x930d910d1533963dc4564da55f5a05e169f762821862 f31
def f33 : X 988524218 4094 10 := fin (sp 4032 f32 (zz (sm t22 ee)))
def f34 : X 13315200 2047 6 := xx ee
def f35 : X 57811619840 3743 9 := xx ee
def t23 : X 56720834560 3807 8 := tP 0x1d02912ce35c39041d45a4e251a5a35e066369d720 f14
def f36 : X 57811619840 3807 9 := fin (sp 1090785345 f35 (zz (sm t23 ee)))
def f37 : X 988524218 3961 10 := xx ee
def t24 : X 988286650 3965 9 := tP 0x4c0ce1101511d22542982da3153934174564934de51556061b6626a26e371d7a0 f36
def f38 : X 988524218 3965 10 := fin (sp 258048 f37 (zz (sm t24 ee)))
def t25 : X 715827840 3581 8 := tP 0x1ce2502d43563933da4174554dc5165605a05da6626a26e371d7638238a3 f23
def f39 : X 988524218 3581 10 := xx (sm t25 ee)
def f40 : X 57811619840 1951 9 := xx ee
def f41 : X 57811619840 2015 9 := fin (sp 1090785345 f40 (zz (sm f23 ee)))
def f42 : X 988524218 3065 10 := xx ee
def t26 : X 988286650 3069 9 := tP 0x4c0ce1101511d22542982da3153934174564934de51556061b6626a26e371d7a0 f41
def f43 : X 988524218 3069 10 := fin (sp 258048 f42 (zz (sm t26 ee)))
def f44 : X 60144451584 2015 6 := xx ee
def t27 : X 570427520 2045 3 := tP 0x1d52d75595dd661763 f22
def t28 : X 13315200 2045 6 := tP 0x1cf2952e13623e24e35638628a3 f44
def f45 : X 869219520 2045 9 := xx (sm t27 (sm t28 ee))
def f46 : X 988524218 2041 10 := xx ee
def t29 : X 988286650 2045 9 := tP 0x460cc10d15018925135141149561b f45
def f47 : X 988524218 2045 10 := fin (sp 258048 f46 (zz (sm t29 ee)))
def t30 : X 8915072 4093 3 := tP 0x1d02d14174d6 f4
def t31 : X 301991040 4093 3 := tP 0x1d029141c5995dc f4
def t32 : X 851971200 4093 6 := tP 0x1dc2962d635d4174564d95995dc65d f34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f48 : X 988524218 4093 10 := fin (sp 34905131040 f47 (sp 17452565520 f43 (sp 8726282760 f39 (sp 2181570690 f38 (zz (sm t30 (sm t31 (sm t32 ee))))))))
def f49 : X 12582912 2047 0 := xx ee
def f50 : X 15036112896 3551 6 := xx ee
def t33 : X 318846144 3067 6 := tP 0x18e1cf2933143583993dc4154d951c55961f6607217e1821 f50
def f51 : X 453097179 3067 8 := xx (sm t33 ee)
def t34 : X 66560 4091 0 := tP 0x296417 f49
def t35 : X 50343936 4091 3 := tP 0x3103514184585995d8619 f4
def f52 : X 453097179 4091 8 := fin (sp 17452565520 f51 (zz (sm t34 (sm t35 ee))))
def f53 : X 852172800 2047 6 := xx ee
def t36 : X 10737418880 3551 3 := tP 0x1cd24e821 f18
def f54 : X 15036113792 3551 8 := xx (sm t36 ee)
def f55 : X 32715694110 3051 9 := xx ee
def t37 : X 32715571230 3055 8 := tP 0x470880c910d1e025a36139a3db4df52055965a69b6df7207e2821 f54
def f56 : X 32715694110 3055 9 := fin (sp 258048 f55 (zz (sm t37 ee)))
def f57 : X 988524218 3577 10 := xx ee
def t38 : X 988520506 3579 9 := tP 0x930d910d1533963dc4564da55f5a05e169f762821862 f56
def f58 : X 988524218 3579 10 := fin (sp 4032 f57 (zz (sm t38 ee)))
def f59 : X 988524218 3066 10 := xx ee
def f60 : X 988524218 2555 10 := xx ee
def t39 : X 852176000 3067 8 := tP 0x1d72132562932d635d3993dc41945c4d651755659765f7207617e0821 f54
def f61 : X 988524218 3067 10 := fin (sp 63 f59 (sp 8726282760 f60 (zz (sm t39 ee))))
def f62 : X 15036113792 3927 8 := xx ee
def f63 : X 15036113792 3935 8 := fin (sp 16515072 f62 (zz (sm f26 ee)))
def f64 : X 988520506 1019 9 := xx ee
def t40 : X 715825194 2043 8 := tP 0x470c81491d721325535d3993db4594d551765f6e0761821 f63
def f65 : X 988520506 2043 9 := fin (sp 17452565520 f64 (zz (sm t40 ee)))
def f66 : X 988524218 2043 10 := fin (sp 4032 f46 (zz (sm f65 ee)))
def t41 : X 715825152 4091 6 := tP 0x3573d041d5565996dc f53
def t42 : X 852172800 4091 6 := tP 0x35741d599 f53
def t43 : X 973319866 4091 8 := tP 0x518b31161d f52
def f67 : X 988524218 4091 10 := fin (sp 34905131040 f66 (sp 17452565520 f61 (sp 8726282760 f58 (zz (sm t41 (sm t42 (sm t43 ee)))))))
def t44 : X 11184768 2047 6 := tP 0x24a3d0556 f34
def t45 : X 13110450 2047 6 := tP 0x4d110151 f34
def t46 : X 14909496 2047 6 := tP 0xc710a14b1ca3503d04d6556 f34
def f68 : X 15445690 2047 9 := xx (sm t44 (sm t45 (sm t46 ee)))
def f69 : X 988524218 4071 10 := xx ee
def t47 : X 15445690 4087 9 := tP 0x500ca1561cf2d5453 f68
def f70 : X 988524218 4087 10 := fin (sp 1056964608 f69 (zz (sm t47 ee)))
def t48 : X 184594443 4079 6 := tP 0x100510d33163513d74114594d95d861c6dd f53
def t49 : X 318846144 4079 6 := tP 0x1911d32963173534134594d95975d861d65d71d f53
def t50 : X 436209306 4079 6 := tP 0x4d0d01111d32562973534134594d65db65b6dd71d f53
def f71 : X 453097179 4079 9 := xx (sm t48 (sm t49 (sm t50 ee)))
def t51 : X 973319866 4079 9 := tP 0x518b31161d f71
def f72 : X 988524218 4079 10 := fin (sp 16515072 f69 (zz (sm t51 ee)))
def t52 : X 14909496 4095 5 := tP 0xcd10e15334f3913d44594d551755a5dc65c f0
def t53 : X 436209306 4095 5 := tP 0x460cc10d18925035061b f1
def t54 : X 715825194 4095 7 := tP 0x470c814920939151765f6e0761821 f2
def t55 : X 715827840 4095 7 := tP 0x20b39151765f6e0761821 f2
def t56 : X 851971250 4095 7 := tP 0x4810914d20b24a28e2cf34f38f51755659765f720761821 f2
def t57 : X 852176000 4095 7 := tP 0x20b24a28b3913d041151755659765f720761821 f2
def t58 : X 443025050 4095 6 := tP 0x460cc10d18925035049561b f10
def t59 : X 954433592 4095 6 := tP 0x500d110f1501cf25029135c3dd41b45d55b59d5dc6df7217627e2 f11
def t60 : X 988286650 4095 8 := tP 0x480cd10e14f1d72132562952d035d3993dc41b4db51765f6e07217627e1 f6
def t61 : X 988520506 4095 8 := tP 0x930d910d1533963dc4564da55f5a05e169f762821862 f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f73 : X 988524218 4095 10 := fin (sp 1056964608 f72 (sp 16515072 f70 (sp 258048 f67 (sp 4032 f48 (sp 63 f33 (zz (sm t52 (sm t53 (sm t54 (sm t55 (sm t56 (sm t57 (sm t58 (sm t59 (sm t60 (sm t61 ee))))))))))))))))
def t62 : X 7454748 4087 6 := tP 0x870ca10b1cf2d53503903d14154564d5515557 f34
def t63 : X 238608384 4087 6 := tP 0x1cd2992d334f38f3d941b4554d951955b59a5d965b f34
def t64 : X 374956032 4087 6 := tP 0x1cd2992d335039041c4564dc51959a5d965c f34
def t65 : X 477102108 4087 6 := tP 0x870ca10b1db2d535c4154564da51c59b5dc69b f34
def f74 : X 511303710 4087 9 := xx (sm t62 (sm t63 (sm t64 (sm t65 ee))))
def f75 : X 45108341376 2015 8 := xx ee
def f76 : X 58888252800 2013 9 := xx ee
def t66 : X 58888249344 2015 8 := tP 0x1cd2592df3503903dc4194624d955a5e065f69c71f75f7e2862 f75
def f77 : X 58888252800 2015 9 := fin (sp 4032 f76 (zz (sm t66 ee)))
def f78 : X 511305630 3833 10 := xx ee
def t67 : X 511182750 3837 9 := tP 0x4b08d0ce1101db21525128e2d135c3964564dd51f5605a269d6e37227637e3823 f77
def f79 : X 511305630 3837 10 := fin (sp 258048 f78 (zz (sm t67 ee)))
def t68 : X 528347167 4023 10 := tP 0x705b09510f1d821225828c31235c3964984da f79
def f80 : X 528347167 4087 10 := fin (sp 1090785345 t68 (zz (sm f74 ee)))
def f81 : X 1056698302 1791 11 := xx ee
def t69 : X 511305630 3839 10 := tP 0x905b09510f1c920c25229831835c3964984da f80
def f82 : X 1056698302 3839 11 := fin (sp 34905131040 f81 (zz (sm t69 ee)))
def f83 : X 1056698302 4095 11 := fin (sp 4363141380 f82 (zz (sm f73 ee)))
def f84 : X 45108169344 2015 7 := xx ee
def f85 : X 62292233856 991 8 := xx ee
def f86 : X 62292233856 2015 8 := fin (sp 17452565520 f85 (zz (sm f84 ee)))
def f87 : X 62292233914 2044 9 := xx ee
def t70 : X 62292233856 2045 8 := tP 0x1e125f2a22e34d5 f86
def f88 : X 62292233914 2045 9 := fin (sp 63 f87 (zz (sm t70 ee)))
def f89 : X 15208122 1527 8 := xx ee
def t71 : X 13110450 2039 7 := tP 0x4d10e1501d929a2dc34e3904df5a05e265a69c7e0822 f12
def f90 : X 15208122 2039 8 := fin (sp 8726282760 f89 (zz (sm t71 ee)))
def f91 : X 62292233914 2007 9 := xx ee
def f92 : X 62292233914 2039 9 := fin (sp 67645734912 f91 (zz (sm f90 ee)))
def f93 : X 41439881600 2015 8 := xx ee
def f94 : X 62292233914 2013 9 := xx ee
def t72 : X 62292230202 2015 8 := tP 0x470c810b14d2132df35f3964624d65625995da6a2761822 f93
def f95 : X 62292233914 2015 9 := fin (sp 4032 f94 (zz (sm t72 ee)))
def t73 : X 12582960 2047 3 := tP 0x110151 f4
def f96 : X 62292233914 2047 9 := fin (sp 67645734912 f95 (sp 16515072 f92 (sp 4032 f88 (zz (sm t73 (sm t45 ee))))))
def f97 : X 63265312442 4047 10 := xx ee
def t74 : X 62292233914 4063 9 := tP 0xd310715f2562e25e1 f96
def f98 : X 63265312442 4063 10 := fin (sp 1056964608 f97 (zz (sm t74 ee)))
def f99 : X 63265550010 4059 11 := xx ee
def f100 : X 63265550010 4063 11 := fin (sp 258048 f99 (zz (sm f98 ee)))
def f101 : X 63265550010 4095 11 := fin (sp 67645734912 f100 (zz (sm f73 ee)))
def t75 : X 23622411648 4095 5 := tP 0x1d32142963504e252059f65f6a0722 f0
def t76 : X 27917289114 4095 5 := tP 0x4d0ce1101d32542963504e252159f65f6a1722 f0
def t77 : X 30064885788 4095 5 := tP 0x860c710a1ca30e3503d0620662721862 f1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f102 : X 32212379550 4095 8 := xx (sm t1 (sm t75 (sm t76 (sm t77 ee))))
def f103 : X 494260253 4095 7 := xx ee
def f104 : X 23628178816 4095 6 := xx ee
def t78 : X 5452595200 4063 3 := tP 0x41845e59a5e069e f4
def t79 : X 6442475520 4063 3 := tP 0x35039145f59f5e0 f4
def t80 : X 21474918400 4063 3 := tP 0x3914625a25e0822 f4
def t81 : X 21810380800 4063 3 := tP 0x41c46259a5e069c722822 f4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f105 : X 25082032128 4063 8 := xx (sm t78 (sm t79 (sm t80 (sm t81 ee))))
def f106 : X 46182349504 1983 9 := xx ee
def t82 : X 45108341376 2047 8 := tP 0x1cc24e2d030e3613953d84184594da55c5de61c65f7217a17e38218a3 f105
def f107 : X 46182349504 2047 9 := fin (sp 1090785345 f106 (zz (sm t82 ee)))
def t83 : X 23622321558 3807 7 := tP 0x4d08e1101d921a29c35065c7e2 f12
def f108 : X 32220120990 3807 9 := xx (sm t83 ee)
def f109 : X 66588250046 3454 10 := xx ee
def t84 : X 57996217782 3966 9 := tP 0x540930d61171561e021f2622a32e24df5205635a25e3863 f108
def f110 : X 66588250046 3966 10 := fin (sp 8726282760 f109 (zz (sm t84 ee)))
def t85 : X 64440241980 4094 9 := tP 0x860c710c14d18b1d720f2632912cd30f3543e04544944d65625e07a37e2823 f107
def f111 : X 66588250046 4094 10 := fin (sp 2181570690 f110 (zz (sm t85 ee)))
def f112 : X 66588503998 4090 11 := xx ee
def f113 : X 66588503998 4094 11 := fin (sp 258048 f112 (zz (sm f111 ee)))
def f114 : X 920350080 1791 9 := xx ee
def t86 : X 49404373888 1791 9 := tP 0x20b24a3913d051755665f6a3721760823 f114
def f115 : X 49404373888 2047 9 := fin (sp 4363141380 t86 (zz (sm t82 ee)))
def f116 : X 55848419328 2015 5 := xx ee
def t87 : X 40812153216 2015 5 := tP 0x1ce2102d13904d67e2 f116
def t88 : X 40812306432 2015 5 := tP 0x3504d67e2 f116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f117 : X 57996438912 2015 9 := xx (sm t87 (sm t88 (sm f116 ee)))
def f118 : X 66588503936 2557 10 := xx ee
def t89 : X 57996438912 3069 9 := tP 0x1e021f2a32e2354393417456 f117
def f119 : X 66588503936 3069 10 := fin (sp 8726282760 f118 (zz (sm t89 ee)))
def t90 : X 49404373888 4093 9 := tP 0x1d72112633543e055f f115
def f120 : X 66588503936 4093 10 := fin (sp 17452565520 f119 (zz (sm t90 ee)))
def f121 : X 66588503998 4092 11 := xx ee
def f122 : X 66588503998 4093 11 := fin (sp 63 f121 (zz (sm f120 ee)))
def f123 : X 15270937472 4063 7 := xx ee
def f124 : X 920350080 2041 9 := xx ee
def t91 : X 920346624 2043 8 := tP 0x1cd2132593503963dc4534d655a5995dc65a69f720761 f63
def f125 : X 920350080 2043 9 := fin (sp 4032 f124 (zz (sm t91 ee)))
def t92 : X 570427520 2047 3 := tP 0x1d02d15995dd f4
def t93 : X 920128896 2047 7 := tP 0x2132592992d555a59b5df69b6dc7207617e0 f123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f126 : X 920350080 2047 9 := fin (sp 258048 f125 (zz (sm t92 (sm f34 (sm f53 (sm t93 ee))))))
def f127 : X 64440487680 2037 9 := xx ee
def t94 : X 64440483840 2039 8 := tP 0x1d02a22d634f3903e24214554d55165625a3661720763822 f14
def f128 : X 64440487680 2039 9 := fin (sp 4032 f127 (zz (sm t94 ee)))
def f129 : X 66588503936 2939 10 := xx ee
def t95 : X 64440487680 3067 9 := tP 0x20928b3953d44174568218a3 f128
def f130 : X 66588503936 3067 10 := fin (sp 2181570690 f129 (zz (sm t95 ee)))
def t96 : X 49404373888 4091 9 := tP 0x1d720b24a2a32d13543913d042051755659f65f6a3721760823 f126
def f131 : X 66588503936 4091 10 := fin (sp 17452565520 f130 (zz (sm t96 ee)))
def f132 : X 66588503998 4091 11 := fin (sp 63 f112 (zz (sm f131 ee)))
def t97 : X 6442451328 4063 3 := tP 0x1d021145f59f5e0 f4
def f133 : X 23991510400 4063 8 := xx (sm t97 (sm t81 ee))
def f134 : X 920350080 1783 9 := xx ee
def f135 : X 920350080 2039 9 := fin (sp 4363141380 f134 (zz (sm f14 ee)))
def t98 : X 23991420310 4063 8 := tP 0x4d08e110 f133
def t99 : X 32715573150 3551 9 := tP 0x4b08d0ce1102512d13513914df5205a25e16df75f7e0822 f135
def f136 : X 32715573150 4063 9 := fin (sp 8726282760 t99 (zz (sm t98 ee)))
def f137 : X 15036056448 3935 6 := xx ee
def t100 : X 13315200 2043 6 := tP 0x1d72132562932d635441545f4d65175565a05e1821 f137
def t101 : X 55848419328 2043 6 := tP 0x38f3d44204545155565a25e08218a3 f44
def f138 : X 57996438912 2043 9 := xx (sm t100 (sm t101 ee))
def f139 : X 66588503936 2551 10 := xx ee
def t102 : X 57996438912 3063 9 := tP 0x1e021f2a32e2354393417456 f138
def f140 : X 66588503936 3063 10 := fin (sp 8726282760 f139 (zz (sm t102 ee)))
def t103 : X 49404373888 4087 9 := tP 0x4d0910ce10f20b24b28b2cd3514d951a55b5dc65f6a36e07218218638a3 f136
def f141 : X 66588503936 4087 10 := fin (sp 17452565520 f140 (zz (sm t103 ee)))
def f142 : X 66588503998 4086 11 := xx ee
def f143 : X 66588503998 4087 11 := fin (sp 63 f142 (zz (sm f141 ee)))
def t104 : X 15032443776 4063 6 := tP 0x1d02112533503963d745f4df5e065f720761 f53
def t105 : X 23622411648 4063 6 := tP 0x1d020b2e239145f4df5a25e0822 f34
def t106 : X 27917289114 4063 6 := tP 0x4b0cd1101d02512e236245f4e259f5e17e2862 f34
def t107 : X 30064885788 4063 6 := tP 0x8d0d11133533963d74625e0662720761822862 f53
def f144 : X 32212379550 4063 9 := xx (sm t104 (sm t105 (sm t106 (sm t107 ee))))
def f145 : X 32220243870 4055 10 := xx ee
def f146 : X 32220243870 4063 10 := fin (sp 16515072 f145 (zz (sm f144 ee)))
def f147 : X 58902405120 1887 9 := xx ee
def f148 : X 58902405120 2015 9 := fin (sp 2181570690 f147 (zz (sm f23 ee)))
def f149 : X 66588503936 991 10 := xx ee
def t108 : X 49404373888 2015 9 := tP 0x1d02162592da3503933dc45f4d655d5e069d7617e1862 f148
def f150 : X 66588503936 2015 10 := fin (sp 17452565520 f149 (zz (sm t108 ee)))
def f151 : X 66588503998 2014 11 := xx ee
def f152 : X 66588503998 2015 11 := fin (sp 63 f151 (zz (sm f150 ee)))
def f153 : X 66588503998 4063 11 := fin (sp 34905131040 f152 (zz (sm f146 ee)))
def f154 : X 66588503936 2943 10 := xx ee
def t109 : X 49404373888 3967 9 := tP 0x540880ce1201d720b2512a32d43543e04634d951a55b5dc65b6a36e07217e08218638a3 f136
def f155 : X 66588503936 3967 10 := fin (sp 17452565520 f154 (zz (sm t109 ee)))
def f156 : X 32220243870 3962 10 := xx ee
def t110 : X 32220120990 3966 9 := tP 0x6009f0e21211d4213256295 f108
def f157 : X 32220243870 3966 10 := fin (sp 258048 f156 (zz (sm t110 ee)))
def f158 : X 66588503998 1918 11 := xx ee
def f159 : X 66588503998 3966 11 := fin (sp 34905131040 f158 (zz (sm f157 ee)))
def f160 : X 66588503998 3967 11 := fin (sp 63 f159 (zz (sm f155 ee)))
def t111 : X 5858688 3839 6 := tP 0x20b391517 f34
def t112 : X 15036112896 3839 6 := tP 0x3903d141151655759765f721760821 f53
def t113 : X 23622411648 3839 6 := tP 0x20b3914df5a25e0822 f34
def t114 : X 30072225792 3839 6 := tP 0x3503903d14114d6516557597662721760822 f53
def f161 : X 32220243840 3839 9 := xx (sm t111 (sm t112 (sm t113 (sm t114 ee))))
def t115 : X 27917289114 3935 6 := tP 0x480d31141e12132954e2822 f137
def f162 : X 32220120990 3935 9 := xx (sm f137 (sm t115 ee))
def f163 : X 32220243870 3834 10 := xx ee
def t116 : X 32220120990 3838 9 := tP 0x6009f0e21211d4213256295 f162
def f164 : X 32220243870 3838 10 := fin (sp 258048 f163 (zz (sm t116 ee)))
def f165 : X 32220243870 3839 10 := fin (sp 63 f164 (zz (sm f161 ee)))
def f166 : X 66588503998 1791 11 := xx ee
def f167 : X 66588503998 3839 11 := fin (sp 34905131040 f166 (zz (sm f165 ee)))
def f168 : X 66588250046 1791 10 := xx ee
def f169 : X 66588250046 2047 10 := fin (sp 4363141380 f168 (zz (sm f96 ee)))
def f170 : X 920350080 2029 9 := xx ee
def t117 : X 920346624 2031 8 := tP 0x1cd2132593503963dc4534d655a5995dc65a69f720761 f54
def f171 : X 920350080 2031 9 := fin (sp 4032 f170 (zz (sm t117 ee)))
def f172 : X 66588503936 2555 10 := xx ee
def t118 : X 49404373888 3579 9 := tP 0x1d720b24a2a32d13543913d042051755659f65f6a3721760823 f171
def f173 : X 66588503936 3579 10 := fin (sp 17452565520 f172 (zz (sm t118 ee)))
def f174 : X 66588503998 3578 11 := xx ee
def f175 : X 66588503998 3579 11 := fin (sp 63 f174 (zz (sm f173 ee)))
def t119 : X 66588250046 3583 10 := tP 0xc524b4df5205635a25e1 f169
def f176 : X 66588503998 3583 11 := fin (sp 258048 f175 (zz (sm t119 ee)))
def f177 : X 51552387072 2015 3 := xx ee
def t120 : X 23622321536 3039 3 := tP 0x1d021129645f59f5e07e08238a3 f177
def t121 : X 60144222208 3039 3 := tP 0x4174635575975e18638a3 f177
def f178 : X 66588249984 3039 8 := xx (sm t120 (sm t121 ee))
def f179 : X 64440241980 3069 8 := xx ee
def f180 : X 54539264000 2015 7 := xx ee
def f181 : X 53700406400 2015 6 := xx ee
def t122 : X 30064887580 3069 7 := tP 0x8d0d111321625729936039c3dd4214624e05a25e065c71d7617e2822863 f180
def t123 : X 55848422656 3069 6 := tP 0x1e02202a32e23543944174564d47e0 f181
def t124 : X 60144455224 3069 8 := tP 0xc71081531d721125328b2e33d441f4604d55575975e17e18218a3 f178
def f182 : X 64440487740 3069 10 := xx (sm t122 (sm t123 (sm t124 (sm f179 ee))))
def t125 : X 64440483900 3071 9 := tP 0x540ce1201541d72142512a33973d441146351955a59b5dc65a69c6dc7217e1863 f136
def f183 : X 64440487740 3071 10 := fin (sp 4032 f182 (zz (sm t125 ee)))
def f184 : X 66588503998 2943 11 := xx ee
def f185 : X 66588503998 3071 11 := fin (sp 2181570690 f184 (zz (sm f183 ee)))
def f186 : X 25082032151 4062 9 := xx ee
def f187 : X 25082032151 4063 9 := fin (sp 63 f186 (zz (sm f105 ee)))
def f188 : X 62292471424 991 9 := xx ee
def f189 : X 62292471424 2015 9 := fin (sp 17452565520 f188 (zz (sm f75 ee)))
def f190 : X 62292471482 2044 10 := xx ee
def t126 : X 62292471424 2045 9 := tP 0x1e125f2a22e334f4d5 f189
def f191 : X 62292471482 2045 10 := fin (sp 63 f190 (zz (sm t126 ee)))
def t127 : X 62292467770 2047 9 := tP 0x1f0930df10d1533223963e24564d855959a5dc62165f69f7227a37e18228638a3 f187
def f192 : X 62292471482 2047 10 := fin (sp 4032 f191 (zz (sm t127 ee)))
def f193 : X 66588503998 2047 11 := fin (sp 4363141380 f166 (zz (sm f192 ee)))
def t128 : X 5768598 4095 5 := tP 0x4d08e1101d921a29c3504d665c f0
def t129 : X 11182122 4095 5 := tP 0x4e0d015434f3913d64164594d551755a59a5dc65a69c f0
def t130 : X 13110450 4095 5 := tP 0x4d10e1501d42992da34e3904d65175dc f0
def t131 : X 13315200 4095 5 := tP 0x1ce2942d935039145a4d65175dc65c69c f0
def t132 : X 23622321558 4095 5 := tP 0x4d08e1101d32142963504e252059f65f6a0722 f0
def t133 : X 30072111132 4095 5 := tP 0x8d0ce1103613a24204e25205625a16626a1720822 f0
def t134 : X 40812150822 4095 5 := tP 0x4d08e1503573934144d451759766369f7207e3823 f0
def t135 : X 15036112910 4095 7 := tP 0x470880c9 f2
def t136 : X 30072225820 4095 7 := tP 0x870c81091c92093504d67e2 f2
def t137 : X 12247086 4095 6 := tP 0x470880ca1501cf2153933d641645f5605a05e2822 f104
def t138 : X 14159286 4095 6 := tP 0x4d08e11015f1d02162e03935e2822 f104
def t139 : X 14380416 4095 6 := tP 0x1d02162df3934605e27e0822 f104
def t140 : X 15974460 4095 6 := tP 0x870c810a14d1cf2152953503963d341545f4d65605e2822 f104
def t141 : X 15036056462 4095 6 := tP 0x4a08d0ce1d421325029536039f4214e051555659f7e0862 f104
def t142 : X 30064887580 4095 6 := tP 0x860c710c1cc20d25228c30e3503933d6416496620662721862 f10
def t143 : X 7989150 4095 7 := tP 0x90490880ca1071cc21225829a31a35b3923da4184954dc55659c61a69c6dc f103
def t144 : X 15445690 4095 7 := tP 0x904908b0ca10714b1cc24e2922d43123583943d241445a4954db51755659b5dc61b6dc f103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f194 : X 66588503998 4095 11 := fin (sp 34905131040 f193 (sp 17452565520 f185 (sp 8726282760 f176 (sp 4363141380 f167 (sp 2181570690 f160 (sp 67645734912 f153 (sp 16515072 f143 (sp 258048 f132 (sp 4032 f122 (sp 63 f113 (zz (sm t128 (sm t129 (sm t130 (sm t131 (sm t52 (sm t2 (sm t132 (sm t76 (sm t133 (sm t134 (sm t135 (sm f2 (sm t136 (sm t137 (sm t138 (sm t139 (sm t140 (sm t141 (sm t142 (sm f102 (sm t143 (sm t144 ee)))))))))))))))))))))))))))))))))
def f195 : X 32715696030 4090 10 := xx ee
def t145 : X 32715573150 4094 9 := tP 0x4b08d0ce1101e025129a2cd36139141b4df5205995e16626df75f7e0822 f126
def f196 : X 32715696030 4094 10 := fin (sp 258048 f195 (zz (sm t145 ee)))
def f197 : X 32715696030 4089 10 := xx ee
def t146 : X 32715573150 4093 9 := tP 0x4b08d0ce10f1e020d25a2912cd3613db45a4df5215595e065f6a16df7207e28228628a3 f115
def f198 : X 32715696030 4093 10 := fin (sp 258048 f197 (zz (sm t146 ee)))
def f199 : X 27917395610 4091 6 := xx ee
def f200 : X 886046720 2047 3 := xx ee
def t147 : X 32776 4091 0 := tP 0xd63d7 f49
def t148 : X 33280 4091 0 := tP 0x2563d7 f49
def t149 : X 33562624 4091 0 := tP 0x3565995d9 f49
def t150 : X 2147491840 4091 0 := tP 0x35659f5df f49
def t151 : X 17179934720 4091 0 := tP 0x4165a25e2 f49
def t152 : X 302064768 4091 3 := tP 0x1d429635741a59965d69d f200
def t153 : X 25769902104 4091 3 := tP 0xd41163d741a5165a25da6a2721762 f200
def t154 : X 28353603200 4091 6 := tP 0x5b0d911c1e125f2a234f65b f199
def f201 : X 28353603226 4091 8 := xx (sm t147 (sm t148 (sm t149 (sm t150 (sm t151 (sm t152 (sm t153 (sm f199 (sm t154 ee)))))))))
def f202 : X 32212379550 4091 8 := xx (sm t151 ee)
def f203 : X 28353601562 4091 6 := xx ee
def f204 : X 818085888 2047 4 := xx ee
def f205 : X 32715696030 3961 10 := xx ee
def f206 : X 32715696030 3963 10 := fin (sp 4032 f205 (zz (sm t19 ee)))
def t155 : X 50331651 3951 3 := tP 0x15057621663 f22
def t156 : X 167772170 3951 3 := tP 0x550d75576616e3863 f22
def f207 : X 29444014107 3951 8 := xx (sm t155 (sm t156 ee))
def f208 : X 32723558400 2551 9 := xx ee
def t157 : X 15270993920 3575 8 := tP 0x1a0540ce12035a3943d44e051855c61b65c69e7217a17e0822 f207
def f209 : X 32723558400 3575 9 := fin (sp 17452565520 f208 (zz (sm t157 ee)))
def f210 : X 32715696030 3819 10 := xx ee
def t158 : X 32212379550 3835 9 := tP 0x530940d51161d921a25b29c35939f3d94134da52055f5a065c6a26e27207e2821 f209
def f211 : X 32715696030 3835 10 := fin (sp 1056964608 f210 (zz (sm t158 ee)))
def t159 : X 436207642 3055 4 := tP 0x4e0cf1143993d951b5596e0721821 f17
def t160 : X 852172800 3055 6 := tP 0x3913d041151755659765f720761821 f50
def f212 : X 988520506 3055 9 := xx (sm t159 (sm t160 ee))
def f213 : X 32715696030 3577 10 := xx ee
def t161 : X 32715694110 3579 9 := tP 0x850d910d15f3913dc4624df55a5a25e069f761822862 f212
def f214 : X 32715696030 3579 10 := fin (sp 4032 f213 (zz (sm t161 ee)))
def t162 : X 25769902104 3067 4 := tP 0xce1143a23e1415562822 f17
def f215 : X 28353603226 3067 8 := xx (sm t162 ee)
def f216 : X 15270937472 3807 7 := xx ee
def f217 : X 15036112896 3807 6 := xx ee
def t163 : X 30064885788 3067 6 := tP 0x8d0d31143603a23e14154e05607e2 f217
def t164 : X 23991510400 3067 7 := tP 0x1e022225f29f3533944154da51c55966269f6e07207e0822862 f216
def f218 : X 32715696030 3067 10 := xx (sm t163 (sm t164 (sm f215 ee)))
def t165 : X 30064885760 4091 4 := tP 0x3913d64205a25e0721762 f204
def t166 : X 23991510400 4091 7 := tP 0x1e021f2622a23533944154df52056265a6dc7e0862 f123
def t167 : X 436315802 4091 6 := tP 0x5b0d911c1df2612a234f7e1 f203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f219 : X 32715696030 4091 10 := fin (sp 17452565520 f218 (sp 8726282760 f214 (sp 4363141380 f211 (sp 2181570690 f206 (zz (sm t6 (sm t165 (sm t166 (sm t167 (sm f201 (sm f202 (sm f7 ee))))))))))))
def f220 : X 15036113792 3583 7 := xx ee
def f221 : X 58902405120 1999 9 := xx ee
def f222 : X 58902405120 2031 9 := fin (sp 67645734912 f221 (zz (sm t117 ee)))
def t168 : X 167772170 4079 3 := tP 0x500d14595995db f4
def t169 : X 340787200 4079 3 := tP 0x41445a5dc f4
def t170 : X 30541873152 4079 6 := tP 0x35442045a4d65605a25dc6606e2721762821 f53
def t171 : X 32715571230 4079 7 := tP 0x470880c910d21f2593a23dc4df52055a66269c6df7207e2821862 f220
def t172 : X 32723435550 3567 9 := tP 0x4d08e0d01114114df5205575a25e16dd863 f222
def f223 : X 32723435550 4079 9 := fin (sp 8726282760 t172 (zz (sm t168 (sm t169 (sm t170 (sm t171 ee))))))
def f224 : X 32715696030 4075 10 := xx ee
def t173 : X 32715573150 4079 9 := tP 0x6009f0e21211d32142552964d455665a6dc f223
def f225 : X 32715696030 4079 10 := fin (sp 258048 f224 (zz (sm t173 ee)))
def f226 : X 32715696030 4047 10 := xx ee
def f227 : X 32715696030 4063 10 := fin (sp 1056964608 f226 (zz (sm f144 ee)))
def t174 : X 32715573150 3839 9 := tP 0x4b08d0ce10f20924a2912d13514df5215625e065f6a16e27208228628a3 f115
def f228 : X 32715696030 3839 10 := fin (sp 258048 f211 (zz (sm t174 ee)))
def t175 : X 32715573150 3583 9 := tP 0x4b08d0ce1102512d13513914df5205a25e16df75f7e0822 f126
def f229 : X 32715696030 3583 10 := fin (sp 258048 f214 (zz (sm t175 ee)))
def t176 : X 15032442894 4095 5 := tP 0x460870ca18730e3d062065f7217e0 f1
def t177 : X 23991508992 4095 5 := tP 0x4df5205a2 f0
def t178 : X 28353495066 4095 5 := tP 0x460c710a19f1e12a231935b41c61f6616e17227e1862 f1
def t179 : X 28353496704 4095 5 := tP 0x1cd24e29035c39941b4db51c59966269f7217e1862 f0
def t180 : X 28353496730 4095 7 := tP 0x480cd10e20924a28f34f38f4df52156265f6e1722821862 f2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f230 : X 32715696030 4095 10 := fin (sp 8726282760 f229 (sp 4363141380 f228 (sp 67645734912 f227 (sp 1056964608 f225 (sp 258048 f219 (sp 4032 f198 (sp 63 f196 (zz (sm t53 (sm t176 (sm t1 (sm t177 (sm t178 (sm t179 (sm t77 (sm t180 (sm t7 (sm f102 ee))))))))))))))))))
def f231 : X 50164067200 2047 8 := xx ee
def t181 : X 570425344 2047 0 := tP 0x5995dd f49
def t182 : X 570564608 2047 3 := tP 0x3505995dd f4
def f232 : X 63250345600 2047 8 := xx (sm t181 (sm t182 ee))
def f233 : X 42540625920 1951 9 := xx ee
def t183 : X 119275527 4023 7 := tP 0x704908b1c924b4954d951755a5d861f6616a37e1 f84
def t184 : X 16361717775 3991 9 := tP 0xc04d08e0d131339945f4954df51b5575e161b6dd7607a1863 f233
def t185 : X 16361717775 3511 9 := tP 0xc04d08e0d149e4df5205575e16dd863 f233
def f234 : X 16361717775 4023 9 := fin (sp 67645734912 t184 (sp 8726282760 t185 (zz (sm t183 ee))))
def f235 : X 67612438400 1533 10 := xx ee
def t186 : X 58888252800 2045 9 := tP 0x2306009f0e21e322029f2e23523934144554a24e052355f61d65a6dc71d79f7e0822863 f234
def f236 : X 67612438400 2045 10 := fin (sp 8726282760 f235 (zz (sm t186 ee)))
def f237 : X 45812812416 2015 8 := xx ee
def t187 : X 41449840640 2015 8 := tP 0x1cd24e2d14d951555a5dd69b821 f237
def f238 : X 42540625920 2015 9 := fin (sp 1090785345 f233 (zz (sm t187 ee)))
def f239 : X 67612438400 1531 10 := xx ee
def t188 : X 58888252800 2043 9 := tP 0x1cc2122932d431236039a41745a4934e251c62265f69f7227607a27e3 f238
def f240 : X 67612438400 2043 10 := fin (sp 8726282760 f239 (zz (sm t188 ee)))
def t189 : X 6442451328 3807 3 := tP 0x1cd20e f18
def f241 : X 15267324800 3807 8 := xx (sm t189 (sm f18 ee))
def f242 : X 16357848000 3743 9 := xx ee
def f243 : X 16357848000 3807 9 := fin (sp 1090785345 f242 (zz (sm f241 ee)))
def f244 : X 67612438400 1007 10 := xx ee
def t190 : X 50164067200 2031 9 := tP 0x18820b30e39162065f6a36e17607a3 f243
def f245 : X 67612438400 2031 10 := fin (sp 17452565520 f244 (zz (sm t190 ee)))
def f246 : X 67612438400 1503 10 := xx ee
def f247 : X 67612438400 2015 10 := fin (sp 8726282760 f246 (zz (sm f77 ee)))
def t191 : X 39258685440 2047 3 := tP 0x42046359a5dd6a0763 f4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f248 : X 67612438400 2047 10 := fin (sp 67645734912 f247 (sp 1056964608 f245 (sp 258048 f240 (sp 4032 f236 (zz (sm t182 (sm t191 (sm f231 (sm f232 ee)))))))))
def f249 : X 16361779200 3991 9 := xx ee
def t192 : X 255651840 4023 8 := tP 0x1cd2592d330d34f3993db4554934d951555a5da61a65f6a16e37e3 f75
def f250 : X 16361779200 4023 9 := fin (sp 67645734912 f249 (zz (sm t192 ee)))
def f251 : X 67612434494 1022 10 := xx ee
def t193 : X 50164064302 2046 9 := tP 0x4c0920d315432336039f3e14554944d452356361d65a7a3 f250
def f252 : X 67612434494 2046 10 := fin (sp 17452565520 f251 (zz (sm t193 ee)))
def f253 : X 67612438462 2044 11 := xx ee
def f254 : X 67612438462 2046 11 := fin (sp 4032 f253 (zz (sm f252 ee)))
def f255 : X 67612438462 2047 11 := fin (sp 63 f254 (zz (sm f248 ee)))
def t194 : X 33806219231 4031 11 := tP 0x518b31161d7a3 f255
def f256 : X 33806219231 4095 11 := fin (sp 1090785345 t194 (zz (sm f230 ee)))
def f257 : X 340787200 4095 2 := xx ee
def t195 : X 85196800 4095 2 := tP 0x49661c f257
def t196 : X 5858688 4095 5 := tP 0x1d921a29c3504d665c f0
def t197 : X 357912576 4095 5 := tP 0x30d35839a41c493619 f0
def f258 : X 392000960 4095 8 := xx (sm t195 (sm t196 (sm f1 (sm t197 ee))))
def f259 : X 32723437470 4055 10 := xx ee
def f260 : X 32723437470 4063 10 := fin (sp 16515072 f259 (zz (sm f136 ee)))
def t198 : X 25082033600 3999 9 := tP 0x18b31161d7a3 f77
def f261 : X 25082033600 4063 9 := fin (sp 1090785345 t198 (zz (sm f133 ee)))
def t199 : X 511182750 4087 9 := tP 0x4608c0cd10e18925030d3503904d851e55f5a061b6e279f7e2822 f261
def f262 : X 32723437470 4087 10 := fin (sp 67645734912 f259 (zz (sm t199 ee)))
def f263 : X 32723437470 4077 10 := xx ee
def f264 : X 32723437470 4079 10 := fin (sp 4032 f263 (zz (sm f223 ee)))
def t200 : X 477102108 4095 5 := tP 0x8d0ce11035b39a41c4d565a69b f0
def t201 : X 15267266574 4095 5 := tP 0x4d08e0d036039f4214df5205a165a6df71f7e0821 f0
def t202 : X 23991418902 4095 5 := tP 0x4d08e1104df5205a2 f0
def t203 : X 30541873180 4095 7 := tP 0x870c81091c920935c39a3db4d659c7e2 f2
def t204 : X 30534534940 4095 6 := tP 0x860c710c1cc20d25028c31a35c41b49c4da59b62066269c6dc721821 f10
def t205 : X 511182750 4095 8 := tP 0x4608c0cd10e18925030d35039049561b f258
def t206 : X 32723437440 4095 8 := tP 0x1961d421325629532236039f42149556261c65a6e0720821862 f258
def t207 : X 32723437470 4094 10 := tP 0x6009f0e21211d421325629565a6dc f260
def t208 : X 32723437470 4093 10 := tP 0x6009f0e21211d421325629565a6dc f262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f265 : X 32723437470 4095 10 := fin (sp 67645734912 f260 (sp 1056964608 f264 (sp 16515072 f262 (sp 4032 t208 (sp 63 t207 (zz (sm t200 (sm t2 (sm t201 (sm t132 (sm t202 (sm t76 (sm t178 (sm t179 (sm t133 (sm t180 (sm t203 (sm t204 (sm t205 (sm t206 ee))))))))))))))))))))
def f266 : X 47994374912 4095 6 := xx ee
def f267 : X 47994372096 4095 5 := xx ee
def f268 : X 50176122880 3455 9 := xx ee
def t209 : X 41449840640 3967 8 := tP 0x31a36041445a4d45185dc61d66375e7a38a3 f105
def f269 : X 50176122880 3967 9 := fin (sp 8726282760 f268 (zz (sm t209 ee)))
def f270 : X 50176122880 1999 9 := xx ee
def t210 : X 783998976 2031 8 := tP 0x1cd21325934f3953db45b4d555a5da69f6e07617e0 f54
def f271 : X 50176122880 2031 9 := fin (sp 67645734912 f270 (zz (sm t210 ee)))
def t211 : X 49404370944 2015 8 := tP 0x3503933d645f4da55c59a5e069c7617e1862 f23
def f272 : X 50176122880 2015 9 := fin (sp 1056964608 f270 (zz (sm t211 ee)))
def t212 : X 42960158720 2047 3 := tP 0x4214635615a1863 f4
def t213 : X 715825152 2047 6 := tP 0x3d05566dc f53
def f273 : X 50176122880 2047 9 := fin (sp 67645734912 f272 (sp 1056964608 f271 (zz (sm t212 (sm t213 ee)))))
def t214 : X 85196800 4079 3 := tP 0x41445a49451a59a5d861a f4
def t215 : X 204472320 4079 3 := tP 0x41445a55a59a5db f4
def t216 : X 5452595200 4079 3 := tP 0x42045a59e5d8620 f4
def t217 : X 39258685440 4079 3 := tP 0x42045a5a35dd6a0760823 f4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f274 : X 49085153280 4079 8 := xx (sm t214 (sm t215 (sm t216 (sm t217 ee))))
def t218 : X 47994552320 3583 8 := tP 0x3923d845e55a5e0761 f274
def f275 : X 50176122880 3583 9 := fin (sp 2181570690 f268 (zz (sm t218 ee)))
def t219 : X 238608384 4095 5 := tP 0x3d05566dc f0
def t220 : X 715825152 4095 5 := tP 0x1931d729531935d3d341b4574d55595db61d65b6dd71d f1
def t221 : X 749912064 4095 5 := tP 0x18e1cf29131a35b41d51a55b5dd61a65b71d f1
def t222 : X 40812306432 4095 5 := tP 0x3573934144544d451759766369f7207e3823 f0
def t223 : X 47256354816 4095 5 := tP 0x1911cf28e3233613914205235615e0620661723 f1
def t224 : X 783998976 4095 7 := tP 0x1cd21325934f3953db45b4d555a5da69f6e07617e0 f2
def t225 : X 49404370944 4095 7 := tP 0x1cd21325f34f3953e14614e15175635e17e3821 f2
def t226 : X 50175934464 4095 6 := tP 0x2132592df55a5e0761 f266
def t227 : X 50176122880 3839 9 := tP 0x39151765f6a36e1760 f273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f276 : X 50176122880 4095 9 := fin (sp 34905131040 f273 (sp 8726282760 f275 (sp 4363141380 t227 (sp 2181570690 f269 (zz (sm t219 (sm t220 (sm t221 (sm t222 (sm t223 (sm f267 (sm t224 (sm t225 (sm t226 ee))))))))))))))
def f277 : X 50175937408 2029 9 := xx ee
def t228 : X 50163878784 2045 8 := tP 0x1e020d25a2cd3613db45a4df5595e065b6df75f7e3863 f75
def t229 : X 50175937408 2037 9 := tP 0x2094d951b55a5dd821 f277
def f278 : X 50175937408 2045 9 := fin (sp 16515072 t229 (zz (sm t228 ee)))
def t230 : X 45812812416 4093 8 := tP 0x1d72132532952d535d39941b4dd5595db66369f6df7217617e38238638a3 f133
def t231 : X 50175937408 3837 9 := tP 0x20b51765f6a36e1760 f278
def f279 : X 50175937408 4093 9 := fin (sp 4363141380 t231 (zz (sm t230 ee)))
def f280 : X 50176125824 4089 10 := xx ee
def f281 : X 50176125824 4093 10 := fin (sp 258048 f280 (zz (sm f279 ee)))
def t232 : X 50176122926 4094 10 := tP 0x470880c914b f281
def f282 : X 50176122926 4095 10 := fin (sp 63 t232 (zz (sm f276 ee)))
def f283 : X 49404373888 2047 8 := xx ee
def t233 : X 32715573150 4093 8 := tP 0x4b08d0ce10f1e020d25a2912cd3613db45a4df5215595e065f6a16df7207e28228628a3 f283
def f284 : X 32715573150 4095 8 := fin (sp 4032 t233 (zz (sm t7 ee)))
def f285 : X 25082032128 4063 7 := xx ee
def f286 : X 25088061440 4055 8 := xx (sm f105 ee)
def f287 : X 25088061440 4063 8 := fin (sp 16515072 f286 (zz (sm f285 ee)))
def f288 : X 49404373934 4090 9 := xx ee
def t234 : X 49404185518 4093 8 := tP 0x4c08d0ce1501d22162582d93153573934144934d451555a5975dc62166369f7207a17e38238a3 f287
def t235 : X 49404373934 4089 9 := tP 0x470880c914b f288
def f289 : X 49404373934 4093 9 := fin (sp 258048 t235 (zz (sm t234 ee)))
def t236 : X 784001920 4095 8 := tP 0x4d08e0d110f24b28b2cd34e3914dc51f5605e16dd71d7627e2822 f284
def t237 : X 784001966 4094 9 := tP 0x4708b0c914839151765f6a06e1763823 f289
def f290 : X 784001966 4095 9 := fin (sp 63 t237 (zz (sm t236 ee)))
def f291 : X 369190272 4095 4 := xx ee
def t238 : X 5452595200 4095 2 := tP 0x51859a69e720 f257
def t239 : X 6442475520 4095 2 := tP 0x35439669f720 f257
def t240 : X 184595136 4095 5 := tP 0x24a3d06dc f1
def t241 : X 15267267456 4095 5 := tP 0x1cd20e25036039f4214df5205a165a6df71f7e0821 f0
def t242 : X 14176748352 4095 4 := tP 0x1871d821824a29e35b39e42161b65a69b6de7207a1821 f291
def f292 : X 16357848000 4095 8 := xx (sm t238 (sm t239 (sm t240 (sm t1 (sm t241 (sm t242 ee))))))
def f293 : X 16357848015 4090 9 := xx ee
def t243 : X 16357786575 4093 8 := tP 0xc04d08e0d01921d321425631a35839941b4994da51859b62065e69f6dc7217a07e0862 f287
def t244 : X 16357848015 4089 9 := tP 0x60470880c9 f293
def f294 : X 16357848015 4093 9 := fin (sp 258048 t244 (zz (sm t243 ee)))
def t245 : X 16357848015 4094 9 := tP 0x60470880c9 f294
def f295 : X 16357848015 4095 9 := fin (sp 63 t245 (zz (sm f292 ee)))
def t246 : X 715655808 4095 5 := tP 0x1cd24e2d035b39941d4d951b55b59d5dd65b69b71d f0
def t247 : X 40812153216 4095 5 := tP 0x1cd20e2d03573934144d451759766369f7207e3823 f0
def f296 : X 50175937408 4095 8 := xx (sm t246 (sm t241 (sm t247 (sm f267 ee))))
def f297 : X 50175937454 4062 9 := xx ee
def t248 : X 50163878830 4093 8 := tP 0x4c08d0ce1501d22132542d631a35d39941b49d4db51a59962066369f6e07217617a07e38218a3 f287
def t249 : X 50175937454 4085 9 := tP 0x4708b0c814920924b4d951d55a5db65f6a36e0761 f297
def f298 : X 50175937454 4093 9 := fin (sp 16515072 t249 (zz (sm t248 ee)))
def t250 : X 50175937454 4094 9 := tP 0x470880c914b f298
def f299 : X 50175937454 4095 9 := fin (sp 63 t250 (zz (sm f296 ee)))
def f300 : X 62277267130 2047 7 := xx ee
def t251 : X 65431388160 4095 6 := tP 0x5c0e21101dd26329135b39c3e14214626a16dd7237627e18228628a3 f11
def t252 : X 65431392000 4093 7 := tP 0x5c0e211014a1dd21c26329135b3a23e14214636a16e371d7637e1821 f300
def f301 : X 65431392000 4095 7 := fin (sp 4032 t252 (zz (sm t251 ee)))
def f302 : X 65431392060 4094 8 := xx ee
def f303 : X 65431392060 4095 8 := fin (sp 63 f302 (zz (sm f301 ee)))
def f304 : X 511303710 4095 7 := xx ee
def f305 : X 49404373934 4090 10 := xx ee
def f306 : X 49404373934 4091 10 := fin (sp 63 f305 (zz (sm t96 ee)))
def f307 : X 15270994816 3919 9 := xx ee
def f308 : X 15270994816 3935 9 := fin (sp 1056964608 f307 (zz (sm f63 ee)))
def f309 : X 15270994816 3535 9 := xx ee
def f310 : X 15270994816 3551 9 := fin (sp 1056964608 f309 (zz (sm f54 ee)))
def f311 : X 15270994816 4063 9 := fin (sp 8726282760 f310 (sp 2181570690 f308 (zz (sm t79 (sm t104 (sm f123 ee))))))
def f312 : X 56720837888 2029 9 := xx ee
def t253 : X 56720834560 2031 8 := tP 0x1e02222633543963d74204624d65205625a35e06a07237627e08238628a3 f54
def f313 : X 56720837888 2031 9 := fin (sp 4032 f312 (zz (sm t253 ee)))
def f314 : X 63265549952 2543 10 := xx ee
def t254 : X 54539267200 3055 9 := tP 0x1c821f2a32e234e3934174564d465a71d7e0 f313
def f315 : X 63265549952 3055 10 := fin (sp 8726282760 f314 (zz (sm t254 ee)))
def t255 : X 45812984448 4079 9 := tP 0x20b39151765f6a36e1763823 f311
def f316 : X 63265549952 4079 10 := fin (sp 17452565520 f315 (zz (sm t255 ee)))
def f317 : X 67628687360 2559 10 := xx ee
def t256 : X 58902405120 3071 9 := tP 0x1e021f2a32e235439341745665a71d7e08a3 f126
def f318 : X 67628687360 3071 10 := fin (sp 8726282760 f317 (zz (sm t256 ee)))
def f319 : X 67628691390 4090 13 := xx ee
def f320 : X 67628691390 4089 13 := xx ee
def f321 : X 67628691390 4083 13 := xx ee
def f322 : X 67628691390 4075 13 := xx ee
def f323 : X 67628691390 4059 13 := xx ee
def f324 : X 31632773120 2991 9 := xx ee
def t257 : X 14180208640 4015 8 := tP 0x1d421225531436039e3e151556061965e6a06e179f7e0 f241
def f325 : X 31632773120 4015 9 := fin (sp 17452565520 f324 (zz (sm t257 ee)))
def f326 : X 16361779200 3743 9 := xx ee
def f327 : X 16361779200 3807 9 := fin (sp 1090785345 f326 (zz (sm f19 ee)))
def f328 : X 63250345600 1007 9 := xx ee
def t258 : X 45801974400 2031 8 := tP 0x20b39165f6a36e1763823 f241
def f329 : X 63250345600 2031 9 := fin (sp 17452565520 f328 (zz (sm t258 ee)))
def t259 : X 920346624 3963 8 := tP 0x1d429a2ce35739441d51a599 f14
def t260 : X 32723558400 3963 9 := tP 0x31935939a3db41c49361979f f325
def t261 : X 49404373888 3963 9 := tP 0x1d720b24a2a32d13543913d042051755659f65f6a3721760823 f135
def t262 : X 50164067200 3963 9 := tP 0x1cc2122532d431a35d3993db4554d451a55a62066369f6e17607a3 f327
def t263 : X 63265546240 3963 9 := tP 0x1d72552962d335d3db41c4594d77e3 f329
def f330 : X 67628691328 3963 12 := xx (sm t259 (sm t260 (sm t261 (sm t262 (sm t263 ee)))))
def f331 : X 67628691390 3962 13 := xx ee
def f332 : X 67628691390 3963 13 := fin (sp 63 f331 (zz (sm f330 ee)))
def t264 : X 41439879168 3835 7 := tP 0x1dd2592da35d39945a4e355f5e066369f760821 f84
def t265 : X 647651328 3835 6 := tP 0x34f3903d741d4d55165996616a2763 f44
def t266 : X 15270993920 3835 8 := tP 0x190930df10d3593933df4d951855c61b65e69c6e171f79f7e2821 f28
def t267 : X 64440483840 3835 8 := tP 0x1d021626234f3953e14564d65175635a25e17e3821 f63
def f333 : X 67628687360 3835 11 := xx (sm t264 (sm t265 (sm t266 (sm t267 ee))))
def f334 : X 67628691328 3833 12 := xx ee
def f335 : X 67628691328 3835 12 := fin (sp 4032 f334 (zz (sm f333 ee)))
def f336 : X 67628691390 3834 13 := xx ee
def f337 : X 67628691390 3835 13 := fin (sp 63 f336 (zz (sm f335 ee)))
def t268 : X 21810380800 3055 3 := tP 0x3603a26a07227e0822 f18
def f338 : X 65446871040 3055 8 := xx (sm t268 ee)
def f339 : X 51266715648 3887 9 := xx ee
def t269 : X 49085153280 4015 8 := tP 0x49661c7a2 f338
def f340 : X 51266715648 4015 9 := fin (sp 2181570690 f339 (zz (sm t269 ee)))
def t270 : X 14176747520 3551 4 := tP 0x39e3d852055a61e69e6e0821 f17
def t271 : X 15032442880 3551 4 := tP 0x35439f3d452055f821 f17
def f341 : X 16357847040 3551 8 := xx (sm t270 (sm t271 ee))
def t272 : X 61083746360 3055 8 := tP 0xcc10d14e3153613953db55b5985d961966369b6dd71d75e7a37e2821863 f341
def t273 : X 1056440382 3055 9 := tP 0x470880c910d14e1d425a3573dd55959d5df7207617e1821 f310
def t274 : X 67612180542 3055 9 := tP 0x470880c910d14e1e025a36139a3db4df5205596636dd71d75f7e2821862 f310
def t275 : X 67628433408 3055 9 := tP 0x49661c7a2 f340
def t276 : X 32723435550 3055 9 := tP 0x470880ca10b1d42132952d636039f4214625605a05e065a6df71f75f7e1822862 f171
def t277 : X 58902183990 3055 9 := tP 0x4708810a14b1e021f2a32e23543934174564df5205a25e365a71d7e08a3 f171
def f342 : X 67628433470 3055 11 := xx (sm t272 (sm t273 (sm t274 (sm t275 (sm t276 (sm t277 ee))))))
def f343 : X 67628691328 2555 12 := xx ee
def t278 : X 50176125824 3579 11 := tP 0x470930d910d15f2132592cd35f3963dc46255a5e0761 f342
def f344 : X 67628691328 3579 12 := fin (sp 17452565520 f343 (zz (sm t278 ee)))
def f345 : X 67628691390 3578 13 := xx ee
def f346 : X 67628691390 3579 13 := fin (sp 63 f345 (zz (sm f344 ee)))
def t279 : X 30541873152 3551 6 := tP 0x35c39a3db4d659c7e2 f50
def t280 : X 27924104858 3551 8 := tP 0xd310715f2562e25e1862 f90
def t281 : X 15270936590 3551 7 := tP 0x470880c92094d951b55a821 f216
def t282 : X 15270937472 3551 7 := tP 0x2094d951b55a821 f216
def t283 : X 30541874972 3551 9 := tP 0x8b0ce11020a2512d139641445551c55759a5db6a26dd7207618638a3 f313
def t284 : X 32723435550 3551 9 := tP 0x470880ca10b2132992df35f39641c46255f59a5e069f6df71f761822862 f171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f347 : X 32723437470 3551 11 := xx (sm t279 (sm t280 (sm t281 (sm t282 (sm t283 (sm t99 (sm t284 ee)))))))
def t285 : X 58902408576 3067 11 := tP 0x540930d61171e021f2622a32d43533964174624df5205635a05e365a6dc71d7e0863 f347
def f348 : X 67628691328 3067 12 := fin (sp 8726282760 f343 (zz (sm t285 ee)))
def f349 : X 67628691390 3066 13 := xx ee
def f350 : X 67628691390 3067 13 := fin (sp 63 f349 (zz (sm f348 ee)))
def t286 : X 238551054 3823 7 := tP 0x470890cb24b51765f6a16e3863 f84
def t287 : X 30541873152 3823 7 := tP 0x1d42162553603a23e15566a06e27217e0821862 f26
def t288 : X 23991418902 3823 6 := tP 0x4f0901113d141156259f5e066269f7207e1823863 f44
def f351 : X 32723435550 3823 10 := xx (sm t286 (sm t287 (sm t288 ee)))
def f352 : X 67628687360 1531 11 := xx ee
def t289 : X 58902405120 2043 10 := tP 0x6008e0da11436041a4544df52055959f5d96636a06dd7237e2863 f351
def f353 : X 67628687360 2043 11 := fin (sp 8726282760 f352 (zz (sm t289 ee)))
def f354 : X 67628691328 2041 12 := xx ee
def f355 : X 67628691328 2043 12 := fin (sp 4032 f354 (zz (sm f353 ee)))
def f356 : X 67628691390 2042 13 := xx ee
def f357 : X 67628691390 2043 13 := fin (sp 63 f356 (zz (sm f355 ee)))
def t290 : X 15270993934 4091 9 := tP 0x470880c91d421325536039f3e165a f311
def t291 : X 15270994816 4091 9 := tP 0x1d421325536039f3e165a f311
def t292 : X 45812981802 4091 9 := tP 0x470c81491d721325535d3993db4594d551766369f6e175f7e3823 f311
def t293 : X 920350080 4091 9 := tP 0x1d429a2ce35741d599 f126
def t294 : X 63265549952 4091 10 := tP 0x1d72552962d335d3db41c4597e3 f316
def t295 : X 65447116860 4091 10 := tP 0x8d0d311915f3593963dc4624d955a5e0761 f318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f358 : X 67628691390 4091 13 := fin (sp 34905131040 f357 (sp 17452565520 f350 (sp 8726282760 f346 (sp 4363141380 f337 (sp 2181570690 f332 (sp 67645734912 f323 (sp 1056964608 f322 (sp 16515072 f321 (sp 4032 f320 (sp 63 f319 (zz (sm t290 (sm t291 (sm t292 (sm t293 (sm f219 (sm f306 (sm t294 (sm t295 ee)))))))))))))))))))
def t296 : X 56720834560 4095 7 := tP 0x1d020e25135c39a3dd45a4e252056359a5dc69d7227637e38628a3 f2
def t297 : X 64440483840 4095 7 := tP 0x1d021626234f3953e14564d65175635a25e17e3821 f2
def t298 : X 65446871100 4095 9 := tP 0x8d0ce10f15134f3963dc4624dc55a59c5e065c7617e2 f276
def t299 : X 920128950 4095 8 := tP 0xc524b4db51f5a05e16dd7627e2822 f284
def t300 : X 1022607420 4095 8 := tP 0x5008e0d110f1501cf20e25029135c39a3dd41b45d51a55b59d5dc69f6e07217627e2822 f102
def t301 : X 32723558400 4095 8 := tP 0x500960e211c1cd21325f29934f3953e141b4db51656259c66169b6df7217e2821 f102
def t302 : X 50164064302 4095 8 := tP 0x460870c81491891c920931161d7a3 f292
def t303 : X 58888031670 4095 8 := tP 0x4608c10d14e18b2d030e3504a34df5205a261d763 f258
def t304 : X 58888252800 4095 8 := tP 0x18b3114a34df5205a261d763 f258
def t305 : X 58902183990 4095 8 := tP 0x540930d61171561e021f2622a34e051f5a25e365a6dc71d7e0863 f284
def t306 : X 63250108090 4095 8 := tP 0x480cd10e14f1e121f2622a32d035b3993dc41d4e252156359d6626e17237e18218628a3 f6
def t307 : X 63265308730 4095 8 := tP 0x460c71081491931d321f25931635f3a23dc4d655f5a25dc61c6a36dd76379f7e2821863 f292
def t308 : X 50176125824 4095 10 := tP 0x470880c914b f282
def t309 : X 58902187446 4095 10 := tP 0xc524b4df5205635a25e36dd863 f265
def t310 : X 58902408576 4095 10 := tP 0x4d08e0d111024b2cd34e3914df5205635a25e36dd863 f265
def t311 : X 67628433470 4095 10 := tP 0x930d910d15f3963dc46255a5e0761 f282
def t312 : X 49404373934 4095 9 := tP 0x8520b39151765f6a36e1760823 f290
def t313 : X 50164067246 4095 9 := tP 0x518b31161d7a3 f295
def t314 : X 67612438462 4095 11 := tP 0x518b31161d7a3 f256
abbrev Qaa (k : ℕ) (s : St) : Bool := !Qct 67628691390 13833969810 53794721580 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev Qat := QdZ 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820
abbrev Ql3 : List St := ((Qew 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qc4 67628691390 13833969810 [(715825194,8),(715827840,8),(851971250,8),(852176000,8),(15036112910,8),(15036113792,8),(28353496730,8),(30072225820,8),(30541873180,8),(56720834560,8),(64440483840,8),(65446871100,10),(511182750,9),(920128950,9),(1022607420,9),(32212379550,9),(32723437440,9),(32723558400,9),(50164064302,9),(50175937408,9),(58888031670,9),(58888252800,9),(58902183990,9),(63250108090,9),(63265308730,9),(15445690,8),(511303710,8),(988524218,11),(32715696030,11),(32723437470,11),(50176122926,11),(50176125824,11),(58902187446,11),(58902408576,11),(67628433470,11),(784001966,10),(49404373934,10),(50164067246,10),(50175937454,10),(65431392060,9),(63265550010,12),(1056698302,12),(66588503998,12),(67612438462,12)] (inpA 4095)) (fun l => Qde 67628691390 [258048] l && QbP 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820 0x8618619238e38e28a28a28a28a59649249249249249249248e5965965965965965 13 l)).map (fun l => (⟨0, Nat.sub 0x8618619238e38e28a28a28a28a59649249249249249249248e5965965965965965 (sumC l), l⟩ : St)))
abbrev QmY : List W := [⟨62, 0x3ffffffff0005500002a80001, 0x700038001c000e000700038001c000e000700038001c000e00073004600003200019, 0x3fff1fff80001100000880000, 0x700038001c000e000700038001c000e000700038001ffff1fff83001300001880018, 0x40040000000000000040040041000000001040000040040040, 0, 0x40040000000000000040040041000000001040000040040040⟩, ⟨3968, 0x7fffc000000000000050000028000, 0x78003c001e000f00078003c001e000f00078003c001e000f000780002040130031300, 0x7fe1c000000000000010000008000, 0x78003c001e000f00078003c001e000f00078003c7fe1c00f000780002010130019300, 0x1000001000001001001000001040001000041041040001000001, 0, 0x1000001000001001001000001040001000041041040001000001⟩, ⟨253952, 0x3ffffffffffff8000000000000aa80005540002aa0, 0x18000c0006000300018000c0006000300018000c000600030001800a20006600002020, 0x3fcfffe7fff3f8000000000000a080001140000a80, 0x18000c0006000300018000c000603fcfffe7fff3f8060003000180a0a0003340000a80, 0x1000001001000040000001041001040001000041040001001000001000, 0, 0x1000001001000040000001041001040001000041040001001000001000⟩, ⟨16252928, 0xffffffffc0000000000000000000000000002a80001550000a, 0xe000700038001c000e000700038001c000e000700038001c000e0080488200444c8082, 0xf8fffc7fc00000000000000000000000000022000011100008, 0xe000700038001c000e00f8fffc7fc1c000e000700038001c000e0080620200511c8088, 0x40000040040000000000001000000040041001000040000000000001000000000, 0, 0x40000040040000000000001000000040041001000040000000000001000000000⟩, ⟨1040187392, 0x7ffffffffffff000000000000000000000000000000000040002aa800055400, 0x300018000c0006000300018000c0006000300018000c000600030004400090000804c00, 0x73fff9fffcfff0000000000000000000000000000000000000022a800051000, 0x3000180073fff9fffcfff18000c0006000300018000c00060003000040023a800851800, 0x1000000001000000000000000040000000000000040000001000040041000000, 0, 0x1000000001000000000000000040000000000000040000001000040041000000⟩, ⟨66571993088, 0x1ffffffff8000000000000000000000000000000000000000000000015500002a8000154, 0x1c000e000700038001c000e000700038001c000e000700038001c0000191109888100044, 0x3fff1fff800000000000000000000000000000000000000000000001440000220000110, 0x3fff1ffff00038001c000e000700038001c000e000700038001c00014c1109a20100110, 0x40000000040000000000041040000000000000001041000000000000041041, 0, 0x40000000040000000000041040000000000000001041000000000000041041⟩, ⟨2181570690, 0xffffffffc0001ffff800505500282a801, 0x5200290014800a4005200290014800a4005200290014800a4005200c001091000c08846, 0xd6ffeb7fc0001adff0004044002022001, 0x5200290014800a4005200290014800a4005200d6ffeb7fca401adff40040c4002422047, 0x40000000000000000000000000000000000001000041041040000000000, 0, 0x40000000000000000000000000000000000001000041041040000000000⟩, ⟨4363141380, 0xffff800000000000000007fffc0000000000000000000000000152800029400014a, 0x20891044882244112208910448822441122089104488224411220891620000610006509, 0xefbb0000000000000000077dd800000000000000000000000000108000084000042, 0x2089efbb08224411220891044f7dd841122089104488224411220890308000484006443, 0x1000000000000000000040041040000000000000000000000001000041041, 0, 0x1000000000000000000040041040000000000000000000000001000041041⟩, ⟨8726282760, 0x1ffff0000000000001ffff0000000000001ffff000000000000000002850280428040294, 0x4120209010480824041202090104808240412020901048082404122040a00026260290, 0x1fbed0000000000001fbed0000000000001fbed000000000000000000810080408000004, 0x1fbed0209010480825fbed0209010480825fbed02090104808240412081088040e220004, 0x41000000000000001041000000000040000040000000041000, 0, 0x41000000000000001041000000000040000040000000041000⟩, ⟨17452565520, 0x3fffe0000000000003fffe0000000000003fffe00000280528140294020, 0x882044102208110408820441022081104088204410220811040882000881681c8090000, 0x2efbe0000000000002efbe0000000000002efbe00000200400000204020, 0x8820441022082efbe8820441022082efbe8820441022082efbe88200208440088204020, 0x1041040000041000000000000000041000000000000000000041000041, 0, 0x1041040000041000000000000000041000000000000000000041000041⟩, ⟨34905131040, 0x7fffc00000000ffff8000000000000000000000000000004002802801501400, 0x1014480a2405120289014480a2405120289014480a240512028901440916406801101020, 0x3faec000000007f5d8000000000000000000000000000004000800000400400, 0x1014480a23faee028901447f5dc05120289014480a240512028901444914c04000400420, 0x41001000000000000041040001000001041041000000, 0, 0x41001000000000000041040001000001041041000000⟩]
abbrev n359_R : List St := [991,1007,1015,1021,1022,1023,1503,1519,1527,1533,1534,1535,1759,1775,1783,1789,1790,1791,1887,1903,1911,1917,1918,1919,1951,1967,1975,1981,1982,1983,2015,2031,2039,2045,2046,2047].map (QmN 0x8618619238e38e28a28a28a28a59649249249249249249248e5965965965965965 QmY)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QmW : Ql3 = n359_R := by decide +kernel
abbrev Qmz : List St := (n359_R.take 1).flatMap (Qat 12)
def Qmv : (Qmz).all (Qaa 12) = true := by decide +kernel
def Qmw : (n359_R.take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qmv
abbrev n359_Y3 : List St := ((n359_R.drop 1).take 1).flatMap (Qat 12)
def Qmt : (n359_Y3.take 1).all (Qaa 12) = true := by decide +kernel
def Qms : ((n359_Y3.drop 1).take 1).all (Qaa 12) = true := by decide +kernel
def Qmr : (n359_Y3.drop 2).all (Qaa 12) = true := by decide +kernel
def Qmu : ((n359_R.drop 1).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y3 (Qaa 12) 1 Qmt (Qab n359_Y3 (Qaa 12) 1 1 Qms Qmr))
abbrev Qmy : List St := ((n359_R.drop 2).take 1).flatMap (Qat 12)
def Qmp : (Qmy).all (Qaa 12) = true := by decide +kernel
def Qmq : ((n359_R.drop 2).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qmp
abbrev n359_Y9 : List St := ((n359_R.drop 3).take 1).flatMap (Qat 12)
def QlB : (n359_Y9.take 1).all (Qaa 12) = true := by decide +kernel
def QlA : ((n359_Y9.drop 1).take 1).all (Qaa 12) = true := by decide +kernel
def Qlz : ((n359_Y9.drop 2).take 1).all (Qaa 12) = true := by decide +kernel
def Qly : ((n359_Y9.drop 3).take 1).all (Qaa 12) = true := by decide +kernel
def Qlx : ((n359_Y9.drop 4).take 1).all (Qaa 12) = true := by decide +kernel
def Qlw : ((n359_Y9.drop 5).take 1).all (Qaa 12) = true := by decide +kernel
def Qlv : ((n359_Y9.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def Qlu : (n359_Y9.drop 7).all (Qaa 12) = true := by decide +kernel
def Qmo : ((n359_R.drop 3).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y9 (Qaa 12) 1 QlB (Qab n359_Y9 (Qaa 12) 1 1 QlA (Qab n359_Y9 (Qaa 12) 2 1 Qlz (Qab n359_Y9 (Qaa 12) 3 1 Qly (Qab n359_Y9 (Qaa 12) 4 1 Qlx (Qab n359_Y9 (Qaa 12) 5 1 Qlw (Qab n359_Y9 (Qaa 12) 6 1 Qlv Qlu)))))))
abbrev QlH : List St := ((n359_R.drop 4).take 1).flatMap (Qat 12)
def Qls : (QlH).all (Qaa 12) = true := by decide +kernel
def Qlt : ((n359_R.drop 4).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qls
abbrev n359_Y20 : List St := ((n359_R.drop 5).take 1).flatMap (Qat 12)
def Qlq : (n359_Y20.take 1).all (Qaa 12) = true := by decide +kernel
def Qlp : ((n359_Y20.drop 1).take 1).all (Qaa 12) = true := by decide +kernel
def Qlo : ((n359_Y20.drop 2).take 1).all (Qaa 12) = true := by decide +kernel
def Qln : ((n359_Y20.drop 3).take 3).all (Qaa 12) = true := by decide +kernel
def Qlm : ((n359_Y20.drop 6).take 3).all (Qaa 12) = true := by decide +kernel
def Qll : (n359_Y20.drop 9).all (Qaa 12) = true := by decide +kernel
def Qlr : ((n359_R.drop 5).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y20 (Qaa 12) 1 Qlq (Qab n359_Y20 (Qaa 12) 1 1 Qlp (Qab n359_Y20 (Qaa 12) 2 1 Qlo (Qab n359_Y20 (Qaa 12) 3 3 Qln (Qab n359_Y20 (Qaa 12) 6 3 Qlm Qll)))))
abbrev n359_Y27 : List St := ((n359_R.drop 6).take 1).flatMap (Qat 12)
def Qlj : (n359_Y27.take 2).all (Qaa 12) = true := by decide +kernel
def Qli : ((n359_Y27.drop 2).take 1).all (Qaa 12) = true := by decide +kernel
def Qlh : (n359_Y27.drop 3).all (Qaa 12) = true := by decide +kernel
def Qlk : ((n359_R.drop 6).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y27 (Qaa 12) 2 Qlj (Qab n359_Y27 (Qaa 12) 2 1 Qli Qlh))
abbrev n359_Y31 : List St := ((n359_R.drop 7).take 1).flatMap (Qat 12)
abbrev n359_Y32 : List St := (n359_Y31.take 1).flatMap (Qat 11)
def Qle : (n359_Y32.take 2).all (Qaa 11) = true := by decide +kernel
def Qld : (n359_Y32.drop 2).all (Qaa 11) = true := by decide +kernel
def Qlf : (n359_Y31.take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y32 (Qaa 11) 2 Qle Qld)
def Qlc : ((n359_Y31.drop 1).take 2).all (Qaa 12) = true := by decide +kernel
def Qlb : (n359_Y31.drop 3).all (Qaa 12) = true := by decide +kernel
def Qlg : ((n359_R.drop 7).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y31 (Qaa 12) 1 Qlf (Qab n359_Y31 (Qaa 12) 1 2 Qlc Qlb))
abbrev QlG : List St := ((n359_R.drop 8).take 1).flatMap (Qat 12)
def Qk9 : (QlG).all (Qaa 12) = true := by decide +kernel
def Qla : ((n359_R.drop 8).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qk9
abbrev n359_Y39 : List St := ((n359_R.drop 9).take 1).flatMap (Qat 12)
def Qk7 : (n359_Y39.take 1).all (Qaa 12) = true := by decide +kernel
def Qk6 : ((n359_Y39.drop 1).take 3).all (Qaa 12) = true := by decide +kernel
def Qk5 : ((n359_Y39.drop 4).take 1).all (Qaa 12) = true := by decide +kernel
def Qk4 : ((n359_Y39.drop 5).take 1).all (Qaa 12) = true := by decide +kernel
def Qk3 : ((n359_Y39.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def Qk2 : (n359_Y39.drop 7).all (Qaa 12) = true := by decide +kernel
def Qk8 : ((n359_R.drop 9).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y39 (Qaa 12) 1 Qk7 (Qab n359_Y39 (Qaa 12) 1 3 Qk6 (Qab n359_Y39 (Qaa 12) 4 1 Qk5 (Qab n359_Y39 (Qaa 12) 5 1 Qk4 (Qab n359_Y39 (Qaa 12) 6 1 Qk3 Qk2)))))
abbrev n359_Y46 : List St := ((n359_R.drop 10).take 1).flatMap (Qat 12)
def Qk0 : (n359_Y46.take 4).all (Qaa 12) = true := by decide +kernel
def QkZ : (n359_Y46.drop 4).all (Qaa 12) = true := by decide +kernel
def Qk1 : ((n359_R.drop 10).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y46 (Qaa 12) 4 Qk0 QkZ)
abbrev n359_Y49 : List St := ((n359_R.drop 11).take 1).flatMap (Qat 12)
def QkX : (n359_Y49.take 1).all (Qaa 12) = true := by decide +kernel
def QkW : ((n359_Y49.drop 1).take 1).all (Qaa 12) = true := by decide +kernel
def QkV : ((n359_Y49.drop 2).take 4).all (Qaa 12) = true := by decide +kernel
def QkU : ((n359_Y49.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def QkT : (n359_Y49.drop 7).all (Qaa 12) = true := by decide +kernel
def QkY : ((n359_R.drop 11).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y49 (Qaa 12) 1 QkX (Qab n359_Y49 (Qaa 12) 1 1 QkW (Qab n359_Y49 (Qaa 12) 2 4 QkV (Qab n359_Y49 (Qaa 12) 6 1 QkU QkT))))
abbrev n359_Y55 : List St := ((n359_R.drop 12).take 1).flatMap (Qat 12)
def QkR : (n359_Y55.take 3).all (Qaa 12) = true := by decide +kernel
def QkQ : ((n359_Y55.drop 3).take 1).all (Qaa 12) = true := by decide +kernel
def QkP : (n359_Y55.drop 4).all (Qaa 12) = true := by decide +kernel
def QkS : ((n359_R.drop 12).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y55 (Qaa 12) 3 QkR (Qab n359_Y55 (Qaa 12) 3 1 QkQ QkP))
abbrev n359_Y59 : List St := ((n359_R.drop 13).take 1).flatMap (Qat 12)
def QkN : (n359_Y59.take 3).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y61 : List St := (n359_Y59.drop 3).flatMap (Qat 11)
def QkL : (n359_Y61.take 3).all (Qaa 11) = true := by decide +kernel
def QkK : (n359_Y61.drop 3).all (Qaa 11) = true := by decide +kernel
def QkM : (n359_Y59.drop 3).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y61 (Qaa 11) 3 QkL QkK)
def QkO : ((n359_R.drop 13).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y59 (Qaa 12) 3 QkN QkM)
abbrev QlF : List St := ((n359_R.drop 14).take 1).flatMap (Qat 12)
def QkI : (QlF).all (Qaa 12) = true := by decide +kernel
def QkJ : ((n359_R.drop 14).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) QkI
abbrev n359_Y66 : List St := ((n359_R.drop 15).take 1).flatMap (Qat 12)
def QkG : (n359_Y66.take 1).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y68 : List St := ((n359_Y66.drop 1).take 1).flatMap (Qat 11)
def QkE : (n359_Y68.take 2).all (Qaa 11) = true := by decide +kernel
def QkD : (n359_Y68.drop 2).all (Qaa 11) = true := by decide +kernel
def QkF : ((n359_Y66.drop 1).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y68 (Qaa 11) 2 QkE QkD)
def QkC : ((n359_Y66.drop 2).take 3).all (Qaa 12) = true := by decide +kernel
def QkB : ((n359_Y66.drop 5).take 1).all (Qaa 12) = true := by decide +kernel
def QkA : ((n359_Y66.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def Qkz : (n359_Y66.drop 7).all (Qaa 12) = true := by decide +kernel
def QkH : ((n359_R.drop 15).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y66 (Qaa 12) 1 QkG (Qab n359_Y66 (Qaa 12) 1 1 QkF (Qab n359_Y66 (Qaa 12) 2 3 QkC (Qab n359_Y66 (Qaa 12) 5 1 QkB (Qab n359_Y66 (Qaa 12) 6 1 QkA Qkz)))))
abbrev n359_Y75 : List St := ((n359_R.drop 16).take 1).flatMap (Qat 12)
def Qkx : (n359_Y75.take 1).all (Qaa 12) = true := by decide +kernel
def Qkw : (n359_Y75.drop 1).all (Qaa 12) = true := by decide +kernel
def Qky : ((n359_R.drop 16).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y75 (Qaa 12) 1 Qkx Qkw)
abbrev n359_Y78 : List St := ((n359_R.drop 17).take 1).flatMap (Qat 12)
def Qku : (n359_Y78.take 1).all (Qaa 12) = true := by decide +kernel
def Qkt : ((n359_Y78.drop 1).take 1).all (Qaa 12) = true := by decide +kernel
def Qks : ((n359_Y78.drop 2).take 1).all (Qaa 12) = true := by decide +kernel
def Qkr : ((n359_Y78.drop 3).take 4).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y83 : List St := ((n359_Y78.drop 7).take 1).flatMap (Qat 11)
def Qkp : (n359_Y83.take 4).all (Qaa 11) = true := by decide +kernel
def Qko : ((n359_Y83.drop 4).take 1).all (Qaa 11) = true := by decide +kernel
def Qkn : ((n359_Y83.drop 5).take 1).all (Qaa 11) = true := by decide +kernel
def Qkm : (n359_Y83.drop 6).all (Qaa 11) = true := by decide +kernel
def Qkq : ((n359_Y78.drop 7).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y83 (Qaa 11) 4 Qkp (Qab n359_Y83 (Qaa 11) 4 1 Qko (Qab n359_Y83 (Qaa 11) 5 1 Qkn Qkm)))
def Qkl : (n359_Y78.drop 8).all (Qaa 12) = true := by decide +kernel
def Qkv : ((n359_R.drop 17).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y78 (Qaa 12) 1 Qku (Qab n359_Y78 (Qaa 12) 1 1 Qkt (Qab n359_Y78 (Qaa 12) 2 1 Qks (Qab n359_Y78 (Qaa 12) 3 4 Qkr (Qab n359_Y78 (Qaa 12) 7 1 Qkq Qkl)))))
abbrev QlE : List St := ((n359_R.drop 18).take 1).flatMap (Qat 12)
def Qkj : (QlE).all (Qaa 12) = true := by decide +kernel
def Qkk : ((n359_R.drop 18).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qkj
abbrev QlD : List St := ((n359_R.drop 19).take 1).flatMap (Qat 12)
def Qkh : (QlD).all (Qaa 12) = true := by decide +kernel
def Qki : ((n359_R.drop 19).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qkh
abbrev QlC : List St := ((n359_R.drop 20).take 1).flatMap (Qat 12)
def Qkf : (QlC).all (Qaa 12) = true := by decide +kernel
def Qkg : ((n359_R.drop 20).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qkf
abbrev n359_Y95 : List St := ((n359_R.drop 21).take 1).flatMap (Qat 12)
def Qkd : (n359_Y95.take 3).all (Qaa 12) = true := by decide +kernel
def Qkc : ((n359_Y95.drop 3).take 2).all (Qaa 12) = true := by decide +kernel
def Qkb : ((n359_Y95.drop 5).take 1).all (Qaa 12) = true := by decide +kernel
def Qka : (n359_Y95.drop 6).all (Qaa 12) = true := by decide +kernel
def Qke : ((n359_R.drop 21).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y95 (Qaa 12) 3 Qkd (Qab n359_Y95 (Qaa 12) 3 2 Qkc (Qab n359_Y95 (Qaa 12) 5 1 Qkb Qka)))
abbrev Qik : List St := ((n359_R.drop 22).take 1).flatMap (Qat 12)
def Qie : (Qik).all (Qaa 12) = true := by decide +kernel
def Qif : ((n359_R.drop 22).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qie
abbrev n359_Y102 : List St := ((n359_R.drop 23).take 1).flatMap (Qat 12)
def Qic : (n359_Y102.take 7).all (Qaa 12) = true := by decide +kernel
def Qib : (n359_Y102.drop 7).all (Qaa 12) = true := by decide +kernel
def Qid : ((n359_R.drop 23).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y102 (Qaa 12) 7 Qic Qib)
abbrev Qij : List St := ((n359_R.drop 24).take 1).flatMap (Qat 12)
def Qh9 : (Qij).all (Qaa 12) = true := by decide +kernel
def Qia : ((n359_R.drop 24).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qh9
abbrev Qii : List St := ((n359_R.drop 25).take 1).flatMap (Qat 12)
def Qh7 : (Qii).all (Qaa 12) = true := by decide +kernel
def Qh8 : ((n359_R.drop 25).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qh7
abbrev Qih : List St := ((n359_R.drop 26).take 1).flatMap (Qat 12)
def Qh5 : (Qih).all (Qaa 12) = true := by decide +kernel
def Qh6 : ((n359_R.drop 26).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qh5
abbrev n359_Y111 : List St := ((n359_R.drop 27).take 1).flatMap (Qat 12)
def Qh3 : (n359_Y111.take 2).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y113 : List St := ((n359_Y111.drop 2).take 1).flatMap (Qat 11)
def Qh1 : (n359_Y113.take 1).all (Qaa 11) = true := by decide +kernel
def Qh0 : ((n359_Y113.drop 1).take 1).all (Qaa 11) = true := by decide +kernel
def QhZ : ((n359_Y113.drop 2).take 3).all (Qaa 11) = true := by decide +kernel
def QhY : (n359_Y113.drop 5).all (Qaa 11) = true := by decide +kernel
def Qh2 : ((n359_Y111.drop 2).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y113 (Qaa 11) 1 Qh1 (Qab n359_Y113 (Qaa 11) 1 1 Qh0 (Qab n359_Y113 (Qaa 11) 2 3 QhZ QhY)))
def QhX : (n359_Y111.drop 3).all (Qaa 12) = true := by decide +kernel
def Qh4 : ((n359_R.drop 27).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y111 (Qaa 12) 2 Qh3 (Qab n359_Y111 (Qaa 12) 2 1 Qh2 QhX))
abbrev n359_Y119 : List St := ((n359_R.drop 28).take 1).flatMap (Qat 12)
def QhV : (n359_Y119.take 2).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y121 : List St := ((n359_Y119.drop 2).take 1).flatMap (Qat 11)
def QhT : (n359_Y121.take 1).all (Qaa 11) = true := by decide +kernel
def QhS : ((n359_Y121.drop 1).take 1).all (Qaa 11) = true := by decide +kernel
def QhR : ((n359_Y121.drop 2).take 1).all (Qaa 11) = true := by decide +kernel
def QhQ : (n359_Y121.drop 3).all (Qaa 11) = true := by decide +kernel
def QhU : ((n359_Y119.drop 2).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y121 (Qaa 11) 1 QhT (Qab n359_Y121 (Qaa 11) 1 1 QhS (Qab n359_Y121 (Qaa 11) 2 1 QhR QhQ)))
def QhP : (n359_Y119.drop 3).all (Qaa 12) = true := by decide +kernel
def QhW : ((n359_R.drop 28).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y119 (Qaa 12) 2 QhV (Qab n359_Y119 (Qaa 12) 2 1 QhU QhP))
abbrev n359_Y127 : List St := ((n359_R.drop 29).take 1).flatMap (Qat 12)
def QhN : (n359_Y127.take 5).all (Qaa 12) = true := by decide +kernel
def QhM : ((n359_Y127.drop 5).take 1).all (Qaa 12) = true := by decide +kernel
def QhL : (n359_Y127.drop 6).all (Qaa 12) = true := by decide +kernel
def QhO : ((n359_R.drop 29).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y127 (Qaa 12) 5 QhN (Qab n359_Y127 (Qaa 12) 5 1 QhM QhL))
abbrev n359_Y131 : List St := ((n359_R.drop 30).take 1).flatMap (Qat 12)
def QhJ : (n359_Y131.take 5).all (Qaa 12) = true := by decide +kernel
def QhI : ((n359_Y131.drop 5).take 2).all (Qaa 12) = true := by decide +kernel
def QhH : ((n359_Y131.drop 7).take 2).all (Qaa 12) = true := by decide +kernel
def QhG : (n359_Y131.drop 9).all (Qaa 12) = true := by decide +kernel
def QhK : ((n359_R.drop 30).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y131 (Qaa 12) 5 QhJ (Qab n359_Y131 (Qaa 12) 5 2 QhI (Qab n359_Y131 (Qaa 12) 7 2 QhH QhG)))
abbrev n359_Y136 : List St := ((n359_R.drop 31).take 1).flatMap (Qat 12)
def QhE : (n359_Y136.take 2).all (Qaa 12) = true := by decide +kernel
def QhD : ((n359_Y136.drop 2).take 1).all (Qaa 12) = true := by decide +kernel
def QhC : ((n359_Y136.drop 3).take 3).all (Qaa 12) = true := by decide +kernel
def QhB : ((n359_Y136.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def QhA : (n359_Y136.drop 7).all (Qaa 12) = true := by decide +kernel
def QhF : ((n359_R.drop 31).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y136 (Qaa 12) 2 QhE (Qab n359_Y136 (Qaa 12) 2 1 QhD (Qab n359_Y136 (Qaa 12) 3 3 QhC (Qab n359_Y136 (Qaa 12) 6 1 QhB QhA))))
abbrev Qig : List St := ((n359_R.drop 32).take 1).flatMap (Qat 12)
def Qhy : (Qig).all (Qaa 12) = true := by decide +kernel
def Qhz : ((n359_R.drop 32).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) Qhy
abbrev n359_Y144 : List St := ((n359_R.drop 33).take 1).flatMap (Qat 12)
def Qhw : (n359_Y144.take 1).all (Qaa 12) = true := by decide +kernel
def Qhv : ((n359_Y144.drop 1).take 1).all (Qaa 12) = true := by decide +kernel
def Qhu : ((n359_Y144.drop 2).take 1).all (Qaa 12) = true := by decide +kernel
def Qht : ((n359_Y144.drop 3).take 3).all (Qaa 12) = true := by decide +kernel
def Qhs : ((n359_Y144.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def Qhr : ((n359_Y144.drop 7).take 1).all (Qaa 12) = true := by decide +kernel
def Qhq : ((n359_Y144.drop 8).take 3).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y152 : List St := ((n359_Y144.drop 11).take 1).flatMap (Qat 11)
def Qho : (n359_Y152.take 5).all (Qaa 11) = true := by decide +kernel
def Qhn : ((n359_Y152.drop 5).take 7).all (Qaa 11) = true := by decide +kernel
def Qhm : (n359_Y152.drop 12).all (Qaa 11) = true := by decide +kernel
def Qhp : ((n359_Y144.drop 11).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y152 (Qaa 11) 5 Qho (Qab n359_Y152 (Qaa 11) 5 7 Qhn Qhm))
def Qhl : ((n359_Y144.drop 12).take 2).all (Qaa 12) = true := by decide +kernel
def Qhk : ((n359_Y144.drop 14).take 2).all (Qaa 12) = true := by decide +kernel
def Qhj : (n359_Y144.drop 16).all (Qaa 12) = true := by decide +kernel
def Qhx : ((n359_R.drop 33).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y144 (Qaa 12) 1 Qhw (Qab n359_Y144 (Qaa 12) 1 1 Qhv (Qab n359_Y144 (Qaa 12) 2 1 Qhu (Qab n359_Y144 (Qaa 12) 3 3 Qht (Qab n359_Y144 (Qaa 12) 6 1 Qhs (Qab n359_Y144 (Qaa 12) 7 1 Qhr (Qab n359_Y144 (Qaa 12) 8 3 Qhq (Qab n359_Y144 (Qaa 12) 11 1 Qhp (Qab n359_Y144 (Qaa 12) 12 2 Qhl (Qab n359_Y144 (Qaa 12) 14 2 Qhk Qhj))))))))))
abbrev n359_Y159 : List St := ((n359_R.drop 34).take 1).flatMap (Qat 12)
def Qhh : (n359_Y159.take 1).all (Qaa 12) = true := by decide +kernel
def Qhg : ((n359_Y159.drop 1).take 2).all (Qaa 12) = true := by decide +kernel
def Qhf : ((n359_Y159.drop 3).take 3).all (Qaa 12) = true := by decide +kernel
def Qhe : ((n359_Y159.drop 6).take 3).all (Qaa 12) = true := by decide +kernel
def Qhd : ((n359_Y159.drop 9).take 1).all (Qaa 12) = true := by decide +kernel
def Qhc : (n359_Y159.drop 10).all (Qaa 12) = true := by decide +kernel
def Qhi : ((n359_R.drop 34).take 1).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y159 (Qaa 12) 1 Qhh (Qab n359_Y159 (Qaa 12) 1 2 Qhg (Qab n359_Y159 (Qaa 12) 3 3 Qhf (Qab n359_Y159 (Qaa 12) 6 3 Qhe (Qab n359_Y159 (Qaa 12) 9 1 Qhd Qhc)))))
abbrev n359_Y166 : List St := (n359_R.drop 35).flatMap (Qat 12)
abbrev n359_Y167 : List St := (n359_Y166.take 1).flatMap (Qat 11)
def Qg9 : (n359_Y167.take 4).all (Qaa 11) = true := by decide +kernel
def Qg8 : ((n359_Y167.drop 4).take 3).all (Qaa 11) = true := by decide +kernel
def Qg7 : (n359_Y167.drop 7).all (Qaa 11) = true := by decide +kernel
def Qha : (n359_Y166.take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y167 (Qaa 11) 4 Qg9 (Qab n359_Y167 (Qaa 11) 4 3 Qg8 Qg7))
abbrev n359_Y171 : List St := ((n359_Y166.drop 1).take 1).flatMap (Qat 11)
def Qg5 : (n359_Y171.take 2).all (Qaa 11) = true := by decide +kernel
def Qg4 : ((n359_Y171.drop 2).take 3).all (Qaa 11) = true := by decide +kernel
def Qg3 : ((n359_Y171.drop 5).take 1).all (Qaa 11) = true := by decide +kernel
def Qg2 : ((n359_Y171.drop 6).take 6).all (Qaa 11) = true := by decide +kernel
def Qg1 : (n359_Y171.drop 12).all (Qaa 11) = true := by decide +kernel
def Qg6 : ((n359_Y166.drop 1).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y171 (Qaa 11) 2 Qg5 (Qab n359_Y171 (Qaa 11) 2 3 Qg4 (Qab n359_Y171 (Qaa 11) 5 1 Qg3 (Qab n359_Y171 (Qaa 11) 6 6 Qg2 Qg1))))
def Qg0 : ((n359_Y166.drop 2).take 3).all (Qaa 12) = true := by decide +kernel
def QgZ : ((n359_Y166.drop 5).take 1).all (Qaa 12) = true := by decide +kernel
def QgY : ((n359_Y166.drop 6).take 1).all (Qaa 12) = true := by decide +kernel
def QgX : ((n359_Y166.drop 7).take 1).all (Qaa 12) = true := by decide +kernel
def QgW : ((n359_Y166.drop 8).take 2).all (Qaa 12) = true := by decide +kernel
def QgV : ((n359_Y166.drop 10).take 1).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y183 : List St := ((n359_Y166.drop 11).take 1).flatMap (Qat 11)
def QgT : (n359_Y183.take 1).all (Qaa 11) = true := by decide +kernel
def QgS : ((n359_Y183.drop 1).take 4).all (Qaa 11) = true := by decide +kernel
def QgR : ((n359_Y183.drop 5).take 2).all (Qaa 11) = true := by decide +kernel
def QgQ : (n359_Y183.drop 7).all (Qaa 11) = true := by decide +kernel
def QgU : ((n359_Y166.drop 11).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y183 (Qaa 11) 1 QgT (Qab n359_Y183 (Qaa 11) 1 4 QgS (Qab n359_Y183 (Qaa 11) 5 2 QgR QgQ)))
def QgP : ((n359_Y166.drop 12).take 3).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y189 : List St := ((n359_Y166.drop 15).take 1).flatMap (Qat 11)
def QgN : (n359_Y189.take 4).all (Qaa 11) = true := by decide +kernel
abbrev n359_Y191 : List St := ((n359_Y189.drop 4).take 1).flatMap (Qat 10)
def QgL : (n359_Y191.take 10).all (Qaa 10) = true := by decide +kernel
def QgK : (n359_Y191.drop 10).all (Qaa 10) = true := by decide +kernel
def QgM : ((n359_Y189.drop 4).take 1).all (Qaa 11) = true := Qad _ _ _ _ _ 8 _ (by decide +kernel) (Qae n359_Y191 (Qaa 10) 10 QgL QgK)
def QgJ : ((n359_Y189.drop 5).take 1).all (Qaa 11) = true := by decide +kernel
def QgI : ((n359_Y189.drop 6).take 1).all (Qaa 11) = true := by decide +kernel
def QgH : ((n359_Y189.drop 7).take 1).all (Qaa 11) = true := by decide +kernel
abbrev n359_Y197 : List St := ((n359_Y189.drop 8).take 1).flatMap (Qat 10)
def QgF : (n359_Y197.take 9).all (Qaa 10) = true := by decide +kernel
def QgE : (n359_Y197.drop 9).all (Qaa 10) = true := by decide +kernel
def QgG : ((n359_Y189.drop 8).take 1).all (Qaa 11) = true := Qad _ _ _ _ _ 8 _ (by decide +kernel) (Qae n359_Y197 (Qaa 10) 9 QgF QgE)
def QgD : (n359_Y189.drop 9).all (Qaa 11) = true := by decide +kernel
def QgO : ((n359_Y166.drop 15).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y189 (Qaa 11) 4 QgN (Qab n359_Y189 (Qaa 11) 4 1 QgM (Qab n359_Y189 (Qaa 11) 5 1 QgJ (Qab n359_Y189 (Qaa 11) 6 1 QgI (Qab n359_Y189 (Qaa 11) 7 1 QgH (Qab n359_Y189 (Qaa 11) 8 1 QgG QgD))))))
def QgC : ((n359_Y166.drop 16).take 1).all (Qaa 12) = true := by decide +kernel
def QgB : ((n359_Y166.drop 17).take 1).all (Qaa 12) = true := by decide +kernel
def QgA : ((n359_Y166.drop 18).take 2).all (Qaa 12) = true := by decide +kernel
abbrev n359_Y204 : List St := ((n359_Y166.drop 20).take 1).flatMap (Qat 11)
def Qgy : (n359_Y204.take 6).all (Qaa 11) = true := by decide +kernel
def Qgx : (n359_Y204.drop 6).all (Qaa 11) = true := by decide +kernel
def Qgz : ((n359_Y166.drop 20).take 1).all (Qaa 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n359_Y204 (Qaa 11) 6 Qgy Qgx)
def Qgw : ((n359_Y166.drop 21).take 1).all (Qaa 12) = true := by decide +kernel
def Qgv : ((n359_Y166.drop 22).take 3).all (Qaa 12) = true := by decide +kernel
def Qgu : (n359_Y166.drop 25).all (Qaa 12) = true := by decide +kernel
def Qhb : (n359_R.drop 35).all (Qaa 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n359_Y166 (Qaa 12) 1 Qha (Qab n359_Y166 (Qaa 12) 1 1 Qg6 (Qab n359_Y166 (Qaa 12) 2 3 Qg0 (Qab n359_Y166 (Qaa 12) 5 1 QgZ (Qab n359_Y166 (Qaa 12) 6 1 QgY (Qab n359_Y166 (Qaa 12) 7 1 QgX (Qab n359_Y166 (Qaa 12) 8 2 QgW (Qab n359_Y166 (Qaa 12) 10 1 QgV (Qab n359_Y166 (Qaa 12) 11 1 QgU (Qab n359_Y166 (Qaa 12) 12 3 QgP (Qab n359_Y166 (Qaa 12) 15 1 QgO (Qab n359_Y166 (Qaa 12) 16 1 QgC (Qab n359_Y166 (Qaa 12) 17 1 QgB (Qab n359_Y166 (Qaa 12) 18 2 QgA (Qab n359_Y166 (Qaa 12) 20 1 Qgz (Qab n359_Y166 (Qaa 12) 21 1 Qgw (Qab n359_Y166 (Qaa 12) 22 3 Qgv Qgu)))))))))))))))))
def Qmx : (Ql3).all (Qaa 13) = true := QeL QmW (Qae n359_R (Qaa 13) 1 Qmw (Qab n359_R (Qaa 13) 1 1 Qmu (Qab n359_R (Qaa 13) 2 1 Qmq (Qab n359_R (Qaa 13) 3 1 Qmo (Qab n359_R (Qaa 13) 4 1 Qlt (Qab n359_R (Qaa 13) 5 1 Qlr (Qab n359_R (Qaa 13) 6 1 Qlk (Qab n359_R (Qaa 13) 7 1 Qlg (Qab n359_R (Qaa 13) 8 1 Qla (Qab n359_R (Qaa 13) 9 1 Qk8 (Qab n359_R (Qaa 13) 10 1 Qk1 (Qab n359_R (Qaa 13) 11 1 QkY (Qab n359_R (Qaa 13) 12 1 QkS (Qab n359_R (Qaa 13) 13 1 QkO (Qab n359_R (Qaa 13) 14 1 QkJ (Qab n359_R (Qaa 13) 15 1 QkH (Qab n359_R (Qaa 13) 16 1 Qky (Qab n359_R (Qaa 13) 17 1 Qkv (Qab n359_R (Qaa 13) 18 1 Qkk (Qab n359_R (Qaa 13) 19 1 Qki (Qab n359_R (Qaa 13) 20 1 Qkg (Qab n359_R (Qaa 13) 21 1 Qke (Qab n359_R (Qaa 13) 22 1 Qif (Qab n359_R (Qaa 13) 23 1 Qid (Qab n359_R (Qaa 13) 24 1 Qia (Qab n359_R (Qaa 13) 25 1 Qh8 (Qab n359_R (Qaa 13) 26 1 Qh6 (Qab n359_R (Qaa 13) 27 1 Qh4 (Qab n359_R (Qaa 13) 28 1 QhW (Qab n359_R (Qaa 13) 29 1 QhO (Qab n359_R (Qaa 13) 30 1 QhK (Qab n359_R (Qaa 13) 31 1 QhF (Qab n359_R (Qaa 13) 32 1 Qhz (Qab n359_R (Qaa 13) 33 1 Qhx (Qab n359_R (Qaa 13) 34 1 Qhi Qhb)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QmX : Qbn 67628691390 13833969810 53794721580 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820 0x8618619238e38e28a28a28a28a59649249249249249249248e5965965965965965 13 [(715825194,8),(715827840,8),(851971250,8),(852176000,8),(15036112910,8),(15036113792,8),(28353496730,8),(30072225820,8),(30541873180,8),(56720834560,8),(64440483840,8),(65446871100,10),(511182750,9),(920128950,9),(1022607420,9),(32212379550,9),(32723437440,9),(32723558400,9),(50164064302,9),(50175937408,9),(58888031670,9),(58888252800,9),(58902183990,9),(63250108090,9),(63265308730,9),(15445690,8),(511303710,8),(988524218,11),(32715696030,11),(32723437470,11),(50176122926,11),(50176125824,11),(58902187446,11),(58902408576,11),(67628433470,11),(784001966,10),(49404373934,10),(50164067246,10),(50175937454,10),(65431392060,9),(63265550010,12),(1056698302,12),(66588503998,12),(67612438462,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QmV : E 67628691390 4095 13 [258048] := QbK QmX (sm t54 (sm t55 (sm t56 (sm t57 (sm t135 (sm f2 (sm t180 (sm t136 (sm t203 (sm t296 (sm t297 (sm t298 (sm t205 (sm t299 (sm t300 (sm f102 (sm t206 (sm t301 (sm t302 (sm f296 (sm t303 (sm t304 (sm t305 (sm t306 (sm t307 (sm t144 (sm f304 (sm f73 (sm f230 (sm f265 (sm f282 (sm t308 (sm t309 (sm t310 (sm t311 (sm f290 (sm t312 (sm t313 (sm f299 (sm f303 (sm f101 (sm f83 (sm f194 (sm t314 ee)))))))))))))))))))))))))))))))))))))))))))) (QcW Qmx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f359 : X 67628691390 4095 13 := fin (sp 258048 f358 QmV)
def f360 : X 63250345658 2046 9 := xx ee
def f361 : X 63250345658 2047 9 := fin (sp 63 f360 (zz (sm f232 ee)))
def f362 : X 54526160000 2015 6 := xx ee
def f363 : X 1006882620 3837 6 := xx ee
def t315 : X 503318430 3837 6 := tP 0x4b08d0d01111db21d25f2902df35c4116a26e371f7637e2 f362
def t316 : X 771943296 3837 6 := tP 0x1dd20a25029135b39c3df41f45f6a26e37237e28a3 f362
def t317 : X 906194304 3837 6 := tP 0x1dd21f29135c3a26a37e3 f362
def f364 : X 1040445374 3837 9 := xx (sm t315 (sm t316 (sm t317 (sm f363 ee))))
def f365 : X 29451204315 3991 10 := xx ee
def t318 : X 460175067 4023 9 := tP 0x205b09510f1491891d821225528c2d531235c3964524954d659a61d f364
def f366 : X 29451204315 4023 10 := fin (sp 67645734912 f365 (zz (sm t318 ee)))
def t319 : X 29444126427 4031 9 := tP 0x518b31161d7a3 f361
def f367 : X 29451204315 4031 10 := fin (sp 16515072 f366 (zz (sm t319 ee)))
def f368 : X 62174761017 4031 7 := xx ee
def t320 : X 13315200 3063 6 := tP 0x1cf2952e13623e24224534e35635a18628a3 f44
def t321 : X 60144451584 3063 6 := tP 0x4214555a3 f44
def f369 : X 62292471424 3063 9 := xx (sm t320 (sm t321 ee))
def f370 : X 64356089915 3006 10 := xx ee
def t322 : X 46903590955 4030 9 := tP 0x70490ca14b1d72552922d335d3db41845949d55d5975dd61b65b7a27e3 f369
def f371 : X 64356089915 4030 10 := fin (sp 17452565520 f370 (zz (sm t322 ee)))
def f372 : X 64356093691 4028 11 := xx ee
def f373 : X 64356093691 4030 11 := fin (sp 4032 f372 (zz (sm f371 ee)))
def f374 : X 64356335355 4026 12 := xx ee
def f375 : X 64356335355 4030 12 := fin (sp 258048 f374 (zz (sm f373 ee)))
def f376 : X 46903769792 4025 10 := xx ee
def t323 : X 46903593664 4029 9 := tP 0x18a1d72552922d335d3db41845949d59d61b65b7a27e3 f369
def f377 : X 46903769792 4029 10 := fin (sp 258048 f376 (zz (sm t323 ee)))
def f378 : X 64356335296 3005 11 := xx ee
def f379 : X 64356335296 4029 11 := fin (sp 17452565520 f378 (zz (sm f377 ee)))
def f380 : X 64356335355 4028 12 := xx ee
def f381 : X 64356335355 4029 12 := fin (sp 63 f380 (zz (sm f379 ee)))
def f382 : X 54539062400 2015 6 := xx ee
def f383 : X 20719939584 3039 4 := xx ee
def t324 : X 11811205824 4027 4 := tP 0x1901d82593193613dc41c65f7217a17e1862 f383
def t325 : X 11451072 4027 6 := tP 0x18a1d725628b2d131935c3dd45f4a24d55635dd66371d7e2 f382
def t326 : X 46182346752 4027 6 := tP 0x1d72a32d13173633d145649955c59f5e365c72175f79f7e1862 f382
def f384 : X 46182349504 4027 8 := xx (sm t324 (sm t325 (sm t326 ee)))
def f385 : X 62174761017 4011 9 := xx ee
def t327 : X 61218459705 4027 8 := tP 0x60c710914b1c93504d67e2 f384
def f386 : X 62174761017 4027 9 := fin (sp 1056964608 f385 (zz (sm t327 ee)))
def f387 : X 63366475835 3899 9 := xx ee
def f388 : X 63366475835 4027 9 := fin (sp 2181570690 f387 (zz (sm t327 ee)))
def t328 : X 60129771576 2043 4 := tP 0xcc10d1583613d941945c6216627227a17e3 f383
def f389 : X 63250341946 2043 8 := xx (sm t328 ee)
def t329 : X 596520960 4027 6 := tP 0x30f3503dd4174954d6559621662763 f44
def t330 : X 29444124699 4027 8 := tP 0x531161d7a3 f389
def f390 : X 64356331579 4027 11 := xx (sm t329 (sm t330 (sm f386 (sm f388 ee))))
def f391 : X 64356335355 4025 12 := xx ee
def f392 : X 64356335355 4027 12 := fin (sp 4032 f391 (zz (sm f390 ee)))
def f393 : X 63250108090 2015 8 := xx ee
def f394 : X 46903767040 3935 8 := xx ee
def t331 : X 596379840 4023 5 := tP 0x18e1d02d13914944d651d5995d8620662763 f116
def t332 : X 732871360 4023 8 := tP 0x4d0d110f14c18d24b28b2cd31134f3d149c4df5615e26236dd71d763862 f393
def t333 : X 46182349504 4023 8 := tP 0x910cb1171631911cb20c2512922de3173633d74524944d65175575975e17a07e28238638a3 f179
def t334 : X 46903767040 4023 8 := tP 0x3233573dd49f559621 f394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f395 : X 46903769792 4023 10 := xx (sm t331 (sm t332 (sm t333 (sm t334 ee))))
def f396 : X 64356335296 2999 11 := xx ee
def f397 : X 64356335296 4023 11 := fin (sp 17452565520 f396 (zz (sm f395 ee)))
def f398 : X 64356335355 4022 12 := xx ee
def f399 : X 64356335355 4023 12 := fin (sp 63 f398 (zz (sm f397 ee)))
def f400 : X 11998638784 4007 9 := xx ee
def t335 : X 11995755200 4015 8 := tP 0x18830e61a65f69e6e17a0 f241
def f401 : X 11998638784 4015 9 := fin (sp 16515072 f400 (zz (sm t335 ee)))
def f402 : X 46903769792 1967 10 := xx ee
def f403 : X 46903769792 4015 10 := fin (sp 34905131040 f402 (zz (sm f401 ee)))
def f404 : X 64356335296 2991 11 := xx ee
def f405 : X 64356335296 4015 11 := fin (sp 17452565520 f404 (zz (sm f403 ee)))
def f406 : X 64356335355 4014 12 := xx ee
def f407 : X 64356335355 4015 12 := fin (sp 63 f406 (zz (sm f405 ee)))
def f408 : X 62277267072 2015 6 := xx ee
def t336 : X 60129542200 2015 3 := tP 0xd01111564114625a25e1 f177
def f409 : X 62277267130 2015 8 := xx (sm t336 (sm f408 ee))
def f410 : X 63250345600 2015 8 := xx ee
def t337 : X 45801799722 2015 5 := tP 0x4e0d015139051b5995dd65b7e0821862 f116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f411 : X 63250345658 2015 10 := xx (sm t337 (sm f409 (sm f393 (sm f410 ee))))
def f412 : X 29451204315 3991 11 := xx ee
def t338 : X 29444126427 3999 10 := tP 0x518b31161d7a3 f411
def f413 : X 29451204315 3999 11 := fin (sp 16515072 f412 (zz (sm t338 ee)))
def f414 : X 64356335355 1951 12 := xx ee
def f415 : X 64356335355 3999 12 := fin (sp 34905131040 f414 (zz (sm f413 ee)))
def t339 : X 50331651 4031 3 := tP 0x100514115995d8619 f4
def t340 : X 20719940800 4031 6 := tP 0x1d821e28c35c3a269f7e2 f3
def t341 : X 732868651 4031 8 := tP 0x70480c914a1d721325529230e35d3993db4184584944d459761f6606e1762822 f5
def t342 : X 869219520 4031 8 := tP 0x1881d72132562922d630e35d3993dc41845c4944d651755761f6607217627e1822 f5
def t343 : X 29444015835 4031 8 := tP 0x804d0ce10f1901e121f26229e35b3993dc4184e252155e5986226616de7227a07e1862 f5
def t344 : X 29444126400 4031 8 := tP 0x18b31161d7a3 f232
def t345 : X 28991141595 4031 7 := tP 0x518b3117a3 f300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f416 : X 64356335355 4031 12 := fin (sp 67645734912 f415 (sp 1056964608 f407 (sp 16515072 f399 (sp 258048 f392 (sp 4032 f381 (sp 63 f375 (zz (sm t339 (sm t340 (sm t341 (sm t342 (sm t343 (sm t344 (sm t345 (sm f368 (sm f367 ee))))))))))))))))
def f417 : X 392000960 4093 8 := xx ee
def f418 : X 973319808 2047 6 := xx ee
def f419 : X 28353601562 4063 6 := xx ee
def f420 : X 28353496704 4063 5 := xx ee
def f421 : X 58888252854 2044 10 := xx ee
def f422 : X 58888252854 2045 10 := fin (sp 63 f421 (zz (sm t186 ee)))
def f423 : X 528349151 3517 11 := xx ee
def t346 : X 528349120 4029 10 := tP 0x5b09510f14919b1d821225528c2db30f35c3963d545549b4d551d55f5a062269f6e3762822 f422
def t347 : X 528349151 4028 11 := tP 0x905b09510f1d821228c35c3964da f423
def f424 : X 528349151 4029 11 := fin (sp 63 t347 (zz (sm t346 ee)))
def f425 : X 15032443776 3807 6 := xx ee
def t348 : X 570564608 2031 3 := tP 0x39165f760 f18
def t349 : X 839068800 2031 6 := tP 0x20b24a28b3913d041165f720761821 f425
def f426 : X 973319866 2031 9 := xx (sm t348 (sm t349 ee))
def f427 : X 1040445374 3709 10 := xx ee
def t350 : X 973319866 3965 9 := tP 0x5b10f1491dd29135c f426
def f428 : X 1040445374 3965 10 := fin (sp 4363141380 f427 (zz (sm t350 ee)))
def f429 : X 528349151 3957 11 := xx ee
def t351 : X 520222687 3965 10 := tP 0x518b31161d f428
def f430 : X 528349151 3965 11 := fin (sp 16515072 f429 (zz (sm t351 ee)))
def f431 : X 528349151 3773 11 := xx ee
def f432 : X 528349151 3837 11 := fin (sp 1090785345 f431 (zz (sm f79 ee)))
def f433 : X 511305630 3577 10 := xx ee
def t352 : X 511182750 3581 9 := tP 0x150540930d61151d221825e29f49e4d851e55f5a061b65a6dc7217a07e1 f234
def f434 : X 511305630 3581 10 := fin (sp 258048 f433 (zz (sm t352 ee)))
def f435 : X 528349151 3581 11 := fin (sp 1090785345 f423 (zz (sm f434 ee)))
def f436 : X 511305630 3065 10 := xx ee
def t353 : X 511182750 3069 9 := tP 0x4c08d0ce1111d221725829d3153543934564934d451555e59f5df61b65a6e07237637a0 f238
def f437 : X 511305630 3069 10 := fin (sp 258048 f436 (zz (sm t353 ee)))
def f438 : X 528349151 4025 11 := xx ee
def t354 : X 528347167 4027 10 := tP 0x705b09510f1d821225828c31235c3964984da f437
def f439 : X 528349151 4027 11 := fin (sp 4032 f438 (zz (sm t354 ee)))
def t355 : X 3728256 4093 5 := tP 0x1d420a25329535939b3dc4df52156265b7e2 f420
def t356 : X 5768598 4093 5 := tP 0x4909911b1d421c2532964df5215a26df71f f420
def t357 : X 251720640 4093 6 := tP 0x24a3d06dc f3
def t358 : X 318846163 4093 6 := tP 0x904b10f1911d828c2d131b35c45b61d f418
def t359 : X 436315802 4093 6 := tP 0x5b0d911c1df2612a234f7e1 f419
def t360 : X 528349151 3069 11 := tP 0x905b09510f1d821228c35c3964da f439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f440 : X 528349151 4093 11 := fin (sp 17452565520 t360 (sp 8726282760 f435 (sp 4363141380 f432 (sp 2181570690 f430 (sp 1090785345 f424 (zz (sm t355 (sm t356 (sm t357 (sm t358 (sm t359 (sm f417 ee))))))))))))
def f441 : X 33814216735 2975 10 := xx ee
def t361 : X 16361717775 3999 9 := tP 0xc04d08e0d131339945f4954df51b5575e161b6dd7607a1863 f238
def f442 : X 33814216735 3999 10 := fin (sp 17452565520 f441 (zz (sm t361 ee)))
def f443 : X 33814218719 3997 11 := xx ee
def f444 : X 33814218719 3999 11 := fin (sp 4032 f443 (zz (sm f442 ee)))
def f445 : X 937393600 1981 10 := xx ee
def t362 : X 33814216735 2999 10 := tP 0x60470880ca10b1921d42132952d631e36039f42146255e59e5de65a6e072076079f7e1822 f445
def f446 : X 33814216735 4023 10 := fin (sp 17452565520 t362 (zz (sm f234 ee)))
def f447 : X 59993193920 3997 11 := xx ee
def t363 : X 59993190400 3999 10 := tP 0xc04d08e0d111041149e4df5205635a25e36dd863 f446
def f448 : X 59993193920 3999 11 := fin (sp 4032 f447 (zz (sm t363 ee)))
def t364 : X 869010675 4031 8 := tP 0x804910d14e18f1d72132562922d035d3993dc4184944d851755759c61f6607217627e0821862 f5
def t365 : X 25081939415 4031 8 := tP 0xc04d08e1101d821e28c35c3a249e4da5205a269f f417
def t366 : X 42540468672 4031 8 := tP 0x19e1d821e2922d232335d39241749f4d95185995e362065a69e72079f7e3823 f417
def t367 : X 57811402805 4031 8 := tP 0x708810914a1c924a35c39a3dd41849c4e252056359e5da61d69d72276379f863 f5
def t368 : X 59992968695 4030 11 := tP 0x120540930d611715619e1e021f2622a32e249e4df5205635a25e365a6dc71d863 f444
def t369 : X 59992968695 4029 11 := tP 0xc04d08e11015119e1e021f2a32e231235439341745665a71d f448
def t370 : X 59992968695 4023 11 := tP 0xc524b49e4df5205635a25e36dd863 f444
def t371 : X 59992968695 3999 11 := tP 0xc04d08e110151 f448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f449 : X 59992968695 4031 11 := fin (sp 67645734912 t371 (sp 16515072 t370 (sp 4032 t369 (sp 63 t368 (zz (sm t364 (sm t365 (sm t366 (sm t367 ee)))))))))
def f450 : X 47994552320 4091 7 := xx ee
def f451 : X 51266908160 3515 10 := xx ee
def t372 : X 42540625920 4027 9 := tP 0x1e021f2a32de32035439341745249f4e351e61c65a71d7a27e38228a3 f77
def f452 : X 51266908160 4027 10 := fin (sp 8726282760 f451 (zz (sm t372 ee)))
def f453 : X 51266908160 3511 10 := xx ee
def t373 : X 42540625920 4023 9 := tP 0x31f3994534a351d620 f238
def f454 : X 51266908160 4023 10 := fin (sp 8726282760 f453 (zz (sm t373 ee)))
def f455 : X 51266908160 1967 10 := xx ee
def t374 : X 16361779200 4015 9 := tP 0x1931d421225531f36039e3e14934d462065e69f6e1 f243
def f456 : X 51266908160 4015 10 := fin (sp 34905131040 f455 (zz (sm t374 ee)))
def f457 : X 51266908160 3487 10 := xx ee
def t375 : X 42540625920 3999 9 := tP 0xc04d08e0d149e4df5205635e36dd863 f234
def f458 : X 51266908160 3999 10 := fin (sp 8726282760 f457 (zz (sm t375 ee)))
def t376 : X 50343936 4031 3 := tP 0x3103514115995d8619 f4
def t377 : X 5452595200 4031 3 := tP 0x42045e59a5d862069e f4
def t378 : X 49085153280 4031 7 := tP 0x3923d845e55a5e0761 f450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f459 : X 51266908160 4031 10 := fin (sp 67645734912 f458 (sp 1056964608 f456 (sp 16515072 f454 (sp 258048 f452 (zz (sm t376 (sm t377 (sm t378 ee))))))))
def f460 : X 67628437376 1021 10 := xx ee
def t379 : X 58902187392 3069 9 := tP 0x1e021f2a32e23543934174564d459765a71d f77
def t380 : X 67628437376 2557 10 := tP 0x24b4df5205635a25e16dd f460
def f461 : X 67628437376 3069 10 := fin (sp 8726282760 t380 (zz (sm t379 ee)))
def f462 : X 51266911168 4025 11 := xx ee
def t381 : X 51266718656 4029 10 := tP 0x18a49661c7a2 f461
def f463 : X 51266911168 4029 11 := fin (sp 258048 f462 (zz (sm t381 ee)))
def t382 : X 51266908207 4030 11 := tP 0x60470880c914b f463
def f464 : X 51266908207 4031 11 := fin (sp 63 t382 (zz (sm f459 ee)))
def t383 : X 10737418880 4093 3 := tP 0x1d025142159f5e1 f4
def f465 : X 32212379550 4093 8 := xx (sm t383 ee)
def f466 : X 49085337600 4027 8 := xx ee
def f467 : X 49085337600 4091 8 := fin (sp 1090785345 f466 (zz (sm f450 ee)))
def t384 : X 23622321558 3069 5 := tP 0x4e0901111d421629739f42046251f5a05e27e38238a3 f116
def t385 : X 23622411648 3069 5 := tP 0x1d121429635739f42046251759f5e07e3822 f116
def t386 : X 27917289114 3069 5 := tP 0x4e0d01111d425629739f42146251f5a15e27e08638a3 f116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f468 : X 32212379550 3069 9 := xx (sm t384 (sm t385 (sm t386 (sm t122 ee))))
def f469 : X 66537902080 1979 10 := xx ee
def t387 : X 31632773120 4027 9 := tP 0x5c0960e21101d821225e28c31c35b3953e142149652256159869e6dc79f822862 f468
def f470 : X 66537902080 4027 10 := fin (sp 34905131040 f469 (zz (sm t387 ee)))
def f471 : X 47994552320 2043 7 := xx ee
def t388 : X 221564928 3835 6 := tP 0x3103913db41845a4965176216a26e38638a3 f44
def t389 : X 47994552320 3835 7 := tP 0x3915176a36e1760 f471
def f472 : X 49085337600 3835 9 := xx (sm t388 (sm t389 ee))
def f473 : X 66537902080 2999 10 := xx ee
def t390 : X 49085337600 4023 9 := tP 0x3923d845e55a5e0761 f472
def f474 : X 66537902080 4023 10 := fin (sp 17452565520 f473 (zz (sm t390 ee)))
def f475 : X 66537902080 1967 10 := xx ee
def f476 : X 66537902080 4015 10 := fin (sp 34905131040 f475 (zz (sm f325 ee)))
def t391 : X 12586032 2045 3 := tP 0x1101512a22e3 f177
def t392 : X 39258687744 2045 3 := tP 0x2102d142046359a5dd822 f177
def f477 : X 56720624948 2045 8 := xx (sm t391 (sm t392 ee))
def t393 : X 22900985856 3999 6 := tP 0x30f3913dc46255a5a25e061a6a27207a18238628a3 f44
def t394 : X 49085153280 3999 7 := tP 0x3923d845e55a5e0761 f471
def t395 : X 65514491904 3999 8 := tP 0x9111716320c2922de3113973e341145249e52355a59a5e16a17237607a38238638a3 f477
def f478 : X 66537902080 3999 10 := xx (sm t393 (sm t394 (sm t395 ee)))
def t396 : X 83886080 4031 0 := tP 0x59a5d861a f49
def t397 : X 85196800 4031 3 := tP 0x41445249459a5d861a f4
def t398 : X 60144451584 4095 5 := tP 0x3503913d04d65175566626a37218628a3 f0
def t399 : X 48330362880 4031 6 := tP 0x1911d72a330e3543913d74204634945205585d96197217a37e08218a3 f9
def t400 : X 61083975680 4095 6 := tP 0x4f0d11101e12632a235b3dd41c45d55d59c5e16e37227637e3 f11
def t401 : X 31632773120 4031 8 := tP 0x5c0960e21101d821225e28c31c35b3953e142149652256159869e6dc79f822862 f465
def t402 : X 49085337600 4031 8 := tP 0x3923d845e55a5e0761 f467
def t403 : X 57811619840 4031 8 := tP 0x1d020e25128c31035c39a3dd41845a49a4e252056359e5d861c69d72276379f8628a3 f5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f479 : X 66537902080 4031 10 := fin (sp 67645734912 f478 (sp 1056964608 f476 (sp 16515072 f474 (sp 258048 f470 (zz (sm t396 (sm t397 (sm t377 (sm t398 (sm t378 (sm t399 (sm t400 (sm t401 (sm t402 (sm t403 ee)))))))))))))))
def t404 : X 41439725952 2015 7 := tP 0x2094d955a5dd821 f84
def t405 : X 41439879168 2015 7 := tP 0x1cd24e2d14d955a5dd821 f84
def t406 : X 56707203072 2015 6 := tP 0x38f3dc46255a59c5e0760821 f44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f480 : X 58888252800 2015 10 := xx (sm t404 (sm t405 (sm t406 ee)))
def f481 : X 67612184510 1503 11 := xx ee
def t407 : X 58888031670 2015 10 := tP 0x4d08e110151 f480
def f482 : X 67612184510 2015 11 := fin (sp 8726282760 f481 (zz (sm t407 ee)))
def f483 : X 59993193920 3991 12 := xx ee
def t408 : X 33806092255 3999 11 := tP 0x518b61d7a3 f482
def t409 : X 33814218719 3991 12 := tP 0xb04c08d0ce1102512d131135139149e4df5205575a25e16dd863 f483
def f484 : X 33814218719 3999 12 := fin (sp 16515072 t409 (zz (sm t408 ee)))
def f485 : X 68719476735 4026 14 := xx ee
def f486 : X 68719476735 3518 14 := xx ee
def t410 : X 59992968695 4030 12 := tP 0x120540930d611715619e1e021f2622a32e249e4df5205635a25e365a6dc71d863 f484
def f487 : X 68719476735 4030 14 := fin (sp 258048 f485 (sp 8726282760 f486 (zz (sm t410 ee))))
def f488 : X 59993193920 1951 12 := xx ee
def t411 : X 25082033600 3999 10 := tP 0x18b31161d7a3 f480
def f489 : X 59993193920 3999 12 := fin (sp 34905131040 f488 (sp 16515072 f483 (zz (sm t411 ee))))
def f490 : X 68719476735 4028 14 := xx ee
def f491 : X 68719476735 3517 14 := xx ee
def t412 : X 59993193920 4029 12 := tP 0x19e1e021f2a32e231235439341745665a71d f489
def f492 : X 68719476735 4029 14 := fin (sp 63 f490 (sp 8726282760 f491 (zz (sm t412 ee))))
def f493 : X 68719476735 3515 14 := xx ee
def t413 : X 59993193920 4027 12 := tP 0x120540930d611719e1e021f2622a32d231435339641746249e4df52056359e5e365a6dc71d7a07e0863 f484
def f494 : X 68719476735 4027 14 := fin (sp 63 f485 (sp 8726282760 f493 (zz (sm t413 ee))))
def f495 : X 68719476735 4019 14 := xx ee
def f496 : X 68719476735 1975 14 := xx ee
def t414 : X 33814218719 4023 12 := tP 0xb04c08d0ce1102512d131135139149e4df5205575a25e16dd863 f489
def f497 : X 68719476735 4023 14 := fin (sp 258048 f495 (sp 34905131040 f496 (zz (sm t414 ee))))
def f498 : X 45801974442 2030 9 := xx ee
def f499 : X 45801974442 2031 9 := fin (sp 63 f498 (zz (sm t258 ee)))
def f500 : X 63250341946 1007 9 := xx ee
def t415 : X 45801971754 2031 8 := tP 0x470c814920939165f6a36e1763823 f241
def f501 : X 63250341946 2031 9 := fin (sp 17452565520 f500 (zz (sm t415 ee)))
def f502 : X 12884951808 3807 3 := xx ee
def t416 : X 11995709440 3551 3 := tP 0x21f25939e3d861f6de79f7e0821 f502
def t417 : X 26843648000 3551 3 := tP 0x21e24c31e3a23d041e7a2821862 f502
def t418 : X 28353495040 3551 3 := tP 0x21f2593a23dc65f6df7227e2821862 f502
def f503 : X 29444124672 3551 7 := xx (sm t416 (sm t417 (sm t418 ee)))
def f504 : X 27269632025 4007 8 := xx ee
def t419 : X 27263078425 4015 7 := tP 0xd0d911f3193613db41b61f6626dc7a17e1 f503
def f505 : X 27269632025 4015 8 := fin (sp 16515072 f504 (zz (sm t419 ee)))
def t420 : X 704815146 2031 6 := tP 0x470c814920939165f6e0761821 f425
def t421 : X 838864050 2031 6 := tP 0x4810914d20b24a28e2cf34f38f65f720761821 f425
def t422 : X 61069299256 2031 8 := tP 0x524c2922d531145649555661d7a3 f505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f506 : X 63250345658 2031 11 := xx (sm t420 (sm t421 (sm f499 (sm t422 (sm f501 (sm f329 ee))))))
def f507 : X 67612438462 1775 12 := xx ee
def f508 : X 67612438462 2031 12 := fin (sp 4363141380 f507 (zz (sm f506 ee)))
def f509 : X 68719476735 4007 14 := xx ee
def f510 : X 68719476735 1967 14 := xx ee
def t423 : X 33806219231 4015 12 := tP 0x518b31161d7a3 f508
def f511 : X 68719476735 4015 14 := fin (sp 16515072 f509 (sp 34905131040 f510 (zz (sm t423 ee))))
def f512 : X 68719476735 3998 14 := xx ee
def f513 : X 68719476735 3487 14 := xx ee
def f514 : X 68719476735 3999 14 := fin (sp 63 f512 (sp 8726282760 f513 (zz (sm f489 ee))))
def f515 : X 68719476735 3903 14 := xx ee
def f516 : X 68719476735 3775 14 := xx ee
def f517 : X 68719476735 3519 14 := xx ee
def f518 : X 68719476735 3007 14 := xx ee
def f519 : X 68719476735 1983 14 := xx ee
def t424 : X 255651855 4031 8 := tP 0x60470880ca1d821228c35b3953d04da5566dc f417
def t425 : X 732871360 4031 8 := tP 0x1881d72132552922d230e35d3993db4184584944d451759761f6606e1762822 f5
def t426 : X 16357847055 4031 8 := tP 0x70480890cb1c820924b31161d7a3 f231
def t427 : X 16357848000 4031 8 := tP 0x18b31161d7a3 f231
def t428 : X 16361717775 4031 8 := tP 0x60470880ca1921d821229e31535b39e4214934d951859f65a7207e1821 f417
def t429 : X 25082033600 4031 8 := tP 0x1d821e28c35c3a249e4da5205a269f f417
def t430 : X 42540625920 4031 8 := tP 0x19e1d820c29232335d39141745e49f4d951d5995d862065a69e71d76379f7e0 f417
def t431 : X 33806219200 4031 10 := tP 0x18b31161d7a3 f248
def t432 : X 528349151 4031 11 := tP 0x905b09510f1d821228c35c3964da f440
def t433 : X 33814218719 4031 11 := tP 0xc524b49e4df5205575a25e16dd863 f449
def t434 : X 51266911168 4031 11 := tP 0x60470880c914b f464
def t435 : X 59993193920 4031 11 := tP 0xc04d08e110151 f449
abbrev Qac (k : ℕ) (s : St) : Bool := !Qct 68719476735 13850747026 54868729709 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev QaW := QdZ 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820
abbrev Ql2 : List St := ((Qew 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Qc4 68719476735 13850747026 [(255651855,9),(732868651,9),(732871360,9),(869219520,9),(16357847055,9),(16357848000,9),(16361717775,9),(25081939415,9),(25082033600,9),(29444015835,9),(29444126400,9),(31632773120,9),(42540625920,9),(57811402805,9),(33806219200,11),(51266908160,11),(66537902080,11),(988524218,11),(32715696030,11),(32723437470,11),(29451204315,11),(528349151,12),(33806219231,12),(33814218719,12),(51266908207,12),(51266911168,12),(59992968695,12),(59993193920,12),(1056698302,12),(66588503998,12),(67612438462,12),(67628691390,14),(64356335355,13)] (inpA 4031)) (fun l => Qde 68719476735 [63,4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040] l && QbP 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820 0x218228a28a28a28a28a38e38e38e3965965965965965965965 14 l)).map (fun l => (⟨0, Nat.sub 0x218228a28a28a28a28a38e38e38e3965965965965965965965 (sumC l), l⟩ : St)))
abbrev QmU : List W := [⟨63, 0xfffffffffff2108420010842001, 0x3c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f2008480912054001, 0xffffc3ffff00100020000802000, 0x3c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000fffffc3ffff001000a0902816000, 0x40040000000000001041001041001000040041000, 0, 0x40040000000000001041001041001000040041000⟩, ⟨4032, 0x3fffff000000000000800001080000108, 0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f0020400100000354c, 0x3ffe0f000000000000800000080000000, 0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c3ffe0f0007c0001f00a04000080003444, 0x1000000000001040041040000001001000041, 0, 0x1000000000001040041040000001001000041⟩, ⟨258048, 0xffffffffffffffffc00000000000000004042108424210842, 0x380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e009060140405000802, 0xffc7ffff1ffffc7fc00000000000000004002008020210040, 0x380000e0000380000e0000380000e0000380000e00ffc7ffff1ffffc7fc00e0000380000e00d022048021210040, 0x1000040000040000000040000040041000000000, 0, 0x1000040000040000000040000040041000000000⟩, ⟨16515072, 0xfffffffffff0000000000000000000000000000000000210842001084210, 0x3c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f000411000a0882a0210, 0xfc3ffff0fff0000000000000000000000000000000000200840001004000, 0x3c0000f00003c0000f00003c0000f000fc3ffff0fff03c0000f00003c0000f00003c0000f0004300848089224000, 0x1000000000001000001000001000001041040041000000, 0, 0x1000000000001000001000001000001041040041000000⟩, ⟨1056964608, 0xffffffffffffffffffffff000000000000000000000000000000000000000000009484210948421084, 0xc0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000080a10040900080, 0xf3ffffcfffff3ffffcffff000000000000000000000000000000000000000000009404000908421004, 0xc000030000f3ffffcfffff3ffffcffff0c0000300000c0000300000c0000300000c0000300009404800908d21004, 0x40000000000000000000000000000000000000000000, 0, 0x40000000000000000000000000000000000000000000⟩, ⟨67645734912, 0xfffffffffff0000000000000000000000000000000000000000000000000000000000000000000021084202108420, 0xf00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c00000c03024220408020, 0xffffc3ffff0000000000000000000000000000000000000000000000000000000000000000000020080002100400, 0xffffc3fffff00003c0000f00003c0000f00003c0000f00003c0000f00003c0000f00003c00000c220a0022500400, 0x1000000000040000040000000000000000000041041, 0, 0x1000000000040000040000000000000000000041041⟩, ⟨2181570690, 0xfffffffffff000003fffff2942001094a00109, 0x2480009200024800092000248000920002480009200024800092000248000920002480009200009130100c0a00020, 0xdb7fff6dfff0000036dfff2040001014000109, 0x2480009200024800092000248000920002480009200024800092000db7fff6dfff2480036dfff2051011054000129, 0x1000040040000000000000000, 0, 0x1000040040000000000000000⟩, ⟨4363141380, 0x3fffff0000000000000000000000000003fffff0000000000000000000000000000000000231800003188000, 0x810882042208108820422081088204220810882042208108820422081088204220810882042222a0a00403140880, 0x3dfbdd0000000000000000000000000003dfbdd0000000000000000000000000000000000011000000088000, 0x8108bdfbdd081088204220810882042208108bdfbdd08108820422081088204220810882042220912004000c8880, 0x1000000000000000001000040000000001040000000041040, 0, 0x1000000000000000001000040000000001040000000041040⟩, ⟨8726282760, 0xfffffc0000000000000000fffffc0000000000000000000003fffff0000000000000000000000000438c200030c20, 0x1011004044010110040440101100404401011004044010110040440101100404401011004044000408b0100b0400, 0xfefeec0000000000000000fefeec0000000000000000000003fbfbb00000000000000000000000000304200000820, 0xfefeec0404401011004044fefeec0404401011004044010113fbfbb01011004044010110040440000307210080820, 0x41000000000000000000041000001040000040000, 0, 0x41000000000000000000041000001040000040000⟩, ⟨17452565520, 0x3fffff0000000000000000000000fffffc0000000000000000fffffc0000040084304200430c2, 0x42020108080420201080804202010808042020108080420201080804202010808042020108080400002002000b058, 0x2f7f7f0000000000000000000000bdfdfc0000000000000000bdfdfc000000008410400040082, 0x42020108080420202f7f7f4202010808042020108080bdfdfd0808042020108080bdfdfd08080000841040004809a, 0x41000000000000040001000000001041001041, 0, 0x41000000000000040001000000001041001041⟩, ⟨34905131040, 0xfffffc0000000000000000fffffc000000000000000000000000000000000000008400042840004214, 0x802422009088024220090880242200908802422009088024220090880242200908802422009088440440a00004006, 0x7fdbdc00000000000000007fdbdc000000000000000000000000000000000000000000002040000210, 0x802422009087fdbde00908802422009087fdbde009088024220090880242200908802422009080040402240000212, 0x41041041000001000041041041041000001, 0, 0x41041041000001000041041041041000001⟩]
abbrev Qgt : List St := [2047].map (QmN 0x218228a28a28a28a28a38e38e38e3965965965965965965965 QmU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QmS : Ql2 = Qgt := by decide +kernel
abbrev n520_Y1 : List St := (Qgt).flatMap (QaW 13)
abbrev n520_Y2 : List St := (n520_Y1.take 1).flatMap (QaW 12)
def Qmk : (n520_Y2.take 9).all (Qac 12) = true := by decide +kernel
def Qmj : ((n520_Y2.drop 9).take 3).all (Qac 12) = true := by decide +kernel
def Qmi : ((n520_Y2.drop 12).take 5).all (Qac 12) = true := by decide +kernel
def Qmh : ((n520_Y2.drop 17).take 2).all (Qac 12) = true := by decide +kernel
def Qmg : (n520_Y2.drop 19).all (Qac 12) = true := by decide +kernel
def Qml : (n520_Y1.take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y2 (Qac 12) 9 Qmk (Qab n520_Y2 (Qac 12) 9 3 Qmj (Qab n520_Y2 (Qac 12) 12 5 Qmi (Qab n520_Y2 (Qac 12) 17 2 Qmh Qmg))))
abbrev n520_Y8 : List St := ((n520_Y1.drop 1).take 1).flatMap (QaW 12)
abbrev n520_Y9 : List St := (n520_Y8.take 1).flatMap (QaW 11)
def Qj9 : (n520_Y9.take 7).all (Qac 11) = true := by decide +kernel
def Qj8 : ((n520_Y9.drop 7).take 4).all (Qac 11) = true := by decide +kernel
def Qj7 : ((n520_Y9.drop 11).take 8).all (Qac 11) = true := by decide +kernel
def Qj6 : (n520_Y9.drop 19).all (Qac 11) = true := by decide +kernel
def Qme : (n520_Y8.take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y9 (Qac 11) 7 Qj9 (Qab n520_Y9 (Qac 11) 7 4 Qj8 (Qab n520_Y9 (Qac 11) 11 8 Qj7 Qj6)))
abbrev n520_Y14 : List St := ((n520_Y8.drop 1).take 1).flatMap (QaW 11)
def Qj4 : (n520_Y14.take 9).all (Qac 11) = true := by decide +kernel
def Qj3 : ((n520_Y14.drop 9).take 2).all (Qac 11) = true := by decide +kernel
def Qj2 : ((n520_Y14.drop 11).take 7).all (Qac 11) = true := by decide +kernel
def Qj1 : (n520_Y14.drop 18).all (Qac 11) = true := by decide +kernel
def Qj5 : ((n520_Y8.drop 1).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y14 (Qac 11) 9 Qj4 (Qab n520_Y14 (Qac 11) 9 2 Qj3 (Qab n520_Y14 (Qac 11) 11 7 Qj2 Qj1)))
def Qj0 : ((n520_Y8.drop 2).take 2).all (Qac 12) = true := by decide +kernel
def QjZ : ((n520_Y8.drop 4).take 2).all (Qac 12) = true := by decide +kernel
abbrev n520_Y21 : List St := ((n520_Y8.drop 6).take 1).flatMap (QaW 11)
def QjX : (n520_Y21.take 9).all (Qac 11) = true := by decide +kernel
def QjW : ((n520_Y21.drop 9).take 4).all (Qac 11) = true := by decide +kernel
def QjV : (n520_Y21.drop 13).all (Qac 11) = true := by decide +kernel
def QjY : ((n520_Y8.drop 6).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y21 (Qac 11) 9 QjX (Qab n520_Y21 (Qac 11) 9 4 QjW QjV))
def QjU : ((n520_Y8.drop 7).take 2).all (Qac 12) = true := by decide +kernel
abbrev n520_Y26 : List St := ((n520_Y8.drop 9).take 1).flatMap (QaW 11)
def QjS : (n520_Y26.take 11).all (Qac 11) = true := by decide +kernel
def QjR : (n520_Y26.drop 11).all (Qac 11) = true := by decide +kernel
def QjT : ((n520_Y8.drop 9).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y26 (Qac 11) 11 QjS QjR)
def QjQ : ((n520_Y8.drop 10).take 2).all (Qac 12) = true := by decide +kernel
def QjP : ((n520_Y8.drop 12).take 2).all (Qac 12) = true := by decide +kernel
def QjO : ((n520_Y8.drop 14).take 2).all (Qac 12) = true := by decide +kernel
def QjN : ((n520_Y8.drop 16).take 1).all (Qac 12) = true := by decide +kernel
def QjM : (n520_Y8.drop 17).all (Qac 12) = true := by decide +kernel
def Qmf : ((n520_Y1.drop 1).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y8 (Qac 12) 1 Qme (Qab n520_Y8 (Qac 12) 1 1 Qj5 (Qab n520_Y8 (Qac 12) 2 2 Qj0 (Qab n520_Y8 (Qac 12) 4 2 QjZ (Qab n520_Y8 (Qac 12) 6 1 QjY (Qab n520_Y8 (Qac 12) 7 2 QjU (Qab n520_Y8 (Qac 12) 9 1 QjT (Qab n520_Y8 (Qac 12) 10 2 QjQ (Qab n520_Y8 (Qac 12) 12 2 QjP (Qab n520_Y8 (Qac 12) 14 2 QjO (Qab n520_Y8 (Qac 12) 16 1 QjN QjM)))))))))))
abbrev n520_Y34 : List St := ((n520_Y1.drop 2).take 1).flatMap (QaW 12)
def QjK : (n520_Y34.take 5).all (Qac 12) = true := by decide +kernel
def QjJ : (n520_Y34.drop 5).all (Qac 12) = true := by decide +kernel
def QjL : ((n520_Y1.drop 2).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y34 (Qac 12) 5 QjK QjJ)
def QjI : ((n520_Y1.drop 3).take 1).all (Qac 13) = true := by decide +kernel
abbrev n520_Y38 : List St := ((n520_Y1.drop 4).take 1).flatMap (QaW 12)
def QjG : (n520_Y38.take 11).all (Qac 12) = true := by decide +kernel
def QjF : ((n520_Y38.drop 11).take 7).all (Qac 12) = true := by decide +kernel
def QjE : (n520_Y38.drop 18).all (Qac 12) = true := by decide +kernel
def QjH : ((n520_Y1.drop 4).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y38 (Qac 12) 11 QjG (Qab n520_Y38 (Qac 12) 11 7 QjF QjE))
abbrev n520_Y42 : List St := ((n520_Y1.drop 5).take 1).flatMap (QaW 12)
abbrev n520_Y43 : List St := (n520_Y42.take 1).flatMap (QaW 11)
def QjB : (n520_Y43.take 15).all (Qac 11) = true := by decide +kernel
def QjA : (n520_Y43.drop 15).all (Qac 11) = true := by decide +kernel
def QjC : (n520_Y42.take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y43 (Qac 11) 15 QjB QjA)
abbrev n520_Y46 : List St := ((n520_Y42.drop 1).take 1).flatMap (QaW 11)
def Qjy : (n520_Y46.take 14).all (Qac 11) = true := by decide +kernel
def Qjx : (n520_Y46.drop 14).all (Qac 11) = true := by decide +kernel
def Qjz : ((n520_Y42.drop 1).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y46 (Qac 11) 14 Qjy Qjx)
def Qjw : ((n520_Y42.drop 2).take 3).all (Qac 12) = true := by decide +kernel
def Qjv : ((n520_Y42.drop 5).take 2).all (Qac 12) = true := by decide +kernel
def Qju : ((n520_Y42.drop 7).take 1).all (Qac 12) = true := by decide +kernel
def Qjt : ((n520_Y42.drop 8).take 5).all (Qac 12) = true := by decide +kernel
def Qjs : ((n520_Y42.drop 13).take 1).all (Qac 12) = true := by decide +kernel
def Qjr : ((n520_Y42.drop 14).take 3).all (Qac 12) = true := by decide +kernel
def Qjq : (n520_Y42.drop 17).all (Qac 12) = true := by decide +kernel
def QjD : ((n520_Y1.drop 5).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y42 (Qac 12) 1 QjC (Qab n520_Y42 (Qac 12) 1 1 Qjz (Qab n520_Y42 (Qac 12) 2 3 Qjw (Qab n520_Y42 (Qac 12) 5 2 Qjv (Qab n520_Y42 (Qac 12) 7 1 Qju (Qab n520_Y42 (Qac 12) 8 5 Qjt (Qab n520_Y42 (Qac 12) 13 1 Qjs (Qab n520_Y42 (Qac 12) 14 3 Qjr Qjq))))))))
abbrev n520_Y56 : List St := ((n520_Y1.drop 6).take 1).flatMap (QaW 12)
def Qjo : (n520_Y56.take 4).all (Qac 12) = true := by decide +kernel
def Qjn : ((n520_Y56.drop 4).take 4).all (Qac 12) = true := by decide +kernel
def Qjm : ((n520_Y56.drop 8).take 2).all (Qac 12) = true := by decide +kernel
def Qjl : ((n520_Y56.drop 10).take 2).all (Qac 12) = true := by decide +kernel
def Qjk : (n520_Y56.drop 12).all (Qac 12) = true := by decide +kernel
def Qjp : ((n520_Y1.drop 6).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y56 (Qac 12) 4 Qjo (Qab n520_Y56 (Qac 12) 4 4 Qjn (Qab n520_Y56 (Qac 12) 8 2 Qjm (Qab n520_Y56 (Qac 12) 10 2 Qjl Qjk))))
def Qjj : ((n520_Y1.drop 7).take 1).all (Qac 13) = true := by decide +kernel
def Qji : ((n520_Y1.drop 8).take 1).all (Qac 13) = true := by decide +kernel
abbrev n520_Y64 : List St := ((n520_Y1.drop 9).take 1).flatMap (QaW 12)
def Qjg : (n520_Y64.take 8).all (Qac 12) = true := by decide +kernel
def Qjf : ((n520_Y64.drop 8).take 2).all (Qac 12) = true := by decide +kernel
def Qje : ((n520_Y64.drop 10).take 1).all (Qac 12) = true := by decide +kernel
def Qjd : ((n520_Y64.drop 11).take 4).all (Qac 12) = true := by decide +kernel
def Qjc : ((n520_Y64.drop 15).take 3).all (Qac 12) = true := by decide +kernel
def Qjb : (n520_Y64.drop 18).all (Qac 12) = true := by decide +kernel
def Qjh : ((n520_Y1.drop 9).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y64 (Qac 12) 8 Qjg (Qab n520_Y64 (Qac 12) 8 2 Qjf (Qab n520_Y64 (Qac 12) 10 1 Qje (Qab n520_Y64 (Qac 12) 11 4 Qjd (Qab n520_Y64 (Qac 12) 15 3 Qjc Qjb)))))
abbrev n520_Y71 : List St := ((n520_Y1.drop 10).take 1).flatMap (QaW 12)
abbrev n520_Y72 : List St := (n520_Y71.take 1).flatMap (QaW 11)
def Qi8 : (n520_Y72.take 12).all (Qac 11) = true := by decide +kernel
def Qi7 : (n520_Y72.drop 12).all (Qac 11) = true := by decide +kernel
def Qi9 : (n520_Y71.take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y72 (Qac 11) 12 Qi8 Qi7)
abbrev n520_Y75 : List St := ((n520_Y71.drop 1).take 1).flatMap (QaW 11)
def Qi5 : (n520_Y75.take 11).all (Qac 11) = true := by decide +kernel
def Qi4 : (n520_Y75.drop 11).all (Qac 11) = true := by decide +kernel
def Qi6 : ((n520_Y71.drop 1).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y75 (Qac 11) 11 Qi5 Qi4)
def Qi3 : ((n520_Y71.drop 2).take 5).all (Qac 12) = true := by decide +kernel
def Qi2 : ((n520_Y71.drop 7).take 1).all (Qac 12) = true := by decide +kernel
abbrev n520_Y80 : List St := ((n520_Y71.drop 8).take 1).flatMap (QaW 11)
def Qi0 : (n520_Y80.take 11).all (Qac 11) = true := by decide +kernel
def QiZ : (n520_Y80.drop 11).all (Qac 11) = true := by decide +kernel
def Qi1 : ((n520_Y71.drop 8).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y80 (Qac 11) 11 Qi0 QiZ)
def QiY : ((n520_Y71.drop 9).take 3).all (Qac 12) = true := by decide +kernel
def QiX : ((n520_Y71.drop 12).take 2).all (Qac 12) = true := by decide +kernel
def QiW : ((n520_Y71.drop 14).take 1).all (Qac 12) = true := by decide +kernel
def QiV : (n520_Y71.drop 15).all (Qac 12) = true := by decide +kernel
def Qja : ((n520_Y1.drop 10).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y71 (Qac 12) 1 Qi9 (Qab n520_Y71 (Qac 12) 1 1 Qi6 (Qab n520_Y71 (Qac 12) 2 5 Qi3 (Qab n520_Y71 (Qac 12) 7 1 Qi2 (Qab n520_Y71 (Qac 12) 8 1 Qi1 (Qab n520_Y71 (Qac 12) 9 3 QiY (Qab n520_Y71 (Qac 12) 12 2 QiX (Qab n520_Y71 (Qac 12) 14 1 QiW QiV))))))))
def QiU : ((n520_Y1.drop 11).take 1).all (Qac 13) = true := by decide +kernel
abbrev n520_Y88 : List St := ((n520_Y1.drop 12).take 1).flatMap (QaW 12)
def QiS : (n520_Y88.take 10).all (Qac 12) = true := by decide +kernel
def QiR : ((n520_Y88.drop 10).take 4).all (Qac 12) = true := by decide +kernel
def QiQ : (n520_Y88.drop 14).all (Qac 12) = true := by decide +kernel
def QiT : ((n520_Y1.drop 12).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y88 (Qac 12) 10 QiS (Qab n520_Y88 (Qac 12) 10 4 QiR QiQ))
abbrev n520_Y92 : List St := ((n520_Y1.drop 13).take 1).flatMap (QaW 12)
def QiO : (n520_Y92.take 1).all (Qac 12) = true := by decide +kernel
abbrev n520_Y94 : List St := ((n520_Y92.drop 1).take 1).flatMap (QaW 11)
def QiM : (n520_Y94.take 11).all (Qac 11) = true := by decide +kernel
def QiL : (n520_Y94.drop 11).all (Qac 11) = true := by decide +kernel
def QiN : ((n520_Y92.drop 1).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y94 (Qac 11) 11 QiM QiL)
def QiK : ((n520_Y92.drop 2).take 3).all (Qac 12) = true := by decide +kernel
def QiJ : ((n520_Y92.drop 5).take 1).all (Qac 12) = true := by decide +kernel
abbrev n520_Y99 : List St := ((n520_Y92.drop 6).take 1).flatMap (QaW 11)
def Qgs : (n520_Y99.take 1).all (Qac 11) = true := by decide +kernel
abbrev n520_Y101 : List St := ((n520_Y99.drop 1).take 1).flatMap (QaW 10)
def Qgq : (n520_Y101.take 11).all (Qac 10) = true := by decide +kernel
def Qgp : (n520_Y101.drop 11).all (Qac 10) = true := by decide +kernel
def Qgr : ((n520_Y99.drop 1).take 1).all (Qac 11) = true := Qad _ _ _ _ _ 8 _ (by decide +kernel) (Qae n520_Y101 (Qac 10) 11 Qgq Qgp)
def Qgo : ((n520_Y99.drop 2).take 1).all (Qac 11) = true := by decide +kernel
def Qgn : ((n520_Y99.drop 3).take 6).all (Qac 11) = true := by decide +kernel
def Qgm : ((n520_Y99.drop 9).take 1).all (Qac 11) = true := by decide +kernel
def Qgl : ((n520_Y99.drop 10).take 1).all (Qac 11) = true := by decide +kernel
def Qgk : ((n520_Y99.drop 11).take 3).all (Qac 11) = true := by decide +kernel
def Qgj : ((n520_Y99.drop 14).take 6).all (Qac 11) = true := by decide +kernel
def Qgi : (n520_Y99.drop 20).all (Qac 11) = true := by decide +kernel
def QiI : ((n520_Y92.drop 6).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y99 (Qac 11) 1 Qgs (Qab n520_Y99 (Qac 11) 1 1 Qgr (Qab n520_Y99 (Qac 11) 2 1 Qgo (Qab n520_Y99 (Qac 11) 3 6 Qgn (Qab n520_Y99 (Qac 11) 9 1 Qgm (Qab n520_Y99 (Qac 11) 10 1 Qgl (Qab n520_Y99 (Qac 11) 11 3 Qgk (Qab n520_Y99 (Qac 11) 14 6 Qgj Qgi))))))))
def Qgh : ((n520_Y92.drop 7).take 1).all (Qac 12) = true := by decide +kernel
abbrev n520_Y112 : List St := ((n520_Y92.drop 8).take 1).flatMap (QaW 11)
def Qgf : (n520_Y112.take 1).all (Qac 11) = true := by decide +kernel
def Qge : ((n520_Y112.drop 1).take 1).all (Qac 11) = true := by decide +kernel
def Qgd : ((n520_Y112.drop 2).take 1).all (Qac 11) = true := by decide +kernel
def Qgc : ((n520_Y112.drop 3).take 7).all (Qac 11) = true := by decide +kernel
def Qgb : ((n520_Y112.drop 10).take 4).all (Qac 11) = true := by decide +kernel
def Qga : ((n520_Y112.drop 14).take 2).all (Qac 11) = true := by decide +kernel
def Qf9 : ((n520_Y112.drop 16).take 4).all (Qac 11) = true := by decide +kernel
def Qf8 : (n520_Y112.drop 20).all (Qac 11) = true := by decide +kernel
def Qgg : ((n520_Y92.drop 8).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y112 (Qac 11) 1 Qgf (Qab n520_Y112 (Qac 11) 1 1 Qge (Qab n520_Y112 (Qac 11) 2 1 Qgd (Qab n520_Y112 (Qac 11) 3 7 Qgc (Qab n520_Y112 (Qac 11) 10 4 Qgb (Qab n520_Y112 (Qac 11) 14 2 Qga (Qab n520_Y112 (Qac 11) 16 4 Qf9 Qf8)))))))
abbrev n520_Y121 : List St := ((n520_Y92.drop 9).take 1).flatMap (QaW 11)
def Qf6 : (n520_Y121.take 1).all (Qac 11) = true := by decide +kernel
def Qf5 : ((n520_Y121.drop 1).take 13).all (Qac 11) = true := by decide +kernel
def Qf4 : (n520_Y121.drop 14).all (Qac 11) = true := by decide +kernel
def Qf7 : ((n520_Y92.drop 9).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y121 (Qac 11) 1 Qf6 (Qab n520_Y121 (Qac 11) 1 13 Qf5 Qf4))
abbrev n520_Y125 : List St := ((n520_Y92.drop 10).take 1).flatMap (QaW 11)
def Qf2 : (n520_Y125.take 1).all (Qac 11) = true := by decide +kernel
def Qf1 : ((n520_Y125.drop 1).take 1).all (Qac 11) = true := by decide +kernel
def Qf0 : ((n520_Y125.drop 2).take 2).all (Qac 11) = true := by decide +kernel
def QfZ : ((n520_Y125.drop 4).take 5).all (Qac 11) = true := by decide +kernel
def QfY : ((n520_Y125.drop 9).take 1).all (Qac 11) = true := by decide +kernel
def QfX : ((n520_Y125.drop 10).take 2).all (Qac 11) = true := by decide +kernel
def QfW : ((n520_Y125.drop 12).take 6).all (Qac 11) = true := by decide +kernel
def QfV : (n520_Y125.drop 18).all (Qac 11) = true := by decide +kernel
def Qf3 : ((n520_Y92.drop 10).take 1).all (Qac 12) = true := Qad _ _ _ _ _ 9 _ (by decide +kernel) (Qae n520_Y125 (Qac 11) 1 Qf2 (Qab n520_Y125 (Qac 11) 1 1 Qf1 (Qab n520_Y125 (Qac 11) 2 2 Qf0 (Qab n520_Y125 (Qac 11) 4 5 QfZ (Qab n520_Y125 (Qac 11) 9 1 QfY (Qab n520_Y125 (Qac 11) 10 2 QfX (Qab n520_Y125 (Qac 11) 12 6 QfW QfV)))))))
def QfU : ((n520_Y92.drop 11).take 2).all (Qac 12) = true := by decide +kernel
def QfT : ((n520_Y92.drop 13).take 1).all (Qac 12) = true := by decide +kernel
def QfS : ((n520_Y92.drop 14).take 1).all (Qac 12) = true := by decide +kernel
def QfR : ((n520_Y92.drop 15).take 3).all (Qac 12) = true := by decide +kernel
def QfQ : ((n520_Y92.drop 18).take 2).all (Qac 12) = true := by decide +kernel
def QfP : (n520_Y92.drop 20).all (Qac 12) = true := by decide +kernel
def QiP : ((n520_Y1.drop 13).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y92 (Qac 12) 1 QiO (Qab n520_Y92 (Qac 12) 1 1 QiN (Qab n520_Y92 (Qac 12) 2 3 QiK (Qab n520_Y92 (Qac 12) 5 1 QiJ (Qab n520_Y92 (Qac 12) 6 1 QiI (Qab n520_Y92 (Qac 12) 7 1 Qgh (Qab n520_Y92 (Qac 12) 8 1 Qgg (Qab n520_Y92 (Qac 12) 9 1 Qf7 (Qab n520_Y92 (Qac 12) 10 1 Qf3 (Qab n520_Y92 (Qac 12) 11 2 QfU (Qab n520_Y92 (Qac 12) 13 1 QfT (Qab n520_Y92 (Qac 12) 14 1 QfS (Qab n520_Y92 (Qac 12) 15 3 QfR (Qab n520_Y92 (Qac 12) 18 2 QfQ QfP))))))))))))))
def QfO : ((n520_Y1.drop 14).take 1).all (Qac 13) = true := by decide +kernel
abbrev n520_Y141 : List St := ((n520_Y1.drop 15).take 1).flatMap (QaW 12)
def QfM : (n520_Y141.take 9).all (Qac 12) = true := by decide +kernel
def QfL : ((n520_Y141.drop 9).take 2).all (Qac 12) = true := by decide +kernel
def QfK : (n520_Y141.drop 11).all (Qac 12) = true := by decide +kernel
def QfN : ((n520_Y1.drop 15).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y141 (Qac 12) 9 QfM (Qab n520_Y141 (Qac 12) 9 2 QfL QfK))
def QfJ : ((n520_Y1.drop 16).take 2).all (Qac 13) = true := by decide +kernel
abbrev n520_Y146 : List St := ((n520_Y1.drop 18).take 1).flatMap (QaW 12)
def QfH : (n520_Y146.take 11).all (Qac 12) = true := by decide +kernel
def QfG : (n520_Y146.drop 11).all (Qac 12) = true := by decide +kernel
def QfI : ((n520_Y1.drop 18).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y146 (Qac 12) 11 QfH QfG)
def QfF : ((n520_Y1.drop 19).take 1).all (Qac 13) = true := by decide +kernel
def QfE : ((n520_Y1.drop 20).take 1).all (Qac 13) = true := by decide +kernel
def QfD : ((n520_Y1.drop 21).take 2).all (Qac 13) = true := by decide +kernel
abbrev n520_Y152 : List St := ((n520_Y1.drop 23).take 1).flatMap (QaW 12)
def QfB : (n520_Y152.take 6).all (Qac 12) = true := by decide +kernel
def QfA : ((n520_Y152.drop 6).take 1).all (Qac 12) = true := by decide +kernel
def Qfz : (n520_Y152.drop 7).all (Qac 12) = true := by decide +kernel
def QfC : ((n520_Y1.drop 23).take 1).all (Qac 13) = true := Qad _ _ _ _ _ 10 _ (by decide +kernel) (Qae n520_Y152 (Qac 12) 6 QfB (Qab n520_Y152 (Qac 12) 6 1 QfA Qfz))
def Qfy : (n520_Y1.drop 24).all (Qac 13) = true := by decide +kernel
def Qmm : (Qgt).all (Qac 14) = true := Qad _ _ _ _ _ 11 _ (by decide +kernel) (Qae n520_Y1 (Qac 13) 1 Qml (Qab n520_Y1 (Qac 13) 1 1 Qmf (Qab n520_Y1 (Qac 13) 2 1 QjL (Qab n520_Y1 (Qac 13) 3 1 QjI (Qab n520_Y1 (Qac 13) 4 1 QjH (Qab n520_Y1 (Qac 13) 5 1 QjD (Qab n520_Y1 (Qac 13) 6 1 Qjp (Qab n520_Y1 (Qac 13) 7 1 Qjj (Qab n520_Y1 (Qac 13) 8 1 Qji (Qab n520_Y1 (Qac 13) 9 1 Qjh (Qab n520_Y1 (Qac 13) 10 1 Qja (Qab n520_Y1 (Qac 13) 11 1 QiU (Qab n520_Y1 (Qac 13) 12 1 QiT (Qab n520_Y1 (Qac 13) 13 1 QiP (Qab n520_Y1 (Qac 13) 14 1 QfO (Qab n520_Y1 (Qac 13) 15 1 QfN (Qab n520_Y1 (Qac 13) 16 2 QfJ (Qab n520_Y1 (Qac 13) 18 1 QfI (Qab n520_Y1 (Qac 13) 19 1 QfF (Qab n520_Y1 (Qac 13) 20 1 QfE (Qab n520_Y1 (Qac 13) 21 2 QfD (Qab n520_Y1 (Qac 13) 23 1 QfC Qfy))))))))))))))))))))))
def Qmn : (Ql2).all (Qac 14) = true := QeL QmS Qmm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def QmT : Qbn 68719476735 13850747026 54868729709 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820 0x218228a28a28a28a28a38e38e38e3965965965965965965965 14 [(255651855,9),(732868651,9),(732871360,9),(869219520,9),(16357847055,9),(16357848000,9),(16361717775,9),(25081939415,9),(25082033600,9),(29444015835,9),(29444126400,9),(31632773120,9),(42540625920,9),(57811402805,9),(33806219200,11),(51266908160,11),(66537902080,11),(988524218,11),(32715696030,11),(32723437470,11),(29451204315,11),(528349151,12),(33806219231,12),(33814218719,12),(51266908207,12),(51266911168,12),(59992968695,12),(59993193920,12),(1056698302,12),(66588503998,12),(67612438462,12),(67628691390,14),(64356335355,13)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def QmR : E 68719476735 4031 14 [63,4032,258048,16515072,1056964608,67645734912,2181570690,4363141380,8726282760,17452565520,34905131040] := QbK QmT (sm t424 (sm t341 (sm t425 (sm t342 (sm t426 (sm t427 (sm t428 (sm t365 (sm t429 (sm t343 (sm t344 (sm t401 (sm t430 (sm t367 (sm t431 (sm f459 (sm f479 (sm f73 (sm f230 (sm f265 (sm f367 (sm t432 (sm t194 (sm t433 (sm f464 (sm t434 (sm f449 (sm t435 (sm f83 (sm f194 (sm t314 (sm f359 (sm f416 ee))))))))))))))))))))))))))))))))) (QcW Qmn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f520 : X 68719476735 4031 14 := fin (sp 34905131040 f519 (sp 17452565520 f518 (sp 8726282760 f517 (sp 4363141380 f516 (sp 2181570690 f515 (sp 67645734912 f514 (sp 1056964608 f511 (sp 16515072 f497 (sp 258048 f494 (sp 4032 f492 (sp 63 f487 QmR)))))))))))
def f521 : X 68719476735 4095 14 := fin (sp 1090785345 f520 (zz (sm f359 ee)))
lemma main_refute : QeM CELL_FULL 14 := Qdd (QbO (by decide +kernel) f521)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, QeV g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (13850747026 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, Qaw CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp QlQ i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (Qfp Qir (Nat.le_of_not_lt h))
  have hfin : beh (Qdt C.gates X_FULL) C.output = Qah := by
    rw [← QlR, beh, Qfg, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := Qc8 (Qfq C.gates hF QbX.1 QbX.2.1 12 X_FULL (avM CELL_FULL) Qir Qm7 hinv C.output hfin) hs
  rw [← QbX.2.2] at hb
  exact main_refute hb
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 9]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.or, [2, 13]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.or, [14, 16]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.and, [12, 19]⟩,
      ⟨GateOp.or, [11, 17]⟩,
      ⟨GateOp.and, [15, 21]⟩,
      ⟨GateOp.or, [20, 22]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.and, [14, 24]⟩,
      ⟨GateOp.or, [23, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125427__k15_aux
theorem PEqualNP.Outside.V_meta_125427__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13850747026 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13850747026 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125427__k15_aux.wit, PEqualNP.Outside.V_meta_125427__k15_aux.legal, PEqualNP.Outside.V_meta_125427__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125427__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
