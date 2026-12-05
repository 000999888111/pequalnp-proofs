import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_124019__k13_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → Finset α → Prop
 | 0, av => goal ∈ av
 | k + 1, av => build k av ∨
   (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
   (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv : ℕ → Finset α → Finset α → Prop
 | 0, av0, av => av ⊆ av0
 | u + 1, av0, av => reachAv u av0 av ∨
   (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
   (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A : Finset α) (z : α) : Prop :=
 (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
 ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : List α → Finset α → Prop
 | [], s => s = {goal}
 | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
  build bop uop goal n av := by
 induction hle with
 | refl => exact h
 | step _ ih => exact Or.inl ih
theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
  build bop uop goal k av2 := by
 induction k generalizing av1 av2 with
 | zero => exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip hsub)
  ·exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
  ·exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
  (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
 induction u generalizing av0 with
 | zero => exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
  (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
  build bop uop goal (u + m) av0 := by
 induction u generalizing av0 with
 | zero => simpa using build_subset hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
  reachAv bop uop (u + 1) av0 av := Or.inl h
theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
  {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
  reachAv bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
  {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
  reachAv bop uop (u + 1) av0 (insert z av) := by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
  ·exact Or.inl (ih skip)
  ·exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
  ·exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
  (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
  reachAv bop uop (u + 1) av0 s' := by
 rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
 have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
 ·have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 ·have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
  ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
  build bop uop goal zs.length s := by
 induction zs generalizing s with
 | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
  have hb := ih htl
  have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
    b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
  ·exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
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
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
  (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
  {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
  (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
  {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
  ∃ w ∈ s, D w := by
 induction zs generalizing s with
 | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
  have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
  have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
 ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
  z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → List ℕ → Finset ℕ → Prop
 | _, [], s => s = {goal}
 | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
  liveTrace bop uop goal zs s := by
 induction zs generalizing ls s with
 | nil => exact h
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
  exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
  (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
  (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
  (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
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
def listLex : List ℕ → List ℕ → Prop
 | [], [] => False
 | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
 | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
  listLex (pfx ++ xs) (pfx ++ ys) := by
 induction pfx with
 | nil => exact h
 | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
  (∃ xs, xs.length = t ∧ P xs) →
  ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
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
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
 | [], s0, s => s = s0
 | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
  (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
  traceReach bop uop (p ++ q) s0 s2 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, htr⟩
  exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
  (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
  traceReach bop uop (p ++ [z]) s0 s2 :=
 traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
  (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
  liveTrace bop uop goal (p ++ q) s0 := by
 induction p generalizing s0 with
 | nil => subst h1; exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm, hs, htr⟩
  exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
  (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
  reachAv bop uop p.length av0 s := by
 have h0 : reachAv bop uop 0 av0 s0 := hsub
 have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
   reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
  intro p; induction p with
  | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm, hst, htr⟩
   have hr' := liveStep_reachAv hr hst
   have res := ih (u + 1) sm s2 hr' htr
   simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
  (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
  (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
  ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
   pfx ++ sfx = full_zs →
   full_zs.length = t →
   traceReach bop uop pfx s0 s →
   liveTrace bop uop goal sfx s →
   livePor bop uop goal (pfx.getLastD 0) sfx s := by
 intro sfx; induction sfx with
 | nil => intro pfx s _ _ _ htr; exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next, hst2, htr_tl⟩
  have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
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
    have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
     rw [hp] at hreach
     have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
       ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
      intro L; induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold traceReach at hr
       rcases hr with ⟨sm, hs1, hsm⟩
       unfold traceReach at hsm; subst hsm
       exact ⟨s_cur, rfl, hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
       rcases hr with ⟨sm, hsu, htr_u⟩
       obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
       exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
    rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
    ·have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
      reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
     have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
     have hb_tl : build bop uop goal (1 + sfx.length) s' := by
      simpa [Nat.add_comm] using liveTrace_to_build htr_short
     have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
      reachAv_build hr_av hb_tl
     obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
     have hlt_t : zs'.length < t := by
      rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
     exact hmin_len zs' hlt_t s_w hs_w htr_w
    ·let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
     have htr_ys : liveTrace bop uop goal ys s0 :=
      traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
     have hlen_ys : ys.length = t := by
      rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
     have hlex : listLex ys full_zs := by
      have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
      rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
     exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
  have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
  have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
  have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
  have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
  ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
 classical
 obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
 have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
  ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
 let t := Nat.find hex
 have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
 have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
 have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
 obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
  exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
 refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
 have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
  (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
 rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
  (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
  (L.drop s).all f = true := by
 have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
  (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
  ∃ a, ws = [a] ∧ f a = goal := by
 have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
 cases ws with
 | nil => simp at hc
 | cons w ws =>
  cases ws with
  | nil => exact ⟨w, rfl, by simpa using hs⟩
  | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
  (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
 cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
 unfold laneVal
 have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
 have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
 rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
 unfold laneVal
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
 unfold laneVal
 apply Nat.eq_of_testBit_eq; intro r
 simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
 cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, laneVal x l + laneVal y l < 64) →
  x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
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
  have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
  have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
   simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
  have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
  have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
  refine ⟨?_, fun l hl => ?_⟩
  ·have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
   omega
  ·cases l with
   | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
   | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
  (∀ l < L, laneVal y l ≤ laneVal x l) →
  x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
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
  have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
  have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
   simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
  have hge_div : y / 64 ≤ x / 64 := by
   by_contra hlt
   have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
   have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
    intro k; induction k with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ k ihk =>
     intro a b ha hb h
     have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
     have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
     have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
     have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
  have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
  cases l with
  | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
  | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
 | 0 => 0
 | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
  (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
 intro L; induction L with
 | zero =>
  intro x hx
  have hx0 : x = 0 := by simp at hx; omega
  subst hx0; simp [packedGuard]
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
  unfold packedGuard
  have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
  have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
  rw [hm, hd, ih (x / 64) hx']
  have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  ·rintro ⟨h0, htl⟩ l hl
   cases l with
   | zero => rw [laneVal_zero]; exact h0
   | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
  ·intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
    fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
  (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
  packedBInit K lanes < 64 ^ lanes.length ∧
  ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
 induction lanes with
 | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
 | cons p rest ih =>
  have hp := hLb p (by simp)
  obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
  have hval : 32 + K - p.2 < 64 := by omega
  unfold packedBInit
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
  ·cases l with
   | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
   | succ l =>
    rw [laneVal_succ]
    have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
    rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
  (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
  (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
  ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
 rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
 rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u ||| x) ||| (v &&& y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
  ((u &&& x) ||| (v ||| y)) ≤ 1 := by
 rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
 rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
 have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
  have : (64 : ℕ) = 2 ^ 6 := by decide
  rw [this, ← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
 simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
 apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) hsub
 simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
 revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
 apply Nat.eq_of_testBit_eq; intro r
 have hm := congrArg (fun n => n.testBit r) h
 simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
 revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
  (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
  (hz : z ∈ bopM M a b) :
  inAvailM M' av (z &&& M') ∨
  (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 by_cases h0 : z &&& M' = 0
 ·exact Or.inl (Or.inl h0)
 ·by_cases h1 : z &&& M' = M'
  ·exact Or.inl (Or.inr (Or.inl h1))
  ·rcases hz.1 with rfl | rfl
   ·rw [restrict_and] at h0 h1 ⊢
    rcases ha with ha0 | ha1 | ham
    ·simp [ha0] at h0
    ·left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
    ·rcases hb with hb0 | hb1 | hbm
     ·simp [hb0] at h0
     ·left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
   ·rw [restrict_or] at h0 h1 ⊢
    rcases ha with ha0 | ha1 | ham
    ·left; rw [ha0, Nat.zero_or]; exact hb
    ·rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
     exact absurd rfl h1
    ·rcases hb with hb0 | hb1 | hbm
     ·left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
     ·rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
      exact absurd rfl h1
     ·by_cases he : a &&& M' = b &&& M'
      ·left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
      ·exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
        Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
  (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
  inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 rw [restrict_xor hsub]
 rcases ha with ha0 | ha1 | ham
 ·left; right; left; simp [ha0]
 ·left; left; simp [ha1]
 ·by_cases h0 : M' ^^^ (a &&& M') = 0
  ·exact Or.inl (Or.inl h0)
  ·by_cases h1 : M' ^^^ (a &&& M') = M'
   ·exact Or.inl (Or.inr (Or.inl h1))
   ·exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
 unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
  (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
  ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
   liveTrace (bopM M) (uopM M) target zs s →
   (∀ w ∈ s, inAvailM M' av (w &&& M')) →
   ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
    build (bopM M') (uopM M') (target &&& M') m av := by
 intro zs; induction zs with
 | nil =>
  intro s av htr hinv
  change s = {target} at htr; subst htr
  have hnf : isFlatOn M' target = false := by
   cases h : isFlatOn M' target
   ·rfl
   ·rcases (isFlatOn_iff M' target).mp h with h0 | h1
    ·exact absurd h0 ht0
    ·exact absurd h1 ht1
  have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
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
  have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
   have ha_inv := hinv a ha_mem
   have hb_inv := hinv b hb_mem
   have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
     (rest.filter (fun w => isFlatOn M' w = true)).card +
     (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
    rw [hs, Finset.filter_union]
    have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
     (rest.filter (fun w => isFlatOn M' w = true))
    have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
      (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
     rw [Finset.filter_insert, Finset.filter_singleton]
     split_ifs
     ·exact le_trans (Finset.card_insert_le _ _) (by simp)
     ·simp
     ·simp
     ·simp
    omega
   have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
     (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
    ·simp
   have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
    intro hfa hfb
    rw [isFlatOn_iff] at hfa hfb ⊢
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    ·rw [restrict_and]
     rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
    ·rw [restrict_or]
     rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
   by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
   ·have hz_in : inAvailM M' av (z &&& M') := by
     rcases htriv with hfa | hfb | hfz
     ·rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [restrict_and, h0]; left; simp
       ·rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
       ·rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [restrict_and, h0]; left; simp
       ·rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
      ·simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
       rcases hz.1 with rfl | rfl
       ·rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
       ·rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
     ·rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
      ·exact Or.inl h0
      ·exact Or.inr (Or.inl h1)
    have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
    refine ⟨m', ?_, hb'⟩
    simp only [List.length_cons]
    cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
    ·simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
    ·simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
    ·simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
    ·have hfz := hboth_flat hfa hfb
     simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
   ·push Not at htriv
    obtain ⟨hfa, hfb, hfz⟩ := htriv
    have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
    have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
    have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
    simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
    rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
    ·have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
     obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
     exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
    ·have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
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
   have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
    rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
    constructor
    ·rintro (h0 | h1)
     ·right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
     ·left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
    ·rintro (h0 | h1)
     ·right; simp [h0]
     ·left; simp [h1]
   have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
     (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
    rw [hs, Finset.filter_union, Finset.filter_singleton]
    have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
     (rest.filter (fun w => isFlatOn M' w = true))
    split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
   have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
     (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
    rw [Finset.filter_insert, hflat_eq]
    split_ifs with hf
    ·rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
    ·simp
   by_cases hfa : isFlatOn M' a = true
   ·have hz_in : inAvailM M' av (z &&& M') := by
     rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
    have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
     (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
    obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
    exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
   ·rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
    ·have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
      (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
     obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
     exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
    ·have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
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
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
  (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < l.length
 ·simp [h]
 ·simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
  (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
 rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
  (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
 rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
 split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
 split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
 split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
 apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
 split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
  loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
 by_cases hr : r < pairs.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
  hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
 by_cases hr : r < pairs.length
 ·simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
 ·simp [hr]
def mkPairs0 (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
 (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
  (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
 | [], _ => []
 | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def mulH (L : ℕ) : ℕ := if L % 37 = 0 then 1 else 37
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * mulH h.length) % h.length) 0
def mkPre (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
 mkPre (mkPairs0 M target cells) ++ mkPairs0 M target cells
lemma hdL_lt (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
 | [], s, h => by simp [hdL] at h
 | x :: l, s, h => by
  simp only [hdL, List.length_cons] at h ⊢
  cases hx : hdP x
  ·rw [hx] at h; have := hdL_lt r l (s + 1) h; omega
  ·rw [hx] at h
   rcases List.mem_cons.mp h with rfl | h
   ·omega
   ·have := hdL_lt r l (s + 1) h; omega
lemma ixH_lt {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
 unfold ixH at h
 split_ifs at h with hl
 ·simp at h
 ·obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  by_cases hb : t * mulH (hdL P 0).length % (hdL P 0).length < (hdL P 0).length
  ·rw [List.getD_eq_getElem _ _ hb]
   have := hdL_lt _ P 0 (List.getElem_mem hb); omega
  ·rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma mkPre_length (P : List (ℕ × ℕ)) : (mkPre P).length = if P.length ≤ 64 then 0 else 64 := by
 unfold mkPre ixH; split_ifs <;> simp
lemma mkPre_mem {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ mkPre P) : x ∈ P := by
 unfold mkPre at h
 obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
 rw [List.getD_eq_getElem _ _ (ixH_lt hr)]
 exact List.getElem_mem _
lemma valid_mkPairs0 (M target : ℕ) (cells : List ℕ) :
  ∀ pq ∈ mkPairs0 M target cells,
   M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
 intro pq hpq
 simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
 exact ⟨hMp, htp, hMq, htq⟩
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
  ∀ pq ∈ mkPairs M target cells,
   M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
 intro pq hpq
 rcases List.mem_append.mp hpq with h | h
 ·exact valid_mkPairs0 M target cells pq (mkPre_mem h)
 ·exact valid_mkPairs0 M target cells pq h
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
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
 unfold porOk; simp only [brec]
 rcases h with rfl | h | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·subst h; simp [Nat.beq_eq]
 ·have hble : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
 unfold porOk1; simp only [brec]
 rcases h with rfl | h | hlt
 ·simp
 ·subst h; simp [Nat.beq_eq]
 ·have hble : Nat.ble s ls = false := by
   cases hb : Nat.ble s ls
   ·rfl
   ·have := Nat.ble_eq.mp hb; omega
  split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
 induction l1 with
 | nil => simp [ncuts_nil]
 | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
  (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
 induction ws with
 | nil => simp [ncuts_nil]
 | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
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
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
  ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
 induction ws with
 | nil => rfl
 | cons x xs ih =>
  change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
  rw [brec, ih, List.map_cons, List.contains_cons]
  have hq : Nat.beq z x.tt = (z == x.tt) := rfl
  rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool)
   (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
  isFreshW cell z ws = true := by
 unfold isFreshW; simp only [brec, memW_eq]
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
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
 induction xs with
 | nil => intro _ _; rfl
 | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
 cases ws with
 | nil => rfl
 | cons a t =>
  cases t with
  | nil => simp [isGoalW]; rfl
  | cons _ _ => simp [isGoalW]
def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
 List.rec (motive := fun _ => Bool) false
  (fun a t _ => List.rec (motive := fun _ => Bool)
   (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _ => List.rec (motive := fun _ => Bool)
    (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _ => false) t2)
   t)
  ws
def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
 induction ws with
 | nil => rfl
 | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
  (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
  chkT
def bOneK (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (a b : W) (sa sb : ℕ) (pre mid post : List W) (tt pz0 : ℕ) (z : W) (baseZ : ℕ) : Bool :=
  revK mid post fun m => revK pre m fun r =>
   orB
    (Bool.rec (motive := fun _ => Bool) false
     (Bool.rec (motive := fun _ => Bool) false
      (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
        (Nat.beq (Nat.lor baseZ sa) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (orB
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) false
        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
        (Nat.beq (Nat.lor baseZ sb) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive := fun _ => Bool) false
       (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext))))
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    bOneK m60 guard d maxNext sz next a b sa sb pre mid post tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ baseZ)
def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 st (Nat.lor x y) fun zc =>
 st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
    (isFreshW cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
 st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
   (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun b post ih mid pmCut =>
   st (wsep d b) fun sb =>
    Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
      (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
     true
     (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
  rem mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (preCut : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a rest ih pre preCut =>
   st (wsep d a) fun sa =>
    Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
     (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
 st (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive := fun _ => Bool) false
   (Bool.rec (motive := fun _ => Bool) false
    (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
    (isFreshW cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
 st (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive := fun _ => Bool) false
   (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
   (porOk1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
  (rem pre : List W) (preCut : ℕ) : Bool :=
 List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
  (fun a post ih pre preCut =>
   Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
    (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def KWSpanSpec (step source packed n : ℕ) : Prop :=
 ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def kwSpanLinear (s x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))
def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
 | 0, n => kwSpanLinear s x n
 | f+1, n =>
  if n ≤ 1 then kwSpanLinear s x n else
  let h := n/2
  let a := kwSpanCore s x f h
  let b := a ||| (a >>> (h*s))
  if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n
def kwRowStarts (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => kwRowStarts d n ||| 2 ^ (n*d)
def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x
def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x
def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b
def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b
def qUnsignedCovers : List W → ℕ × ℕ
 | [] => (0,0)
 | w :: rest =>
  let c := qUnsignedCovers rest
  (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def qSignedMasks (dup : ℕ) (w : W) : ℕ × ℕ :=
 let u := w.s1 ^^^ (w.s1 &&& dup)
 let p := u &&& w.s0
 (p,u ^^^ p)
def qSide (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def qPairOr (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def qForceFold (dup : ℕ) : List W → ℕ × ℕ
 | [] => (0,0)
 | w::ws =>
  let x := qSignedMasks dup w
  let tail := qForceFold dup ws
  if x.1 == 0 || x.2 == 0 then tail else qPairOr x tail
def qForceMasks (ws : List W) := qForceFold (qUnsignedCovers ws).2 ws
def QForcePrivate (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
 w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def kwForce (n d rowStarts : ℕ) (ws : List W) : Bool :=
 let a := qForceMasks ws
 (kwRowBits rowStarts d a.1 &&& kwRowBits rowStarts d a.2 == 0) &&
 (kwColBits n d a.1 &&& kwColBits n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem stP_eq {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def qCovS (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def qForceFoldS (dup : ℕ) (ws : List W) : ℕ × ℕ :=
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
def kwForceM (d L H cm full : ℕ) (ws : List W) : Bool :=
 stP (qCovS ws) fun _ dp => stT dp fun dup =>
  stP (qForceFoldS dup ws) fun a1 a2 => stT (Nat.land a1 full) fun x => stT (Nat.land a2 full) fun y =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
     (Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
      (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
     true (Nat.beq y 0))
    true (Nat.beq x 0)
def kwTop (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (kwRowStarts d n) (Nat.pow 2 d)) 1
def kwFull (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
 List.rec (motive := fun _ => List W) []
  (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def qFoldR (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
 List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
  (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
      (Nat.ble B p)) ws
def kwForceR (d L H cm full D : ℕ) (ws : List W) : Bool :=
 stP (qCovS ws) fun _ dp => stT dp fun dup =>
  stP (qFoldR (Nat.pow 2 D) dup ws) fun a1 a2 =>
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
def vRound (d L H cm full RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
 Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
  (fun _ ih vs A B C E => vAcc (vR0 d L H cm full RS ih vs A B C E) vs 0 0 0 0)
def qProp (fuel d L H cm full RS D : ℕ) (ws : List W) : Bool :=
 stP (qCovS ws) fun u1 u2 =>
   vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => vRound d L H cm full RS fuel vs 0 0 0 0) ws []
def kwGuardQ (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwTop n d) fun H => stT (kwFull n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (kwRowStarts d n) fun RS => qProp 4 d L H cm full RS D ws) (Nat.ble 1 d))
       (kwForceR d L H cm full D ws))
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
def r0Test (d L H cm full RS D : ℕ) (ws : List W) : Bool := covK (gPos D) (rEnd d L H cm full RS) ws [] 0 0
def r1Test (d L H cm full RS D : ℕ) (ws : List W) : Bool :=
 covK (gAll D) (fun _ a b => stT (ndf a b) fun U => covK (gCol D U) (rEnd d L H cm full RS) ws [] 0 0) ws [] 0 0
def rrG (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (cell target : ℕ) (ws : List W) : Bool :=
 stT (kwPos cell target (List.range 36)).length fun n =>
 stT (kwNeg cell target (List.range 36)).length fun d =>
 stT (kwTop n d) fun H => stT (kwFull n d) fun full => stT (Nat.xor full H) fun L =>
 stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => stT (kwRowStarts d n) fun RS =>
 Bool.rec (motive := fun _ => Bool) true (T d L H cm full RS D ws) (Nat.ble 1 d)

def kwGuardX (m60 cell target k : ℕ) (ws : List W) : Bool :=
 stT (lenW ws) fun l =>
 Bool.rec (motive := fun _ => Bool)
  (Bool.rec (motive := fun _ => Bool) (kwGuardQ cell target k ws)
   (Bool.rec (motive := fun _ => Bool) (rrG r1Test cell target ws) true (Nat.beq (ncuts false ws) m60))
   (Nat.beq k l))
  (rrG r0Test cell target ws)
  (Nat.beq (Nat.succ k) l)
def kwGuardH (m60 cell target k : ℕ) (ws : List W) : Bool := kwGuardX m60 cell target k ws
lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
 cases c <;> simp_all
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
 Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
  (fun _ _ ws => isGoalW target ws)
  (fun k ih =>
   Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => reach1W target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
      (fun _ _ ws => reach2W cell target ngoal ws)
      (fun k2 _ ls pz ws => kwGuardH m60 cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
      k1)
    k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
 if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
 else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
 else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
  callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
 unfold callChk keepChk; simp only [brec]
 cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  List W → List W → ℕ → List St
 | [], _, _ => []
 | b :: post, mid, pmCut =>
  let sb := wsep d b
  let r := rOfW pre mid post
  kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: rest, pre, preCut =>
  let sa := wsep d a
  kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
 | [], _, _ => []
 | a :: post, pre, preCut =>
  kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
  kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
 let sz := lenW st0.ws
 let maxNext := Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
  (if c = true then l else []).any f = (c && l.any f) := by
 cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
  bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
   (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold bOne bOneL bOneG bOneK kidsBOne rOfW
 simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
 ·cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases isFreshW cell (Nat.land a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      if_bool_any, hd, Bool.and_assoc]
 ·cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases isFreshW cell (Nat.lor a.tt b.tt) ws
    ·simp
    ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
      if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
  ∀ rem mid pmCut,
   bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons b post ih =>
  intro mid pmCut
  change st (wsep d b) (fun sb =>
   Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
     (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
    true
    (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
  rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
  simp only [kidsBInner, List.any_append]
  cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
  cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre preCut,
   bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a rest ih =>
  intro pre preCut
  change st (wsep d a) (fun sa =>
   Bool.rec (motive := fun _ => Bool)
    (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
    (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
  rw [st_eq, brec, ih, bInner_eq]
  simp only [kidsBOuter, List.any_append]
  cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
  uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
   (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
    (fun s => next s.ls s.pz s.ws) := by
 unfold uOne uOneL uOneG kidsUOne
 simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
 have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
  intro b1 c; cases b1 <;> simp
 cases porOk1 ls a.tt (Nat.xor cell a.tt)
 ·simp
 ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
  cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
  ·simp
  ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
   cases isFreshW cell (Nat.xor cell a.tt) ws
   ·simp
   ·simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
  (ws : List W) :
  ∀ rem pre preCut,
   uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
 intro rem; induction rem with
 | nil => intro _ _; rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive := fun _ => Bool)
   (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
   (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
  rw [brec, ih, uOne_eq]
  simp only [kidsU, List.any_append]
  cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
  stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
   (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
 unfold stepF kidsL
 simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
 congr 1
 cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
 ·simp [List.any_append]
 ·cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
  (h1 : L.all (fun s => !isGoalW target s.ws) = true)
  (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
   (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
  L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
 rw [List.all_eq_true]; intro s hs
 change !(kwGuardH m60 cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
 apply kwNoReach
 rw [stepF_eq]
 have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
 rw [hng, Bool.false_or, Bool.not_eq_true']
 cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
 ·rfl
 ·exfalso
  obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
  have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
  have := List.all_eq_true.mp h2 c hm
  simp [hnc] at this
def sumC (ws : List W) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
 !l.isEmpty && Nat.ble l.length (k + 1) &&
 Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
 Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
 (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
 x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
 sub : w.tt &&& M = w.tt
 hlo : w.lo = loOf pairs w.tt
 hhi : w.hi = hiOf pairs w.tt
 hs1 : w.s1 = w.lo ^^^ w.hi
 hs0 : w.s0 = w.lo &&& w.s1
 ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
 hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
 hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) :
  bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
 refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
 rw [hw.hc, laneVal_lor]
 have ⟨ha1, haP⟩ := hw.ha.2 l hl
 have ⟨hb1, hbP⟩ := hw.hb.2 l hl
 obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
 refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 ·exact Or.inl (haP ha)
 ·exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) (r : ℕ) :
  w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
 rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
 split_ifs with hr
 ·cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 ·rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) (r : ℕ) :
  (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
 split_ifs with hr
 ·cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 ·rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (hw : WWF M pairs lanes w) (r : ℕ) :
  w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
 rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
 split_ifs with hr
 ·cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 ·rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [restrict_and, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, loOf_and]
 ·rw [ha.hhi, hb.hhi, hiOf_and]
 ·refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
  rw [laneVal_lor]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [restrict_and]
  rcases h2 he with h | h
  ·rw [uP h, Nat.zero_and]
  ·rw [vP h, Nat.and_zero]
 ·refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
  rw [laneVal_land]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_and u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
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
 ·rw [restrict_or, ha.sub, hb.sub]
 ·rw [ha.hlo, hb.hlo, loOf_or]
 ·rw [ha.hhi, hb.hhi, hiOf_or]
 ·refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
  rw [laneVal_land]
  have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
  obtain ⟨h1, h2⟩ := bit01_and u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
 ·refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
  rw [laneVal_lor]
  have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or u1 v1
  refine ⟨h1, fun he => ?_⟩
  dsimp only; rw [restrict_or]
  rcases h2 he with h | h
  ·rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
  ·rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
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
 ·rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
 ·rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
 ·rw [ha.hs1]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_xor]
  cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 ·rw [ha.hs1, ha.hlo, ha.hhi]
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  ·simp only [hr, ↓reduceDIte, decide_true]
   cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
  ·simp [hr]
 ·refine ⟨ha.hb.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.hb.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
 ·refine ⟨ha.ha.1, fun l hl => ?_⟩
  obtain ⟨h1, hP⟩ := ha.ha.2 l hl
  refine ⟨h1, fun he => ?_⟩
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
 ·rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
  (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
  ∀ l < lanes.length,
   let za := if isOr then a.a &&& b.a else a.a ||| b.a
   let zb := if isOr then a.b ||| b.b else a.b &&& b.b
   let zc := za ||| zb
   laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
 intro l hl
 have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
 have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
 rw [ha.hc, hb.hc]
 cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
 ·exact bit01_closed_and h1 h2 h3 h4
 ·exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
  (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
  a.testBit p ≠ a.testBit q := by
 simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
 rcases hz with ⟨rfl, _⟩
 revert hd; simp only [Nat.testBit_xor, hp, hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = true ∧ z.testBit q = false) :
  (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
  (hd : z.testBit p = false ∧ z.testBit q = true) :
  (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
 simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land, Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
  ncuts true ws = 2 ^ pairs.length - 1 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < pairs.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have hpr := hp _ (List.getElem_mem hr)
  have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
  obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
   hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s1.testBit r = true
  rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep true w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
   change w.s1.testBit r = true at hwr
   rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
  (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
  (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
  ncuts false ws = 2 ^ pairs.length - 1 := by
 have hcard_le := liveTrace_card h
 rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
 have hzeq : zs.length = k := by omega
 apply Nat.eq_of_testBit_eq; intro r
 rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < pairs.length
 ·simp only [hr, decide_true, List.any_eq_true]
  have hpr := hp _ (List.getElem_mem hr)
  have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
  obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
   hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  refine ⟨w, hw, ?_⟩
  change w.s0.testBit r = true
  rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
 ·simp only [hr, decide_false]
  cases h1 : ws.any (fun w => (wsep false w).testBit r)
  ·rfl
  ·exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
   change w.s0.testBit r = true at hwr
   rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
  ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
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
  have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
    obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
     ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    ·rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
        rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
         rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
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
   obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
    ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
   rcases Finset.mem_insert.mp hw with rfl | hw'
   ·right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
    rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
    cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
   ·exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
  (R S : Finset ℕ) (r0 sA : ℕ)
  (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
  (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
   (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
   (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
  (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
 rw [Nat.beq_eq, lor_eq, lor_eq]
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
 by_cases hr : r < pairs.length
 ·simp only [hr, decide_true, Bool.or_eq_true]
  rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
  ·exact Or.inl (Or.inl h1)
  ·exact Or.inl (Or.inr h2)
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  ·right; rw [List.any_eq_true]
   obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
   refine ⟨w, hw, ?_⟩
   change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
 ·simp only [hr, decide_false]
  have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
  have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
   cases hq : rest.any (fun w => (wsep true w).testBit r)
   ·rfl
   ·exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
    change w.s1.testBit r = true at hwr
    rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
  simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
  ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
  ∀ (R S : Finset ℕ) (r0 sA : ℕ),
   R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
   (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
    (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
    (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
   (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
   disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
 intro ws; induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
  have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
  rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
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
  change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
   fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (orB
     (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
     (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
     (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
     (Nat.beq r1 r0))))
    true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
  simp only [stT_eq, st_eq, brec]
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
    rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
   have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
    intro r hr; have ⟨h1, h2⟩ := hhi r hr
    have hlt : ¬ r < pairs.length := by omega
    rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
   have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
     (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
     (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
    intro hwS r hr
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
    ·right; left; exact h2
    ·by_cases huw : u = w.tt
     ·subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
     ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    ·right; right; right; exact ⟨u, hu, hu1, hu2⟩
   have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
     (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
     (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
    intro hwR r hr
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    ·left; exact h1
    ·right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
    ·right; right; left; exact ⟨u, hu, hu1, hu2⟩
    ·by_cases huw : u = w.tt
     ·subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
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
     ·right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
     ·by_cases huw : u = w.tt
      ·subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
      ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     ·by_cases huw : u = w.tt
      ·subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
      ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
    have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
      ·left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
      ·right; left; exact h2
      ·by_cases huw : u = w.tt
       ·subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
       ·right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      ·by_cases huw : u = w.tt
       ·subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
       ·right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
     have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
     simp only [hsuf, ↓reduceIte]
     exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
      (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
    ·simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
     by_cases hwS : w.tt ∈ S
     ·right
      have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
      have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
      have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
      simp only [hsuf, ↓reduceIte]
      exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
     ·left
      have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
       List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
      have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
      simp only [hsuf, ↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
       (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
  (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
  (hle : zs.length ≤ k) (hc : ws.length = k) :
  disjPair (2 ^ pairs.length - 1) ws = true := by
 unfold disjPair; rw [brec]
 by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
 ·simp only [h0, ↓reduceIte]
 ·simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  by_cases htight : zs.length + 1 = k
  ·exfalso
   have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
   simp [hcut0] at h0
  ·have hzeq : zs.length = k := by omega
   obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
    liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
   exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
    (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
  (hnd : (ws.map W.tt).Nodup)
  (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
  reach1W target (M ^^^ target) ws = true := by
 cases zs with
 | nil =>
  obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
  simp [reach1W, orB_eq, ha]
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
    ·rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
    ·rcases hz.1 with he | he
     ·simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
     ·simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
  ·have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
   obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
   simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
   have hae : a = M ^^^ z := by
    have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
   simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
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
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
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
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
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
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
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
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  {l : ℕ} (hl : l < lanes.length) :
  sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
 induction ws with
 | nil => simp [sumLaneC]
 | cons w rest ih =>
  have hnd' := List.nodup_cons.mp hnd
  have hwf_w := hwf w (by simp)
  have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
  have iht := ih hnd'.2 hwf_r
  have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
  simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
  have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
   fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
  ·simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
  ·have hc0 : laneVal w.c l = 0 := by
    by_contra hne; exact hf (hcP (by omega))
   simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
 pz < 64 ^ lanes.length ∧
 ∀ l < lanes.length,
  let M_l := (lanes.getD l (0, 0)).1
  let lb_l := (lanes.getD l (0, 0)).2
  laneVal pz l ≤ 62 ∧
  ∃ u : ℕ, ∃ av : Finset ℕ,
   reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
   (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
   laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
  {k pz : ℕ} {zs : List ℕ} {ws : List W}
  (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
  (hinv : LaneInv avM_fn lanes k pz ws)
  (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
  pz &&& packedGuard lanes.length = packedGuard lanes.length := by
 rw [laneVal_guard_iff lanes.length pz hinv.1]
 intro l hl
 have hmem : lanes.getD l (0, 0) ∈ lanes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
 obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
 obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
 have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
  intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
 obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
 have hb_all := reachAv_build hr_av hb_m
 have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
  by_contra hlt
  exact hno (build_mono hb_all (by omega))
 have hfc := sumLaneC_le_filter hnd hwf hl
 omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
  ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
   c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
   c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
 intro l0; induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
  left; exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append, kidsU, List.mem_append]; right
  apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
  simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
 (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
  (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
  (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
  (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
  (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
  (hperm : ws.Perm (a :: b :: r))
  (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
  (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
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
  LaneInv avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
   laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
 have hac_bl := WWF_c_bitLane hwf_a
 have hbc_bl := WWF_c_bitLane hwf_b
 have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
 have hzc_lt : nw.c < 64 ^ lanes.length := by
  rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  ·exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
  ·exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
  intro l hl; rw [hnw_c]
  have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
  have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  ·exact bit01_le1_and h1 h2 h3 h4
  ·exact bit01_le1_or h1 h2 h3 h4
 have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
  intro l hl; rw [laneVal_land]
  have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
  exact (bit01_and h1 h2).1
 have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
  have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
 have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
  rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
 have hcl := flat_binary_closed hwf_a hwf_b isOr
 have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
   31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
   laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
  intro l hl
  rw [hsub0.2 l hl, hadd.2 l hl]
  have h62 := (hinv.2 l hl).1
  have h32 := hge32 l hl
  have hcz := hzc_le1 l hl
  have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
  omega
 have hstep_lane : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
    laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
  intro l hl
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
  have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
  have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
   rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
  have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
   simp only [sumLaneC, List.map_cons, List.sum_cons]
  have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
  have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
  by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
  ·rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
   ·refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
    ·intro w hw; simp only [List.mem_cons] at hw
     rcases hw with rfl | hwa | hwb | hrw
     ·exact hz_in
     ·rw [hwa]; exact hav_ws a ha_in
     ·rw [hwb]; exact hav_ws b hb_in
     ·exact hav_ws w (hr_in w hrw)
    ·have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
     omega
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
    ·have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
     omega
  ·have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
   have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rcases hone with hca | hcb
    ·rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [restrict_and, h0]; left; simp
      ·rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
      ·rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
    ·rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [restrict_and, h0]; left; simp
      ·rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
     ·rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
      ·rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
      ·rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
   refine ⟨u, av, hr_av, ?_, ?_⟩
   ·intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hwb | hrw
    ·exact hz_in
    ·rw [hwa]; exact hav_ws a ha_in
    ·rw [hwb]; exact hav_ws b hb_in
    ·exact hav_ws w (hr_in w hrw)
   ·have hrel := (bit01_and_add hca1 hcb1).2 hone
    rw [laneVal_land] at hpz0_eq
    omega
 refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 ·refine ⟨hsub0.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
 ·have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
   (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
  refine ⟨hsb.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
  rw [hsb.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
   simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
  dsimp only at heq' ⊢; rw [hsc]; omega
 ·have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
   (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
  refine ⟨hsa.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
  rw [hsa.2 l hl]
  refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
  have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
   simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
  dsimp only at heq' ⊢; rw [hsc]; omega
 ·have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
   (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
  have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
   (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
  refine ⟨hsab.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
  have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
  rw [hsab.2 l hl, hsa.2 l hl]
  refine ⟨by omega, u', av', hr', hav', ?_⟩
  have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
   simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
  dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
  {k pz : ℕ} {ws r : List W} {a nw : W}
  (hwf_a : WWF M pairs lanes a)
  (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
  (hz_uop : nw.tt ∈ uopM M a.tt)
  (hperm : ws.Perm (a :: r))
  (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
  (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
  (keepA : Bool) :
  let pz0 := pz - a.c
  let pz' := if keepA then pz0 - a.c else pz0
  let cws := if keepA then nw :: a :: r else nw :: r
  LaneInv avM_fn lanes k pz' cws ∧
  (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
 have hac_bl := WWF_c_bitLane hwf_a
 have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
  have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
 have hstep_lane : ∀ l (hl : l < lanes.length),
   let M_l := (lanes.getD l (0, 0)).1
   let lb_l := (lanes.getD l (0, 0)).2
   ∃ u' : ℕ, ∃ av' : Finset ℕ,
    reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
    (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
    laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
  have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
   rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
  have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
   simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
  have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0 : laneVal a.c l = 0
  ·rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
   ·refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
    intro w hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    ·exact hz_in
    ·rw [hwa]; exact hav_ws a ha_in
    ·exact hav_ws w (hr_in w hrw)
   ·refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
  ·have hca1' : laneVal a.c l = 1 := by omega
   have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
    rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
    rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
 ·have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
   (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  refine ⟨hsa.1, fun l hl => ?_⟩
  obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
  have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
  rw [hsa.2 l hl, hsub0.2 l hl]
  refine ⟨by omega, u', av', hr', hav', ?_⟩
  have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
   simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
  rw [hsub0.2 l hl] at heq'
  omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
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
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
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
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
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
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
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
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
 intro r
 simp
theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
 intro r
 simp
theorem kwSpanMerge {step src a b n m : ℕ}
  (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
  KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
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
theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
 induction n with
 | zero => exact kwSpanZero _ _
 | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)
theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
 induction f generalizing n with
 | zero => exact kwSpanLinear_spec _ _ _
 | succ f ih =>
  simp only [kwSpanCore]
  split
  ·exact kwSpanLinear_spec _ _ _
  ·have h := kwSpanMerge (ih (n/2)) (ih (n/2))
   split
   ·rename_i hn
    have hn' : n/2+n/2 = n := by omega
    rwa [hn'] at h
   ·rename_i hn
    have hn' : n/2+n/2+1 = n := by omega
    have hh := kwSpanMerge h (kwSpanOne s x)
    rwa [hn'] at hh
theorem kwSpan_testBit (step n x r : ℕ) :
  (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
 kwSpanCore_spec step x 5 n r
theorem kwRowStarts_bit (d n r : ℕ) :
  (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
 induction n with
 | zero => simp [kwRowStarts]
 | succ n ih =>
  rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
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
theorem kwRows_overlap {n d x y : ℕ}
  (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
  ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
 obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
 subst r
 exact ⟨i,hi,hx,hy⟩
theorem kwCols_overlap {n d x y : ℕ}
  (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
  ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
 obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
 simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
 obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
 exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  i * ns.length + j < (kwPairs ps ns).length := by
 rw [kwPairs_length]
 calc
  _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
  _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
  _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
  (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
 induction ps generalizing i with
 | nil => simp at hi
 | cons p ps ih =>
  cases i with
  | zero =>
   simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
   rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
  | succ i =>
   have h' : i < ps.length := by simpa using hi
   have hh := ih h'
   simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
   rw [List.getElem_append_right (by simp; omega)]
   simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh
def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d
structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
 word : ℕ
 color : ℕ → Option Bool
 mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
 covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
  ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QUnate (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
 ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j
theorem q2_of_unate {ps s sg} (h : QUnate ps s sg) : Nonempty (Q2Fact ps s) := by
 refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
 ·intro i j hh; simp [QDir] at hh
 ·intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem qDir_ne {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
 obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem qDir_bop {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
  QDir d a i j ∨ QDir d b i j := by
 cases d
 ·exact bopM_anti M i j a b z hz h
 ·exact bopM_mon M i j a b z hz h
theorem q2_pure {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
  (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
  Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let color := fun w => if w = a ∨ w = b then old.color z else old.color w
 have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
   (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  ·rcases qDir_bop hz hd with ha | hb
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
theorem q2_unary {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
  (hz : z ∈ uopM M a) (old : QUnate ps (insert z r) sg) :
  Nonempty (Q2Fact ps (insert a r)) := by
 let c := fun v => if v = a then none else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·exact Or.inl (uopM_sep M i j (hm _ hij).1 (hm _ hij).2 a v hz (qDir_ne hd))
 ·by_cases eq : v = a
  ·exact Or.inl (eq ▸ qDir_ne hd)
  ·exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem q2_shared {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
  (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
  (old : QUnate ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
 let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
 refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
 intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
 rcases Finset.mem_insert.mp hv with rfl | hv
 ·rcases qDir_bop hz hd with ha | hb'
  ·exact Or.inl (qDir_ne ha)
  ·exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
 ·by_cases ea : v = a
  ·exact Or.inl (ea ▸ qDir_ne hd)
  ·refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
   by_cases eb : v = b
   ·subst v; simp [c,Ne.symm hab,hb hv]
   ·simp [c,ea,eb]
theorem qUnate_tight {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
  (h : liveTrace (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
  QUnate ps s (fun _ => true) := by
 intro i j him
 exact liveTrace_tight (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => qDir_bop hz h) h hc
theorem qUnate_slack {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QUnate ps s sg := by
 have card := liveTrace_card h
 by_cases eq : s.card = zs.length+1
 ·exact ⟨_,qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
 ·obtain ⟨R,S,hR,hS,hd,hc'⟩ := liveTrace_slack1_split hp zs s h (by omega)
  refine ⟨fun w => decide (w ∈ R),?_⟩
  intro i j hm
  obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
  rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
  ·exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
  ·have nr := Finset.disjoint_right.mp hd hw
   exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩
theorem q2_of_trace {M target : ℕ} {ps : List (ℕ × ℕ)}
  (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  {zs : List ℕ} {s : Finset ℕ}
  (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
  Nonempty (Q2Fact ps s) := by
 induction zs generalizing s with
 | nil =>
  obtain ⟨sg,hs⟩ := qUnate_slack hp h (by simp); exact q2_of_unate hs
 | cons z zs ih =>
  by_cases small : (z::zs).length ≤ s.card
  ·obtain ⟨sg,hs⟩ := qUnate_slack hp h small; exact q2_of_unate hs
  have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
  rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
  have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
  have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  ·have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
   rw [hset] at exactCard ⊢
   by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
   ·have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
    exact q2_shared hab hz (fun _ => rfl) (qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
    obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
    exact q2_shared hab hz (fun h => (hb h).elim) hsg
   ·have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
    obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
    have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
    rw [Finset.insert_comm a b]
    exact q2_shared (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
   ·have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
    obtain ⟨ft⟩ := ih ht (by omega)
    exact q2_pure ha hb hz ft
  ·have hset : s = insert a r := by rw [hs]; ext; simp
   rw [hset] at exactCard ⊢
   have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
   obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
   exact q2_unary (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg
def QUniq (s : Finset ℕ) (w i j : ℕ) : Prop :=
 ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem qUniqueQDir {ps s w i j} (q : Q2Fact ps s) (hu : QUniq s w i j)
  (diff : q.word.testBit i ≠ q.word.testBit j) :
  q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
 cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
  have eq := hu v hv (by simp [v0,v1])
  subst w; exact ⟨vc,v0.symm,v1.symm⟩
 ·obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
  have eq := hu v hv (by simp [v1,v0])
  subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem qUnique_alt {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QUniq s w i j) :
  (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
  (∃ d, q.color w = some d ∧ QDir d w i j) := by
 rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
 ·exact Or.inl (qUniqueQDir q hu hd)
 ·have eq := hu v hv (qDir_ne vd)
  subst w; exact Or.inr ⟨d,vc,vd⟩
theorem qShared_forced {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
  (hu : QUniq s w i j) (hu' : QUniq s w i' j') (opp : w.testBit i ≠ w.testBit i') :
  q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
 rcases qUnique_alt q hp hu with hh | ⟨d,hd,hi,_⟩
 ·exact hh.2
 ·rcases qUnique_alt q hp' hu' with hh | ⟨d',hd',hi',_⟩
  ·simp [hd] at hh
  ·have he : d = d' := Option.some.inj (hd.symm.trans hd')
   exact (opp (hi.trans (he.trans hi'.symm))).elim
theorem qCover_mem {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
  (qUnsignedCovers ws).1.testBit r = true := by
 induction ws with
 | nil => simp at hm
 | cons a t ih =>
  rw [qUnsignedCovers, Nat.testBit_lor, Bool.or_eq_true]
  rcases List.mem_cons.mp hm with he | ht
  ·subst w; exact Or.inl hw
  ·exact Or.inr (ih ht)
theorem qCover_double {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
  (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (qUnsignedCovers ws).2.testBit r = true := by
 induction ws with
 | nil => simp at ha
 | cons w t ih =>
  rw [qUnsignedCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
  rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
  ·exact False.elim (hne (e1.trans e2.symm))
  ·subst a; exact Or.inl ⟨h1,qCover_mem t2 h2⟩
  ·subst b; exact Or.inl ⟨h2,qCover_mem t1 h1⟩
  ·exact Or.inr (ih t1 t2)
theorem qSigned_true {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (qSide d (qSignedMasks dup w)).testBit r = true) :
  w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
 cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
  simp_all [qSide,qSignedMasks,Nat.testBit_xor]
theorem qSide_or (d : Bool) (a b : ℕ × ℕ) :
  qSide d (qPairOr a b) = qSide d a ||| qSide d b := by cases d <;> rfl
theorem qForceFold_bit {dup r : ℕ} {ws : List W} {d : Bool} :
  (qSide d (qForceFold dup ws)).testBit r = true →
  ∃ w ∈ ws, (qSide d (qSignedMasks dup w)).testBit r = true ∧ qSide (!d) (qSignedMasks dup w) ≠ 0 := by
 induction ws with
 | nil => cases d <;> simp [qForceFold,qSide]
 | cons w t ih =>
  intro h
  simp only [qForceFold] at h
  split at h
  ·obtain ⟨u,ht,hb,hm⟩ := ih h
   exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
  ·rename_i hn
   rw [qSide_or,Nat.testBit_lor,Bool.or_eq_true] at h
   rcases h with hw | ht
   ·refine ⟨w,List.mem_cons_self,hw,?_⟩
    cases d <;> simp_all [qSide,Bool.or_eq_true]
   ·obtain ⟨u,hu,hb,hm⟩ := ih ht
    exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem qSigned_private {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
  (h : (qSide d (qSignedMasks (qUnsignedCovers ws).2 w)).testBit r = true) : QForcePrivate ws w r d := by
 obtain ⟨hw,hd,h0⟩ := qSigned_true h
 refine ⟨hm,hw,h0,?_⟩
 intro u hu hb
 by_contra hn
 have hh := qCover_double hu hm hn hb hw
 simp_all
theorem qForce_private {ws : List W} {r : ℕ} {d : Bool}
  (h : (qSide d (qForceMasks ws)).testBit r = true) :
  ∃ w, QForcePrivate ws w r d ∧ ∃ s, QForcePrivate ws w s (!d) := by
 obtain ⟨w,hm,hw,hn⟩ := qForceFold_bit h
 obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
 exact ⟨w,qSigned_private hm hw,s,qSigned_private hm hs⟩
theorem kwForce_sound {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
  (hp : ∀ i < n, ∀ j < d, (qForceMasks ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
  (hn : ∀ i < n, ∀ j < d, (qForceMasks ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
  kwForce n d (kwRowStarts d n) ws = true := by
 simp only [kwForce,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·by_contra h
  obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := kwRows_overlap h
  have := (hp i hi j hj h1).1
  have := (hn i hi j' hj' h2).1
  simp_all
 ·by_contra h
  obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := kwCols_overlap h
  have := (hp i hi j hj h1).2
  have := (hn i' hi' j hj h2).2
  simp_all
theorem qForce_private_data {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
  (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QForcePrivate ws w r d) :
  ∃ hr : r < ps.length,
   QUniq (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
 obtain ⟨hm,h1,h0,hu⟩ := hp
 rw [WWF_testBit_s1 (hf w hm)] at h1
 by_cases hr : r < ps.length
 ·rw [dite_eq_left hr] at h1
  rw [WWF_testBit_s0 (hf w hm),dite_eq_left hr] at h0
  refine ⟨hr,?_,?_⟩
  ·intro v hv hne
   obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
   have hot : u.s1.testBit r = true := by
    rw [WWF_testBit_s1 (hf u hmu),dite_eq_left hr]
    simpa using hne
   exact congrArg W.tt (hu u hmu hot)
  ·unfold QDir
   cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
 ·simp [hr] at h1
theorem qForce_endpoints {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
  (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
  {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
  (h : (qSide d (qForceMasks ws)).testBit (i*ns.length+j) = true) :
  q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
 obtain ⟨v,pv,r,pr⟩ := qForce_private h
 obtain ⟨_,u1,d1⟩ := qForce_private_data hf pv
 obtain ⟨hr,u2,d2⟩ := qForce_private_data hf pr
 rw [kwPairs_get hi hj] at u1 d1
 have hm : (ps[i],ns[j]) ∈ kwPairs ps ns := kwPairs_get hi hj ▸ List.getElem_mem (kwPairs_index_lt hi hj)
 have hm' := List.getElem_mem hr
 have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (kwPairs ps ns)[r].1 := by
  rw [d1.1, d2.1]; cases d <;> decide
 obtain ⟨hpos,hneg⟩ := qShared_forced q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
 exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩
theorem qForce_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (mkPairs0 M t cells) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (mkPairs0 M t cells) lanes v) :
  kwForce (kwPos M t cells).length (kwNeg M t cells).length
   (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
 let ps := kwPos M t cells; let ns := kwNeg M t cells
 let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
 let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
 apply kwForce_sound rows cols
 ·intro i hi j hj h
  have hh := qForce_endpoints (ps := ps) (ns := ns) (d := true) q hf hi hj h
  have hi' : i < ps.length := hi
  have hj' : j < ns.length := hj
  simpa [rows,cols,hi',hj'] using hh
 ·intro i hi j hj h
  have hh := qForce_endpoints (ps := ps) (ns := ns) (d := false) q hf hi hj h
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
theorem qCovS_eq (ws : List W) : qCovS ws = qUnsignedCovers ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : qCovS (w :: ws) = stP (qCovS ws)
   (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
  rw [e, stP_eq, ih]
  simp only [stT_eq, qUnsignedCovers]
  rfl
theorem qForceFoldS_eq (dup : ℕ) (ws : List W) : qForceFoldS dup ws = qForceFold dup ws := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : qForceFoldS dup (w :: ws) = stP (qForceFoldS dup ws)
   (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
    stT (Nat.land u w.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := rfl
  rw [e, stP_eq, ih]
  simp only [stT_eq, qForceFold, qSignedMasks, qPairOr, nbeq0]
  generalize qForceFold dup ws = tail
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
theorem fdN_bit {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
 have h' : (a ||| (a >>> s)).testBit r = true := h
 rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
 exact h'
theorem fdN_ex {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
  ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
 intro r h
 rcases fdN_bit h with h | h
 ·exact ha r h
 ·obtain ⟨t, ht⟩ := ha _ h
  refine ⟨c + t, ?_⟩
  have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
   show r + (c + t) * d = r + c * d + t * d
   rw [Nat.add_mul]; omega
  rw [e]; exact ht
theorem colT_bit {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
 fdN_ex (fdN_ex (fdN_ex (fdN_ex (fdN_ex (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem rowT_bit {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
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
theorem kwTop_bit {n d r : ℕ} : (kwTop n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
 have e : kwTop n d = (kwRowStarts d n * 2 ^ d) >>> 1 := rfl
 rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, kwRowStarts_bit]
 constructor
 ·rintro ⟨h1, i, hi, h2⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  ·subst h0; simp at h2
  ·exact ⟨i, hi, h0, by omega⟩
 ·rintro ⟨i, hi, h0, h⟩
  exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (kwFull n d).testBit r = true ↔ r < n * d := by
 have e : kwFull n d = 2 ^ (n * d) - 1 := rfl
 rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem kwForceM_of {n d : ℕ} {ws : List W} (h : kwForce n d (kwRowStarts d n) ws = true) :
  kwForceM d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) ws = true := by
 unfold kwForceM
 simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq]
 unfold kwForce qForceMasks at h
 dsimp only at h
 rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
 obtain ⟨hr, hc⟩ := h
 generalize (qForceFold (qUnsignedCovers ws).2 ws).1 = a1 at *
 generalize (qForceFold (qUnsignedCovers ws).2 ws).2 = a2 at *
 have hfull : ∀ a q : ℕ, (Nat.land a (kwFull n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
  intro a q hq
  have hq' : (a &&& kwFull n d).testBit q = true := hq
  rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at hq'
  exact hq'
 have hrow : Nat.land (kwTop n d) (Nat.land (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)))
   (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have hne' : (kwTop n d &&& (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)) &&&
   rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))).testBit r = true := hne
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at hne'
  obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := hne'
  have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
   intro i hi
   have e : (Nat.xor (kwFull n d) (kwTop n d)) = kwFull n d ^^^ kwTop n d := rfl
   have hlt : i * d + (d - 1) < n * d := by
    have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at this; omega
   rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  obtain ⟨j1, hj1, hx⟩ := rowT_bit hd hL hi h1
  obtain ⟨j2, hj2, hy⟩ := rowT_bit hd hL hi h2
  have b : (kwRowBits (kwRowStarts d n) d a1 &&& kwRowBits (kwRowStarts d n) d a2).testBit (i * d) = true := by
   simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one]
   exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (hfull _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (hfull _ _ hy).1⟩
  rw [hr] at b; simp at b
 have hcol : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (kwFull n d))) (colT d (Nat.land a2 (kwFull n d)))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have hne' : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (kwFull n d)) &&& colT d (Nat.land a2 (kwFull n d)))).testBit r = true := hne
  rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hne'
  obtain ⟨hrd, h1, h2⟩ := hne'
  obtain ⟨t1, hx⟩ := colT_bit h1
  obtain ⟨t2, hy⟩ := colT_bit h2
  have tn : ∀ t, r + t * d < n * d → t < n := by
   intro t ht
   exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
  have b : (kwColBits n d a1 &&& kwColBits n d a2).testBit r = true := by
   simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit]
   exact ⟨⟨hrd, t1, tn _ (hfull _ _ hx).2, (hfull _ _ hx).1⟩, hrd, t2, tn _ (hfull _ _ hy).2, (hfull _ _ hy).1⟩
  rw [hc] at b; simp at b
 rw [hrow, hcol]
 cases Nat.beq (Nat.land a1 (kwFull n d)) 0 <;> cases Nat.beq (Nat.land a2 (kwFull n d)) 0 <;> rfl
theorem shW_eq (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
  (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e, ih]; rfl
theorem preD_eq (M t : ℕ) (cells : List ℕ) :
  preD (kwPos M t cells).length (kwNeg M t cells).length = (mkPre (mkPairs0 M t cells)).length := by
 have e : mkPairs0 M t cells = kwPairs (kwPos M t cells) (kwNeg M t cells) := rfl
 rw [mkPre_length, e, kwPairs_length]
 unfold preD
 cases h : Nat.ble (Nat.mul (kwPos M t cells).length (kwNeg M t cells).length) 64
 ·have : ¬ (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := fun hh => by
   rw [← Nat.ble_eq] at hh
   exact Bool.false_ne_true (h.symm.trans hh)
  rw [if_neg this]
 ·have hh : (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := Nat.ble_eq.mp h
  rw [if_pos hh]
theorem loOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, testBit_loOf, testBit_loOf]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem hiOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_shiftRight, testBit_hiOf, testBit_hiOf]
 by_cases hr : r < P.length
 ·have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
  simp
 ·have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
  rw [dif_neg hr, dif_neg h2]
theorem WWF_shift {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
  WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
 sub := h.sub
 hlo := by show w.lo >>> A.length = _; rw [h.hlo, loOf_shift]
 hhi := by show w.hi >>> A.length = _; rw [h.hhi, hiOf_shift]
 hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
 hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
 ha := h.ha
 hb := h.hb
 hc := h.hc
theorem qForce_shift {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
  (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
  kwForce (kwPos M t cells).length (kwNeg M t cells).length
   (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length)
   (shW (preD (kwPos M t cells).length (kwNeg M t cells).length) ws) = true := by
 rw [preD_eq, shW_eq]
 have e : (ws.map fun w => (⟨w.tt, w.lo >>> (mkPre (mkPairs0 M t cells)).length, w.hi >>> (mkPre (mkPairs0 M t cells)).length,
   w.s0 >>> (mkPre (mkPairs0 M t cells)).length, w.s1 >>> (mkPre (mkPairs0 M t cells)).length, w.a, w.b, w.c⟩ : W)).map W.tt
   = ws.map W.tt := by
  rw [List.map_map]; rfl
 refine qForce_mkPairs (lanes := lanes) ?_ ?_
 ·rw [e]
  exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
 ·intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact WWF_shift (hf u hu)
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
theorem qCovS_sh (D : ℕ) (ws : List W) :
  qCovS (shW D ws) = (Nat.shiftRight (qCovS ws).1 D, Nat.shiftRight (qCovS ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e1 : ∀ (v : W) (vs : List W), qCovS (v :: vs) =
    (v.s1 ||| (qCovS vs).1, (v.s1 &&& (qCovS vs).1) ||| (qCovS vs).2) := by
   intro v vs
   have h : qCovS (v :: vs) = stP (qCovS vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
    (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
   rw [h]; simp only [stP_eq, stT_eq]; rfl
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  rw [e2, e1, e1, ih]
  refine Prod.ext ?_ ?_
  ·exact (Nat.shiftRight_or_distrib).symm
  ·change ((w.s1 >>> D) &&& ((qCovS ws).1 >>> D)) ||| ((qCovS ws).2 >>> D) = ((w.s1 &&& (qCovS ws).1) ||| (qCovS ws).2) >>> D
   rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem qFoldR_sh (D dup : ℕ) (ws : List W) :
  qForceFoldS (Nat.shiftRight dup D) (shW D ws) =
   (Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).2 D) := by
 induction ws with
 | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
 | cons w ws ih =>
  have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
   Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
  have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), qForceFoldS dp (v :: vs) =
    stP (qForceFoldS dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
      (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
  have f2 : ∀ (v : W) (vs : List W), qFoldR (Nat.pow 2 D) dup (v :: vs) =
    stP (qFoldR (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
    stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
    stT (Nat.land u v.s0) fun p =>
    stT (Nat.xor u p) fun q =>
     Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
      (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
      (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
  rw [e2, f1, f2, ih]
  simp only [stP_eq, stT_eq, bleS]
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
theorem kwForceR_eq (d L H cm full D : ℕ) (ws : List W) :
  kwForceR d L H cm full D ws = kwForceM d L H cm full (shW D ws) := by
 unfold kwForceR kwForceM
 simp only [stP_eq, stT_eq]
 rw [qCovS_sh]
 simp only [qFoldR_sh]

def pickM (I : List W) : ℕ → List W :=
 List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
  (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def rootM (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (pickM I m)), pickM I m⟩
theorem all_of_eq {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
 subst e; exact h
theorem tb_ndf (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
 have e : ndf x y = x ^^^ (x &&& y) := rfl
 rw [e, Nat.testBit_xor, Nat.testBit_land]
 cases x.testBit r <;> cases y.testBit r <;> rfl
theorem tb_lor (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem tb_land (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem tb_xor (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem tb_shr (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
 apply Nat.exists_testBit_of_ne_zero
 intro e; subst e; exact Bool.noConfusion h
theorem mulRow {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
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
theorem rowS_bit {n d x r : ℕ} (hd : 0 < d)
  (h : (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
 have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
  intro i hi
  have hlt : i * d + (d - 1) < n * d := by
   have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
   rw [Nat.add_mul] at this; omega
  rw [tb_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
 generalize hz : Nat.shiftRight (Nat.land (kwTop n d) (rowT (Nat.xor (kwFull n d) (kwTop n d)) x)) (Nat.pred d) = z at *
 have hzb : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
  intro k hk
  rw [← hz, tb_shr, tb_land, Bool.and_eq_true, kwTop_bit] at hk
  obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
  have e' : d - 1 + k = i * d + (d - 1) := e
  refine ⟨i, hi, by omega, ?_⟩
  have h2' : (rowT (Nat.xor (kwFull n d) (kwTop n d)) x).testBit (d - 1 + k) = true := h2
  rw [e'] at h2'
  exact rowT_bit hd hL hi h2'
 have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
 have h1 := mulRow hd z z Nat.lt_two_pow_self (fun k hk => by
  obtain ⟨i, _, e, _⟩ := hzb k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
 obtain ⟨i, hi, e, j, hj, hx⟩ := hzb _ h1
 have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
 refine ⟨?_, i * d + j, ?_, hx⟩
 ·rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
 ·rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem mulCol {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * kwRowStarts d n < 2 ^ (n * d) ∧
  ∀ r, (c * kwRowStarts d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
 intro n
 induction n with
 | zero => exact ⟨by simp [kwRowStarts], fun r h => by simp [kwRowStarts] at h⟩
 | succ n ih =>
  have hlt : kwRowStarts d n < 2 ^ (n * d) := by
   apply Nat.lt_pow_two_of_testBit
   intro i hi
   cases hb : (kwRowStarts d n).testBit i
   ·rfl
   ·obtain ⟨j, hj, e⟩ := (kwRowStarts_bit d n i).mp hb
    have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
    omega
  have e0 : kwRowStarts d (n + 1) = 2 ^ (n * d) * 1 + kwRowStarts d n := by
   rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
  have e : c * kwRowStarts d (n + 1) = 2 ^ (n * d) * c + c * kwRowStarts d n := by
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
theorem colS_bit {n d x r : ℕ} (hd : 0 < d)
  (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) x).testBit r = true) :
  r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
 have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [tb_land]
  have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
   have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
   rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [this]; rfl
 obtain ⟨h1, h2⟩ := (mulCol hd hc n).2 r h
 refine ⟨h1, ?_⟩
 rw [tb_land, Bool.and_eq_true] at h2
 obtain ⟨t, ht⟩ := colT_bit h2.2
 exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem vAll_eq (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
 induction ws with
 | nil => intro acc; rfl
 | cons w ws ih =>
  intro acc
  have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
  rw [e, ih]; simp
theorem vUpd_eq (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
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
theorem vAcc_eq (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
  vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
 induction vs with
 | nil => intros; rfl
 | cons v vs ih =>
  intro a b c e
  have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
  rw [h, ih]; rfl
theorem orF_bit (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
  (orF f vs a).testBit r = true := by
 induction vs with
 | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
 | cons v vs ih =>
  intro a h
  apply ih
  rw [tb_lor, Bool.or_eq_true]
  rcases h with h | ⟨u, hu, hb⟩
  ·exact Or.inl (Or.inl h)
  ·rcases List.mem_cons.mp hu with rfl | hu
   ·exact Or.inl (Or.inr hb)
   ·exact Or.inr ⟨u, hu, hb⟩

theorem dupF_bit {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
  e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
  ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
 induction L with
 | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
 | cons z L ih =>
  intro c e h
  obtain ⟨h1, h2, h3⟩ := ih _ _ h
  rw [tb_lor, tb_land, Bool.or_eq_false_iff] at h1
  rw [tb_lor, Bool.or_eq_true] at h2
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
theorem vUp1_ok {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
  (hon : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
   ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
  VOk q (vUp1 on v) t := by
 unfold vUp1
 cases hz : Nat.beq (Nat.land v.c on) 0
 ·show VOk q (vFix v (Nat.land v.c on)) t
  unfold vFix
  have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
   intro r hr
   rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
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
   rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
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
    rw [tb_land, hv.2.1 hk r hr hs, b r hr, hs]; rfl
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
  ·obtain ⟨r, hr⟩ := bne0 hm
   obtain ⟨a, b⟩ := um r hr
   refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
   ·intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
   ·intro hk r hr hs
    show (Nat.land v.c v.m).testBit r = true
    rw [tb_land, hv.2.2 hk r hr hs, b r hr, hs]; rfl
  ·exact hv
 ·exact hv
theorem vRound_sound {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
  (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
  (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
  (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
  (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
  (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
  vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
   fuel (L.map Prod.fst) A B C E = true := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro L A B C E hL hT hA hB hC hE
  have e : vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
   (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
   (vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
  rw [e, vAcc_eq]
  have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
   ·exact (he hk).elim
  have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
   intro r hr h1 h2
   obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
   obtain ⟨x, hx, rfl⟩ := hT t ht
   rcases (hL x hx).1 with he | ⟨_, he⟩
   ·exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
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
   exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
  have gu := fun r => dupF_bit (r := r) L 0 0
  generalize orF V.p (L.map Prod.fst) 0 = a at *
  generalize orF V.m (L.map Prod.fst) 0 = b at *
  generalize orF V.c (L.map Prod.fst) 0 = c1 at *
  generalize dupF (L.map Prod.fst) 0 0 = c2 at *
  unfold vR0 vR1 vR2
  have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
   intro r hr h1 h2
   rw [tb_ndf, tb_lor, ga r hr h1 h2]
   cases hb : B.testBit r
   ·cases hc : C.testBit r
    ·rfl
    ·rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
  have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
   intro r hr h1 h2
   rw [tb_ndf, tb_lor, gb r hr h1 h2]
   cases hb : A.testBit r
   ·cases hc : E.testBit r
    ·rfl
    ·rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
   ·rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
  generalize ndf a (Nat.lor B C) = p at *
  generalize ndf b (Nat.lor A E) = m at *
  have cov : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
   cases h : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
    obtain ⟨hN, hr⟩ := hr
    cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    ·rw [gm r hN h1 h2] at hr; simp at hr
    ·rw [gp r hN h1 h2] at hr; simp at hr
    ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rfl
  rw [cov]
  show vR3 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) _ _ A B C E a b _ _ _ = true
  have ffp : ∀ r, (ndf (kwFull n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
   intro r hr
   rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·rw [gm r hN h1 h2] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have ffn : ∀ r, (ndf (kwFull n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
   intro r hr
   rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
   obtain ⟨hN, hr⟩ := hr
   refine ⟨hN, ?_⟩
   cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
   ·exact ⟨rfl, rfl⟩
   ·rw [gp r hN h1 h2] at hr; simp at hr
   ·rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
  have fon : ∀ r, (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
   intro r hr
   rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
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
  generalize ndf (kwFull n d) (Nat.lor m c1) = fp at *
  generalize ndf (kwFull n d) (Nat.lor p c1) = fn at *
  generalize ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2) = on at *
  unfold vR3
  have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = true := by
   intro r hr
   rw [tb_lor, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hA r hr
   ·obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.1
    ·obtain ⟨hN', hcol⟩ := hC r' hx
     cases h1 : q.row (r' / d)
     ·rw [gb r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
     ·rfl
  have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
    r < n * d ∧ q.row (r / d) = false := by
   intro r hr
   rw [tb_lor, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hB r hr
   ·obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.1
    ·obtain ⟨hN', hcol⟩ := hE r' hx
     cases h1 : q.row (r' / d)
     ·rfl
     ·rw [ga r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
  have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = true := by
   intro r hr
   rw [tb_lor, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hC r hr
   ·obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffn r' hx).2.2
    ·obtain ⟨hN', hrow⟩ := hA r' hx
     cases h1 : q.col (r' % d)
     ·rw [ga r' hN' hrow h1] at hb; exact Bool.noConfusion hb
     ·rfl
  have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b)))).testBit r = true →
    r < n * d ∧ q.col (r % d) = false := by
   intro r hr
   rw [tb_lor, Bool.or_eq_true] at hr
   rcases hr with hr | hr
   ·exact hE r hr
   ·obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
    refine ⟨hN, ?_⟩
    rw [← er]
    rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
    rcases hx with hx | ⟨hx, hb⟩
    ·exact (ffp r' hx).2.2
    ·obtain ⟨hN', hrow⟩ := hB r' hx
     cases h1 : q.col (r' % d)
     ·rfl
     ·rw [gb r' hN' hrow h1] at hb; exact Bool.noConfusion hb
  generalize Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
  generalize Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
  generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a))) = C' at *
  generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b))) = E' at *
  unfold vR4
  have z1 : Nat.beq (Nat.land A' B') 0 = true := by
   cases h : Nat.beq (Nat.land A' B') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [tb_land, Bool.and_eq_true] at hr
    have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  have z2 : Nat.beq (Nat.land C' E') 0 = true := by
   cases h : Nat.beq (Nat.land C' E') 0
   ·obtain ⟨r, hr⟩ := bne0 h
    rw [tb_land, Bool.and_eq_true] at hr
    have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
   ·rfl
  rw [z1, z2]
  cases hon : Nat.beq on 0
  ·show vUpd on _ (L.map Prod.fst) [] = true
   rw [vUpd_eq, List.append_nil]
   have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map, List.map_map]; rfl
   rw [e2]
   apply ih
   ·intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply vUp1_ok (hL x hx)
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
def qdOf {ps ns T : List ℕ} (q : Q2Fact (kwPairs ps ns) T.toFinset) : QD (ps.length * ns.length) ns.length T where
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
  have hm : (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∈ kwPairs ps ns := by
   rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
   unfold kwPairs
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
theorem qProp_sound {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
  (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset)
  (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (kwPairs ps ns).length then
   (w.tt.testBit (kwPairs ps ns)[r].1 != w.tt.testBit (kwPairs ps ns)[r].2) else false)
  (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (kwPairs ps ns).length then
   (w.tt.testBit (kwPairs ps ns)[r].1 && !w.tt.testBit (kwPairs ps ns)[r].2) else false) :
  qProp fuel ns.length (Nat.xor (kwFull ps.length ns.length) (kwTop ps.length ns.length)) (kwTop ps.length ns.length)
   (Nat.sub (Nat.pow 2 ns.length) 1) (kwFull ps.length ns.length) (kwRowStarts ns.length ps.length) D ws = true := by
 have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (kwPairs ps ns).length,
   (kwPairs ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
  intro r hr
  have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
  have b : r % ns.length < ns.length := Nat.mod_lt _ hd
  have e := kwPairs_get a b
  have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
  refine ⟨by rw [kwPairs_length]; exact hr, ?_⟩
  rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
  congr 1; exact er.symm
 have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [tb_shr, h0 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
 have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
  intro w hw r hr
  rw [tb_shr, tb_xor, h0 w hw, h1 w hw] at hr
  by_contra hc
  rw [dite_eq_right (by rw [kwPairs_length]; exact hc), dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
 have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := hpair r hr
  rw [tb_shr, h0 w hw, dite_eq_left h, e]; rfl
 have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
  intro w hw r hr
  obtain ⟨h, e⟩ := hpair r hr
  rw [tb_shr, tb_xor, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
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
 unfold qProp
 rw [stP_eq, vAll_eq, qCovS_eq, List.append_nil]

 have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
   (Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D).testBit r = true →
   (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
    ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
  intro w hw r hN hs hU
  rw [tb_shr, tb_ndf, Bool.and_eq_true] at hU
  have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
   intro t ht hb
   obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
   by_contra hne
   have := qCover_double hu hw (fun e => hne (by rw [e])) (es u hu r hb hN) hs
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
 generalize Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D = U at *
 have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
  rw [List.map_reverse, List.map_map]; rfl
 rw [eL]
 apply vRound_sound hd (qdOf q)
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
     rw [tb_land, Bool.and_eq_true] at hr'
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
    rw [tb_lor, hp]; rfl
  ·intro hk r hr hs
   show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
   have hp := (em w hw r hr).trans hs
   have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
    cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
    ·obtain ⟨r', hr'⟩ := bne0 h
     rw [tb_land, Bool.and_eq_true] at hr'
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
    rw [tb_lor, hp, Bool.or_true]
 ·intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
 all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem kwGuardQ_of {M target k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
  (hf : ∀ v ∈ ws, WWF M (mkPairs M target (List.range 36)) lanes v)
  (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (mkPairs M target (List.range 36)) (ws.map W.tt).toFinset)) :
  kwGuardQ M target k ws = true := by
 unfold kwGuardQ
 simp only [stT_eq]
 cases hb : Nat.beq k (Nat.succ (lenW ws))
 ·rfl
 ·obtain ⟨q⟩ := h hb
  have e1 : kwForceR (kwNeg M target (List.range 36)).length
    (Nat.xor (kwFull (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) (kwTop (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length))
    (kwTop (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) (Nat.sub (Nat.pow 2 (kwNeg M target (List.range 36)).length) 1)
    (kwFull (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length)
    (preD (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) ws = true := by
   rw [kwForceR_eq]; exact kwForceM_of (qForce_shift q hf)
  rw [e1]
  cases hd : Nat.ble 1 (kwNeg M target (List.range 36)).length
  ·rfl
  replace hd := Nat.ble_eq.mp hd
  show qProp 4 _ _ _ _ _ _ _ ws = true
  have e0 : mkPairs0 M target (List.range 36) = kwPairs (kwPos M target (List.range 36)) (kwNeg M target (List.range 36)) := rfl
  have q' : Q2Fact (kwPairs (kwPos M target (List.range 36)) (kwNeg M target (List.range 36))) (ws.map W.tt).toFinset :=
   ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
  refine qProp_sound (ps := kwPos M target (List.range 36)) (ns := kwNeg M target (List.range 36)) hd 4 q' ?_ ?_
  ·intro w hw r
   have := WWF_testBit_s1 (WWF_shift (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← preD_eq] at this
   exact this
  ·intro w hw r
   have := WWF_testBit_s0 (WWF_shift (hf w hw)) r
   rw [Nat.testBit_shiftRight, ← preD_eq] at this
   exact this

def PQ (M t p q : ℕ) : Prop := M.testBit p = true ∧ t.testBit p = true ∧ M.testBit q = true ∧ t.testBit q = false

structure Own (M t : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (pol : ℕ → Bool) : Prop where
 mem : ∀ p q, PQ M t p q → f p q ∈ s ∧ QDir (pol (f p q)) (f p q) p q
 rect : ∀ p q p' q', PQ M t p q → PQ M t p' q' → f p q = f p' q' → f p q' = f p q
theorem own_sel {M a b z : ℕ} (hz : z ∈ bopM M a b) (e : Bool) :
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
theorem own_merge {M t a b z : ℕ} {r : Finset ℕ} {f' : ℕ → ℕ → ℕ} {pol' : ℕ → Bool}
  (na : a ∉ r) (nb : b ∉ r) (hab : a ≠ b) (hz : z ∈ bopM M a b) (old : Own M t (insert z r) f' pol') :
  ∃ f, Own M t (insert a (insert b r)) f (fun w => if w = a ∨ w = b then pol' z else pol' w) := by
 obtain ⟨D, hD, hc⟩ := own_sel hz (pol' z)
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
theorem own0 {M t : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : liveTrace (bopM M) (uopM M) t zs s)
  (hc : s.card = zs.length + 1) : ∃ f, Own M t s f (fun _ => true) := by
 induction zs generalizing s with
 | nil =>
  change s = {t} at h; subst h
  exact ⟨fun _ _ => t, fun p q hd => ⟨by simp, hd.2.1, hd.2.2.2⟩, fun _ _ _ _ _ _ _ => rfl⟩
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, hok, hout, hs, rfl⟩, ht⟩
  have hzr : z ∉ r := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
  have hc' := liveTrace_card ht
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
   obtain ⟨f, hf⟩ := own_merge na nb hab hz hf'
   rw [hset]
   exact ⟨f, by simpa using hf⟩
  ·have hset : s = insert a r := by rw [hs]; ext; simp
   have := Finset.card_insert_le a r
   rw [← hset] at this; omega
theorem own1 {M t p0 q0 : ℕ} (hd0 : PQ M t p0 q0) {zs : List ℕ} {s : Finset ℕ}
  (h : liveTrace (bopM M) (uopM M) t zs s) (hc : s.card = zs.length)
  (hm : ∀ w ∈ s, ¬ QDir true w p0 q0) : ∃ f pol, Own M t s f pol := by
 induction zs generalizing s with
 | nil => change s = {t} at h; subst h; simp at hc
 | cons z zs ih =>
  rcases h with ⟨s', ⟨A, r, hok, hout, hs, rfl⟩, ht⟩
  have hzr : z ∉ r := fun hx => hout (hs ▸ Finset.mem_union_right _ hx)
  have hc' := liveTrace_card ht
  have hi := Finset.card_insert_of_notMem hzr
  rw [hi] at hc'
  rw [List.length_cons] at hc
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  ·have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
   have hm' : ∀ w ∈ insert z r, ¬ QDir true w p0 q0 := by
    intro w hw hq
    rcases Finset.mem_insert.mp hw with rfl | hw
    ·rcases qDir_bop hz hq with h | h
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
     obtain ⟨f, hf⟩ := own_merge ha hb hab hz hf'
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
theorem cov_spec (g : W → ℕ) (k : List ℕ → ℕ → ℕ → Bool) : ∀ (ws : List W) (acc : List ℕ) (a b : ℕ), ∃ A B,
  covK g k ws acc a b = k ((ws.map g).reverse ++ acc) A B ∧
  (∀ r, A.testBit r = true ↔ a.testBit r = true ∨ ∃ w ∈ ws, (g w).testBit r = true) ∧
  (∀ r, B.testBit r = false → b.testBit r = false ∧ (a.testBit r = true → ∀ w ∈ ws, (g w).testBit r = false) ∧
   ∀ w ∈ ws, ∀ w' ∈ ws, (g w).testBit r = true → (g w').testBit r = true → w = w')
 | [], acc, a, b => ⟨a, b, rfl, by simp, by simp⟩
 | w :: ws, acc, a, b => by
  obtain ⟨A, B, h1, h2, h3⟩ := cov_spec g k ws (g w :: acc) (Nat.lor a (g w)) (Nat.lor b (Nat.land a (g w)))
  refine ⟨A, B, ?_, ?_, ?_⟩
  ·have e : covK g k (w :: ws) acc a b = stT (g w) fun x => stT (Nat.lor b (Nat.land a x)) fun b' =>
    stT (Nat.lor a x) fun a' => covK g k ws (x :: acc) a' b' := rfl
   rw [e, stT_eq, stT_eq, stT_eq, h1]; simp
  ·intro r
   rw [h2, tb_lor, Bool.or_eq_true]
   simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  ·intro r hr
   obtain ⟨g1, g2, g3⟩ := h3 r hr
   rw [tb_lor, Bool.or_eq_false_iff, tb_land] at g1
   obtain ⟨g1, g4⟩ := g1
   have g5 : (g w).testBit r = true → ∀ w' ∈ ws, (g w').testBit r = false := fun h =>
    g2 (by rw [tb_lor, h, Bool.or_true])
   refine ⟨g1, fun ha => ?_, ?_⟩
   ·rw [ha, Bool.true_and] at g4
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    ·exact g4
    ·exact g2 (by rw [tb_lor, ha, Bool.true_or]) w' hw'
   ·intro u hu v hv h h'
    rcases List.mem_cons.mp hu with rfl | hu1 <;> rcases List.mem_cons.mp hv with rfl | hv1
    ·rfl
    ·exact absurd h' (by rw [g5 h v hv1]; exact Bool.false_ne_true)
    ·exact absurd h (by rw [g5 h' u hu1]; exact Bool.false_ne_true)
    ·exact g3 u hu1 v hv1 h h'
theorem hDis_sound {n d U : ℕ} (hd : 0 < d) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r) :
  ∀ (xs : List (ℕ × ℕ)) (acc : ℕ), (xs.map Prod.fst).Nodup →
   (∀ p ∈ xs, ∀ r, p.2.testBit r = true → U.testBit r = true → r < n * d ∧ F r = p.1) →
   (∀ p ∈ xs, ∀ r, acc.testBit r = true → F r ≠ p.1) →
   hDis d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) U (xs.map Prod.snd) acc = true
 | [], _, _, _, _ => rfl
 | p :: xs, acc, hn, h1, h2 => by
  rw [List.map_cons, List.nodup_cons] at hn
  have e : ∀ L H cm RS, hDis d L H cm RS U ((p :: xs).map Prod.snd) acc = stT (Nat.land p.2 U) fun f =>
   Bool.rec (motive := fun _ => Bool)
    (stT (Nat.land (rowS d L H cm f) (colS d cm RS f)) fun h =>
     Bool.rec (motive := fun _ => Bool) false (stT (Nat.lor acc h) (hDis d L H cm RS U (xs.map Prod.snd))) (Nat.beq (Nat.land acc h) 0))
    (hDis d L H cm RS U (xs.map Prod.snd) acc) (Nat.beq f 0) := fun _ _ _ _ => rfl
  rw [e, stT_eq]
  cases hf : Nat.beq (Nat.land p.2 U) 0
  ·show stT _ _ = true
   rw [stT_eq]
   have hh : ∀ r, (Nat.land (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.land p.2 U))).testBit r = true → F r = p.1 := by
    intro r h
    rw [tb_land, Bool.and_eq_true] at h
    obtain ⟨_, r1, e1, b1⟩ := rowS_bit hd h.1
    obtain ⟨_, r2, e2, b2⟩ := colS_bit hd h.2
    rw [tb_land, Bool.and_eq_true] at b1 b2
    obtain ⟨l1, f1⟩ := h1 p List.mem_cons_self r1 b1.1 b1.2
    obtain ⟨l2, f2⟩ := h1 p List.mem_cons_self r2 b2.1 b2.2
    have := hr r1 r2 l1 l2 (f1.trans f2.symm)
    rw [e1, e2, Nat.mul_comm, Nat.div_add_mod] at this
    exact this.trans f1
   have hz : Nat.beq (Nat.land acc (Nat.land (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.land p.2 U))
     (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.land p.2 U)))) 0 = true := by
    by_contra hc
    obtain ⟨r, hr'⟩ := bne0 (Bool.eq_false_iff.mpr hc)
    rw [tb_land, Bool.and_eq_true] at hr'
    exact h2 p List.mem_cons_self r hr'.1 (hh r hr'.2)
   rw [hz]
   show stT _ _ = true
   rw [stT_eq]
   refine hDis_sound hd F hr xs _ hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
   intro q hq r h
   rw [tb_lor, Bool.or_eq_true] at h
   rcases h with h | h
   ·exact h2 q (List.mem_cons_of_mem _ hq) r h
   ·intro he
    exact hn.1 (List.mem_map.mpr ⟨q, hq, by rw [← he, hh r h]⟩)
  ·exact hDis_sound hd F hr xs acc hn.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
theorem rEnd_sound {n d : ℕ} (hd : 0 < d) {ws : List W} {g : W → ℕ} (hnd : (ws.map W.tt).Nodup) (F : ℕ → ℕ)
  (hr : ∀ r r', r < n * d → r' < n * d → F r = F r' → F (r / d * d + r' % d) = F r)
  (hB : ∀ w ∈ ws, ∀ r, (g w).testBit r = true → r < n * d)
  (hO : ∀ r < n * d, ∃ w ∈ ws, w.tt = F r ∧ (g w).testBit r = true) :
  covK g (rEnd d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)) ws [] 0 0 = true := by
 obtain ⟨A, B, h1, h2, h3⟩ := cov_spec g (rEnd d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1)
  (kwFull n d) (kwRowStarts d n)) ws [] 0 0
 rw [h1, List.append_nil]
 unfold rEnd
 have hA : Nat.beq A (kwFull n d) = true := by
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
 rw [stT_eq]
 have e : (ws.map g).reverse = ((ws.map fun w => (w.tt, g w)).reverse).map Prod.snd := by simp [List.map_reverse, Function.comp_def]
 rw [e]
 apply hDis_sound hd F hr
 ·rw [List.map_reverse, List.nodup_reverse]; simpa [Function.comp_def] using hnd
 ·intro p hp r h hU
  rw [List.mem_reverse, List.mem_map] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  have hl := hB w hw r h
  rw [tb_ndf, Bool.and_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨w0, hw0, e0, b0⟩ := hO r hl
  have := (h3 r hU.2).2.2 w hw w0 hw0 h b0
  exact ⟨hl, by rw [← e0, this]⟩
 ·intro p _ r h; simp at h
theorem covK2 {D U : ℕ} (w : W) (r : ℕ) : (gCol D U w).testBit r =
    (((gPos D w).testBit r && !((Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) != 0)) ||
     ((Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r && !((Nat.land (gPos D w) U) != 0))) := by
  have b0 : ∀ x : ℕ, (x != 0) = !Nat.beq x 0 := fun x => by cases x <;> rfl
  unfold gCol vCol gPos
  rw [b0, b0, Bool.not_not, Bool.not_not]
  cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 <;>
    cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 <;> simp [tb_lor]
theorem rr_of {M t k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W} {zs : List ℕ} (hnd : (ws.map W.tt).Nodup)
  (hf : ∀ v ∈ ws, WWF M (mkPairs M t (List.range 36)) lanes v)
  (hp : ∀ pq ∈ mkPairs M t (List.range 36), PQ M t pq.1 pq.2)
  (h : liveTrace (bopM M) (uopM M) t zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k)
  (hQ : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (mkPairs M t (List.range 36)) (ws.map W.tt).toFinset)) :
  kwGuardX (2 ^ (mkPairs M t (List.range 36)).length - 1) M t k ws = true := by
 have hcard : (ws.map W.tt).toFinset.card = ws.length := by
  rw [List.toFinset_card_of_nodup hnd, List.length_map]
 have hc := liveTrace_card h
 rw [hcard] at hc
 have e0 : mkPairs0 M t (List.range 36) = kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36)) := rfl
 have b1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (preD (kwPos M t (List.range 36)).length (kwNeg M t (List.range 36)).length + r) =
   if h : r < (kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36))).length then
   (w.tt.testBit (kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36)))[r].1 !=
    w.tt.testBit (kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := WWF_testBit_s1 (WWF_shift (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← preD_eq] at this
  exact this
 have b0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (preD (kwPos M t (List.range 36)).length (kwNeg M t (List.range 36)).length + r) =
   if h : r < (kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36))).length then
   (w.tt.testBit (kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36)))[r].1 &&
    !w.tt.testBit (kwPairs (kwPos M t (List.range 36)) (kwNeg M t (List.range 36)))[r].2) else false := by
  intro w hw r
  have := WWF_testBit_s0 (WWF_shift (hf w hw)) r
  rw [Nat.testBit_shiftRight, ← preD_eq] at this
  exact this
 have pq : ∀ p ∈ kwPos M t (List.range 36), ∀ q ∈ kwNeg M t (List.range 36), PQ M t p q := by
  intro p hp q hq
  simp only [kwPos, kwNeg, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp hq
  exact ⟨hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩
 generalize hD : preD (kwPos M t (List.range 36)).length (kwNeg M t (List.range 36)).length = D at b1 b0

 have key : 0 < (kwNeg M t (List.range 36)).length → ∀ f pol, Own M t (ws.map W.tt).toFinset f pol →
   ((∀ w, pol w = true) → rrG r0Test M t ws = true) ∧ rrG r1Test M t ws = true := by
  intro hd f pol ho
  have hb : Nat.ble 1 (kwNeg M t (List.range 36)).length = true := Nat.ble_eq.mpr hd
  unfold rrG r0Test r1Test
  simp only [stT_eq]
  rw [hb, hD]
  generalize hps : kwPos M t (List.range 36) = ps at b1 b0 pq hd
  generalize hns : kwNeg M t (List.range 36) = ns at b1 b0 pq hd
  have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (kwPairs ps ns).length,
    (kwPairs ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∧
    PQ M t (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
   intro r hr
   have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
   have b : r % ns.length < ns.length := Nat.mod_lt _ hd
   have e := kwPairs_get a b
   have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
   rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
   exact ⟨by rw [kwPairs_length]; exact hr, by congr 1; exact er.symm, pq _ (List.getElem_mem a) _ (List.getElem_mem b)⟩
  have lt0 : ∀ w ∈ ws, ∀ r, (gPos D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gPos, tb_shr, b0 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have lt1 : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → r < ps.length * ns.length := by
   intro w hw r hr
   rw [gAll, tb_shr, b1 w hw] at hr
   by_contra hc
   rw [dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have e0 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gPos D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := hpair r hr
   rw [gPos, tb_shr, b0 w hw, dite_eq_left h, e]
  have e1 : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (gAll D w).testBit r =
    (w.tt.testBit (ps.getD (r / ns.length) 0) != w.tt.testBit (ns.getD (r % ns.length) 0)) := by
   intro w hw r hr
   obtain ⟨h, e, _⟩ := hpair r hr
   rw [gAll, tb_shr, b1 w hw, dite_eq_left h, e]
  have em : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = ((gAll D w).testBit r ^^ (gPos D w).testBit r) := by
   intro w _ r; rw [tb_shr, tb_xor, gAll, gPos, tb_shr, tb_shr]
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
   refine rEnd_sound hd hnd (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) hrect lt0 ?_
   intro r hr
   obtain ⟨w, hw, e, q⟩ := own r hr
   refine ⟨w, hw, e, ?_⟩
   rw [hpol] at q
   rw [e0 w hw r hr, q.1, q.2]; rfl
  ·obtain ⟨A, B, c1, c2, c3⟩ := cov_spec (gAll D) (fun _ a b => stT (ndf a b) fun U => covK (gCol D U)
    (rEnd ns.length (Nat.xor (kwFull ps.length ns.length) (kwTop ps.length ns.length)) (kwTop ps.length ns.length)
     (Nat.sub (Nat.pow 2 ns.length) 1) (kwFull ps.length ns.length) (kwRowStarts ns.length ps.length)) ws [] 0 0) ws [] 0 0
   show covK (gAll D) _ ws [] 0 0 = true
   simp only [stT_eq] at c1 ⊢
   rw [c1]
   have un : ∀ w ∈ ws, ∀ r, (gAll D w).testBit r = true → (ndf A B).testBit r = true →
     r < ps.length * ns.length ∧ QDir (pol w.tt) w.tt (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0) := by
    intro w hw r h hU
    have hl := lt1 w hw r h
    rw [tb_ndf, Bool.and_eq_true, Bool.not_eq_true'] at hU
    obtain ⟨w0, hw0, _, q⟩ := own r hl
    have b : (gAll D w0).testBit r = true := by
     rw [e1 w0 hw0 r hl, q.1, q.2]; cases pol w0.tt <;> rfl
    rw [(c3 r hU.2).2.2 w hw w0 hw0 h b]
    exact ⟨hl, q⟩
   refine rEnd_sound hd hnd (fun r => f (ps.getD (r / ns.length) 0) (ns.getD (r % ns.length) 0)) hrect ?_ ?_
   ·intro w hw r h
    rw [covK2, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    ·exact lt0 w hw r h.1
    ·rw [em w hw] at h
     cases h1 : (gAll D w).testBit r
     ·rw [h1, Bool.false_xor] at h; exact lt0 w hw r h.1
     ·exact lt1 w hw r h1
   ·intro r hr
    obtain ⟨w, hw, e, q⟩ := own r hr
    refine ⟨w, hw, e, ?_⟩
    have nz : ∀ x : ℕ, (x != 0) = true → ∃ r, x.testBit r = true := fun x hx =>
     Nat.exists_testBit_of_ne_zero (by simpa using hx)
    rw [covK2]
    cases hq : pol w.tt
    ·rw [hq] at q
     have z : (Nat.land (gPos D w) (ndf A B) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨r1, h1⟩ := nz _ hc
      rw [tb_land, Bool.and_eq_true] at h1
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
      rw [tb_land, Bool.and_eq_true, em w hw] at h1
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
 have nd : ∀ T, (0 < (kwNeg M t (List.range 36)).length → rrG T M t ws = true) → rrG T M t ws = true := by
  intro T h
  by_cases hd : 0 < (kwNeg M t (List.range 36)).length
  ·exact h hd
  ·have hb : Nat.ble 1 (kwNeg M t (List.range 36)).length = false := by
    rw [Bool.eq_false_iff]; intro hh; exact hd (Nat.ble_eq.mp hh)
   unfold rrG; simp only [stT_eq]; rw [hb]
 unfold kwGuardX
 rw [stT_eq]
 cases h0 : Nat.beq (Nat.succ k) (lenW ws)
 ·cases h1 : Nat.beq k (lenW ws)
  ·exact kwGuardQ_of hf hQ
  ·cases h2 : Nat.beq (ncuts false ws) (2 ^ (mkPairs M t (List.range 36)).length - 1)
   ·apply nd; intro hd
    rw [lenW_eq, Nat.beq_eq] at h1

    have ex : ∃ pq ∈ mkPairs M t (List.range 36), ∀ w ∈ ws, ¬ QDir true w.tt pq.1 pq.2 := by
     by_contra hc
     push_neg at hc
     have : ncuts false ws = 2 ^ (mkPairs M t (List.range 36)).length - 1 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [testBit_ncuts, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      ·rintro ⟨w, hw, h⟩
       have h' : w.s0.testBit r = true := h
       rw [WWF_testBit_s0 (hf w hw)] at h'
       by_contra hr
       rw [dite_eq_right hr] at h'; exact Bool.noConfusion h'
      ·intro hr
       obtain ⟨w, hw, q⟩ := hc _ (List.getElem_mem hr)
       refine ⟨w, hw, ?_⟩
       show w.s0.testBit r = true
       rw [WWF_testBit_s0 (hf w hw), dite_eq_left hr, q.1, q.2]; rfl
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
 ·rw [lenW_eq, Nat.beq_eq] at h0
  apply nd; intro hd
  obtain ⟨f, ho⟩ := own0 h (by rw [hcard]; omega)
  exact (key hd f _ ho).1 (fun _ => rfl)
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  (ht0 : target ≠ 0) (ht1 : target ≠ M)
  (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
            M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
  (hpLayout : pairs = mkPairs M target (List.range 36))
  (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
   (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
   LaneInv avM_fn lanes k pz ws →
   livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
   zs.length ≤ k →
   noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
 intro k; induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
  simp [noptF, isGoalW_eq, hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   exact reach1W_complete hnd (livePor_to_trace hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    change (kwGuardH (2 ^ pairs.length - 1) M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
     (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
    rw [Bool.and_eq_true]
    constructor
    ·have hcard : (ws.map W.tt).toFinset.card = ws.length := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
     subst hpLayout
     refine rr_of hnd hwf hp (livePor_to_trace hpor) hle fun hq => ?_
     rw [lenW_eq, Nat.beq_eq] at hq
     exact q2_of_trace hp (livePor_to_trace hpor) (by omega)
    ·have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
      (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
     rw [hst, Bool.or_eq_true]
     by_cases hg : ws.map W.tt = [target]
     ·left; simp [isGoalW_eq, hg]
     ·right; rw [List.any_eq_true]
      obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => 0
 | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
 induction lanes with
 | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
 | cons p rest ih =>
  unfold packFlatA
  have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [laneVal_zero]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
      (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
    rw [hm]; refine ⟨hbit, fun he => ?_⟩
    simpa [Nat.beq_eq, land_eq] using he
   | succ l =>
    rw [laneVal_succ]
    have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
      packFlatA tt rest := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
  bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
 induction lanes with
 | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
 | cons p rest ih =>
  unfold packFlatB
  have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  refine ⟨?_, fun l hl => ?_⟩
  ·simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
  ·cases l with
   | zero =>
    rw [laneVal_zero]; simp only [List.getD_cons_zero]
    have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
      (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
    rw [hm]; refine ⟨hbit, fun he => ?_⟩
    simpa [Nat.beq_eq, land_eq] using he
   | succ l =>
    rw [laneVal_succ]
    have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
      packFlatB tt rest := by omega
    rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
  {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
  sumC ws < 64 ^ lanes.length ∧
  ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
 | cons w rest ih =>
  have hwf_w := hwf w (by simp)
  have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
  have hc_bl := WWF_c_bitLane hwf_w
  have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
   have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
   simp only [List.length_cons] at hlen; omega)
  refine ⟨hadd.1, fun l hl => ?_⟩
  change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
   laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
  rw [hadd.2 l hl, (hl_r l hl).1]
  have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
  exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 390665163
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
 rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
 Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
 Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOf pairs w
 let hi := hiOf pairs w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := packFlatA w lanes
 let b := packFlatB w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
 | [], acc => acc.reverse
 | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
  (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
 unfold checkW at h
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
 refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
 ·rw [ha]; exact packFlatA_bitLane w.tt lanes
 ·rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
 w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
  (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
  (beh W i).testBit r = (W.getD r []).getD i false := by
 rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
 exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
 simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
  (step w g).getD i false = w.getD i false := by
 simp only [step, List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 ·rw [List.getElem?_append_left h]
 ·rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
  (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
 simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
  (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
 by_cases h : r < W.length
 ·simp [h]
 ·simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
  (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [beh_testBit, beh_testBit, mapstep_row]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
 ·simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
  (hi : L ≤ i) : beh W i = 0 := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [beh_testBit, Nat.zero_testBit]
 by_cases h : r < W.length
 ·exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
 ·rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
  (beh W i).testBit r = false := by
 rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_land, testBit_CELL]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_lor, testBit_CELL]
 by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
 g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (g : Gate) (z : ℕ)
  (hz : ∀ r, (r < NM → z.testBit r =
    g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
   (NM ≤ r → z.testBit r = false)) :
  beh (W.map (fun w => step w g)) L = z := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [beh_testBit, mapstep_row]
 by_cases h : r < W.length
 ·simp only [h, ↓reduceIte]
  have := getD_step_eq (w := W.getD r []) (g := g)
  rw [hl _ (row_of_lt h)] at this
  rw [this, (hz r).1 (hN ▸ h)]
 ·simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
  (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
  (g : Gate) (hg : okGateN g) :
  ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
    (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
   beh (W.map (fun w => step w g)) L = z := by
 obtain ⟨op, inputs⟩ := g
 obtain ⟨hop, hlen⟩ := hg
 simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi := beh_ltNM hN
 have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
 have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
 match inputs, hlen with
 | [], _ =>
  rcases hop with rfl | rfl | rfl
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  ·refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
  ·refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
   intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
 | [i], _ =>
  rcases hop with rfl | rfl | rfl
  ·refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
  ·refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
   intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
   ·rcases hinv i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases hz0 : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl hz0)
     ·by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl hz1))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
 | [i, j], _ =>
  rcases hop with rfl | rfl | rfl
  ·refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
   ·by_cases hz0 : beh W i &&& beh W j = 0
    ·exact Or.inl (Or.inl hz0)
    ·by_cases hz1 : beh W i &&& beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl hz1))
     ·rcases hinv i with hi0 | hi1 | him
      ·simp [hi0] at hz0
      ·left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
      ·rcases hinv j with hj0 | hj1 | hjm
       ·simp [hj0] at hz0
       ·left; rw [hj1, land_CELL (hi i)]; exact hinv i
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.and_self]; exact hinv j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
  ·refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
   ·by_cases hz0 : beh W i ||| beh W j = 0
    ·exact Or.inl (Or.inl hz0)
    ·by_cases hz1 : beh W i ||| beh W j = CELL_FULL
     ·exact Or.inl (Or.inr (Or.inl hz1))
     ·rcases hinv i with hi0 | hi1 | him
      ·left; rw [hi0, Nat.zero_or]; exact hinv j
      ·rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
      ·rcases hinv j with hj0 | hj1 | hjm
       ·left; rw [hj0, Nat.or_zero]; exact hinv i
       ·rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
       ·by_cases he : beh W i = beh W j
        ·left; rw [he, Nat.or_self]; exact hinv j
        ·exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
  ·refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
   ·rcases hinv i with h0 | h1 | hmem
    ·left; right; left; simp [h0]
    ·left; left; simp [h1]
    ·by_cases hz0 : CELL_FULL ^^^ beh W i = 0
     ·exact Or.inl (Or.inl hz0)
     ·by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
      ·exact Or.inl (Or.inr (Or.inl hz1))
      ·exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
   ·intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
     fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
 | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
 gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
  ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
 induction gs with
 | nil => intro W; simp [stepAll]
 | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM {t : ℕ} (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
  (ht0 : t ≠ 0) (ht1 : t ≠ CELL_FULL) :
  ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
   (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = t →
   build (bopM CELL_FULL) (uopM CELL_FULL) t gs.length av := by
 induction gs with
 | nil =>
  intro L W av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  ·exact absurd h0 ht0
  ·exact absurd h1 ht1
  ·exact hmem
 | cons g gs ih =>
  intro L W av hl hN hinv o ho
  obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
  have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
   intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
  have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
  ·have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [hbz]; exact hin
    ·rw [beh_old hl g hi]; exact hinv i
   exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
  ·have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [beh_old hl g hi]
     rcases hinv i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
    ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
  ·have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
    intro i; by_cases hi : i = L
    ·subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
    ·rw [beh_old hl g hi]
     rcases hinv i with h0 | h1 | hm
     ·exact Or.inl h0
     ·exact Or.inr (Or.inl h1)
     ·exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
   exact Or.inr (Or.inr ⟨a, ha, z, hz,
    ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
def swapGateWord (i j w : Nat) : Nat :=
 if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
  (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
 by_cases eqij : i = j
 ·subst j
  simp [swapGateWord]
 by_cases ki : k = i
 ·subst k
  simp only [Equiv.swap_apply_left]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [swapGateWord, if_pos h] using h
  ·simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.true_or]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 by_cases kj : k = j
 ·subst k
  simp only [Equiv.swap_apply_right]
  by_cases h : w.testBit i = w.testBit j
  ·simpa only [swapGateWord, if_pos h] using h.symm
  ·simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
    Nat.testBit_two_pow_self, Bool.or_true]
   cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
 ·rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  unfold swapGateWord
  split
  ·rfl
  ·simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
    Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
 | [], w => w
 | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
 | [] => Equiv.refl _
 | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
  (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
 induction xs generalizing k with
 | nil => rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
 simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
  permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
  permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
  permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [permGateWord_bit]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
  build (bopM m) (uopM m) g k s →
  build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
   (permGateWord xs g) k (s.image (permGateWord xs)) := by
 let f := permGateWord xs
 have fi : Function.Injective f := permGateWord_inj xs
 have z0 : f 0 = 0 := permGateWord_zero xs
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
    ·exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
    ·rcases Finset.mem_singleton.mp h with rfl
     exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
   ·simpa only [Finset.image_insert] using ih _ next
  ·obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
   refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
    ⟨?_,proper pr⟩, ?_⟩)
   ·rcases Finset.mem_singleton.mp member with rfl
    exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
   ·simpa only [Finset.image_insert] using ih _ next
variable {TT : ℕ}
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (TT M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
 ¬ build (bopM M) (uopM M) (TT &&& M) k (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
 | [], _ => []
 | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am : ℕ) : List ℕ := maskList INP_ALL am
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
 intro x hx
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
 exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
  (h' : SubRefuteFrom TT M A' k) : SubRefuteFrom TT M A k :=
 fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
  (h' : SubRefuteFrom TT M A' k) : SubRefuteFrom TT M A k :=
 subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
def RootFree (TT M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
 ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
  ¬ livePor (bopM M) (uopM M) (TT &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree TT M A K []) :
  SubRefuteFrom TT M A K := by
 intro hb
 obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
 exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
  (hA : A.all (fun a => a == w || A'.contains a) = true)
  (h1 : RootFree TT M A' K req) (h2 : RootFree TT M A K (w :: req)) : RootFree TT M A K req := by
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
def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
 req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let pairs := mkPairs M target (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (TT M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) : Bool :=
 let pairs := mkPairs M target (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq target (Nat.land TT M) && !Nat.beq target 0 && !Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2 ^ pairs.length - 1) &&
 Nat.beq guard (packedGuard lanes.length) &&
 Nat.beq binit (packedBInit K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land TT p.1) 0 && !Nat.beq (Nat.land TT p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
 decide (inpw.map W.tt).Nodup &&
 inpw.all (checkW M pairs lanes) &&
 A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
 inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
  {A req : List ℕ}
  (hchk : checkNodeA TT M target ngoal m60 guard binit K lanes inpw A = true)
  (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1))
  (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
  RootFree TT M A K req := by
 unfold checkNodeA at hchk
 simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
  hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
 have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
 have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
 let pairs := mkPairs M target (List.range NM)
 have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
   M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
 have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
   1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
  have htp_eq : target &&& p.1 = TT &&& p.1 := by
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
  checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
 have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
 have htr' := livePor_to_trace hpor'
 have hcard_l : l.length ≤ K + 1 := by
  have := liveTrace_card htr'
  rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
 have hbi := packedBInit_props K lanes (by omega)
  (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
 have hsc := sumC_props hwf_l (by omega)
 have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
  have hmem : lanes.getD idx (0, 0) ∈ lanes := by
   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
  have := hL_bnd _ hmem
  rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
 have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
  exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne : l.isEmpty = false := by
  cases hl : l
  ·exfalso
   have h1 := ncuts1_of_live hpairs hwf_l htr'
   rw [hl, ncuts_nil] at h1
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
       rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
       rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
      rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
    obtain ⟨p, hp1, hp2, hp3⟩ := hpos
    obtain ⟨q, hq1, hq2, hq3⟩ := hneg
    have hmem : (p, q) ∈ pairs := by
     simp only [pairs, mkPairs, List.mem_append]
     right
     simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true']
     exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
    exact List.length_pos_of_mem hmem
   have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
   omega
  ·rfl
 have hok : okRoot m60 guard binit K l = true := by
  unfold okRoot
  simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
  refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
  ·rw [hm60]
   cases hlen : Nat.beq l.length (K + 1)
   ·simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
   ·simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  ·split_ifs with h
   ·rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
   ·rfl
 have hreq_l : reqIn M req l = true := by
  simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
  intro r hr
  have hrS := hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
 have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
  (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal, ← hm60, ← hguard] at h1
 have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
 change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
 cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
  (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem swF_eq (i j w : ℕ) : swF i j w = swapGateWord i j w := by
 have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
  intro a
  change 1 &&& (w >>> a) = _
  rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
 unfold swF swapGateWord
 rw [key i, key j]
 cases w.testBit i <;> cases w.testBit j <;> rfl
theorem pgF_eq (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = permGateWord xs w := by
 induction xs with
 | nil => rfl
 | cons p xs ih =>
  obtain ⟨i, j⟩ := p
  change swF i j (pgF xs w) = swapGateWord i j (permGateWord xs w)
  rw [swF_eq, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
 !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
 Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
abbrev VT (M T : ℕ) (A : List ℕ) (k : ℕ) : Prop := ¬ build (bopM M) (uopM M) T k (avMA M A)
def tbCT (xs : List (ℕ × ℕ)) (M M' T T' : ℕ) (A B : List ℕ) : Bool :=
 Nat.beq (pgF xs M) M' && Nat.beq (pgF xs T) T' &&
  A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem transportT (xs : List (ℕ × ℕ)) {M M' T T' k : ℕ} {A A' : List ℕ}
  (hc : tbCT xs M M' T T' A A' = true) (h : VT M' T' A' k) : VT M T A k := by
 intro hb
 simp only [tbCT, Bool.and_eq_true, Nat.beq_eq, pgF_eq, List.all_eq_true] at hc
 obtain ⟨⟨hM, hT⟩, hA⟩ := hc
 have hb' := permGateWord_build xs M T k (avMA M A) hb
 rw [hM, hT] at hb'
 refine h (build_subset hb' ?_)
 intro y hy
 obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
 simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
 obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
 have hw := hA a ha
 have e0 : Nat.beq (Nat.land a M) 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
 have e1 : Nat.beq (Nat.land a M) M = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
 rw [tbW, e0, e1, Bool.false_or, Bool.false_or, pgF_eq] at hw
 simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
 obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
 refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
 ·intro h'
  have : Nat.beq (permGateWord xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
  rw [p0] at this; exact Bool.noConfusion this
 ·intro h'
  have : Nat.beq (permGateWord xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
  rw [p1] at this; exact Bool.noConfusion this
def checkNodeS (TT M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
 let pairs := mkPairs M target (List.range NM)
 Nat.beq (Nat.land M CELL_FULL) M &&
 Nat.beq target (Nat.land TT M) && !Nat.beq target 0 && !Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2 ^ pairs.length - 1) &&
 Nat.beq guard (packedGuard lanes.length) &&
 Nat.beq binit (packedBInit K lanes) &&
 Nat.ble K 14 &&
 lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land TT p.1) 0 && !Nat.beq (Nat.land TT p.1) p.1 &&
  Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
  (A : List ℕ) :
  checkNodeA TT M target ngoal m60 guard binit K lanes inpw A =
   (checkNodeS TT M target ngoal m60 guard binit K lanes &&
   decide (inpw.map W.tt).Nodup &&
   inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
   A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
   inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
 intro xs
 induction xs with
 | nil => intro acc y; simp [dedupNat]
 | cons x xs ih =>
  intro acc y
  by_cases hc : acc.contains x = true
  ·have hx : x ∈ acc := List.contains_iff_mem.mp hc
   rw [dedupNat, if_pos hc, ih, List.mem_cons]
   constructor
   ·rintro (h | h)
    ·exact Or.inl (Or.inr h)
    ·exact Or.inr h
   ·rintro ((rfl | h) | h)
    ·exact Or.inr hx
    ·exact Or.inl h
    ·exact Or.inr h
  ·rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
   tauto
theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
 intro xs
 induction xs with
 | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc : acc.contains x = true
  ·rw [dedupNat, if_pos hc]; exact ih acc h
  ·rw [dedupNat, if_neg hc]
   exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
  ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
 intro L
 induction L with
 | nil => rfl
 | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  (mkInpwA M target lanes A).map W.tt =
   dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
 map_tt_mkW _ _ _
theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
  (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
  checkW M pairs lanes (mkW pairs lanes y) = true := by
 have e : checkW M pairs lanes (mkW pairs lanes y) =
   (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
   Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
   Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
   Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
    (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
   Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
   Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
    (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
 rw [e, hy, h0, h1]
 simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
  (hw : w ∈ mkInpwA M target lanes A) :
  ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
   Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
 simp only [mkInpwA, List.mem_map] at hw
 obtain ⟨y, hy, rfl⟩ := hw
 have h := (dedupNat_mem _ [] y).mp hy
 simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
 exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
  (h : checkNodeS TT M target ngoal m60 guard binit K lanes = true) :
  checkNodeA TT M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
 rw [checkNodeA_eqS, h, Bool.true_and]
 simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
 refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
 ·rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
 ·intro w hw
  obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
  exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
 ·intro x hx
  show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
   ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
  rw [mkInpwA_tt]
  cases h0 : Nat.beq (Nat.land x M) 0
  ·cases h1 : Nat.beq (Nat.land x M) M
   ·simp only [Bool.false_or]
    apply List.contains_iff_mem.mpr
    apply (dedupNat_mem _ _ _).mpr
    left
    simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
   ·simp
  ·simp
 ·intro w hw
  obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (hchk : checkNodeS TT M target ngoal m60 guard binit K lanes = true)
  (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1))
  (hRoots : (((mkInpwA M target lanes A).sublists.filter
   (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
  RootFree TT M A K req :=
 prove_rootFree (checkNodeA_mk hchk) hL hRoots
lemma tbNat (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
 show (w.testBit i).toNat = (w >>> i) &&& 1
 rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
 rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def loOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) pairs
def hiOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) pairs
theorem loOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : loOfS pairs w = loOf pairs w := by
 unfold loOf
 induction pairs with
 | nil => rfl
 | cons pq t ih =>
  have e : loOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (loOfS t w)) := rfl
  rw [e, ih, ← tbNat]; rfl
theorem hiOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : hiOfS pairs w = hiOf pairs w := by
 unfold hiOf
 induction pairs with
 | nil => rfl
 | cons pq t ih =>
  have e : hiOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (hiOfS t w)) := rfl
  rw [e, ih, ← tbNat]; rfl
def mkWS (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
 let lo := loOfS pairs w
 let hi := hiOfS pairs w
 let s1 := Nat.xor lo hi
 let s0 := Nat.land lo s1
 let a := packFlatA w lanes
 let b := packFlatB w lanes
 ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem mkWS_eq (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS pairs lanes = mkW pairs lanes := by
 funext w; unfold mkWS mkW; simp only [loOfS_eq, hiOfS_eq]
def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
 let pairs := mkPairs M target (List.range NM)
 let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
 (dedupNat raw []).map (mkWS pairs lanes)
theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
  mkInpwF M target lanes A = mkInpwA M target lanes A := by
 unfold mkInpwF mkInpwA; simp only [mkWS_eq]
theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
  {A req : List ℕ}
  (hchk : checkNodeS TT M target ngoal m60 guard binit K lanes = true)
  (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1))
  (hRoots : (((mkInpwF M target lanes A).sublists.filter
   (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
  RootFree TT M A K req :=
 prove_rootFreeS hchk hL (by rw [← mkInpwF_eq]; exact hRoots)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
  ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom TT M A K) :
  RootFree TT M A K req := by
 intro zs S hle hS _ hpor
 exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)
abbrev XT (TT m a k : ℕ) := SubRefuteFrom TT m (inpA a) k
abbrev ET (TT m a k : ℕ) (q : List ℕ) := RootFree TT m (inpA a) k q
abbrev DT (TT a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, XT TT p.1 a (p.2 - 1)
def rq (m60 : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
 List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
  (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60))
  (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem rq_nil (m60 : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq m60 [] acc X out =
  Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60) := rfl
theorem rq_cons (m60 : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq m60 (w :: rem) acc X out =
  rq m60 rem acc X (rq m60 rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
 have h : rq m60 (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
  (fun Y => rq m60 rem acc X (rq m60 rem (w :: acc) Y out)) := rfl
 rw [h, stT_eq]
theorem rq_out (m60 : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
  l ∈ out → l ∈ rq m60 rem acc X out
 | [], acc, X, out, h => by
  rw [rq_nil]
  cases Nat.beq (Nat.land X m60) m60
  ·exact h
  ·exact List.mem_cons_of_mem _ h
 | w :: rem, acc, X, out, h => by
  rw [rq_cons]
  exact rq_out m60 l rem _ _ _ (rq_out m60 l rem _ _ _ h)
theorem rq_mem (m60 : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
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
  rw [rq_nil, Nat.beq_eq.mpr e]
  exact List.mem_cons_self
 | cons a _ ih =>
  intro acc X out cov
  rw [rq_cons]
  exact ih acc X _ cov
 | cons_cons a _ ih =>
  intro acc X out cov
  rw [rq_cons, List.reverse_cons, List.append_assoc]
  refine rq_out m60 _ _ _ _ _ (ih (a :: acc) _ out ?_)
  intro b hb
  have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
   Nat.testBit_lor X (a.s0 ||| a.s1) b
  rw [e1]
  rcases cov b hb with h | ⟨w, hw, h⟩
  ·left; rw [h]; rfl
  ·rcases List.mem_cons.mp hw with rfl | hw
   ·left; rw [h, Bool.or_true]
   ·exact Or.inr ⟨w, hw, h⟩
theorem ncuts_bit (d : Bool) (b : ℕ) : ∀ l : List W, (ncuts d l).testBit b = true →
  ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
 | [], h => by
  have e : ncuts d [] = 0 := rfl
  rw [e, Nat.zero_testBit] at h
  exact Bool.noConfusion h
 | w :: l, h => by
  have e : ncuts d (w :: l) = wsep d w ||| ncuts d l := rfl
  rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
  rcases h with h | h
  ·refine ⟨w, List.mem_cons_self, ?_⟩
   rw [Nat.testBit_lor]
   cases d
   ·have h' : w.s0.testBit b = true := h
    rw [h']; rfl
   ·have h' : w.s1.testBit b = true := h
    rw [h', Bool.or_true]
  ·obtain ⟨v, hv, h2⟩ := ncuts_bit d b l h
   exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def rootsQ (m60 : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq m60 I.reverse [] 0 []).filter p
theorem rootsQ_all {M m60 guard binit K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
  (h : ((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true) :
  ((I.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true := by
 rw [List.all_eq_true] at h ⊢
 intro s hs
 obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
 obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
 refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, hl2⟩, rfl⟩)
 have hsub : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
 have hok : okRoot m60 guard binit K l = true := by
  rw [Bool.and_eq_true] at hl2; exact hl2.2
 have hc : ∃ d, ncuts d l = m60 := by
  unfold okRoot at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨_, Nat.beq_eq.mp hok.1.2⟩
 obtain ⟨d, hd⟩ := hc
 have := rq_mem m60 hsub [] 0 [] (by
  intro b hb
  rw [← hd] at hb
  obtain ⟨w, hw, h2⟩ := ncuts_bit d b l hb
  exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
 rwa [List.reverse_reverse, List.append_nil] at this
def evalCase (TT M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 let target := TT &&& M
 let ngoal := M ^^^ target
 let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
 let guard := packedGuard lanes.length
 let binit := packedBInit K lanes
 let inpw := mkInpwF M target lanes A
 checkNodeS TT M target ngoal m60 guard binit K lanes &&
  (((rootsQ m60 inpw (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))
theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
  (hL : ∀ p ∈ lanes, SubRefuteFrom TT p.1 A (p.2 - 1)) (h : evalCase TT M K lanes A req = true)
  : RootFree TT M A K req := by
 simp only [evalCase, Bool.and_eq_true] at h
 exact prove_rootFreeF h.1 hL (rootsQ_all h.2)
theorem enc_app (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
 induction a with
 | nil => simp [enc]
 | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem enc_const (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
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
theorem cpr_eq (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
 induction L with
 | nil => rfl
 | cons c L ih =>
  have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
  rw [e, ih, ← tbNat]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
 List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem loB_eq (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
   Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
  have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
   unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, enc_app, enc_const, ih, ← tbNat, List.length_map]; rfl
theorem hiB_eq (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
 induction P with
 | nil => rfl
 | cons p P ih =>
  have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
  have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
   unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
  rw [e, e2, enc_app, ih, cpr_eq, List.length_map]; rfl
theorem pre_map (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
  (mkPre P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
 unfold mkPre; rw [List.map_map]
 apply List.map_congr_left; intro r hr
 simp only [Function.comp]
 rw [hx, dif_pos (ixH_lt hr), List.getD_eq_getElem _ _ (ixH_lt hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) k
  (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
 List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem hdZ_eq (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
 induction Z with
 | nil => intro s; rfl
 | cons q Z ih =>
  intro s
  have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
   (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
  rw [e, stT_eq, ih, List.map_cons, List.cons_append, hdL]
  cases hdP (p, q) <;> rfl
theorem hdG_eq (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
 induction P with
 | nil => funext s; rfl
 | cons p P ih =>
  have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
  funext s; rw [e, ih, hdZ_eq]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (mkPre P ++ P) w =
  cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
 rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r)]
 have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.1).length := by
  rw [pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r), List.length_map]
 rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, enc_app]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (mkPre P ++ P) w =
  cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
 rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r)]
 have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.2).length := by
  rw [pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r), List.length_map]
 rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
 rw [List.map_append, enc_app]
def szK (M t : ℕ) (cells : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
 List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
  (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
   (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) cells k
theorem szK_eq (M t : ℕ) (cells : List ℕ) : ∀ k, szK M t cells k =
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
  rw [e, ih, st_eq]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
 st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
 st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
 st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (packFlatA x lanes) fun a => st (packFlatB x lanes) fun b =>
 st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem pr0_eq (M t : ℕ) (cells : List ℕ) : mkPairs0 M t cells =
  pr0 (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem pr0_len (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
 unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
  wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
   k (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes x) := by
 unfold wK mkW
 simp only [st_eq, loB_eq, hiB_eq]
 rw [loPre, hiPre, pr0_len]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
 List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
  (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem wsK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
  wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
   k (xs.map (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes)) := by
 induction xs with
 | nil => intro k; rfl
 | cons x xs ih =>
  intro k
  have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
   wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
    fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
     fun w => k (w :: L) := rfl
  rw [e, ih, wK_eq]; rfl
def evalCaseG (TT M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
 st (Nat.land TT M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
 lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
 st (2 ^ (IX.length + n) - 1) fun m60 => st (packedGuard lanes.length) fun guard => st (packedBInit K lanes) fun binit =>
 st (Nat.xor M t) fun ng =>
 lK (dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
 wsK P Z IX B F E lanes xs fun I =>
 (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
   !Nat.beq (Nat.land TT p.1) 0 && !Nat.beq (Nat.land TT p.1) p.1 &&
   Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
  (((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
   (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
   (fun (s : St) => !noptF M t ng m60 guard K s.ls s.pz s.ws))
theorem pairs_len (M t : ℕ) : (ixH (mkPairs0 M t (List.range NM)).length (hdL (mkPairs0 M t (List.range NM)) 0)).length + (mkPairs0 M t (List.range NM)).length =
  (mkPairs M t (List.range NM)).length := by
 have h := congrArg List.length (pre_map (mkPairs0 M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (mkPairs0 M t (List.range NM)) 0)
  (fun r => testBit_loOf _ 0 r))
 rw [List.length_map, List.length_map] at h
 unfold mkPairs; rw [List.length_append, h]
theorem evalG {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : evalCaseG TT M K lanes A req = true) :
  evalCase TT M K lanes A req = true := by
 unfold evalCaseG at h
 simp only [st_eq, szK_eq, lK_eq, hdG_eq, wsK_eq] at h
 rw [← pr0_len, ← pr0_eq, pairs_len] at h
 have e : mkPre (mkPairs0 M (Nat.land TT M) (List.range NM)) ++ mkPairs0 M (Nat.land TT M) (List.range NM) =
  mkPairs M (Nat.land TT M) (List.range NM) := rfl
 rw [e, ← mkWS_eq] at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
 have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
 unfold evalCase checkNodeS
 simp only [Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {TT a : ℕ} : DT TT a [] := ball_nil
theorem cc {TT m a k ls} (h : XT TT m a k) (t : DT TT a ls) : DT TT a ((m,k+1)::ls) := bc h t
theorem sm {TT m a a' k ls} (h : XT TT m a' k) (t : DT TT a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
  DT TT a ((m,k+1)::ls) := cc (subRefuteFrom_mono hx h) t
theorem xx {TT m a k ls} (h : DT TT a ls) (v : evalCaseG TT m k ls (inpA a) [] = true := by decide +kernel) : XT TT m a k :=
 subRefuteFrom_of_rootFree (solveCase h (evalG v))
theorem zz {TT m a k q ls} (h : DT TT a ls) (v : evalCaseG TT m k ls (inpA a) q = true := by decide +kernel) : ET TT m a k q := solveCase h (evalG v)
theorem sp (w : ℕ) {TT m a a' k : ℕ} {q : List ℕ} (h1 : XT TT m a' k) (h2 : ET TT m a k (w :: q))
  (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : ET TT m a k q :=
 rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem fin {TT m a k} (h : ET TT m a k []) : XT TT m a k := subRefuteFrom_of_rootFree h
def uT (n : ℕ) : List (ℕ × ℕ) :=
 Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
  (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {TT TT' M M' k : ℕ} {A A' : List ℕ} (h : SubRefuteFrom TT' M' A' k)
  (hc : tbCT (uT n) M M' (TT &&& M) (TT' &&& M') A A' = true := by decide +kernel) : SubRefuteFrom TT M A k := transportT (uT n) hc h
abbrev X : ℕ → ℕ → ℕ → Prop := XT TARGET_FULL
abbrev E : ℕ → ℕ → ℕ → List ℕ → Prop := ET TARGET_FULL
abbrev D : ℕ → List (ℕ × ℕ) → Prop := DT TARGET_FULL
lemma ext_gate {M E : ℕ} (sub : M &&& E = M) {a : Finset ℕ} {z : ℕ}
    (h : stepOk (bopM M) (uopM M) a z) (f : ℕ → ℕ)
    (ok : ∀ x ∈ a, f x &&& M = x) :
    ∃ w, w &&& M = z ∧ stepOk (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w : ℕ) (hw : w &&& M = z) (nz : z ≠ 0 ∧ z ≠ M) : w ≠ 0 ∧ w ≠ E := by
    constructor
    · intro e; subst w; simp at hw; exact nz.1 hw.symm
    · intro e; subst w; rw [Nat.and_comm, sub] at hw; exact nz.2 hw.symm
  rcases h with ⟨x, y, ne, rfl, h⟩ | ⟨x, rfl, h⟩
  · have hx := ok x (by simp)
    have hy := ok y (by simp)
    have diff : f x ≠ f y := by intro eq; rw [eq, hy] at hx; exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm, nf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have go (w : ℕ) (hw : w &&& M = z) (hh : w = f x &&& f y ∨ w = f x ||| f y) :
        ∃ w, w &&& M = z ∧ stepOk (bopM E) (uopM E) (({x, y} : Finset ℕ).image f) w :=
      ⟨w, hw, Or.inl ⟨f x, f y, diff, by simp, Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert, Finset.mem_singleton] using hh, nonflat w hw nf⟩⟩⟩
    rcases hm with h1 | h2
    · exact go _ (by rw [restrict_and, hx, hy, h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or, hx, hy, h2]) (Or.inr rfl)
  · have hx := ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm, nf⟩
    have hw : (E ^^^ f x) &&& M = z := by rw [restrict_xor sub, hx, Finset.mem_singleton.mp hm]
    exact ⟨_, hw, Or.inr ⟨f x, by simp, Finset.mem_filter.mpr ⟨by simp, nonflat _ hw nf⟩⟩⟩

lemma ext_trace {M E t : ℕ} (sub : M &&& E = M) (zs : List ℕ) :
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), liveTrace (bopM M) (uopM M) t zs s →
      (∀ x ∈ s, f x &&& M = x) →
      ∃ y vs, y &&& M = t ∧ vs.length = zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s = {t} at tr
    subst s
    exact ⟨f t, [], ok t (by simp), rfl, by simp [liveTrace]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s', ⟨a, r, h, fresh, eq, rfl⟩, tr⟩ := tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w, hw, hs⟩ := ext_gate sub h f (fun x hx => ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn : w ∉ s.image f := by
      rintro hh
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hh
      have ee := ok x hx
      rw [he, hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g := fun x => if x = z then w else f x
    have gz : g z = w := by simp [g]
    have gr : ∀ x ∈ r, g x = f x := by
      intro x hx
      have hne : x ≠ z := fun hh => fresh (hh ▸ hr hx)
      simp [g, hne]
    have hg : ∀ x ∈ insert z r, g x &&& M = x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | he
      · rw [gz, hw]
      · rw [gr _ he, ok _ (hr he)]
    obtain ⟨y, vs, hy, hl, hv⟩ := ih _ g tr hg
    have ee : r.image g = r.image f := Finset.image_congr gr
    rw [Finset.image_insert, gz, ee] at hv
    exact ⟨y, w :: vs, hy, by simp [hl], _, ⟨a.image f, r.image f, hs, hn, by rw [eq, Finset.image_union], rfl⟩, hv⟩

def ExtB (M d : ℕ) : ℕ := M ||| ((2 ^ d - 1) <<< 36)
def Yj (M j : ℕ) : ℕ := (TARGET_FULL &&& M) ||| (j <<< 36)

lemma sub_ExtB (M d : ℕ) : M &&& ExtB M d = M := by
  unfold ExtB
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor]
  cases M.testBit r <;> simp

lemma ext_range (M d y : ℕ) (hM : M < 2 ^ 36)
    (hy : y &&& M = TARGET_FULL &&& M) : ∃ j < 2 ^ d, y &&& ExtB M d = Yj M j := by
  refine ⟨(y >>> 36) % 2 ^ d, Nat.mod_lt _ (by positivity), ?_⟩
  have hMb : ∀ r, 36 ≤ r → M.testBit r = false := fun r hr =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hr))
  apply Nat.eq_of_testBit_eq; intro r
  have hyr := congrArg (fun n => n.testBit r) hy
  simp only [Nat.testBit_land] at hyr
  simp only [ExtB, Yj, Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h36 : r < 36
  · have hn : ¬ (36 ≤ r) := by omega
    simp [hn, hyr]
  · have hr : 36 ≤ r := by omega
    have e : 36 + (r - 36) = r := by omega
    simp [hr, hMb r hr, e]
    exact Bool.and_comm _ _

def CutP (M d K j : ℕ) (U : List ℕ) : Prop :=
  ∀ y zs, y &&& ExtB M d = Yj M j → zs.length ≤ K →
    ¬ liveTrace (bopM (ExtB M d)) (uopM (ExtB M d)) y zs U.toFinset

def cutOk (M d K j m k : ℕ) (U : List ℕ) : Bool :=
  (m &&& ExtB M d == m) && (Yj M j &&& m != 0) && (Yj M j &&& m != m) &&
    decide (K ≤ k + (U.toFinset.filter (fun w => isFlatOn m w = true)).card)

lemma cutOf {M d K j m k : ℕ} {U : List ℕ} (h : cutOk M d K j m k U = true)
    (l : VT m (Yj M j &&& m) U k) : CutP M d K j U := by
  simp only [cutOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨sub, h0⟩, h1⟩, len⟩ := h
  intro y zs hy hl tr
  have eq : y &&& m = Yj M j &&& m := by
    rw [← hy, Nat.and_assoc, Nat.and_comm (ExtB M d), sub]
  have hinv : ∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m) := by
    intro w hw
    by_cases e : w &&& m = 0
    · exact Or.inl e
    by_cases e' : w &&& m = m
    · exact Or.inr (Or.inl e')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w, List.mem_toFinset.mp hw, rfl⟩), e, e'⟩))
  obtain ⟨n, hn, hb⟩ := liveTrace_proj_submat sub (by rw [eq]; exact h0) (by rw [eq]; exact h1) zs _ _ tr hinv
  rw [eq] at hb
  exact l (build_mono hb (by omega))

abbrev CutEnt := ℕ × ℕ × ℕ
def cutEntOk (M d K : ℕ) (U : List ℕ) (b : CutEnt) : Bool :=
  (b.1 &&& ExtB M d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (U.toFinset.filter (fun w => isFlatOn b.1 w = true)).card)
def cutsOk (M d K : ℕ) (U : List ℕ) (L : List CutEnt) : Bool :=
  L.all (cutEntOk M d K U) &&
    (List.range (2 ^ d)).all (fun j => L.any (fun b => Yj M j &&& b.1 == b.2.1))

lemma cuts_cover {M d K : ℕ} {U : List ℕ} {L : List CutEnt} (ok : cutsOk M d K U L = true)
    (pairs : ∀ b ∈ L, VT b.1 b.2.1 U b.2.2) : ∀ j ∈ List.range (2 ^ d), CutP M d K j U := by
  simp only [cutsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  intro j hj
  obtain ⟨b, hb, eq⟩ := ok.2 j hj
  have hb' := ok.1 b hb
  simp only [cutEntOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨sub, h0⟩, h1⟩, len⟩ := hb'
  refine cutOf (m := b.1) (k := b.2.2) ?_ ?_
  · simp only [cutOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    rw [eq]
    exact ⟨⟨⟨sub, h0⟩, h1⟩, len⟩
  · rw [eq]; exact pairs b hb

lemma extRoot (a d K M : ℕ) (U : List ℕ) (f : ℕ → ℕ) (hM : M < 2 ^ 36)
    (ok : (inpA a).all (fun w => f (w &&& M) &&& M == w &&& M) = true)
    (eq : (avMA M (inpA a)).image f = U.toFinset)
    (all : ∀ j ∈ List.range (2 ^ d), CutP M d K j U) : RootFree TARGET_FULL M (inpA a) K (inpA a) := by
  intro zs S hl hS req tr
  have es : S = avMA M (inpA a) := by
    apply Finset.Subset.antisymm hS
    intro x hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨⟨w, hw, rfl⟩, _, _⟩ := hx
    exact req w hw
  have hok : ∀ x ∈ S, f x &&& M = x := by
    intro x hx
    have hu := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨⟨w, hw, rfl⟩, _, _⟩ := hu
    exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
  obtain ⟨y, vs, hy, hv, ht⟩ := ext_trace (sub_ExtB M d) zs S f (livePor_to_trace tr) hok
  obtain ⟨j, hj, e⟩ := ext_range M d y hM hy
  rw [es, eq] at ht
  exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
theorem tV (n : ℕ) {M M' T T' k : ℕ} {A A' : List ℕ} (h : VT M' T' A' k)
  (hc : tbCT (uT n) M M' T T' A A' = true := by decide +kernel) : VT M T A k := transportT (uT n) hc h

def c1 : X 5592384 334 6 := xx ee
def t1 : X 5592384 462 6 := tP 0x0 c1
def t2 : X 5858688 462 6 := tP 0x187313353394416493 c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c2 : X 6124992 462 8 := xx (sm t1 (sm t2 ee))
def t3 : X 6124992 974 8 := tP 0x0 c2
def t4 : X 7190208 974 8 := tP 0x20938f515 c2
def c3 : X 8255424 974 9 := xx (sm t3 (sm t4 ee))
def c4 : X 323826880 206 7 := xx ee
def t5 : X 323826880 462 7 := tP 0x0 c4
def c5 : X 357913920 334 7 := xx ee
def t6 : X 357913920 462 7 := tP 0x0 c5
def t7 : X 374957440 462 7 := tP 0x187313353394416493619 c5
def c6 : X 392000960 462 9 := xx (sm c2 (sm t5 (sm t6 (sm t7 ee))))
def t8 : X 392000960 974 9 := tP 0x0 c6
def t9 : X 7190208 718 8 := tP 0x20938f515 c2
def t10 : X 323826880 718 7 := tP 0x0 c4
def c7 : X 453097152 710 7 := xx ee
def t11 : X 453097152 718 7 := tP 0x0 c7
def t12 : X 460064448 718 7 := tP 0x1873133523d5416493619 c7
def t13 : X 6657600 718 6 := tP 0x20938f515 c1
def t14 : X 6923904 718 6 := tP 0x1872093133533953d5416493515 c1
def c8 : X 425985600 586 6 := xx ee
def t15 : X 425985600 718 6 := tP 0x0 c8
def t16 : X 436315776 718 6 := tP 0x1873523d5416619 c8
def c9 : X 460175040 718 9 := xx (sm t9 (sm t10 (sm t11 (sm t12 (sm t13 (sm t14 (sm t15 (sm t16 ee))))))))
def t17 : X 460175040 974 9 := tP 0x0 c9
def c10 : X 7722816 846 7 := xx ee
def t18 : X 357913920 846 7 := tP 0x0 c5
def c11 : X 477218560 782 7 := xx ee
def t19 : X 477218560 846 7 := tP 0x0 c11
def t20 : X 486659904 846 7 := tP 0x1c834e65a c7
def c12 : X 494262080 846 9 := xx (sm c10 (sm t18 (sm t19 (sm t20 ee))))
def t21 : X 494262080 974 9 := tP 0x0 c12
def t22 : X 511305600 974 9 := tP 0x1873133533943d5416493619 c12
def c13 : X 520222656 966 8 := xx ee
def t23 : X 520222656 974 8 := tP 0x0 c13
def t24 : X 528222144 974 8 := tP 0x1873133523943d5416493619 c13
def t25 : X 7722816 974 7 := tP 0x0 c10
def t26 : X 7989120 974 7 := tP 0x1873133533943d5416493 c10
def t27 : X 323826880 974 7 := tP 0x0 c4
def t28 : X 357913920 974 7 := tP 0x0 c5
def t29 : X 374957440 974 7 := tP 0x187313353394416493619 c5
def t30 : X 453097152 974 7 := tP 0x0 c7
def t31 : X 460064448 974 7 := tP 0x1873133523d5416493619 c7
def t32 : X 477218560 974 7 := tP 0x0 c11
def t33 : X 486659904 974 7 := tP 0x1c834e65a c7
def c14 : X 494143296 842 7 := xx ee
def t34 : X 494143296 974 7 := tP 0x0 c14
def t35 : X 503441280 974 7 := tP 0x1873523943d5416619 c14
def t36 : X 511182720 974 7 := tP 0x1871c83133543d541661965a c7
def t37 : X 5592384 974 6 := tP 0x0 c1
def t38 : X 5858688 974 6 := tP 0x187313353394416493 c1
def t39 : X 6657600 974 6 := tP 0x20938f515 c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c15 : X 528349120 974 11 := xx (sm c3 (sm t8 (sm t17 (sm t21 (sm t22 (sm t3 (sm t4 (sm t23 (sm t24 (sm t25 (sm t26 (sm t27 (sm t28 (sm t29 (sm t30 (sm t31 (sm t32 (sm t33 (sm t34 (sm t35 (sm t36 (sm t37 (sm t38 (sm t39 ee))))))))))))))))))))))))
def t40 : X 528349120 975 11 := tP 0x0 c15
def v974 : X 528349151 974 12 := xx ee
def s975 : X 528349151 975 12 := fin (sp 63 v974 (zz (sm t40 ee)))
def c16 : X 5506389 323 7 := xx ee
def t41 : X 5506389 327 7 := tP 0x0 c16
def c17 : X 5592384 326 6 := xx ee
def t42 : X 5592384 327 6 := tP 0x0 c17
def c18 : X 5592405 327 8 := xx (sm t41 (sm t42 ee))
def t43 : X 5592405 839 8 := tP 0x0 c18
def t44 : X 5506389 835 7 := tP 0x0 c16
def t45 : X 7341852 835 7 := tP 0x3189495 c16
def c19 : X 7604061 835 8 := xx (sm t44 (sm t45 ee))
def t46 : X 7604061 839 8 := tP 0x0 c19
def t47 : X 5506389 839 7 := tP 0x0 c16
def t48 : X 7341852 839 7 := tP 0x3189495 c16
def c20 : X 95703 455 7 := xx ee
def t49 : X 120669 839 7 := tP 0x431c934f c20
def c21 : X 425985625 595 7 := xx ee
def t50 : X 6657625 839 7 := tP 0x3183db41c c21
def c22 : X 7720989 837 7 := xx ee
def t51 : X 7720989 839 7 := tP 0x0 c22
def c23 : X 7722816 838 7 := xx ee
def t52 : X 7722816 839 7 := tP 0x0 c23
def c24 : X 5506389 331 6 := xx ee
def t53 : X 116508 839 6 := tP 0x31893923d4416494 c24
def t54 : X 5592384 839 6 := tP 0x0 c17
def t55 : X 6656025 839 6 := tP 0x60c810a38f515 c17
def t56 : X 6657600 839 6 := tP 0x20938f515 c17
def c25 : X 7722845 839 10 := xx (sm t43 (sm t46 (sm t47 (sm t48 (sm t49 (sm t50 (sm t51 (sm t52 (sm t53 (sm t54 (sm t55 (sm t56 ee))))))))))))
def t57 : X 7722845 983 10 := tP 0x0 c25
def v855 : X 528349151 855 12 := xx ee
def v967 : X 528349151 967 12 := xx ee
def s983 : X 528349151 983 12 := fin (sp 2181570690 v855 (sp 1056964608 v967 (zz (sm t57 ee))))
def t58 : X 7989150 987 10 := tP 0x11873133533943d5416493 c25
def v923 : X 528349151 923 12 := xx ee
def v971 : X 528349151 971 12 := xx ee
def s987 : X 528349151 987 12 := fin (sp 1090785345 v923 (sp 1056964608 v971 (zz (sm t58 ee))))
def c26 : X 5592384 332 7 := xx ee
def t59 : X 5592384 844 7 := tP 0x0 c26
def t60 : X 6657600 844 7 := tP 0x20938f515 c26
def c27 : X 7722816 844 8 := xx (sm t59 (sm t60 ee))
def t61 : X 7722816 860 8 := tP 0x0 c27
def t62 : X 5592384 348 7 := tP 0x0 c26
def c28 : X 289739840 92 5 := xx ee
def t63 : X 289739840 348 5 := tP 0x0 c28
def c29 : X 357913920 348 8 := xx (sm t62 (sm t63 ee))
def t64 : X 357913920 860 8 := tP 0x0 c29
def t65 : X 6657600 604 7 := tP 0x20938f515 c26
def t66 : X 425985600 604 7 := tP 0x20931839b41c51555861b6dc c26
def c30 : X 426088000 604 8 := xx (sm t65 (sm t66 ee))
def t67 : X 426088000 860 8 := tP 0x0 c30
def t68 : X 477218560 860 8 := tP 0x19c21025631a3d449b69c6dc c27
def t69 : X 486659904 860 8 := tP 0x19c21025231a3d449b59b c29
def t70 : X 494143296 860 8 := tP 0x19c20c2563183d241c49b51b61a69c c30
def t71 : X 5592384 860 7 := tP 0x0 c26
def t72 : X 6657600 860 7 := tP 0x20938f515 c26
def c31 : X 494262080 860 10 := xx (sm t61 (sm t64 (sm t67 (sm t68 (sm t69 (sm t70 (sm t71 (sm t72 ee))))))))
def t73 : X 494262080 989 10 := tP 0x0 c31
def v861 : X 528349151 861 12 := xx ee
def v988 : X 528349151 988 12 := xx ee
def s989 : X 528349151 989 12 := fin (sp 2181570690 v861 (sp 63 v988 (zz (sm t73 ee))))
def t74 : X 6656025 844 7 := tP 0x60c810a38f515 c26
def c32 : X 118813 836 5 := xx ee
def t75 : X 118813 844 5 := tP 0x0 c32
def c33 : X 7720989 844 8 := xx (sm t74 (sm t75 ee))
def t76 : X 7720989 846 8 := tP 0x0 c33
def t77 : X 6656025 846 7 := tP 0x60c810a38f515 c26
def c34 : X 120669 838 7 := xx ee
def t78 : X 120669 846 7 := tP 0x0 c34
def c35 : X 5592405 334 7 := xx ee
def t79 : X 5592405 846 7 := tP 0x0 c35
def c36 : X 7456540 782 7 := xx ee
def t80 : X 7456540 846 7 := tP 0x0 c36
def c37 : X 7604061 842 7 := xx ee
def t81 : X 7604061 846 7 := tP 0x0 c37
def c38 : X 116508 774 6 := xx ee
def t82 : X 116508 846 6 := tP 0x0 c38
def t83 : X 5506389 846 6 := tP 0x31893943d2416494 c38
def t84 : X 5592384 846 6 := tP 0x0 c1
def t85 : X 6657600 846 6 := tP 0x20938f515 c1
def t86 : X 7341852 846 6 := tP 0x3943d5416 c38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c39 : X 7722845 846 10 := xx (sm t76 (sm t77 (sm t78 (sm t79 (sm t80 (sm t81 (sm c10 (sm t82 (sm t83 (sm t84 (sm t85 (sm t86 ee))))))))))))
def t87 : X 7722845 990 10 := tP 0x0 c39
def v862 : X 528349151 862 12 := xx ee
def s990 : X 528349151 990 12 := fin (sp 2181570690 v862 (sp 1056964608 v974 (zz (sm t87 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c40 : X 503439390 1413 8 := xx ee
def t88 : X 503439390 1477 8 := tP 0x0 c40
def c41 : X 120669 837 7 := xx ee
def t89 : X 486658077 1477 7 := tP 0xc08e0d010f19821a25c29b6dc c41
def c42 : X 520220703 1477 9 := xx (sm t88 (sm t89 ee))
def t90 : X 520220703 1485 9 := tP 0x0 c42
def t91 : X 528220191 1485 9 := tP 0x13133523943d5416493619 c42
def c43 : X 119304199 461 6 := xx ee
def c44 : X 221564941 333 6 := xx ee
def t92 : X 221564941 461 6 := tP 0x0 c44
def t93 : X 238608398 461 6 := tP 0x13133533943d5493619 c44
def c45 : X 374956054 412 6 := xx ee
def t94 : X 251719695 461 6 := tP 0x404308f0d011b31334f3d441a4da59961965b6dc c45
def t95 : X 255590415 461 6 := tP 0x40430950cd11b35539441a4944db55a59865a69b6dc c45
def c46 : X 255651840 460 6 := xx ee
def t96 : X 255651840 461 6 := tP 0x0 c46
def c47 : X 204521484 269 5 := xx ee
def t97 : X 204521484 461 5 := tP 0x0 c47
def t98 : X 251658255 461 5 := tP 0x604a08c0d019029b31041849859a61b65b6dc c28
def c48 : X 87381 325 5 := xx ee
def t99 : X 218157069 461 5 := tP 0xc08e0c410f19821a29b3d841861a69b c48
def c49 : X 5591061 332 5 := xx ee
def t100 : X 221511693 461 5 := tP 0x30950c411b31b39241849555b59a61b69b c49
def t101 : X 234938382 461 5 := tP 0x304308f0c411b31b35b39b3d041949951b59a69b c49
def t102 : X 238551054 461 5 := tP 0x130530940c411519921a29b3133944154d951a55b c48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c50 : X 255651855 461 9 := xx (sm c43 (sm t92 (sm t93 (sm t94 (sm t95 (sm t96 (sm t97 (sm t98 (sm t99 (sm t100 (sm t101 (sm t102 ee))))))))))))
def t103 : X 255651855 1485 9 := tP 0x0 c50
def t104 : X 494141469 1357 8 := tP 0x13523943d5416619 c40
def c51 : X 477216796 1293 7 := xx ee
def t105 : X 477216796 1357 7 := tP 0x0 c51
def c52 : X 494260253 1357 9 := xx (sm t104 (sm t105 ee))
def t106 : X 494260253 1485 9 := tP 0x0 c52
def t107 : X 511303710 1485 9 := tP 0x13133533943d5416493619 c52
def t108 : X 494141469 1485 8 := tP 0x13523943d5416619 c40
def t109 : X 503439390 1485 8 := tP 0x0 c40
def c53 : X 7188507 1229 7 := xx ee
def t110 : X 7188507 1485 7 := tP 0x0 c53
def c54 : X 6123543 1485 6 := xx ee
def c55 : X 8253471 1485 8 := xx (sm t110 (sm c54 ee))
def t111 : X 119304199 1485 6 := tP 0x0 c43
def t112 : X 357912597 1485 6 := tP 0xc05008e1103504d665c c43
def t113 : X 374956054 1485 6 := tP 0x130560941133163533944164934d661965c c43
def c56 : X 391999511 1485 8 := xx (sm c54 (sm t111 (sm t112 (sm t113 ee))))
def c57 : X 460173339 1229 8 := xx ee
def t114 : X 460173339 1485 8 := tP 0x0 c57
def t115 : X 477216796 1485 7 := tP 0x0 c51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c58 : X 528347167 1485 11 := xx (sm t90 (sm t91 (sm t103 (sm t106 (sm t107 (sm t108 (sm t109 (sm c55 (sm c56 (sm t114 (sm t110 (sm t115 ee))))))))))))
def t116 : X 528347167 1487 11 := tP 0x0 c58
def v1485 : X 528349151 1485 12 := xx ee
def s1487 : X 528349151 1487 12 := fin (sp 4032 v1485 (zz (sm t116 ee)))
def t117 : X 486658077 1365 7 := tP 0xc05008e0d010f1981dc21a29b34f3d861c c20
def c59 : X 494141469 1361 7 := xx ee
def t118 : X 494141469 1365 7 := tP 0x0 c59
def t119 : X 469876764 1365 6 := tP 0x1008e0d010f19c21a29b39c3da41b49a51c59b6dc c24
def t120 : X 477102108 1365 6 := tP 0x940d611521a25c29b3943d541651a55c59b6dc c38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c60 : X 494260253 1365 9 := xx (sm t117 (sm t118 (sm t119 (sm t120 ee))))
def t121 : X 494260253 1493 9 := tP 0x0 c60
def c61 : X 8253471 1477 8 := xx ee
def t122 : X 8253471 1493 8 := tP 0x0 c61
def c62 : X 520220703 1493 8 := xx ee
def c63 : X 528220191 1489 8 := xx ee
def t123 : X 528220191 1493 8 := tP 0x0 c63
def c64 : X 255651855 469 8 := xx ee
def t124 : X 255651855 1493 8 := tP 0x0 c64
def c65 : X 460173339 1237 8 := xx ee
def t125 : X 460173339 1493 8 := tP 0x0 c65
def c66 : X 511303710 1429 8 := xx ee
def t126 : X 511303710 1493 8 := tP 0x0 c66
def c67 : X 7188507 1221 7 := xx ee
def t127 : X 7188507 1493 7 := tP 0x0 c67
def t128 : X 486658077 1493 7 := tP 0xc05008e0d010f1981dc21a29b34f3d861c c20
def t129 : X 494141469 1493 7 := tP 0x0 c59
def c68 : X 503439390 1429 7 := xx ee
def t130 : X 503439390 1493 7 := tP 0x0 c68
def t131 : X 511180830 1493 7 := tP 0x130530940d611519921a25c29b3133943d54164d951a55c59b6dc c34
def c69 : X 528347136 1492 7 := xx ee
def t132 : X 528347136 1493 7 := tP 0x0 c69
def c70 : X 391999511 1493 7 := xx ee
def t133 : X 469876764 1493 6 := tP 0x1008e0d010f19c21a29b39c3da41b49a51c59b6dc c24
def t134 : X 477102108 1493 6 := tP 0x940d611521a25c29b3943d541651a55c59b6dc c38
def c71 : X 520093727 1489 6 := xx ee
def t135 : X 520093727 1493 6 := tP 0x0 c71
def c72 : X 6123543 1477 6 := xx ee
def t136 : X 6123543 1493 6 := tP 0x0 c72
def c73 : X 7720989 1349 6 := xx ee
def t137 : X 7720989 1493 6 := tP 0x0 c73
def c74 : X 7987230 1413 6 := xx ee
def t138 : X 7987230 1493 6 := tP 0x0 c74
def c75 : X 221564941 341 6 := xx ee
def t139 : X 221564941 1493 6 := tP 0x0 c75
def t140 : X 255651840 1493 6 := tP 0x1908d0d331a3593d449b4d9 c75
def c76 : X 323825683 1237 6 := xx ee
def t141 : X 323825683 1493 6 := tP 0x0 c76
def c77 : X 426086425 1109 6 := xx ee
def t142 : X 426086425 1493 6 := tP 0x0 c77
def c78 : X 486541149 851 6 := xx ee
def t143 : X 453095451 1493 6 := tP 0xc04208d0d010f19821925c29b3183593dc41b65a6dc c78
def c79 : X 460062747 1233 6 := xx ee
def t144 : X 460062747 1493 6 := tP 0x0 c79
def c80 : X 94231 453 5 := xx ee
def t145 : X 118813 1493 5 := tP 0xc05008e0d010f34f c80
def t146 : X 7864350 1493 5 := tP 0x130530940d61153133943d5416 c32
def c81 : X 798915 199 5 := xx ee
def t147 : X 51130371 1493 5 := tP 0x1981d9 c81
def t148 : X 251658255 1493 5 := tP 0x180580860c71991d831a35949b4d861a69b c81
def t149 : X 289738769 1493 5 := tP 0xc0501101981dc3504184d659c c81
def t150 : X 452984859 1493 5 := tP 0x180580c61071991d831c35849b4d961c65c c81
def c82 : X 95680 454 5 := xx ee
def t151 : X 486539293 1493 5 := tP 0x60870c810a1981da21c29b31835a39b41c c82
def t152 : X 503316510 1493 5 := tP 0x460870c810a1991da21c29b31935a39b41c c82
def c83 : X 5059776 206 5 := xx ee
def t153 : X 5058579 1493 5 := tP 0x604710a1cc292413 c83
def c84 : X 6656025 1093 5 := xx ee
def t154 : X 6656025 1493 5 := tP 0x0 c84
def c85 : X 436314138 1157 5 := xx ee
def t155 : X 6922266 1493 5 := tP 0x4d955b59c c85
def c86 : X 323747859 1233 5 := xx ee
def t156 : X 323747859 1493 5 := tP 0x0 c86
def t157 : X 323825664 1493 5 := tP 0xc05010d3504d665c c86
def t158 : X 425984025 1493 5 := tP 0x3183db41c c84
def c87 : X 469763868 787 5 := xx ee
def t159 : X 436314138 1493 5 := tP 0x4208d0d010f21925c29b3593dc41b65a6dc c87
def c88 : X 3993615 453 5 := xx ee
def t160 : X 3993615 1493 5 := tP 0x0 c88
def t161 : X 238608398 1493 5 := tP 0x1908d0d331a3d449b c88
def c89 : X 187478720 718 5 := xx ee
def t162 : X 374956054 1493 5 := tP 0x460871091991dc25a31935a3993dc41c49a4dc51a55959961c69c6dc c89
def c90 : X 79040 198 4 := xx ee
def t163 : X 102425 1493 4 := tP 0x60c710a18c1d028f34f c90
def c91 : X 5505045 329 4 := xx ee
def t164 : X 114716 1493 4 := tP 0x1008e0d010f3923d4416494 c91
def t165 : X 798723 1493 4 := tP 0x60471cc292413 c90
def t166 : X 4526097 1493 4 := tP 0x610718c1cc292310350416 c90
def c92 : X 4527168 78 4 := xx ee
def t167 : X 4980755 1493 4 := tP 0x604a10c292312413 c92
def t168 : X 5058560 1493 4 := tP 0x18c2923103504164964d6 c92
def c93 : X 87360 324 4 := xx ee
def t169 : X 6815770 1493 4 := tP 0x460c810a193216295313395416 c93
def c94 : X 83220 261 4 := xx ee
def t170 : X 7340060 1493 4 := tP 0xc8114295394416515 c94
def t171 : X 51130368 1493 4 := tP 0x1981cc2923194134984d9 c90
def t172 : X 218103821 1493 4 := tP 0x60870ca1981da29b31835a41b c90
def t173 : X 234881038 1493 4 := tP 0x460870ca1991da29b31935a41b c90
def t174 : X 289669137 1493 4 := tP 0x61071981d829231c35841659c c90
def t175 : X 419430425 1493 4 := tP 0x60c710a1981dc29b31835b41c c90
def t176 : X 436207642 1493 4 := tP 0x460c710a1991dc29b31935b41c c90
def c95 : X 91520 390 4 := xx ee
def t177 : X 469762076 1493 4 := tP 0x870c810a1da21c29b35a39b41c c95
def c96 : X 5857302 1413 4 := xx ee
def t178 : X 5857302 1493 4 := tP 0x0 c96
def c97 : X 385970199 1493 4 := xx ee
def c98 : X 494260224 1364 4 := xx ee
def t179 : X 494260224 1493 4 := tP 0x0 c98
def c99 : X 511303680 1428 4 := xx ee
def t180 : X 511303680 1493 4 := tP 0x0 c99
def c100 : X 74880 134 3 := xx ee
def t181 : X 98328 1493 3 := tP 0xc710a1d028f34f c100
abbrev n0_f (k : ℕ) (s : St) : Bool := !noptF 528347167 390664203 137682964 0x7ffffffffffffffffffffffffffffffffffffffff 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160 k s.ls s.pz s.ws
abbrev n0_k := kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160
abbrev n0_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffffff (mkInpwF 528347167 390664203 [(494260253,10),(8253471,9),(520220703,9),(528220191,9),(255651855,9),(460173339,9),(511303710,9),(7188507,8),(486658077,8),(494141469,8),(503439390,8),(511180830,8),(528347136,8),(391999511,8),(469876764,7),(477102108,7),(520093727,7),(6123543,7),(7720989,7),(7987230,7),(221564941,7),(255651840,7),(323825683,7),(426086425,7),(453095451,7),(460062747,7),(118813,6),(7864350,6),(51130371,6),(251658255,6),(289738769,6),(452984859,6),(486539293,6),(503316510,6),(5058579,6),(6656025,6),(6922266,6),(323747859,6),(323825664,6),(425984025,6),(436314138,6),(3993615,6),(238608398,6),(374956054,6),(102425,5),(114716,5),(798723,5),(4526097,5),(4980755,5),(5058560,5),(6815770,5),(7340060,5),(51130368,5),(218103821,5),(234881038,5),(289669137,5),(419430425,5),(436207642,5),(469762076,5),(5857302,5),(385970199,5),(494260224,5),(511303680,5),(98328,4)] (inpA 1493)) (fun l => reqIn 528347167 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffff 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160 24381945798612159135574455617524384038139090250433308752656548865379644665578128899579629585500525933285998944987297 11 l)).map (fun l => (⟨0, Nat.sub 24381945798612159135574455617524384038139090250433308752656548865379644665578128899579629585500525933285998944987297 (sumC l), l⟩ : St)))
abbrev n0_I : List W := mkInpwF 528347167 390664203 [(494260253,10),(8253471,9),(520220703,9),(528220191,9),(255651855,9),(460173339,9),(511303710,9),(7188507,8),(486658077,8),(494141469,8),(503439390,8),(511180830,8),(528347136,8),(391999511,8),(469876764,7),(477102108,7),(520093727,7),(6123543,7),(7720989,7),(7987230,7),(221564941,7),(255651840,7),(323825683,7),(426086425,7),(453095451,7),(460062747,7),(118813,6),(7864350,6),(51130371,6),(251658255,6),(289738769,6),(452984859,6),(486539293,6),(503316510,6),(5058579,6),(6656025,6),(6922266,6),(323747859,6),(323825664,6),(425984025,6),(436314138,6),(3993615,6),(238608398,6),(374956054,6),(102425,5),(114716,5),(798723,5),(4526097,5),(4980755,5),(5058560,5),(6815770,5),(7340060,5),(51130368,5),(218103821,5),(234881038,5),(289669137,5),(419430425,5),(436207642,5),(469762076,5),(5857302,5),(385970199,5),(494260224,5),(511303680,5),(98328,4)] (inpA 1493)
abbrev n0_R : List St := [127].map (rootM 24381945798612159135574455617524384038139090250433308752656548865379644665578128899579629585500525933285998944987297 n0_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_e : n0_L = n0_R := by decide +kernel
abbrev n0_Y1 : List St := (n0_R).flatMap (n0_k 10)
def n0_h2 : (n0_Y1.take 9).all (n0_f 10) = true := by decide +kernel
def n0_h3 : ((n0_Y1.drop 9).take 9).all (n0_f 10) = true := by decide +kernel
def n0_h4 : ((n0_Y1.drop 18).take 17).all (n0_f 10) = true := by decide +kernel
def n0_h5 : (n0_Y1.drop 35).all (n0_f 10) = true := by decide +kernel
def n0_h1 : (n0_R).all (n0_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n0_Y1 (n0_f 10) 9 n0_h2 (all_next n0_Y1 (n0_f 10) 9 9 n0_h3 (all_next n0_Y1 (n0_f 10) 18 17 n0_h4 n0_h5)))
def n0_h0 : (n0_L).all (n0_f 11) = true := all_of_eq n0_e n0_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0_c : checkNodeS 390665163 528347167 390664203 137682964 0x7ffffffffffffffffffffffffffffffffffffffff 20013717433089259282427448939755486377183359629442766561497545856124811058538265707385024129465353976282731677616160 24381945798612159135574455617524384038139090250433308752656548865379644665578128899579629585500525933285998944987297 11 [(494260253,10),(8253471,9),(520220703,9),(528220191,9),(255651855,9),(460173339,9),(511303710,9),(7188507,8),(486658077,8),(494141469,8),(503439390,8),(511180830,8),(528347136,8),(391999511,8),(469876764,7),(477102108,7),(520093727,7),(6123543,7),(7720989,7),(7987230,7),(221564941,7),(255651840,7),(323825683,7),(426086425,7),(453095451,7),(460062747,7),(118813,6),(7864350,6),(51130371,6),(251658255,6),(289738769,6),(452984859,6),(486539293,6),(503316510,6),(5058579,6),(6656025,6),(6922266,6),(323747859,6),(323825664,6),(425984025,6),(436314138,6),(3993615,6),(238608398,6),(374956054,6),(102425,5),(114716,5),(798723,5),(4526097,5),(4980755,5),(5058560,5),(6815770,5),(7340060,5),(51130368,5),(218103821,5),(234881038,5),(289669137,5),(419430425,5),(436207642,5),(469762076,5),(5857302,5),(385970199,5),(494260224,5),(511303680,5),(98328,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n0_u : E 528347167 1493 11 [] := prove_rootFreeF n0_c (sm t121 (sm t122 (sm c62 (sm t123 (sm t124 (sm t125 (sm t126 (sm t127 (sm t128 (sm t129 (sm t130 (sm t131 (sm t132 (sm c70 (sm t133 (sm t134 (sm t135 (sm t136 (sm t137 (sm t138 (sm t139 (sm t140 (sm t141 (sm t142 (sm t143 (sm t144 (sm t145 (sm t146 (sm t147 (sm t148 (sm t149 (sm t150 (sm t151 (sm t152 (sm t153 (sm t154 (sm t155 (sm t156 (sm t157 (sm t158 (sm t159 (sm t160 (sm t161 (sm t162 (sm t163 (sm t164 (sm t165 (sm t166 (sm t167 (sm t168 (sm t169 (sm t170 (sm t171 (sm t172 (sm t173 (sm t174 (sm t175 (sm t176 (sm t177 (sm t178 (sm c97 (sm t179 (sm t180 (sm t181 ee)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootsQ_all n0_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c101 : X 528347167 1493 11 := fin n0_u
def t182 : X 528347167 1495 11 := tP 0x0 c101
def v1493 : X 528349151 1493 12 := xx ee
def s1495 : X 528349151 1495 12 := fin (sp 4032 v1493 (zz (sm t182 ee)))
def t183 : X 528347167 1499 11 := tP 0x13133523943d5416619 c101
def v1497 : X 528349151 1497 12 := xx ee
def s1499 : X 528349151 1499 12 := fin (sp 4032 v1497 (zz (sm t183 ee)))
def t184 : X 6657600 1228 6 := tP 0x1902162563923d2515 c17
def t185 : X 6923904 1228 6 := tP 0x1961d62102503133533933d34164954d5515 c17
def c102 : X 7190208 1228 8 := xx (sm t184 (sm t185 ee))
def t186 : X 7190208 1244 8 := tP 0x0 c102
def c103 : X 187478720 220 7 := xx ee
def t187 : X 187478720 1244 7 := tP 0x0 c103
def c104 : X 494143296 850 7 := xx ee
def t188 : X 426088000 1244 7 := tP 0x19021c25631c3d441a49451b61c69c c104
def t189 : X 443131520 1244 7 := tP 0x1961d621c25035c3d24144954d851b59b65a6dc c104
def c105 : X 453097152 1236 7 := xx ee
def t190 : X 453097152 1244 7 := tP 0x0 c105
def t191 : X 460064448 1244 7 := tP 0x1873133523d5416493619 c105
def t192 : X 6657600 1244 6 := tP 0x1902162563923d2515 c17
def t193 : X 6923904 1244 6 := tP 0x1961d62102503133533933d34164954d5515 c17
def t194 : X 425985600 1244 6 := tP 0x19c21625631839241c49b51555861b6dc c17
def t195 : X 436315776 1244 6 := tP 0x19c1dc2102503193593993d941c49b51959c65b c17
def t196 : X 323826880 1244 6 := tP 0x1004c10d1901cc28d31635241361c65c c76
def t197 : X 289739840 1244 5 := tP 0x1004c19c1d82903163524164964dc598 c81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c106 : X 460175040 1244 10 := xx (sm t186 (sm t187 (sm t188 (sm t189 (sm t190 (sm t191 (sm t192 (sm t193 (sm t194 (sm t195 (sm t196 (sm t197 ee))))))))))))
def t198 : X 460175040 1501 10 := tP 0x0 c106
def v1245 : X 528349151 1245 12 := xx ee
def v1500 : X 528349151 1500 12 := xx ee
def s1501 : X 528349151 1501 12 := fin (sp 4363141380 v1245 (sp 63 v1500 (zz (sm t198 ee))))
def t199 : X 460173339 1502 10 := tP 0x60470c910a c106
def v1246 : X 528349151 1246 12 := xx ee
def s1502 : X 528349151 1502 12 := fin (sp 4363141380 v1246 (sp 4032 v1500 (zz (sm t199 ee))))
def t200 : X 357912597 1103 7 := tP 0x60871091981dc25a31835a39a3dc41c4d651655665c69c6dc c103
def c107 : X 357913920 1102 7 := xx ee
def t201 : X 357913920 1103 7 := tP 0x0 c107
def c108 : X 340870420 1039 6 := xx ee
def t202 : X 340870420 1103 6 := tP 0x0 c108
def c109 : X 5592405 1103 6 := xx ee
def c110 : X 352408917 327 6 := xx ee
def t203 : X 352408917 1103 6 := tP 0x8418c21028e69c c110
def c111 : X 357827925 1099 6 := xx ee
def t204 : X 357827925 1103 6 := tP 0x0 c111
def c112 : X 340788500 267 5 := xx ee
def t205 : X 335627540 1103 5 := tP 0x8421028e39441669c c112
def t206 : X 340788500 1103 5 := tP 0x8421629469c c112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c113 : X 357913941 1103 9 := xx (sm t200 (sm t201 (sm t202 (sm c109 (sm t203 (sm t204 (sm t205 (sm t206 ee))))))))
def t207 : X 357913941 1615 9 := tP 0x0 c113
def t208 : X 469763868 1543 6 := tP 0x860d211518921625229b49b59c61c69c c8
def c114 : X 469878528 1542 6 := xx ee
def t209 : X 469878528 1543 6 := tP 0x0 c114
def c115 : X 469878556 1543 8 := xx (sm t208 (sm t209 ee))
def t210 : X 469878556 1551 8 := tP 0x0 c115
def t211 : X 477103900 1551 8 := tP 0x3943d5416 c115
def c116 : X 477218588 1551 9 := xx (sm t210 (sm t211 ee))
def t212 : X 477218588 1615 9 := tP 0x0 c116
def t213 : X 469878556 1607 8 := tP 0x0 c115
def c117 : X 486541149 1603 7 := xx ee
def t214 : X 486541149 1607 7 := tP 0x0 c117
def c118 : X 486659933 1607 9 := xx (sm t213 (sm t214 ee))
def t215 : X 486659933 1615 9 := tP 0x0 c118
def t216 : X 477103900 1611 8 := tP 0x3943d5416 c115
def t217 : X 486541149 1611 7 := tP 0x0 c117
def c119 : X 494143325 1611 9 := xx (sm t216 (sm t217 ee))
def t218 : X 494143325 1615 9 := tP 0x0 c119
def c120 : X 221564941 348 7 := xx ee
def t219 : X 221564941 1613 7 := tP 0x1809b0da38f515 c120
def t220 : X 357912597 1613 7 := tP 0x60871091981dc25a31835a39a3dc41c4d651655665c69c6dc c103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c121 : X 494260253 1613 9 := xx (sm t219 (sm t220 ee))
def t221 : X 494260253 1615 9 := tP 0x0 c121
def t222 : X 469878556 1615 8 := tP 0x0 c115
def t223 : X 477103900 1615 8 := tP 0x3943d5416 c115
def c122 : X 221565773 591 8 := xx ee
def t224 : X 221565773 1615 8 := tP 0x0 c122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c123 : X 7722845 1615 8 := xx ee
def c124 : X 494262080 1614 8 := xx ee
def t225 : X 494262080 1615 8 := tP 0x0 c124
def t226 : X 221564941 1615 7 := tP 0x1809b0da38f515 c120
def t227 : X 357912597 1615 7 := tP 0x60871091981dc25a31835a39a3dc41c4d651655665c69c6dc c103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c125 : X 494262109 1615 11 := xx (sm t207 (sm t212 (sm t215 (sm t218 (sm t221 (sm t222 (sm t223 (sm t224 (sm c123 (sm t225 (sm t226 (sm t227 ee))))))))))))
def t228 : X 494262109 1743 11 := tP 0x0 c125
def v1615 : X 528349151 1615 12 := xx ee
def s1743 : X 528349151 1743 12 := fin (sp 2181570690 v1615 (zz (sm t228 ee)))
def t229 : X 5592405 1607 7 := tP 0x100840d610a19621529831a39b41c49b51855859861a69c c59
def c126 : X 7604061 1603 7 := xx ee
def t230 : X 7604061 1607 7 := tP 0x0 c126
def t231 : X 5506389 1607 6 := tP 0x30c81141892923943d2416494 c38
def t232 : X 7341852 1607 6 := tP 0xc81142953943d5416 c38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c127 : X 7722845 1607 9 := xx (sm t229 (sm t230 (sm t231 (sm t232 ee))))
def t233 : X 7722845 1623 9 := tP 0x0 c127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c128 : X 477103900 1555 8 := xx ee
def t234 : X 477103900 1619 8 := tP 0x0 c128
def t235 : X 7604061 1619 7 := tP 0x0 c126
def c129 : X 494143325 1619 9 := xx (sm t234 (sm t235 ee))
def t236 : X 494143325 1623 9 := tP 0x0 c129
def t237 : X 477103900 1623 8 := tP 0x0 c128
def t238 : X 357913941 1623 8 := tP 0x1005c0840d610a19c21629331539941b4994da51a55a61a65a69b c63
def c130 : X 469878556 1559 7 := xx ee
def t239 : X 469878556 1623 7 := tP 0x0 c130
def c131 : X 120669 1607 6 := xx ee
def t240 : X 120669 1623 6 := tP 0x0 c131
def c132 : X 486659933 1623 8 := xx (sm t239 (sm t240 ee))
def c133 : X 494260253 1621 8 := xx ee
def t241 : X 494260253 1623 8 := tP 0x0 c133
def t242 : X 5592405 1623 7 := tP 0x100840d610a19621529831a39b41c49b51855859861a69c c59
def t243 : X 7604061 1623 7 := tP 0x0 c126
def t244 : X 357827925 1623 7 := tP 0x1a0c811419821a25829231c3943d241649a51859c c34
def t245 : X 221565773 1623 7 := tP 0xd0900d319621925c31335b38f3d541c49c4da51559961b65b6dc c69
def c134 : X 426088025 1623 7 := xx ee
def c135 : X 511305600 1430 7 := xx ee
def t246 : X 494262080 1623 7 := tP 0x1871dc21025630d35b38f3d54164934da51561969b c135
def t247 : X 5506389 1623 6 := tP 0x30c81141892923943d2416494 c38
def t248 : X 7341852 1623 6 := tP 0xc81142953943d5416 c38
def t249 : X 289739857 1623 6 := tP 0x1005c0840d610a19c31641949a59b61b65b69b c71
def c136 : X 6657625 1607 6 := xx ee
def t250 : X 6657625 1623 6 := tP 0x0 c136
def c137 : X 7720989 1605 6 := xx ee
def t251 : X 7720989 1623 6 := tP 0x0 c137
def t252 : X 221564941 1623 6 := tP 0x1809b0da38f515 c75
def t253 : X 357913920 1623 6 := tP 0x1005c0d610a19021c2963163934154934da51955959c61c65c69b c79
def t254 : X 425985625 1623 6 := tP 0x3183db41c c136
def c138 : X 503441280 1430 6 := xx ee
def t255 : X 426086425 1623 6 := tP 0x70c81091d021c25629631634f39b3d541c49555b59961a c138
def t256 : X 426088000 1623 6 := tP 0x1871d021c25631c34f39b3d541649555b59961a65c c138
def c139 : X 374957440 1430 6 := xx ee
def t257 : X 486541149 1623 6 := tP 0x708d0ce1101931c920e25429b35b39041c4dc51b59a61a65c69b6dc c139
def t258 : X 486658077 1623 6 := tP 0xc08e0d010f19821a25c29b6dc c131
def t259 : X 486659904 1623 6 := tP 0x1871dc21024d31335b38f3d441b4da59b61b65b c139
def c140 : X 494141469 1617 6 := xx ee
def t260 : X 494141469 1623 6 := tP 0x0 c140
def t261 : X 4527185 1623 5 := tP 0x710818c20c292310350392416496 c82
def t262 : X 289670225 1623 5 := tP 0x710819821829231c35839241649c59861c c82
def t263 : X 289738769 1623 5 := tP 0xc0501101981dc3504184d659c c81
def t264 : X 289739840 1623 5 := tP 0xc0501981dc28c3183584d659c c81
def t265 : X 340788500 1623 5 := tP 0x1a0c811421a29a31c3943da41651c59c c32
def c141 : X 5506389 1099 5 := xx ee
def t266 : X 116508 1623 5 := tP 0x31893923d4416494 c141
def t267 : X 5592384 1623 5 := tP 0x60c810a38f515 c84
def t268 : X 6656025 1623 5 := tP 0x208f11520c24f29241249a55b59c c87
def t269 : X 6657600 1623 5 := tP 0x8f0c911518f20c24f29230f3d541549a55b59c69b c87
def t270 : X 218104653 1623 5 := tP 0x30490890c411b19221325649659a61b65a6dc c86
def t271 : X 352408896 1623 5 := tP 0x1005c10a19021c3123934164934da59c61a65a c86
def t272 : X 425984025 1623 5 := tP 0x209b11521825b29249855b59861a69c c87
def t273 : X 425985600 1623 5 := tP 0x9b0c911519b21825b29249b59861a69c c87
def c142 : X 5858688 1414 5 := xx ee
def t274 : X 469763868 1623 5 := tP 0x870cd10e1c920d25029b35b41c4db51c59a69b6dc c142
def t275 : X 469876764 1623 5 := tP 0x1008e0d010f19c21a29b39c3da41b49a51c59b6dc c141
def t276 : X 469878528 1623 5 := tP 0x1dc21025c35b38f3db41c4da51b59c c142
def c143 : X 477102108 1553 5 := xx ee
def t277 : X 477102108 1623 5 := tP 0x0 c143
def t278 : X 477103872 1623 5 := tP 0x5c0d610a21c25635b3d541651b65a c85
def c144 : X 419534425 1623 5 := xx ee
def t279 : X 87360 1623 4 := tP 0x18c1d021028e34e c90
abbrev n1_f (k : ℕ) (s : St) : Bool := !noptF 494262109 356586313 137675796 0x7ffffffffffffffffffffffffffffffffffffffff 252608628017669405539241776836480426717692013103414713620553131120334982609540762175520 k s.ls s.pz s.ws
abbrev n1_k := kidsL 494262109 0x7ffffffffffffffffffffffffffffffffffffffff 252608628017669405539241776836480426717692013103414713620553131120334982609540762175520
abbrev n1_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffffff (mkInpwF 494262109 356586313 [(7722845,10),(494143325,10),(477103900,9),(357913941,9),(486659933,9),(494260253,9),(5592405,8),(7604061,8),(357827925,8),(469878556,8),(221565773,8),(426088025,8),(494262080,8),(5506389,7),(7341852,7),(289739857,7),(120669,7),(6657625,7),(7720989,7),(221564941,7),(357913920,7),(425985625,7),(426086425,7),(426088000,7),(486541149,7),(486658077,7),(486659904,7),(494141469,7),(4527185,6),(289670225,6),(289738769,6),(289739840,6),(340788500,6),(116508,6),(5592384,6),(6656025,6),(6657600,6),(218104653,6),(352408896,6),(425984025,6),(425985600,6),(469763868,6),(469876764,6),(469878528,6),(477102108,6),(477103872,6),(419534425,6),(87360,5)] (inpA 1623)) (fun l => reqIn 494262109 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffff 252608628017669405539241776836480426717692013103414713620553131120334982609540762175520 299849401714333166438426152094474569012962217202957040596706040552754053355552423684193 11 l)).map (fun l => (⟨0, Nat.sub 299849401714333166438426152094474569012962217202957040596706040552754053355552423684193 (sumC l), l⟩ : St)))
abbrev n1_I : List W := mkInpwF 494262109 356586313 [(7722845,10),(494143325,10),(477103900,9),(357913941,9),(486659933,9),(494260253,9),(5592405,8),(7604061,8),(357827925,8),(469878556,8),(221565773,8),(426088025,8),(494262080,8),(5506389,7),(7341852,7),(289739857,7),(120669,7),(6657625,7),(7720989,7),(221564941,7),(357913920,7),(425985625,7),(426086425,7),(426088000,7),(486541149,7),(486658077,7),(486659904,7),(494141469,7),(4527185,6),(289670225,6),(289738769,6),(289739840,6),(340788500,6),(116508,6),(5592384,6),(6656025,6),(6657600,6),(218104653,6),(352408896,6),(425984025,6),(425985600,6),(469763868,6),(469876764,6),(469878528,6),(477102108,6),(477103872,6),(419534425,6),(87360,5)] (inpA 1623)
abbrev n1_R : List St := [127].map (rootM 299849401714333166438426152094474569012962217202957040596706040552754053355552423684193 n1_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_e : n1_L = n1_R := by decide +kernel
abbrev n1_Y1 : List St := (n1_R).flatMap (n1_k 10)
def n1_h2 : (n1_Y1.take 4).all (n1_f 10) = true := by decide +kernel
def n1_h3 : ((n1_Y1.drop 4).take 14).all (n1_f 10) = true := by decide +kernel
def n1_h4 : (n1_Y1.drop 18).all (n1_f 10) = true := by decide +kernel
def n1_h1 : (n1_R).all (n1_f 11) = true := expand_refute _ _ _ _ _ 8 _ (by decide +kernel) (all_first n1_Y1 (n1_f 10) 4 n1_h2 (all_next n1_Y1 (n1_f 10) 4 14 n1_h3 n1_h4))
def n1_h0 : (n1_L).all (n1_f 11) = true := all_of_eq n1_e n1_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1_c : checkNodeS 390665163 494262109 356586313 137675796 0x7ffffffffffffffffffffffffffffffffffffffff 252608628017669405539241776836480426717692013103414713620553131120334982609540762175520 299849401714333166438426152094474569012962217202957040596706040552754053355552423684193 11 [(7722845,10),(494143325,10),(477103900,9),(357913941,9),(486659933,9),(494260253,9),(5592405,8),(7604061,8),(357827925,8),(469878556,8),(221565773,8),(426088025,8),(494262080,8),(5506389,7),(7341852,7),(289739857,7),(120669,7),(6657625,7),(7720989,7),(221564941,7),(357913920,7),(425985625,7),(426086425,7),(426088000,7),(486541149,7),(486658077,7),(486659904,7),(494141469,7),(4527185,6),(289670225,6),(289738769,6),(289739840,6),(340788500,6),(116508,6),(5592384,6),(6656025,6),(6657600,6),(218104653,6),(352408896,6),(425984025,6),(425985600,6),(469763868,6),(469876764,6),(469878528,6),(477102108,6),(477103872,6),(419534425,6),(87360,5)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n1_u : E 494262109 1623 11 [] := prove_rootFreeF n1_c (sm t233 (sm t236 (sm t237 (sm t238 (sm c132 (sm t241 (sm t242 (sm t243 (sm t244 (sm t239 (sm t245 (sm c134 (sm t246 (sm t247 (sm t248 (sm t249 (sm t240 (sm t250 (sm t251 (sm t252 (sm t253 (sm t254 (sm t255 (sm t256 (sm t257 (sm t258 (sm t259 (sm t260 (sm t261 (sm t262 (sm t263 (sm t264 (sm t265 (sm t266 (sm t267 (sm t268 (sm t269 (sm t270 (sm t271 (sm t272 (sm t273 (sm t274 (sm t275 (sm t276 (sm t277 (sm t278 (sm c144 (sm t279 ee)))))))))))))))))))))))))))))))))))))))))))))))) (rootsQ_all n1_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c145 : X 494262109 1623 11 := fin n1_u
def t280 : X 494262109 1751 11 := tP 0x0 c145
def v1623 : X 528349151 1623 12 := xx ee
def s1751 : X 528349151 1751 12 := fin (sp 2181570690 v1623 (zz (sm t280 ee)))
def t281 : X 511305630 1755 11 := tP 0x11873133533943d5416493619 c145
def v1691 : X 528349151 1691 12 := xx ee
def s1755 : X 528349151 1755 12 := fin (sp 1090785345 v1691 (zz (sm t281 ee)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c146 : X 494141469 849 8 := xx ee
def t282 : X 5592405 1117 8 := tP 0x100840d610a19621529831a39b41c49b51855859861a69c c146
def c147 : X 357913920 1116 7 := xx ee
def t283 : X 357913920 1117 7 := tP 0x0 c147
def c148 : X 357913941 1117 9 := xx (sm t282 (sm t283 ee))
def t284 : X 357913941 1629 9 := tP 0x0 c148
def t285 : X 469878556 1565 8 := tP 0x8e0d010f21a25c29b c115
def t286 : X 477103900 1565 8 := tP 0x940d611521a25c29b3943d5416 c115
def c149 : X 477218588 1565 9 := xx (sm t285 (sm t286 ee))
def t287 : X 477218588 1629 9 := tP 0x0 c149
def t288 : X 5592405 1613 8 := tP 0x100840d610a19621529831a39b41c49b51855859861a69c c146
def t289 : X 5592384 1613 6 := tP 0x190216392 c17
def c150 : X 7722845 1613 9 := xx (sm t288 (sm t289 ee))
def t290 : X 7722845 1629 9 := tP 0x0 c150
def t291 : X 486659933 1629 9 := tP 0xc08e0d010f19821a25c29b c118
def t292 : X 477103900 1625 8 := tP 0x940d611521a25c29b3943d5416 c115
def c151 : X 486659904 1606 7 := xx ee
def t293 : X 486541149 1625 7 := tP 0xc08e0cf11019821a25c29b3d0 c151
def c152 : X 494143325 1625 9 := xx (sm t292 (sm t293 ee))
def t294 : X 494143325 1629 9 := tP 0x0 c152
def t295 : X 357913920 1628 7 := tP 0x0 c147
def c153 : X 426088000 1628 7 := xx ee
def c154 : X 477218560 1564 7 := xx ee
def t296 : X 477218560 1628 7 := tP 0x0 c154
def t297 : X 486659904 1628 7 := tP 0xc08e0d010f19821a25c29b3d0 c117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c155 : X 494262080 1628 9 := xx (sm t295 (sm c153 (sm t296 (sm t297 ee))))
def t298 : X 494262080 1629 9 := tP 0x0 c155
def t299 : X 5592405 1629 8 := tP 0x100840d610a19621529831a39b41c49b51855859861a69c c146
def t300 : X 469878556 1629 8 := tP 0x8e0d010f21a25c29b c115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c156 : X 494262109 1629 11 := xx (sm t284 (sm t287 (sm t290 (sm t291 (sm t294 (sm t298 (sm t299 (sm t300 ee))))))))
def t301 : X 494262109 1757 11 := tP 0x0 c156
def v1629 : X 528349151 1629 12 := xx ee
def s1757 : X 528349151 1757 12 := fin (sp 2181570690 v1629 (zz (sm t301 ee)))
def t302 : X 469878556 1566 8 := tP 0x8e0d010f21a25c29b3943d5416 c128
def t303 : X 477103900 1566 8 := tP 0x940d611521a25c29b c128
def c157 : X 477218588 1566 9 := xx (sm t302 (sm t303 ee))
def t304 : X 477218588 1694 9 := tP 0x0 c157
def c158 : X 7987230 1676 7 := xx ee
def t305 : X 7987230 1678 7 := tP 0x0 c158
def t306 : X 6922266 1678 6 := tP 0x460c810a1962103133533933d34164954d5515 c1
def c159 : X 124830 1670 6 := xx ee
def t307 : X 124830 1678 6 := tP 0x0 c159
def t308 : X 5858710 1678 6 := tP 0x160560840d010a1d021229535839a41b4944dc51555a59a61c6dc c140
def c160 : X 7456540 1550 6 := xx ee
def t309 : X 7456540 1678 6 := tP 0x0 c160
def c161 : X 511180830 1681 6 := xx ee
def t310 : X 7866270 1678 6 := tP 0x530940d61151d921a25b29c6dc c161
def t311 : X 91542 1678 5 := tP 0x4308e0d010d1d421529635a39b41c51b55a59c6dc c143
def t312 : X 116508 1678 5 := tP 0x8e0d010f21425529639a3db41c51a55b59c6dc c143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c162 : X 7989150 1678 9 := xx (sm t305 (sm t306 (sm t307 (sm t308 (sm t309 (sm t310 (sm t311 (sm t312 ee))))))))
def t313 : X 7989150 1694 9 := tP 0x0 c162
def t314 : X 469878556 1686 8 := tP 0x8e0d010f21a25c29b3943d5416 c128
def t315 : X 503439390 1686 7 := tP 0x1a05a08e0c610e19c21028e3193503903d041a49b51a59c69b c35
def c163 : X 503441310 1686 9 := xx (sm t314 (sm t315 ee))
def t316 : X 503441310 1694 9 := tP 0x0 c163
def t317 : X 477103900 1683 8 := tP 0x0 c128
def c164 : X 6030807 1219 7 := xx ee
def t318 : X 7866270 1683 7 := tP 0x3189495 c164
def c165 : X 511182750 1683 9 := xx (sm t317 (sm t318 ee))
def t319 : X 511182750 1694 9 := tP 0x530940d61151d921a25c29b c165
def t320 : X 7987230 1692 7 := tP 0x0 c158
def t321 : X 443129882 1692 7 := tP 0x460c910a3133533d5416493619 c153
def c166 : X 477216796 1564 7 := xx ee
def t322 : X 477216796 1692 7 := tP 0x0 c166
def t323 : X 503439390 1692 7 := tP 0x1a05a08e0c610e19c21028e3193503903d041a49b51a59c69b c35
def c167 : X 511303710 1692 9 := xx (sm t320 (sm t321 (sm t322 (sm t323 ee))))
def t324 : X 511303710 1694 9 := tP 0x0 c167
def t325 : X 469878556 1694 8 := tP 0x8e0d010f21a25c29b3943d5416 c128
def t326 : X 477103900 1694 8 := tP 0x940d611521a25c29b c128
def t327 : X 7987230 1694 7 := tP 0x0 c158
def t328 : X 443129882 1694 7 := tP 0x460c910a3133533d5416493619 c153
def t329 : X 477216796 1694 7 := tP 0x0 c166
def t330 : X 503439390 1694 7 := tP 0x1a05a08e0c610e19c21028e3193503903d041a49b51a59c69b c35
def t331 : X 511180830 1694 7 := tP 0x160530940d611519c1d921a29b49555c c164
def c168 : X 221565773 335 7 := xx ee
def t332 : X 238609294 1694 7 := tP 0x1905909b0da1872093133533953d4493619 c168
def c169 : X 528220191 1745 7 := xx ee
def t333 : X 374957462 1694 7 := tP 0x1605c0840d010a1d621029235539841b4944da55859b61a69c6dc c169
def c170 : X 511305600 1694 7 := xx ee
def t334 : X 6922266 1694 6 := tP 0x460c810a1962103133533933d34164954d5515 c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c171 : X 511305630 1694 11 := xx (sm t304 (sm t313 (sm t316 (sm t319 (sm t324 (sm t325 (sm t326 (sm t327 (sm t328 (sm t329 (sm t330 (sm t331 (sm t332 (sm t333 (sm c170 (sm t334 ee))))))))))))))))
def t335 : X 511305630 1758 11 := tP 0x0 c171
def v1694 : X 528349151 1694 12 := xx ee
def s1758 : X 528349151 1758 12 := fin (sp 1090785345 v1694 (zz (sm t335 ee)))
def c172 : X 357912597 333 7 := xx ee
def t336 : X 119304199 845 7 := tP 0xc04408e10d3504d665c c172
def t337 : X 255590415 845 7 := tP 0x30440950cc11b3924184954d555859a61b65a69b6dc c172
def c173 : X 221564941 845 6 := xx ee
def t338 : X 3993615 845 6 := tP 0x580920cc35a3954db69b c173
def c174 : X 187478027 589 6 := xx ee
def t339 : X 187478027 845 6 := tP 0x0 c174
def c175 : X 238608398 781 6 := xx ee
def t340 : X 238608398 845 6 := tP 0x0 c175
def t341 : X 251719695 845 6 := tP 0x580920cc35b3934da55a c174
def t342 : X 255651840 845 6 := tP 0x580920cc31835b3954da c175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c176 : X 255651855 845 9 := xx (sm t336 (sm t337 (sm t338 (sm t339 (sm c173 (sm t340 (sm t341 (sm t342 ee))))))))
def t343 : X 255651855 1869 9 := tP 0x0 c176
def t344 : X 323825683 461 7 := tP 0x604710a c4
def t345 : X 357912597 461 7 := tP 0x0 c172
def t346 : X 374956054 461 7 := tP 0x1313353394416493619 c172
def c177 : X 6123543 461 6 := xx ee
def c178 : X 391999511 461 9 := xx (sm t344 (sm t345 (sm t346 (sm c177 ee))))
def t347 : X 391999511 1869 9 := tP 0xc05008e10d4d665c c178
def t348 : X 374956054 1805 7 := tP 0x1005008e10d3163563944134964d661c65c c172
def c179 : X 503439390 1797 7 := xx ee
def t349 : X 503439390 1805 7 := tP 0x0 c179
def c180 : X 511180830 1801 7 := xx ee
def t350 : X 511180830 1805 7 := tP 0x0 c180
def t351 : X 436314138 1805 6 := tP 0x480c910a34e65a c114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c181 : X 511303710 1805 9 := xx (sm t348 (sm t349 (sm t350 (sm t351 ee))))
def t352 : X 511303710 1869 9 := tP 0x0 c181
def c182 : X 520220703 1861 8 := xx ee
def t353 : X 520220703 1869 8 := tP 0x0 c182
def c183 : X 528220191 1865 8 := xx ee
def t354 : X 528220191 1869 8 := tP 0x0 c183
def c184 : X 460173339 1613 8 := xx ee
def t355 : X 460173339 1869 8 := tP 0x0 c184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c185 : X 494260253 1869 8 := xx ee
def t356 : X 119304199 1869 7 := tP 0xc04408e10d3504d665c c172
def t357 : X 255590415 1869 7 := tP 0x30440950cc11b3924184954d555859a61b65a69b6dc c172
def t358 : X 323825683 1869 7 := tP 0x604710a18c1d028d4d665c c4
def t359 : X 374956054 1869 7 := tP 0x1005008e10d3163563944134964d661c65c c172
def t360 : X 453095451 1869 7 := tP 0x60480c910a34e65a c151
def t361 : X 503439390 1869 7 := tP 0x0 c179
def t362 : X 511180830 1869 7 := tP 0x0 c180
def c186 : X 8253471 1869 7 := xx ee
def c187 : X 528347136 1868 7 := xx ee
def t363 : X 528347136 1869 7 := tP 0x0 c187
def t364 : X 436314138 1869 6 := tP 0x480c910a34e65a c114
def c188 : X 8253440 1868 6 := xx ee
def t365 : X 8253440 1869 6 := tP 0x0 c188
def t366 : X 3993615 1869 6 := tP 0x580920cc35a3954db69b c173
def t367 : X 6123543 1869 6 := tP 0xc05008e10d4d6 c177
def c189 : X 7188507 1613 6 := xx ee
def t368 : X 7188507 1869 6 := tP 0x0 c189
def c190 : X 7720989 1869 6 := xx ee
def c191 : X 7987230 1805 6 := xx ee
def t369 : X 7987230 1869 6 := tP 0x0 c191
def t370 : X 187478027 1869 6 := tP 0x0 c174
def t371 : X 221564941 1869 6 := tP 0x0 c173
def t372 : X 238608398 1869 6 := tP 0x0 c175
def t373 : X 251719695 1869 6 := tP 0x580920cc35b3934da55a c174
def t374 : X 255651840 1869 6 := tP 0x580920cc31835b3954da c175
def t375 : X 357912597 1869 6 := tP 0xc05008e1103504d665c c43
def c192 : X 385970199 453 6 := xx ee
def t376 : X 385970199 1869 6 := tP 0xc05008e10d65c c192
def t377 : X 391999488 1869 6 := tP 0x1004c08e10d3163523944134934d661c65c c192
def c193 : X 460062747 1609 6 := xx ee
def t378 : X 460062747 1869 6 := tP 0x0 c193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c194 : X 528347167 1869 11 := xx (sm t343 (sm t347 (sm t352 (sm t353 (sm t354 (sm t355 (sm c185 (sm t356 (sm t357 (sm t358 (sm t359 (sm t360 (sm t361 (sm t362 (sm c186 (sm t363 (sm t364 (sm t365 (sm t366 (sm t367 (sm t368 (sm c190 (sm t369 (sm t370 (sm t371 (sm t372 (sm t373 (sm t374 (sm t375 (sm t376 (sm t377 (sm t378 ee))))))))))))))))))))))))))))))))
def t379 : X 528347167 1871 11 := tP 0x0 c194
def v1869 : X 528349151 1869 12 := xx ee
def s1871 : X 528349151 1871 12 := fin (sp 4032 v1869 (zz (sm t379 ee)))
def c195 : X 5058579 197 7 := xx ee
def t380 : X 5058579 1095 7 := tP 0xc05010d4d6 c195
def t381 : X 5059776 1095 7 := tP 0xc05010d18c1d028d4d6 c195
def c196 : X 5059795 1095 8 := xx (sm t380 (sm t381 ee))
def t382 : X 5059795 1351 8 := tP 0x0 c196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c197 : X 357827925 331 8 := xx ee
def t383 : X 6030807 1351 8 := tP 0x80581141da2924dc61a c197
def t384 : X 5058579 453 7 := tP 0x0 c195
def c198 : X 6123543 453 8 := xx (sm t384 (sm c80 ee))
def t385 : X 6123543 1351 8 := tP 0xc05008e10d4d6 c198
def t386 : X 5059776 1350 7 := tP 0xc05010d18c1d028d4d6 c195
def t387 : X 5858688 1350 6 := tP 0x1c920934f38f4da51b59c c114
def c199 : X 6124992 1350 8 := xx (sm t386 (sm t387 ee))
def t388 : X 6124992 1351 8 := tP 0x0 c199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c200 : X 6125015 1351 10 := xx (sm t382 (sm t383 (sm t385 (sm t388 ee))))
def t389 : X 6125015 1879 10 := tP 0x0 c200
def v1367 : X 528349151 1367 12 := xx ee
def v1863 : X 528349151 1863 12 := xx ee
def s1879 : X 528349151 1879 12 := fin (sp 8726282760 v1367 (sp 1056964608 v1863 (zz (sm t389 ee))))
def t390 : X 5858710 1355 8 := tP 0x560840d010a1d020f2993543993d94194da51b59c65a69c c40
def c201 : X 511180830 920 7 := xx ee
def t391 : X 95703 1355 7 := tP 0x304c08e0d010d1931d421529631935a39b41c4dc51b55a59965c6dc c201
def c202 : X 6125015 1355 9 := xx (sm t390 (sm t391 ee))
def t392 : X 6125015 1867 9 := tP 0x0 c202
def t393 : X 5858710 1803 8 := tP 0x560840d010a1d020f2993543993d94194da51b59c65a69c c40
def c203 : X 5506389 329 6 := xx ee
def t394 : X 91542 1803 6 := tP 0x804810e18728d352394416 c203
def c204 : X 7989150 1803 9 := xx (sm t393 (sm t394 ee))
def t395 : X 7989150 1867 9 := tP 0x0 c204
def c205 : X 8255455 1867 10 := xx (sm t392 (sm t395 ee))
def t396 : X 8255455 1883 10 := tP 0x0 c205
def t397 : X 255651855 859 9 := tP 0x580920cc35b3954da c50
def c206 : X 119304647 347 7 := xx ee
def t398 : X 119304647 859 7 := tP 0x0 c206
def c207 : X 255652815 859 10 := xx (sm t397 (sm t398 ee))
def t399 : X 255652815 1883 10 := tP 0x0 c207
def t400 : X 374957462 1371 9 := tP 0x1c0560840d010a1dc21028c31a35439a3da4da51859b61965a69b c42
def t401 : X 6125015 1371 9 := tP 0x0 c202
def c208 : X 392000983 1371 10 := xx (sm t400 (sm t401 ee))
def t402 : X 392000983 1883 10 := tP 0x0 c208
def t403 : X 374957462 1819 9 := tP 0x1c0560840d010a1dc21028c31a35439a3da4da51859b61965a69b c42
def t404 : X 7989150 1819 9 := tP 0x0 c204
def c209 : X 511305630 1819 10 := xx (sm t403 (sm t404 ee))
def t405 : X 511305630 1883 10 := tP 0x0 c209
def t406 : X 255651855 1881 9 := tP 0x580920cc35b3954da c50
def c210 : X 7987230 1801 6 := xx ee
def t407 : X 7987230 1817 6 := tP 0x0 c210
def t408 : X 238608398 1817 6 := tP 0x4c0920d831835b3954da c46
def t409 : X 374956054 1817 6 := tP 0x5008e10d4d665c c45
def c211 : X 494143296 1354 6 := xx ee
def t410 : X 443129882 1817 6 := tP 0x460c810919621c2502903503d24144954d851b59c65a c211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c212 : X 511303710 1817 9 := xx (sm t407 (sm t408 (sm t409 (sm t410 ee))))
def t411 : X 511303710 1881 9 := tP 0x0 c212
def c213 : X 528347167 1881 10 := xx (sm t406 (sm t411 ee))
def t412 : X 528347167 1883 10 := tP 0x0 c213
def t413 : X 374957462 1883 9 := tP 0x1c0560840d010a1dc21028c31a35439a3da4da51859b61965a69b c42
def t414 : X 6125015 1883 9 := tP 0x0 c202
def t415 : X 7989150 1883 9 := tP 0x0 c204
def t416 : X 255651855 1883 9 := tP 0x580920cc35b3954da c50
def t417 : X 511303710 1883 9 := tP 0x0 c212
def c214 : X 460173339 1625 8 := xx ee
def t418 : X 460173339 1627 8 := tP 0x0 c214
def t419 : X 460175040 1627 8 := tP 0x60470c910a c214
def c215 : X 460175067 1627 9 := xx (sm t418 (sm t419 ee))
def t420 : X 460175067 1883 9 := tP 0x0 c215
def c216 : X 6030807 1475 7 := xx ee
def t421 : X 120669 1867 7 := tP 0x30431891c93123933d44164944d4 c216
def t422 : X 116508 1867 6 := tP 0x80c810e18928f3923d4416494 c24
def c217 : X 7722845 1867 8 := xx (sm t421 (sm t422 ee))
def t423 : X 7722845 1883 8 := tP 0x0 c217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c218 : X 486659933 1875 8 := xx ee
def t424 : X 486659933 1883 8 := tP 0x0 c218
def c219 : X 494262109 1883 9 := xx (sm t423 (sm t424 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c220 : X 520222687 1875 9 := xx ee
def t425 : X 520222687 1883 9 := tP 0x0 c220
def c221 : X 5592405 1359 6 := xx ee
def c222 : X 357827925 1355 6 := xx ee
def t426 : X 357827925 1359 6 := tP 0x0 c222
def t427 : X 357912597 1359 6 := tP 0xc05008e1103504d665c c43
def c223 : X 357913920 1358 6 := xx ee
def t428 : X 357913920 1359 6 := tP 0x0 c223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c224 : X 357913941 1359 8 := xx (sm c221 (sm t426 (sm t427 (sm t428 ee))))
def t429 : X 528220191 1883 8 := tP 0x1a0460940c811419c21629431839241a49b4d451555861965b69b c224
def c225 : X 5506389 1355 5 := xx ee
def t430 : X 7341852 1819 5 := tP 0x3189495 c225
def c226 : X 5592384 1358 5 := xx ee
def t431 : X 469763868 1819 5 := tP 0x860cc10e19a21c25029b31c39b49a51b59c c226
def t432 : X 477102108 1819 5 := tP 0x160940d611519c21a29b49555c c225
def t433 : X 477103872 1819 5 := tP 0x18820931a39b41c49451555a69b6dc c226
def c227 : X 477103900 1819 7 := xx (sm t430 (sm t431 (sm t432 (sm t433 ee))))
def t434 : X 477103900 1883 7 := tP 0x0 c227
def c228 : X 95703 1479 6 := xx ee
def t435 : X 357827925 1883 6 := tP 0x1a0481141981d821a29231c35239441649a51859c61a c228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c229 : X 494143325 1883 8 := xx (sm t434 (sm t435 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c230 : X 528222175 1883 9 := xx (sm t429 (sm c229 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c231 : X 528349120 1882 9 := xx ee
def t436 : X 528349120 1883 9 := tP 0x0 c231
def t437 : X 5858710 1883 8 := tP 0x560840d010a1d020f2993543993d94194da51b59c65a69c c40
def c232 : X 385971671 1363 8 := xx ee
def t438 : X 385971671 1883 8 := tP 0x0 c232
def t439 : X 460173339 1883 8 := tP 0x0 c214
def t440 : X 460175040 1883 8 := tP 0x60470c910a c214
def c233 : X 7720989 1865 6 := xx ee
def t441 : X 7720989 1881 6 := tP 0x0 c233
def c234 : X 369190294 1175 6 := xx ee
def t442 : X 486658077 1881 6 := tP 0x105a08e0c710e1dc21028e31035b38f41c61b65b69c c234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c235 : X 494260253 1881 8 := xx (sm t441 (sm t442 ee))
def t443 : X 494260253 1883 8 := tP 0x0 c235
def c236 : X 503441310 1811 8 := xx ee
def t444 : X 503441310 1883 8 := tP 0x0 c236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c237 : X 511182750 1819 8 := xx ee
def t445 : X 511182750 1883 8 := tP 0x0 c237
def c238 : X 494262080 1358 8 := xx ee
def t446 : X 511305600 1883 8 := tP 0x19c1dc21625031a35a3943d441649b4db51561969b c238
def t447 : X 95703 1883 7 := tP 0x304c08e0d010d1931d421529631935a39b41c4dc51b55a59965c6dc c201
def t448 : X 120669 1883 7 := tP 0x30431891c93123933d44164944d4 c216
def t449 : X 369190294 1883 7 := tP 0x1a05a0c810e1991c821a25a28d31c3593d965a69c c41
def c239 : X 477103900 1811 7 := xx ee
def t450 : X 469878556 1883 7 := tP 0x3943d5416 c239
def c240 : X 8128479 1867 7 := xx ee
def t451 : X 8128479 1883 7 := tP 0x0 c240
def c241 : X 8253471 1865 7 := xx ee
def t452 : X 8253471 1883 7 := tP 0x0 c241
def c242 : X 8255424 1866 7 := xx ee
def t453 : X 8255424 1883 7 := tP 0x0 c242
def t454 : X 119304647 1883 7 := tP 0x0 c206
def t455 : X 187478731 1883 7 := tP 0x1805909b0db1981d921b25b38f51569b c206
def c243 : X 528347136 1484 7 := xx ee
def t456 : X 238609294 1883 7 := tP 0x4c0900d21d621825c31235b39541c49c4da59861c c243
def c244 : X 323826899 1115 7 := xx ee
def t457 : X 323826899 1883 7 := tP 0x0 c244
def c245 : X 374957462 1431 7 := xx ee
def t458 : X 357913941 1883 7 := tP 0x118730d352394416493619 c245
def c246 : X 443131546 1563 7 := xx ee
def t459 : X 443131546 1883 7 := tP 0x0 c246
def c247 : X 374957462 1175 7 := xx ee
def t460 : X 520220703 1883 7 := tP 0x705a08e0c810e1dc21028e30e35b38f3d34d951b59a61b65b69b c247
def c248 : X 528222144 1882 7 := xx ee
def t461 : X 528222144 1883 7 := tP 0x0 c248
def t462 : X 528347136 1883 7 := tP 0x180920cc19c21625031a3583943d441249b4da51559c61965c6dc c168
def c249 : X 3994575 843 7 := xx ee
def t463 : X 3994575 1883 7 := tP 0x0 c249
def c250 : X 7190235 1611 7 := xx ee
def t464 : X 7190235 1883 7 := tP 0x0 c250
def c251 : X 255591375 859 7 := xx ee
def t465 : X 255591375 1883 7 := tP 0x0 c251
def t466 : X 255652800 1883 7 := tP 0x1805909b0da20938f51569b c249
def c252 : X 385971671 1479 7 := xx ee
def t467 : X 391906775 1883 7 := tP 0x1a0481141981d821a29231c35239441649c4dc619 c252
def c253 : X 391999511 1369 7 := xx ee
def t468 : X 391999511 1883 7 := tP 0x0 c253
def c254 : X 392000960 1370 7 := xx ee
def t469 : X 392000960 1883 7 := tP 0x0 c254
def c255 : X 453097179 1619 7 := xx ee
def t470 : X 453097179 1883 7 := tP 0x0 c255
def c256 : X 460064475 1627 7 := xx ee
def t471 : X 460064475 1883 7 := tP 0x0 c256
def t472 : X 494262080 1883 7 := tP 0x1871dc21025630d35b38f3d54164934da51561969b c170
def t473 : X 91542 1883 6 := tP 0x804810e18728d352394416 c203
def t474 : X 116508 1883 6 := tP 0x80c810e18928f3923d4416494 c24
def c257 : X 204522252 271 6 := xx ee
def t475 : X 8253440 1883 6 := tP 0x920cc2162503123523943d44164964da51559b c257
def c258 : X 520095680 1474 6 := xx ee
def t476 : X 51130563 1883 6 := tP 0x80491881c821824c29231235a49b4dc61b65b69b c258
def c259 : X 520093727 1473 6 := xx ee
def t477 : X 306783378 1883 6 := tP 0x1605c0840d010a1d63504184da59b61a69c6dc c259
def t478 : X 1864135 1883 6 := tP 0x404c08e10d1901d621931a35239441349c4dc59a65c69c c45
def c260 : X 2929355 587 6 := xx ee
def t479 : X 2929355 1883 6 := tP 0x0 c260
def t480 : X 3993615 1883 6 := tP 0x580920cc35a3954db69b c44
def c261 : X 3994560 842 6 := xx ee
def t481 : X 3994560 1883 6 := tP 0x0 c261
def c262 : X 5059795 1099 6 := xx ee
def t482 : X 5059795 1883 6 := tP 0x0 c262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c263 : X 528349151 1883 12 := xx (sm t396 (sm t399 (sm t402 (sm t405 (sm t412 (sm t413 (sm t414 (sm t415 (sm t416 (sm t417 (sm t420 (sm c219 (sm t425 (sm c230 (sm t436 (sm t437 (sm t429 (sm t423 (sm t438 (sm t439 (sm t440 (sm t424 (sm c229 (sm t443 (sm t444 (sm t445 (sm t446 (sm t447 (sm t448 (sm t449 (sm t450 (sm t434 (sm t451 (sm t452 (sm t453 (sm t454 (sm t455 (sm t456 (sm t457 (sm t458 (sm t459 (sm t460 (sm t461 (sm t462 (sm t463 (sm t464 (sm t465 (sm t466 (sm t467 (sm t468 (sm t469 (sm t470 (sm t471 (sm t472 (sm t473 (sm t474 (sm t475 (sm t476 (sm t477 (sm t478 (sm t479 (sm t480 (sm t481 (sm t482 ee))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def s1883 : X 528349151 1883 12 := tP 0x0 c263
def t483 : X 5059776 1612 7 := tP 0x1004c10d1901cc28d316352413 c195
def t484 : X 6657600 1612 6 := tP 0x1902162563923d2515 c1
def c264 : X 7190208 1612 8 := xx (sm t483 (sm t484 ee))
def t485 : X 7190208 1628 8 := tP 0x0 c264
def t486 : X 5059776 1116 7 := tP 0x1004c10d1901cc28d316352413 c195
def t487 : X 289739840 1116 5 := tP 0x1004c19c1d82903163524164964dc598 c81
def c265 : X 323826880 1116 8 := xx (sm t486 (sm t487 ee))
def t488 : X 323826880 1628 8 := tP 0x0 c265
def t489 : X 5059776 1628 7 := tP 0x1004c10d1901cc28d316352413 c195
def t490 : X 187478720 1628 7 := tP 0xc08f10d18c1cf24d31834e39b3d04194d451555665a69b6dc c172
def t491 : X 443131520 1628 7 := tP 0x1961d621c25035c3d24144954d851b59b65a6dc c14
def t492 : X 453097152 1628 7 := tP 0xc08d0d010f1981cc21925c29b30d35041965a c117
def t493 : X 460064448 1628 7 := tP 0x19c1c821624c31839241c49b4db51555c59861965c69b c5
def t494 : X 6657600 1628 6 := tP 0x1902162563923d2515 c1
def t495 : X 6923904 1628 6 := tP 0x1961d62503523d841b4954dc55859b61c6dc c8
def t496 : X 425985600 1628 6 := tP 0x19c21625631839241c49b51555861b6dc c1
def t497 : X 436315776 1628 6 := tP 0x19c1dc2503523d541649b619 c8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c266 : X 460175040 1628 10 := xx (sm t485 (sm t488 (sm t489 (sm t490 (sm c153 (sm t491 (sm t492 (sm t493 (sm t494 (sm t495 (sm t496 (sm t497 ee))))))))))))
def t498 : X 460175040 1885 10 := tP 0x0 c266
def v1884 : X 528349151 1884 12 := xx ee
def s1885 : X 528349151 1885 12 := fin (sp 4363141380 v1629 (sp 63 v1884 (zz (sm t498 ee))))
def t499 : X 460173339 1886 10 := tP 0x60470c910a c266
def v1630 : X 528349151 1630 12 := xx ee
def s1886 : X 528349151 1886 12 := fin (sp 4363141380 v1630 (sp 4032 v1884 (zz (sm t499 ee))))
def t500 : X 528347167 1935 11 := tP 0x13133523943d5416619 c194
def v1933 : X 528349151 1933 12 := xx ee
def s1935 : X 528349151 1935 12 := fin (sp 4032 v1933 (zz (sm t500 ee)))
def s1943 : X 528349151 1943 12 := tP 0x11873133523943d5416619 c263
def t501 : X 6125015 1947 10 := tP 0x1187313352394416 c200
def v1435 : X 528349151 1435 12 := xx ee
def v1931 : X 528349151 1931 12 := xx ee
def s1947 : X 528349151 1947 12 := fin (sp 8726282760 v1435 (sp 1056964608 v1931 (zz (sm t501 ee))))
def t502 : X 460175040 1949 10 := tP 0x1873133523d5416619 c266
def v1693 : X 528349151 1693 12 := xx ee
def v1948 : X 528349151 1948 12 := xx ee
def s1949 : X 528349151 1949 12 := fin (sp 4363141380 v1693 (sp 63 v1948 (zz (sm t502 ee))))
def t503 : X 460173339 1950 10 := tP 0x60470c910a1873133523d5416619 c266
def s1950 : X 528349151 1950 12 := fin (sp 4363141380 v1694 (sp 4032 v1948 (zz (sm t503 ee))))
def c267 : XT 4685632459 40802279446 389 7 := xx ee
def c268 : X 40086361408 350 8 := xx ee
def t504 : X 40086361408 862 8 := tP 0x0 c268
def c269 : X 44449502784 606 8 := xx ee
def t505 : X 44449502784 862 8 := tP 0x0 c269
def c270 : X 47721858816 798 8 := xx ee
def t506 : X 47721858816 862 8 := tP 0x0 c270
def c271 : X 48326104896 846 8 := xx ee
def t507 : X 48326104896 862 8 := tP 0x0 c271
def c272 : X 48812644160 862 10 := xx (sm t504 (sm t505 (sm t506 (sm t507 ee))))
def t508 : XT 8980599755 44030070784 716 6 := tP 0xc09211e1902162a33d241e51555e5a17a1863 c203
def t509 : XT 8980599755 45104078848 716 6 := tP 0x1308d11f1962102a33533d341f4954d651655f5a17e3863 c203
def c273 : XT 8980599755 46178086912 716 8 := xx (sm t508 (sm t509 ee))
def c274 : X 289670225 75 5 := xx ee
def t510 : XT 36897887179 36507296914 391 5 := tP 0x118735241661f723 c274
def c275 : XT 36897887179 36507312150 389 5 := xx ee
def t511 : XT 36897887179 36507312150 391 5 := tP 0x0 c275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c276 : XT 36897887179 36507313558 391 8 := xx (sm t510 (sm t511 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x991 : E 528349151 991 12 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760] := extRoot 991 5 12 528349151 [31,1984,126976,8126464,520093696,68736520257,137473040514,274946081028,549892162056] (fun w : ℕ => if w = 31 then 31 else if w = 1984 then 1984 else if w = 126976 then 126976 else if w = 8126464 then 8126464 else if w = 520093696 then 520093696 else if w = 17043521 then 68736520257 else if w = 34087042 then 137473040514 else if w = 68174084 then 274946081028 else if w = 136348168 then 549892162056 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1305675038739,1168235823107,7),(1511828578326,274877972482,7),(1511834345472,412321644544,7),(1786713317376,687199551488,7),(1924145350428,1099511628552,7),(1443109098816,1374389604672,7),(1924615112448,1649602986752,7),(1718412902400,618764697600,7),(1993359087424,356586304,10),(1855433060352,549760602112,8),(1236950672790,1236950647170,8),(1993358968640,69075993408,9)]) (by decide +kernel) (bc (tV 0x13133524164a54e45a8 c195) (bc (tV 0x7e58268e8 c267) (bc (tV 0x1a52262a83133653944164a54e6968 c26) (bc (tV 0x1a52272a83133653953e74164a54e85275689689e8 c26) (bc (tV 0x31894a75265a89a7 c16) (bc (tV 0x604810a34e4a44e65a8 c195) (bc (tV 0x804910a31a35b41c4a64e75a8 c195) (bc (tV 0x1a42272a831839b41c5155646276e8727928 c26) (bc (tV 0x7a48268678e8 c272) (bc (tV 0x7a47e58678e8 c273) (bc (tV 0x7e58e8 c276) (bc (tV 0x5c0a80d610a19c22825635b3a73d541649b4da5265665a86276676a49269a89e8 c167) ball_nil)))))))))))))
def v479 : X 528349151 479 12 := xx ee
def v735 : X 528349151 735 12 := xx ee
def v863 : X 528349151 863 12 := xx ee
def v927 : X 528349151 927 12 := xx ee
def s991 : X 528349151 991 12 := fin (sp 8726282760 v479 (sp 4363141380 v735 (sp 2181570690 v863 (sp 1090785345 v927 (sp 1056964608 s975 (sp 16515072 s983 (sp 258048 s987 (sp 4032 s989 (sp 63 s990 x991)))))))))
def t512 : X 357827925 1363 7 := tP 0x1a0481141981d821a29231c35239441649a51859c61a c20
def c277 : X 477103900 1299 7 := xx ee
def t513 : X 477103900 1363 7 := tP 0x0 c277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c278 : X 494143325 1363 9 := xx (sm t512 (sm t513 ee))
def c279 : X 56311678748 1307 8 := xx ee
def t514 : XT 1464406987 56311678748 1371 8 := tP 0x0 c279
def c280 : XT 1464406987 56915920733 1355 8 := xx ee
def t515 : XT 1464406987 56915920733 1371 8 := tP 0x0 c280
def c281 : XT 1464406987 57394857821 1363 8 := xx ee
def t516 : XT 1464406987 57394857821 1371 8 := tP 0x0 c281
def c282 : XT 1464406987 57402458141 1369 8 := xx ee
def t517 : XT 1464406987 57402458141 1371 8 := tP 0x0 c282
def t518 : XT 1464406987 57402459968 1371 8 := tP 0x1c0a20d610a19c22225631a3a03d442249b52369e8a3 c133
def t519 : XT 1464406987 56304338716 1371 7 := tP 0x490a311b20924d28e34e3a23db41c4e252056359a69b6dc7228a3 c158
def c283 : XT 1464406987 53039335001 1115 7 := xx ee
def t520 : XT 1464406987 53039335001 1371 7 := tP 0x0 c283
def t521 : XT 1464406987 52619904601 1371 6 := tP 0x10430a30c91151a31c921e2632923553a23d24164a355e59e7a28a3 c159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c284 : XT 1464406987 57402459997 1371 10 := xx (sm t514 (sm t515 (sm t516 (sm t517 (sm t518 (sm t519 (sm t520 (sm t521 ee))))))))
def c285 : X 57394974749 1365 8 := xx ee
def t522 : X 57394974749 1373 8 := tP 0x0 c285
def c286 : X 53039435801 1117 7 := xx ee
def t523 : X 53039435801 1373 7 := tP 0x0 c286
def c287 : X 56311791644 1309 7 := xx ee
def t524 : X 56311791644 1373 7 := tP 0x0 c287
def c288 : X 56916037661 1357 7 := xx ee
def t525 : X 56916037661 1373 7 := tP 0x0 c288
def c289 : X 57402458141 1369 7 := xx ee
def t526 : X 57402458141 1373 7 := tP 0x0 c289
def t527 : X 39946604557 1373 6 := tP 0x49e520563 c75
def t528 : X 52620005401 1373 6 := tP 0x100a20d639e3d25237a2 c137
def t529 : X 53039333401 1373 6 := tP 0x1c0a20d631839e3d241c49b5236226e271e7a2 c137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c290 : X 57402576925 1373 10 := xx (sm t522 (sm t523 (sm t524 (sm t525 (sm t526 (sm t527 (sm t528 (sm t529 ee))))))))
def t530 : X 7188507 1231 7 := tP 0x0 c53
def t531 : X 7190208 1231 7 := tP 0x60470c910a c53
def c291 : X 6657625 1103 6 := xx ee
def t532 : X 6657625 1231 6 := tP 0x0 c291
def t533 : X 6923930 1231 6 := tP 0x11873133533d5416493 c291
def c292 : X 7190235 1231 8 := xx (sm t530 (sm t531 (sm t532 (sm t533 ee))))
def t534 : X 460173339 1231 8 := tP 0x0 c57
def c293 : X 460175067 1231 9 := xx (sm c292 (sm t534 ee))
def t535 : XT 20791759819 54768023259 1487 9 := tP 0x61e65f6e37228a3 c293
def t536 : XT 20791759819 56908318557 1475 7 := tP 0x105e0a00e21231932142552964de5205635a265e6a06e2723 c201
def t537 : XT 20791759819 57982060446 1475 7 := tP 0x5f0a00e21231d32142552964df5205635a265f6a06e2723 c201
def c294 : XT 20791759819 59055802335 1475 8 := xx (sm t536 (sm t537 ee))
def t538 : XT 20791759819 59055802335 1479 8 := tP 0x0 c294
def c295 : X 7989150 1415 8 := xx ee
def t539 : XT 20791759819 57982183326 1479 8 := tP 0x4df5205635a28a3 c295
def c296 : XT 20791759819 59055929311 1479 9 := xx (sm t538 (sm t539 ee))
def t540 : XT 20791759819 59055929311 1487 9 := tP 0x0 c296
def t541 : XT 20791759819 59063928799 1487 9 := tP 0x11873133523943d541649379f c296
def t542 : XT 20791759819 54768021531 1485 8 := tP 0x61e65f6e37228a3 c57
def c297 : XT 20791759819 54765891603 1229 7 := xx ee
def t543 : XT 20791759819 54765891603 1485 7 := tP 0x0 c297
def c298 : XT 20791759819 59064053791 1485 9 := xx (sm t542 (sm t543 ee))
def t544 : XT 20791759819 59064053791 1487 9 := tP 0x0 c298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c299 : XT 20791759819 59061925335 1487 9 := xx ee
def t545 : XT 20791759819 59055802335 1487 8 := tP 0x0 c294
def c300 : XT 20791759819 54765892819 1231 8 := xx ee
def t546 : XT 20791759819 54765892819 1487 8 := tP 0x0 c300
def t547 : XT 20791759819 54768021531 1487 8 := tP 0x61e65f6e37228a3 c57
def t548 : XT 20791759819 54768023232 1487 8 := tP 0x60470c910a61e65f6e37228a3 c57
def t549 : XT 20791759819 56915920733 1487 8 := tP 0x11873523943d54164de5205635a27a0823 c295
def t550 : XT 20791759819 57982183326 1487 8 := tP 0x4df5205635a28a3 c295
def c301 : XT 20791759819 59061925312 1486 8 := xx ee
def t551 : XT 20791759819 59061925312 1487 8 := tP 0x0 c301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c302 : XT 20791759819 59064055775 1487 11 := xx (sm t535 (sm t540 (sm t541 (sm t544 (sm c299 (sm t545 (sm t546 (sm t547 (sm t548 (sm t549 (sm t550 (sm t551 ee))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x1503 : E 528349151 1503 12 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,17452565520] := extRoot 1503 5 12 528349151 [31,1984,126976,8126464,520093696,68736520257,137473040514,274946081028,550028510224] (fun w : ℕ => if w = 31 then 31 else if w = 1984 then 1984 else if w = 126976 then 126976 else if w = 8126464 then 8126464 else if w = 520093696 then 520093696 else if w = 17043521 then 68736520257 else if w = 34087042 then 137473040514 else if w = 68174084 then 274946081028 else if w = 272696336 then 550028510224 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1924145463324,274877972488,7),(1924145350428,824633721608,7),(1717993574400,1099515891712,7),(1786713317376,1099516411904,7),(1855433060352,1305674846208,8),(1993351366493,550108136265,9),(1649737318428,1649603051528,8),(2062087620510,550124913546,9),(1993358968669,69075993417,10),(1993359085597,356585481,10),(2130312034271,755919033291,11)]) (by decide +kernel) (bc (tV 0x5008e0d010f34f7e78268e89a7 c267) (bc (tV 0x860cc10e1a62272502a83273a84a65285a79e8 c26) (bc (tV 0x1609211519020c28f3163d24154a75245a8928 c16) (bc (tV 0x1008d10f1962132953503d04a74d65255565a8968 c16) (bc (tV 0x1a41e52682a79e8 c102) (bc (tV 0x4a45265685a79e8 c278) (bc (tV 0x5008e0d010f1dc21a29b34f3dc7e78e8 c276) (bc (tV 0x11874a55265685a76196659669a8 c278) (bc (tV 0x7a48268a78e8 c284) (bc (tV 0x7a48268a78e8 c290) (bc (tV 0x7a47e58268a78e8 c302) ball_nil))))))))))))
def v1247 : X 528349151 1247 12 := xx ee
def v1375 : X 528349151 1375 12 := xx ee
def v1439 : X 528349151 1439 12 := xx ee
def s1503 : X 528349151 1503 12 := fin (sp 17452565520 v479 (sp 4363141380 v1247 (sp 2181570690 v1375 (sp 1090785345 v1439 (sp 1056964608 s1487 (sp 16515072 s1495 (sp 258048 s1499 (sp 4032 s1501 (sp 63 s1502 x1503)))))))))
def c303 : XT 34750403531 51545464832 1164 6 := xx ee
def t552 : XT 34750403531 51545464832 1165 6 := tP 0x0 c303
def c304 : XT 34750403531 51539697686 1157 5 := xx ee
def t553 : XT 34750403531 51539697686 1165 5 := tP 0x0 c304
def c305 : XT 34750403531 51545464854 1165 8 := xx (sm t552 (sm t553 ee))
def t554 : X 5592405 1223 7 := tP 0x100840d610a19621529831a39b41c49b51855859861a69c c59
def t555 : X 6030807 1223 7 := tP 0x0 c164
def c306 : X 6123543 1221 7 := xx ee
def t556 : X 6123543 1223 7 := tP 0x0 c306
def t557 : X 6124992 1223 7 := tP 0x60470c810a38f515 c67
def c307 : X 6125015 1223 9 := xx (sm t554 (sm t555 (sm t556 (sm t557 ee))))
def t558 : X 119304199 1229 7 := tP 0x60470891981d925a38f51569b c103
def t559 : X 357912597 1229 7 := tP 0x60871091981dc25a31835a39a3dc41c4d651655665c69c6dc c103
def t560 : X 374956054 1229 7 := tP 0x460871091991dc25a31935a3993dc41c49a4dc51a55959961c69c6dc c103
def c308 : X 6123543 1229 6 := xx ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c309 : X 391999511 1229 9 := xx (sm t558 (sm t559 (sm t560 (sm c308 ee))))
def t561 : XT 3611890635 54766956544 1230 7 := tP 0x1004c08e10d3163523944134a24de52359f8a3 c306
def t562 : XT 3611890635 52618941760 1230 6 := tP 0x100a20d610a1902222963163954184955235635a262269e6e37228a3 c140
def t563 : XT 3611890635 53692949888 1230 6 := tP 0x160a20d010a1d62222903503924154944d85235635a269f6e37228a3 c140
def t564 : XT 3611890635 54760928704 1230 6 := tP 0x4c08e0d010d18c1ce21028d3133543954164de52356259f65e69f6e37228a3 c161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c310 : XT 3611890635 54766958016 1230 9 := xx (sm t561 (sm t562 (sm t563 (sm t564 ee))))
def c311 : X 60599420700 1559 8 := xx ee
def t565 : X 60599420700 1623 8 := tP 0x0 c311
def t566 : X 44241572685 1623 7 := tP 0xd0900d219321425531235b38f3e14154954da5215635a161b65b6a36de7237a1 c69
def t567 : X 52965758293 1623 7 := tP 0xd08f1121932142953103553923e241c4d452256359a61c6626a36de7a3 c69
def c312 : X 61203404637 1607 7 := xx ee
def t568 : X 61203404637 1623 7 := tP 0x0 c312
def c313 : X 61689825117 1619 7 := xx ee
def t569 : X 61689825117 1623 7 := tP 0x0 c313
def t570 : X 61689942045 1623 7 := tP 0xc08e0d010f19821a25c29b6dc862 c312
def t571 : X 61689943872 1623 7 := tP 0xc08e0d010f19821a25c29b3d0862 c313
def t572 : X 44241571853 1623 6 := tP 0x1809b0da38f49e521563 c75
def t573 : X 52613436757 1623 6 := tP 0x608a0c810818f21229430f3923d441549e5225636226a36de7a28a3 c75
def c314 : X 7987230 1669 6 := xx ee
def t574 : X 60599306012 1623 6 := tP 0x490a111b20924d28e34e3a23db41c4e252356159a69b6dc7228638a3 c314
def t575 : X 60599420672 1623 6 := tP 0x5c0a20d010a21c26229035b3a14224da52356159c6a27228638a3 c314
def c315 : X 61622818393 1623 6 := xx ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c316 : X 61689943901 1623 10 := xx (sm t565 (sm t566 (sm t567 (sm t568 (sm t569 (sm t570 (sm t571 (sm t572 (sm t573 (sm t574 (sm t575 (sm c315 ee))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x1759 : E 528349151 1759 12 [63,4032,258048,16515072,1056964608,1090785345,2181570690,8726282760,17452565520] := extRoot 1759 5 12 528349151 [31,1984,126976,8126464,520093696,68736520257,137473040514,275014255112,550028510224] (fun w : ℕ => if w = 31 then 31 else if w = 1984 then 1984 else if w = 126976 then 126976 else if w = 8126464 then 8126464 else if w = 520093696 then 520093696 else if w = 17043521 then 68736520257 else if w = 34087042 then 137473040514 else if w = 136348168 then 275014255112 else if w = 272696336 then 550028510224 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1443327115277,1374473420809,7),(1512063369230,1374490198026,7),(1924615112476,550091358984,8),(1924615227136,275213517568,8),(1649273298966,1099516411906,8),(1924145465116,1649267507976,8),(1993351483421,824986112009,9),(2062095482910,825007538186,9),(1855431995415,1855430660099,9),(1855431996864,206163218880,9),(1993351485277,352392009,10),(1580803616768,481154306048,9),(2062095484830,373818250,10)]) (by decide +kernel) (bc (tV 0x430830c431835b41a4a44e65a869b c195) (bc (tV 0x10430830c431935b41a4a54e65a869b c195) (bc (tV 0x5285665a79a89e8 c128) (bc (tV 0x8e0d010f21a25c29b3d05285675a69a8 c128) (bc (tV 0x8a78e8 c305) (bc (tV 0x6a86e67279a89e8 c115) (bc (tV 0xc05008e0d010f1981dc21a29b34f3d84a44e75285a661c9a79e8 c307) (bc (tV 0x130560940d31151991dc21a29b3163553944134a54e75285595a665c7269669a8 c307) (bc (tV 0x6246656a87279e8 c309) (bc (tV 0x7a47e58a78e8 c310) (bc (tV 0x7a48668a78e8 c316) (bc (tV 0x1805909b0da38f5156246656a66e89a8 c50) (bc (tV 0x11873133943d54166197a58668a78e8 c316) ball_nil))))))))))))))
def v1631 : X 528349151 1631 12 := xx ee
def v1695 : X 528349151 1695 12 := xx ee
def s1759 : X 528349151 1759 12 := fin (sp 17452565520 v735 (sp 8726282760 v1247 (sp 2181570690 v1631 (sp 1090785345 v1695 (sp 1056964608 s1743 (sp 16515072 s1751 (sp 258048 s1755 (sp 4032 s1757 (sp 63 s1758 x1759)))))))))
def c317 : XT 17570534347 51539608982 1283 6 := xx ee
def t576 : XT 17570534347 51539608982 1291 6 := tP 0x0 c317
def c318 : X 120640 836 5 := xx ee
def t577 : XT 17570534347 51544327314 1291 5 := tP 0x461081931c92132a33163933e34224d68a3 c318
def c319 : XT 17570534347 51545376150 1291 8 := xx (sm t576 (sm t577 ee))
def t578 : X 52618407955 1357 7 := tP 0xc04c09e1123103523a24164d6523 c306
def c320 : X 39730311175 333 6 := xx ee
def t579 : X 39730311175 1357 6 := tP 0x0 c320
def t580 : X 55840432150 1357 6 := tP 0x160530941163104967a2 c320
def c321 : X 56914346007 1353 6 := xx ee
def t581 : X 56914346007 1357 6 := tP 0x0 c321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c322 : X 56914440215 1357 9 := xx (sm t578 (sm t579 (sm t580 (sm t581 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x1887 : E 528349151 1887 12 [63,4032,258048,16515072,1056964608,1090785345,4363141380,8726282760,17452565520] := extRoot 1887 5 12 528349151 [31,1984,126976,8126464,520093696,68736520257,137507127556,275014255112,550028510224] (fun w : ℕ => if w = 31 then 31 else if w = 1984 then 1984 else if w = 126976 then 126976 else if w = 8126464 then 8126464 else if w = 520093696 then 520093696 else if w = 17043521 then 68736520257 else if w = 68174084 then 137507127556 else if w = 136348168 then 275014255112 else if w = 272696336 then 550028510224 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1717991976960,1168235892736,7),(1786706485270,137439019010,7),(1717986996243,1649267511299,7),(1717991976979,1099516416003,8),(1649273210262,549760532866,8),(1855431995415,1855430660099,9),(2061584304030,1649267442570,8),(1855431995415,4788227,9),(1580803616768,1443226980352,9),(1855431902679,68724195779,9)]) (by decide +kernel) (bc (tV 0x1004c10d3163524134a74e45a89e8 c195) (bc (tV 0x5008e10d7e78258e8967 c267) (bc (tV 0xc05010d4a44e75a8 c195) (bc (tV 0x60471091871d326828d3133523e44134a84d65679289e8 c102) (bc (tV 0x8a78e8 c319) (bc (tV 0xc05008e10d4d66246676a5728967 c178) (bc (tV 0x80480c61251891d22092542a64a65255a76266a5728967 c197) (bc (tV 0x7a48258a78e8 c322) (bc (tV 0x1805909b0da38f5156246686a66e59689a8 c176) (bc (tV 0x30530940d611218d1ce20f2903683a53e74244956656a76e4728925967 c212) ball_nil)))))))))))
def v1823 : X 528349151 1823 12 := xx ee
def s1887 : X 528349151 1887 12 := fin (sp 17452565520 v863 (sp 8726282760 v1375 (sp 4363141380 v1631 (sp 1090785345 v1823 (sp 1056964608 s1871 (sp 16515072 s1879 (sp 258048 s1883 (sp 4032 s1885 (sp 63 s1886 x1887)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x1951 : E 528349151 1951 12 [63,4032,258048,16515072,1056964608,2181570690,4363141380,8726282760,17452565520] := extRoot 1951 5 12 528349151 [31,1984,126976,8126464,520093696,68753563778,137507127556,275014255112,550028510224] (fun w : ℕ => if w = 31 then 31 else if w = 1984 then 1984 else if w = 126976 then 126976 else if w = 8126464 then 8126464 else if w = 520093696 then 520093696 else if w = 34087042 then 68753563778 else if w = 68174084 then 137507127556 else if w = 136348168 then 275014255112 else if w = 272696336 then 550028510224 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1305671921664,137439481856,7),(1717991976960,1168235892736,7),(1717991899155,1649272160259,7),(1305670086663,206158434307,7),(1717991976979,1099516416003,8),(1649267529045,549755883841,8),(1855431995415,1855430660099,9),(2061584303965,1649267442505,8),(1855431995415,4788227,9),(1580803616768,1443226980352,9),(1855425967575,68719546819,9)]) (by decide +kernel) (bc (tV 0x530941123134134944d47e48258e8 c267) (bc (tV 0x160531123104a74e45a89289e8 c195) (bc (tV 0x130561123163524134a44e75a89289e8 c195) (bc (tV 0x604808a1a42252a83253503a84244a45285a5968 c26) (bc (tV 0x60471091cc2682923e44134a85679289e8 c102) (bc (tV 0x11873133944168a78e8 c319) (bc (tV 0x130560941123163523944136246676a5728967 c178) (bc (tV 0x80d21251892122542a64a65255a76256a67289679a7 c197) (bc (tV 0x13133523944167a48258a78e8 c322) (bc (tV 0x1905809b0da3133523953d46246686a66e59289689a8 c176) (bc (tV 0x304c08e0d010d18f1d32142953163683a53e74244e45255686676a56e87249279e8 c212) ball_nil))))))))))))
def s1951 : X 528349151 1951 12 := fin (sp 17452565520 v927 (sp 8726282760 v1439 (sp 4363141380 v1695 (sp 2181570690 v1823 (sp 1056964608 s1935 (sp 16515072 s1943 (sp 258048 s1947 (sp 4032 s1949 (sp 63 s1950 x1951)))))))))
def t582 : XT 34750536651 34795949754 1671 7 := tP 0x108518720b6196a3 c117
def t583 : XT 34750536651 34527685290 1671 7 := tP 0x904909b10f15b1871cf21928d2cf3593d945861965a6a3723 c117
def c323 : XT 34750536651 34359979706 1671 7 := xx ee
def t584 : XT 34750536651 34762395192 1671 6 := tP 0xc611215518929b2d649b55b59c61c723 c8
def t585 : XT 34750536651 34527682602 1671 6 := tP 0x460c914a3523d5456619723 c8
def c324 : XT 34750536651 34359946418 1159 6 := xx ee
def t586 : XT 34750536651 34359946418 1671 6 := tP 0x0 c324
def t587 : XT 34750536651 34359971384 1671 6 := tP 0x431c934f c324
def t588 : XT 34750536651 34796187264 1671 6 := tP 0x704b0c910a24b28b3523d34154564d6556619663 c193
def c325 : XT 34750536651 34796187322 1671 9 := xx (sm t582 (sm t583 (sm c323 (sm t584 (sm t585 (sm t586 (sm t587 (sm t588 ee))))))))
def t589 : X 369190294 1799 7 := tP 0x5c0840d010a1d021329435539641b4da55659a69c6dc c180
def c326 : X 436315802 1543 7 := xx ee
def t590 : X 436315802 1799 7 := tP 0x0 c326
def c327 : X 477103900 1803 7 := xx ee
def t591 : X 469878556 1799 7 := tP 0x3943d5416 c327
def t592 : X 503318430 1799 7 := tP 0x4608c0ce1101891d220e25429b30e41a49b51a59c61b65c c5
def t593 : X 503439390 1799 7 := tP 0x0 c179
def t594 : X 436314138 1799 6 := tP 0x480c910a34e65a c114
def t595 : X 436315776 1799 6 := tP 0x1c834e65a c114
def t596 : X 469763868 1799 6 := tP 0x860cc10e18920c25029b39041a49b51a59c69b c1
def c328 : X 503441310 1799 9 := xx (sm t589 (sm t590 (sm t591 (sm t592 (sm t593 (sm t594 (sm t595 (sm t596 ee))))))))
def t597 : X 34863058878 1927 8 := tP 0x4608c0ce1101521891d420e25629b2d830e41a49b51a59c61a65e69c6e071e c268
def c329 : X 34863308862 1925 8 := xx ee
def t598 : X 34863308862 1927 8 := tP 0x0 c329
def t599 : X 34729058358 1415 6 := tP 0x4c08f11215335238f3d34144554d461965c6e3 c46
def t600 : X 34695499060 1415 6 := tP 0x805a10e14821a2922d339441645e4dc6a07227a2 c321
def c330 : X 34729061814 1415 8 := xx (sm t599 (sm t600 ee))
def t601 : X 34729061814 1927 8 := tP 0x0 c330
def c331 : X 34829750076 1799 8 := xx ee
def t602 : X 34829750076 1927 8 := tP 0x0 c331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c332 : X 34863312830 1927 10 := xx (sm t597 (sm t598 (sm t601 (sm t602 ee))))
def c333 : XT 34750403531 34369056803 205 7 := xx ee
def t603 : XT 34750403531 34369056803 1229 7 := tP 0x0 c333
def t604 : XT 34750403531 34372784177 1229 7 := tP 0xc0501101513504d6 c333
def t605 : XT 34750403531 34373050418 1229 7 := tP 0x130561131573163534164574934d6 c333
def c334 : XT 34750403531 34359947315 1221 5 := xx ee
def t606 : XT 34750403531 34359947315 1229 5 := tP 0x0 c334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c335 : XT 34750403531 34373316659 1229 9 := xx (sm t603 (sm t604 (sm t605 (sm t606 ee))))
def t607 : X 477103900 1867 7 := tP 0x0 c327
def c336 : X 453095451 1748 7 := xx ee
def t608 : X 486541149 1867 7 := tP 0x1805a09a0dc11b18c20d24f29031835a3db41c65a6dc c336
def t609 : X 469763868 1867 6 := tP 0x860cc10e18920c25029b39041a49b51a59c69b c1
def c337 : X 221512525 843 6 := xx ee
def t610 : X 221512525 1867 6 := tP 0x0 c337
def t611 : X 357827925 1867 6 := tP 0x0 c222
def c338 : X 425985625 1611 6 := xx ee
def t612 : X 425985625 1867 6 := tP 0x0 c338
def c339 : X 494141469 1865 6 := xx ee
def t613 : X 494141469 1867 6 := tP 0x0 c339
def c340 : X 494143296 1866 6 := xx ee
def t614 : X 494143296 1867 6 := tP 0x0 c340
def t615 : X 204473100 1867 5 := tP 0x90430950c911b20925b31b35539441a51b69b c80
def t616 : X 5506389 1867 5 := tP 0x0 c225
def t617 : X 7341852 1867 5 := tP 0x3189495 c225
def t618 : X 218104653 1867 5 := tP 0x30430830c419221325649b4d859a61a65b69b6dc c86
def c341 : X 5591061 333 5 := xx ee
def t619 : X 221511693 1867 5 := tP 0x30950c411b31b39241849555b59a61b69b c341
def c342 : X 4981971 1219 5 := xx ee
def t620 : X 419432025 1867 5 := tP 0x30431891c949b4d859c61b c342
def t621 : X 425984025 1867 5 := tP 0x70c810a3523954164d851b59c61c6dc c142
def t622 : X 425985600 1867 5 := tP 0x1872093523954164d851b59c61c6dc c142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c343 : X 494143325 1867 9 := xx (sm t607 (sm t608 (sm t609 (sm t610 (sm t611 (sm t612 (sm t613 (sm t614 (sm t615 (sm t616 (sm t617 (sm t618 (sm t619 (sm t620 (sm t621 (sm t622 ee))))))))))))))))
def t623 : X 528220191 1867 8 := tP 0x0 c183
def t624 : X 255590415 843 7 := tP 0x30440950cc11b3924184954d555859a61b65a69b6dc c172
def c344 : X 255591375 843 8 := xx (sm t624 (sm c337 ee))
def t625 : X 255591375 1867 8 := tP 0x0 c344
def c345 : X 511182750 1803 8 := xx ee
def t626 : X 511182750 1867 8 := tP 0x0 c345
def t627 : X 255590415 1867 7 := tP 0x30440950cc11b3924184954d555859a61b65a69b6dc c172
def t628 : X 503318430 1867 7 := tP 0x4608c0ce1101891d220e25429b30e41a49b51a59c61b65c c5
def t629 : X 511180830 1867 7 := tP 0x0 c180
def c346 : X 528222144 1866 7 := xx ee
def t630 : X 528222144 1867 7 := tP 0x0 c346
def c347 : X 391906775 1355 7 := xx ee
def t631 : X 391906775 1867 7 := tP 0x0 c347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c348 : X 528222175 1867 10 := xx (sm c343 (sm t623 (sm t625 (sm t626 (sm t627 (sm t607 (sm t608 (sm t628 (sm t629 (sm c240 (sm t630 (sm t631 ee))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x1999 : E 528349151 1999 12 [63,4032,258048,16515072,1090785345,2181570690,4363141380,8726282760,17452565520] := extRoot 1999 5 12 528349151 [68719476767,137438955456,274878033920,549763940352,17043521,34087042,68174084,136348168,272696336] (fun w : ℕ => if w = 31 then 68719476767 else if w = 1984 then 137438955456 else if w = 126976 then 274878033920 else if w = 8126464 then 549763940352 else if w = 17043521 then 17043521 else if w = 34087042 then 34087042 else if w = 68174084 then 68174084 else if w = 136348168 then 136348168 else if w = 272696336 then 272696336 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1443310387212,274945015816,7),(1305871385356,1168298214152,7),(1168600293398,69088641026,8),(1580950717976,1237219082760,8),(1580648653190,1374490198402,8),(1855511068997,1649351328065,8),(1580984280730,1512130544266,9),(1855902975772,1306009797384,9),(1581051406238,369165194,10),(1580917155222,137808118146,9),(1992869883923,1099516416003,9),(1855920015197,1855782388553,10)]) (by decide +kernel) (bc (tV 0x4312434f3e44266a46e67e68248e8926 c267) (bc (tV 0x90480890c812522524c32536542449b4da5a86a56e4 c195) (bc (tV 0x5a08e10e1dc21028e35c3904d951c59a69c8a48e8 c319) (bc (tV 0xa42253a66a8 c115) (bc (tV 0x11241871e42a53643a54a45255a6619664728925966 c197) (bc (tV 0x1242a55a7728 c197) (bc (tV 0x1642e54668e8 c325) (bc (tV 0x641e53673943d54165245655a7668 c328) (bc (tV 0x1642e54668e8 c332) (bc (tV 0x5c0840d010a1d020f2933683a43e64254da51a5645a669c6e8725925 c212) (bc (tV 0x1644665e78e8 c335) (bc (tV 0x641e54e7668 c348) ball_nil)))))))))))))
def v1991 : X 528349151 1991 12 := xx ee
def v1995 : X 528349151 1995 12 := xx ee
def v1997 : X 528349151 1997 12 := xx ee
def v1998 : X 528349151 1998 12 := xx ee
def s1999 : X 528349151 1999 12 := fin (sp 17452565520 s975 (sp 8726282760 s1487 (sp 4363141380 s1743 (sp 2181570690 s1871 (sp 1090785345 s1935 (sp 16515072 v1991 (sp 258048 v1995 (sp 4032 v1997 (sp 63 v1998 x1999)))))))))
def t632 : X 6123543 1733 7 := tP 0x0 c306
def t633 : X 3993615 1733 6 := tP 0x105808d0d331335a38f3d549a4db51569b c75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c349 : X 8253471 1733 9 := xx (sm t632 (sm t633 ee))
def c350 : X 392000960 1238 8 := xx ee
def t634 : X 392000960 1750 8 := tP 0x0 c350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c351 : X 460173339 1749 8 := xx ee
def t635 : X 460175040 1750 8 := tP 0x60470c910a c351
def c352 : X 511305600 1686 8 := xx ee
def t636 : X 511305600 1750 8 := tP 0x0 c352
def t637 : X 6124992 1750 7 := tP 0x60470c810a38f515 c67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c353 : X 528349120 1750 10 := xx (sm t634 (sm t635 (sm t636 (sm t637 ee))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2007 : E 528349151 2007 12 [63,4032,258048,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := extRoot 2007 5 12 528349151 [68719476767,137438955456,274878033920,550275907584,17043521,34087042,68174084,136348168,272696336] (fun w : ℕ => if w = 31 then 68719476767 else if w = 1984 then 137438955456 else if w = 126976 then 274878033920 else if w = 520093696 then 550275907584 else if w = 17043521 then 17043521 else if w = 34087042 then 34087042 else if w = 68174084 then 68174084 else if w = 136348168 then 136348168 else if w = 272696336 then 272696336 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1443113537553,1168235368449,7),(1305675302164,68723671296,7),(1443111407625,1099511631881,7),(1511829287104,1374390063296,7),(1443115933722,274882691082,8),(1580553291028,481040597248,8),(1236957923100,1236954776328,8),(1443116199963,4788235,9),(1855783699797,206514946369,9),(1993324998683,618798845963,10)]) (by decide +kernel) (bc (tV 0xc0501263664244d65a8 c195) (bc (tV 0x4808a12528d3a54245255a47e58248e8925 c267) (bc (tV 0xc08f0cf12618c20f2a43263e65155665a8 c16) (bc (tV 0x60471254265a8 c195) (bc (tV 0x4209510f21325528d3533d54134d45285645a66a66e4728926 c128) (bc (tV 0x500840d610a21029634e3963d45166666a46e87259269669a8 c40) (bc (tV 0x480c81141c92953553944165157e58e8 c276) (bc (tV 0xa43a6528 c349) (bc (tV 0xe42655686e79e8 c278) (bc (tV 0x60470c81092242642a43a65286a79e8 c353) ball_nil)))))))))))
def v2003 : X 528349151 2003 12 := xx ee
def v2005 : X 528349151 2005 12 := xx ee
def v2006 : X 528349151 2006 12 := xx ee
def s2007 : X 528349151 2007 12 := fin (sp 17452565520 s983 (sp 8726282760 s1495 (sp 4363141380 s1751 (sp 2181570690 s1879 (sp 1090785345 s1943 (sp 1056964608 v1991 (sp 258048 v2003 (sp 4032 v2005 (sp 63 v2006 x2007)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2011 : E 528349151 2011 12 [63,4032,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := extRoot 2011 5 12 528349151 [68719476767,137438955456,274886033408,550275907584,17043521,34087042,68174084,136348168,272696336] (fun w : ℕ => if w = 31 then 68719476767 else if w = 1984 then 137438955456 else if w = 8126464 then 274886033408 else if w = 520093696 then 550275907584 else if w = 17043521 then 17043521 else if w = 34087042 then 34087042 else if w = 68174084 then 68174084 else if w = 136348168 then 136348168 else if w = 272696336 then 272696336 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1443113803794,1168235888642,7),(1305670141204,68719542528,7),(1443111673866,1099512152074,7),(1443115667481,274882170889,8),(1511829287104,1374390063296,7),(1580553291028,481040597248,8),(1236950697756,1236950647560,8),(1443116199963,4788235,9),(1855795062166,206527594882,9),(1993324998683,618798845963,10)]) (by decide +kernel) (bc (tV 0x130561263163664244a64e45a89a8 c195) (bc (tV 0x4808a12528d3a54247e58248e8925 c267) (bc (tV 0x130530950d51261932152a43663d34a64d55155645a8926 c16) (bc (tV 0x208f11520c24f2924124945285645a66a86e47269289a8 c128) (bc (tV 0x70461251873133524265a8 c195) (bc (tV 0x560840d010a2162903543903d04166666a46e87259269669a8 c40) (bc (tV 0x480c810e1c928f34f7e58e8 c276) (bc (tV 0x10a43133523a63d5416528 c349) (bc (tV 0x10e41871e42653643a54124a45255685a46196656e79289689e8 c278) (bc (tV 0x60470c81091872242642a43133523a63d54165286196a79e8 c353) ball_nil)))))))))))
def v2009 : X 528349151 2009 12 := xx ee
def v2010 : X 528349151 2010 12 := xx ee
def s2011 : X 528349151 2011 12 := fin (sp 17452565520 s987 (sp 8726282760 s1499 (sp 4363141380 s1755 (sp 2181570690 s1883 (sp 1090785345 s1947 (sp 1056964608 v1995 (sp 16515072 v2003 (sp 4032 v2009 (sp 63 v2010 x2011)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c354 : X 8253471 1740 9 := xx ee
def c355 : XT 34758923211 34376247168 1932 8 := xx ee
def t638 : XT 35295794123 34376247168 1948 8 := tP 0x0 c355
def c356 : XT 35287405515 35400181632 1940 8 := xx ee
def t639 : XT 35295794123 35400181632 1948 8 := tP 0x0 c356
def c357 : XT 35295794123 35280086400 1436 8 := xx ee
def t640 : XT 35295794123 35280086400 1948 8 := tP 0x0 c357
def c358 : XT 35295794123 35348260480 1692 8 := xx ee
def t641 : XT 35295794123 35348260480 1948 8 := tP 0x0 c358
def c359 : XT 35295794123 35382347520 1820 8 := xx ee
def t642 : XT 35295794123 35382347520 1948 8 := tP 0x0 c359
def t643 : XT 35295794123 34374116736 1948 7 := tP 0x1961d62103133533934164524944d85185da61a723 c5
def t644 : XT 35295794123 34375181952 1948 7 := tP 0x1961d62102503133533933d34164524954d45585da61a723 c5
def t645 : XT 35295794123 35333056128 1948 7 := tP 0x19c1dc2102503193593993d941c45249b51959c61d69b6dc723 c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c360 : XT 35295794123 35416434560 1948 10 := xx (sm t638 (sm t639 (sm t640 (sm t641 (sm t642 (sm t643 (sm t644 (sm t645 ee))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2013 : E 528349151 2013 12 [63,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := extRoot 2013 5 12 528349151 [68719476767,137439080448,274886033408,550275907584,17043521,34087042,68174084,136348168,272696336] (fun w : ℕ => if w = 31 then 68719476767 else if w = 126976 then 137439080448 else if w = 8126464 then 274886033408 else if w = 520093696 then 550275907584 else if w = 17043521 then 17043521 else if w = 34087042 then 34087042 else if w = 68174084 then 68174084 else if w = 136348168 then 136348168 else if w = 272696336 then 272696336 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1511833281664,1236955365504,7),(1924435018816,1374678941760,7),(1511833015360,1374393798720,7),(1374391398848,274878435776,8),(1511833547968,1099516416192,8),(1236952445376,137439482304,8),(1511834613184,4788672,9),(2062095607680,2061958185856,10)]) (by decide +kernel) (bc (tV 0x160531261d62933104254934d65a8966 c195) (bc (tV 0x1c05812719c2983163524264984dc5a86277289a7 c195) (bc (tV 0x1004c12519028c3163524264964e65a89a8 c195) (bc (tV 0x4808e1141881c820c29230e3543924964d68a68e8 c319) (bc (tV 0x2683e55669689a8 c102) (bc (tV 0x4809410e18821328d31434e4965168a58e8 c319) (bc (tV 0x60470a80c810a2282a83a53e55265669689a8 c354) (bc (tV 0x4655e67678e8 c360) ball_nil)))))))))
def v2012 : X 528349151 2012 12 := xx ee
def s2013 : X 528349151 2013 12 := fin (sp 17452565520 s989 (sp 8726282760 s1501 (sp 4363141380 s1757 (sp 2181570690 s1885 (sp 1090785345 s1949 (sp 1056964608 v1997 (sp 16515072 v2005 (sp 258048 v2009 (sp 63 v2012 x2013)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2014 : E 528349151 2014 12 [4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := extRoot 2014 5 12 528349151 [68719478720,137439080448,274886033408,550275907584,17043521,34087042,68174084,136348168,272696336] (fun w : ℕ => if w = 1984 then 68719478720 else if w = 126976 then 137439080448 else if w = 8126464 then 274886033408 else if w = 520093696 then 550275907584 else if w = 17043521 then 17043521 else if w = 34087042 then 34087042 else if w = 68174084 then 68174084 else if w = 136348168 then 136348168 else if w = 272696336 then 272696336 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(1787008458770,1237252636674,7),(1786907770892,137506062344,7),(1786874208266,687228321802,7),(1924349820940,274945015816,7),(1924298702857,824650498057,7),(1511833014289,1374393798657,7),(1511835676699,4788235,9),(1511833546771,1099516416003,8),(1649737318428,1649603051528,8)]) (by decide +kernel) (bc (tV 0x1c0591273104254a74d95a865c725967 c195) (bc (tV 0x5a09b0da12734e38f3e74256a76e57e58278e8 c267) (bc (tV 0x460c82a831936839b3d94274a85195a565b6e7968 c26) (bc (tV 0x5a09b0da1273543954265275676a76e67e68278e8 c267) (bc (tV 0x60c82a831839b4275155685a69a79e8 c26) (bc (tV 0x1004c1253163524264a54e65a89689a8 c195) (bc (tV 0xa83a55269689a8 c354) (bc (tV 0x60471092682a83e55669689a8 c102) (bc (tV 0x5a08e0da10e1dc21028e35b38f3dc41a6dc7e78e8 c276) ball_nil))))))))))
def s2014 : X 528349151 2014 12 := fin (sp 17452565520 s990 (sp 8726282760 s1502 (sp 4363141380 s1758 (sp 2181570690 s1886 (sp 1090785345 s1950 (sp 1056964608 v1998 (sp 16515072 v2006 (sp 258048 v2010 (sp 4032 v2012 x2014)))))))))
def c361 : XT 4685632491 38654787636 1285 6 := xx ee
def c362 : XT 34750403531 38856035072 786 6 := xx ee
def c363 : XT 17570536395 25769807416 1539 6 := xx ee
def c364 : XT 39045501899 55840563200 1420 7 := xx ee
def c365 : XT 390798283 17193184384 1166 7 := xx ee
def c366 : XT 935924683 35058352169 601 7 := xx ee
def c367 : XT 399053771 18083041280 1372 8 := xx ee
def c368 : XT 54077756363 53700272146 1165 7 := xx ee
def c369 : XT 8980601803 42964987520 1678 8 := xx ee
def c370 : XT 390665195 2161642934 1419 8 := xx ee
def c371 : XT 2538150859 53692284096 1230 8 := xx ee
def c372 : XT 1472795627 53047722041 1625 8 := xx ee
def c373 : XT 21865501675 21475050804 1287 7 := xx ee
def c374 : XT 19718017995 66572251070 1927 9 := xx ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c375 : XT 3075019723 3942690859 725 8 := xx ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c376 : XT 390667211 55630052544 1246 9 := xx ee
def c377 : XT 927538155 56707206452 1303 7 := xx ee
def t646 : XT 927538155 56707206452 1815 7 := tP 0x0 c377
def c378 : XT 927538155 61069299256 1559 7 := xx ee
def t647 : XT 927538155 61069299256 1815 7 := tP 0x0 c378
def c379 : XT 927538155 65431392060 1815 9 := xx (sm t646 (sm t647 ee))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c380 : XT 2538148811 59978776000 1494 9 := xx ee
def c381 : XT 390796267 34359984188 1797 6 := xx ee
def t648 : XT 390796267 34359984188 1813 6 := tP 0x0 c381
def c382 : XT 390796267 34561245228 789 6 := xx ee
def t649 : XT 390796267 34561245228 1813 6 := tP 0x0 c382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c383 : XT 390796267 34829746236 1813 8 := xx (sm t648 (sm t649 ee))
def c384 : XT 2538148811 59978772480 1492 7 := xx ee
def t650 : XT 927536075 44711451241 855 7 := tP 0xd0ce15019925a2dc30e35b38f3df41a46161b65b69f6e072075e79f821862 c384
def c385 : XT 390667211 55616683200 1238 7 := xx ee
def t651 : XT 927536075 49073359725 855 7 := tP 0x708a0cc14d1981da21025129b2dd31a35b41a45b65a6dc7e0862 c385
def c386 : XT 927536075 49073544000 854 7 := xx ee
def t652 : XT 927536075 49073544000 855 7 := tP 0x0 c386
def t653 : XT 927536075 44711448617 855 6 := tP 0x1809b0dd15b38f3d149e52156369d75e7a1863 c75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c387 : XT 927536075 49073544045 855 9 := xx (sm t650 (sm t651 (sm t652 (sm t653 ee))))
def c388 : XT 49254437867 49085337645 861 8 := xx ee
def t654 : XT 66434307051 49085337645 1885 8 := tP 0x0 c388
def t655 : XT 65360565227 65431388220 1821 7 := tP 0x1005108e0d010f15119c1dd21a29b39c3dd41a45b49d4db51c59a6226636a06dd721821 c347
def t656 : XT 65360565227 65446871100 1821 7 := tP 0x160570940d611515719c1dd21a29b4954d755c5dd6226636a06e0721760821 c347
def c389 : XT 65360565227 65447116860 1821 8 := xx (sm t655 (sm t656 ee))
def t657 : XT 66434307051 65447116860 1885 8 := tP 0x0 c389
def c390 : XT 65897436139 65514491965 1869 8 := xx ee
def t658 : XT 66434307051 65514491965 1885 8 := tP 0x0 c390
def c391 : XT 66434175979 66537652285 1881 8 := xx ee
def t659 : XT 66434307051 66537652285 1885 8 := tP 0x0 c391
def c392 : XT 35295794123 35143738240 924 7 := xx ee
def t660 : XT 66434307051 48330362925 1885 7 := tP 0x70880c914d1de2212603133523953d445749965e6a06e175e7a0821 c392
def c393 : XT 49254306795 49085153325 857 7 := xx ee
def t661 : XT 66434307051 49085153325 1885 7 := tP 0x0 c393
def t662 : XT 66434307051 49085337600 1885 7 := tP 0x1de22026131e3523943d54574a04de6216617a0 c392
def t663 : XT 66434307051 56922427445 1885 7 := tP 0x100840d611616231539841a45b49851655659d5e061d6dd75e822862 c393
def t664 : XT 66434307051 65431388220 1885 7 := tP 0x1005108e0d010f15119c1dd21a29b39c3dd41a45b49d4db51c59a6226636a06dd721821 c347
def t665 : XT 66434307051 65446871100 1885 7 := tP 0x160570940d611515719c1dd21a29b4954d755c5dd6226636a06e0721760821 c347
def c394 : XT 62139339755 62174761017 1629 7 := xx ee
def t666 : XT 66434307051 62174761017 1885 7 := tP 0x0 c394
def c395 : XT 48180696043 47994552364 797 6 := xx ee
def t667 : XT 66434307051 47994552364 1885 6 := tP 0x0 c395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c396 : XT 66434307051 66537902141 1885 10 := xx (sm t654 (sm t657 (sm t658 (sm t659 (sm t660 (sm t661 (sm t662 (sm t663 (sm t664 (sm t665 (sm t666 (sm t667 ee))))))))))))
def c397 : X 54774414528 1230 6 := xx ee
def t668 : X 54774414528 1246 6 := tP 0x0 c397
def c398 : X 55630049280 1244 6 := xx ee
def t669 : X 55616683200 1246 6 := tP 0x1921d32962d73133564124574964d661965c79f7e2 c398
def t670 : X 55629843648 1246 6 := tP 0x18c1cd2902d13504d665c7e2 c398
def t671 : X 55630049280 1246 6 := tP 0x0 c398
def c399 : X 38177487040 222 5 := xx ee
def t672 : X 38177487040 1246 5 := tP 0x0 c399
def t673 : X 53448481856 1246 5 := tP 0x18c1d02902d13504d665c7e2 c399
def t674 : X 54539267200 1246 5 := tP 0x1931d62932d73163534164574934d661965c79f7e2 c399
def c400 : X 38177484800 220 4 := xx ee
def t675 : X 37590284480 1246 4 := tP 0x1981d92dd c400
def c401 : X 57394974720 1364 4 := xx ee
def t676 : X 38168312000 1246 4 := tP 0x18e1cf2d030f35a39a3df41945b61a65c69f6de71f76079f7e2822 c401
def t677 : X 38177343680 1246 4 := tP 0x18c1ce2cf3923de4184984da5db65c6df7607e2822 c401
def t678 : X 38177484800 1246 4 := tP 0x0 c400
def t679 : X 52626398272 1246 4 := tP 0x18d2932d830d3534194584d659d61d7e2 c400
def t680 : X 53435636800 1246 4 := tP 0x18e28f2da31038f3e241c45b61c6a26de760822 c401
def t681 : X 53448281152 1246 4 := tP 0x18c28d2d14d665c7e2 c400
def t682 : X 53448478720 1246 4 := tP 0x3923de41845249e59a5db6e2760822 c401
def t683 : X 53700406400 1246 4 := tP 0x1cc2922d83524194584d959d5d861965d79f7e2 c400
def t684 : X 54526160000 1246 4 := tP 0x1cc2922d33524174534d761965c79f7e2 c400
def t685 : X 54539062400 1246 4 := tP 0x1cc28e2cf3163e241c4dc5985da61c65b69c6df71f75e79f7e0822 c401
def t686 : X 54539264000 1246 4 := tP 0x3133533933df4194534df5985da65b69b6e275e7a27e0 c401
def t687 : X 54761045184 1246 4 := tP 0x1921d32972d831341945f4974d95e262275e7a2 c400
def t688 : X 54774205632 1246 4 := tP 0x18c1cd2912d835245e49e4d65995e261e75f7e2 c400
def t689 : X 54774411264 1246 4 := tP 0x35241845e5995df762 c400
def t690 : X 55616474304 1246 4 := tP 0x18c1ce28f2d038f3d065a69c6dd7e0822 c401
def t691 : X 55616679936 1246 4 := tP 0x34e3d165a6dd7e0 c401
def t692 : X 55629840384 1246 4 := tP 0x3133923d741649359761965a6dd79f7e0 c401
def c402 : X 221564928 340 3 := xx ee
def t693 : X 37581109440 1246 3 := tP 0x18e1cf2d23543943d145549e51f56361f6a36de79f7e3 c402
def t694 : X 37590141120 1246 3 := tP 0x18c1ce2cf3133923d749f4d451e5635e361f69e6e379f c402
def t695 : X 38168309760 1246 3 := tP 0x34e3d149e51f56365e69e6dd75f7a37e3 c402
def t696 : X 38177341440 1246 3 := tP 0x3133923d749f51e5635df61965f69f6dd75e7a3 c402
def t697 : X 52613553216 1246 3 := tP 0x18e28f2d230e38f3d241445549e52256361e6a26e3 c402
def t698 : X 52626395136 1246 3 := tP 0x3163923d74124574a251e56359e5e362269e6e37a2 c402
def t699 : X 53435436096 1246 3 := tP 0x18c28e2cf49e52256369c6dd71e7627a38a3 c402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c403 : X 55630052544 1246 9 := xx (sm t668 (sm t669 (sm t670 (sm t671 (sm t672 (sm t673 (sm t674 (sm t675 (sm t676 (sm t677 (sm t678 (sm t679 (sm t680 (sm t681 (sm t682 (sm t683 (sm t684 (sm t685 (sm t686 (sm t687 (sm t688 (sm t689 (sm t690 (sm t691 (sm t692 (sm t693 (sm t694 (sm t695 (sm t696 (sm t697 (sm t698 (sm t699 ee))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x2015 : E 528349151 2015 12 [63,4032,258048,16515072,1056964608,1090785345,2181570690,4363141380,8726282760,17452565520] := extRoot 2015 11 12 528349151 [68719476767,137438955456,274878033920,549763940352,1100031721472,2199040299073,4398080598146,8796161196292,17592322392584,35184644785168] (fun w : ℕ => if w = 31 then 68719476767 else if w = 1984 then 137438955456 else if w = 126976 then 274878033920 else if w = 8126464 then 549763940352 else if w = 520093696 then 1100031721472 else if w = 17043521 then 2199040299073 else if w = 34087042 then 4398080598146 else if w = 68174084 then 8796161196292 else if w = 136348168 then 17592322392584 else if w = 272696336 then 35184644785168 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cuts_cover (L := [(79233556758548,8864812564480,6),(79302477480704,70368811287296,6),(105827998699520,70368748441600,6),(88510839390208,18141958635520,6),(52982716565016,35321811042824,6),(105621835744532,35253091565824,6),(114624093052928,79439719890944,7),(80264684373248,70369079722240,6),(23639670390784,18691731750912,6),(22402549457536,4672924418688,6),(123214021789468,105621835744008,7),(88579407908873,88510686040073,7),(36146449556608,412321644672,7),(80333403930644,79233892286464,7),(41850166312979,37383400062979,7),(72086884450313,1649284218889,7),(42331202727936,6597074554880,7),(79852033298752,79714593018176,7),(36833997443072,550112399360,8),(38483259295061,35184724410689,8),(71880740479616,1374423089792,7),(110500923383826,109951167561730,7),(88648131913344,17729629782656,8),(5153966523798,68724195714,8),(85761906995207,13194139537411,7),(80402257544960,71606030304000,7),(13331582157710,8796093547402,8),(2680059680085,68719546689,8),(110363484697792,4535490252992,8),(108439339349184,2336466997440,8),(61710559872768,52776893678336,7),(36559136579584,275251789824,8),(108371040796697,2817787953161,8),(131941395334940,43980465111816,7),(44324062577940,44049184653568,7),(136820478306206,39582418666378,9),(124726253028888,1237219082760,8),(7765485465611,5497608474635,8),(114212094162112,137762508992,9),(133522413176604,1306005668616,9),(81638738391047,79439715110915,7),(7765488304139,3298585739275,8),(122458493515200,4398432457152,9),(122733377357248,2199413850560,9),(70712811438108,343932993544,8),(96757493121052,26388614676488,8),(100536812622669,1099595518793,9),(136133777674269,136133639999497,10),(114212094162112,323555520,9)]) (by decide +kernel) (bc (tV 0x16482b8ee c361) (bc (tV 0x2e582b8ee c362) (bc (tV 0x21024c2e63104a659a6e682d8ee c362) (bc (tV 0x9511216739b41849562782c8ee c361) (bc (tV 0x1642e586c8ad c363) (bc (tV 0x8416422428e42482d8ee c361) (bc (tV 0x46682b8ad8ee c364) (bc (tV 0x21a25c29c2e86dc72882b8ee c362) (bc (tV 0xd311516725929b2e86676e786a8ac c363) (bc (tV 0xc910f16c1c928d2ea34f3ec8658a696c9aaaac c363) (bc (tV 0x8d0ce1102112532943904644e45a482d8ac8eeb2d c364) (bc (tV 0xd0ce31034f3953d141546c4934d55155ac8278a48ee92c c364) (bc (tV 0x2e54665e78ad c365) (bc (tV 0x8d11134e41a46b4da52b59c72b8248a88ee92ba2b c364) (bc (tV 0x704a10b1d628b2ed3524164695ad5ea8a492d c365) (bc (tV 0x1645e77688ee c366) (bc (tV 0x1cc2922e941346a5ed8a79e9a6aaad c365) (bc (tV 0x18d21031134e39446b4934eb52b5ab8278a58ee96b c364) (bc (tV 0x5e77688ad c367) (bc (tV 0xc08e11019221429631441a49651a59c5ed61c7698a8a2d c367) (bc (tV 0x70c91653653d24a55655e66196657688ee966 c366) (bc (tV 0x5e77ea8ad8ee c368) (bc (tV 0x2e55e786c8ee c369) (bc (tV 0x1642e55e77ea c370) (bc (tV 0x430850cc1693123553974a95575eb6296eb76a8eeaab c366) (bc (tV 0x4911b20925b28d41c4db59a5eb69c7e58a88ee96ba2b c368) (bc (tV 0x4c08e0d01d22162573103954174954d855a5eb62b6ab72b76a8a596b c367) (bc (tV 0x11641a41e42e53243a54134e45255a45e67e9925 c370) (bc (tV 0x2e54667ea8ad8ee c371) (bc (tV 0x1872e53133524164677e98ad8ee c371) (bc (tV 0x1dc21c24b2ed35b42d46c4da59c5eb69b6ed72c8a596daec c365) (bc (tV 0x3133533944164935e66196667688ad c367) (bc (tV 0x1645e77a98ad8ee c372) (bc (tV 0x908910516c21225529749756c5ed62d6ec76b8eeaed c366) (bc (tV 0x16446682b8ad c373) (bc (tV 0x1642e54667ea82b86c8ad8ee c374) (bc (tV 0xa42253a66a886c8ad8ee c311) (bc (tV 0x1647687a97ea c375) (bc (tV 0x2e54665e77687a97ea8ad8ee c376) (bc (tV 0x1642e546676882b86c8ad8ee c379) (bc (tV 0x100510933144144664e65265a682b8a98eea6b c364) (bc (tV 0x11643133523d54a45646197687aa7e9a6a c375) (bc (tV 0x2e54667687a97ea82b8ad8ee c380) (bc (tV 0x1872e53133523944164674a55255a56197687aa7e982b8ad8eea6a c380) (bc (tV 0x1644668ee c383) (bc (tV 0x8f11b16c41a46b8eeaec c383) (bc (tV 0x1642e54667687a982b86c8ee c387) (bc (tV 0x1644665e77687a982b86c8ad8ee c396) (bc (tV 0x2e54665e77687a97ea8ad8ee c403) ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))
def s2015 : X 528349151 2015 12 := fin (sp 17452565520 s991 (sp 8726282760 s1503 (sp 4363141380 s1759 (sp 2181570690 s1887 (sp 1090785345 s1951 (sp 1056964608 s1999 (sp 16515072 s2007 (sp 258048 s2011 (sp 4032 s2013 (sp 63 s2014 x2015))))))))))
theorem main_refute : SubRefuteFrom TARGET_FULL 528349151 (inpA 2015) 12 := s2015
def W5 : List (List Bool) :=
  (List.range 36).map fun r => (List.range 10).map fun i => Nat.beq (if i < 5 then r / 6 else r % 6 + 5) i
lemma W5_len : W5.length = NM := by decide +kernel
lemma W5_wlen : ∀ w ∈ W5, w.length = 10 := by decide +kernel
lemma W5_cov : (List.range 10).all (fun i => (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains (beh W5 i)) = true := by decide +kernel
lemma W5_row : ∀ u v : Fin 5, W5[6 * u.val + v.val]? = some (PEqualNP.Represents.oneEach u v) := by decide +kernel
lemma M5_cov : ∀ r < 36, (528349151 : ℕ).testBit r = true → ∃ u v : Fin 5, r = 6 * u.val + v.val := by decide +kernel
lemma T5_eq : ∀ u v : Fin 5, (24724971 : ℕ).testBit (5 * u.val + v.val) = TARGET_FULL.testBit (6 * u.val + v.val) := by decide +kernel
lemma T5_proper : TARGET_FULL &&& 528349151 ≠ 0 ∧ TARGET_FULL &&& 528349151 ≠ 528349151 ∧ 528349151 &&& CELL_FULL = 528349151 ∧
    (INP_ALL.all fun u => Nat.beq (Nat.land u 528349151) 0 || (inpA 2015).contains u) = true := by decide +kernel
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (24724971 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  obtain ⟨p0, p1, p2, p3⟩ := T5_proper
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh W5 i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp W5_cov i (List.mem_range.mpr h)
      rw [List.contains_iff_mem] at hm
      by_cases hx0 : beh W5 i = 0
      · exact Or.inl hx0
      · by_cases hx1 : beh W5 i = CELL_FULL
        · exact Or.inr (Or.inl hx1)
        · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond W5_wlen (Nat.le_of_not_lt h))
  obtain ⟨t, ht⟩ : ∃ t, beh (stepAll C.gates W5) C.output = t := ⟨_, rfl⟩
  have hM : t &&& 528349151 = TARGET_FULL &&& 528349151 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_land, Nat.testBit_land]
    cases hr : (528349151 : ℕ).testBit r
    · rw [Bool.and_false, Bool.and_false]
    · have h36 : r < 36 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 528349151 < 2 ^ 36) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hc)))] at hr
        exact Bool.noConfusion hr
      obtain ⟨u, v, rfl⟩ := M5_cov r h36 hr
      have e : (W5.map (fun w => C.gates.foldl step w)).getD (6 * u.val + v.val) [] = C.gates.foldl step (PEqualNP.Represents.oneEach u v) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, W5_row u v]; rfl
      rw [← T5_eq u v, ← ht, beh_testBit, stepAll_eq, e]
      exact congrArg (· && true) (hrep u v)
  have h0 : t &&& 528349151 ≠ 0 := hM ▸ p0
  have h1 : t &&& 528349151 ≠ 528349151 := hM ▸ p1
  have hb := to_buildM C.gates hF (t := t) (fun e => h0 (by rw [e, Nat.zero_and])) (fun e => h1 (by rw [e, Nat.and_comm]; exact p2))
    10 W5 (avM CELL_FULL) W5_wlen W5_len hinv C.output ht
  obtain ⟨zs, hle, s, hsub, htr⟩ := compress_trace hb
  obtain ⟨m, hm, hb2⟩ := liveTrace_proj_submat p2 h0 h1 zs s (avMA 528349151 (inpA 2015)) htr (by
    intro w hw
    obtain ⟨hw1, _, _⟩ := Finset.mem_filter.mp (hsub hw)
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
  rw [hM] at hb2
  exact main_refute (build_mono hb2 (by have : C.gates.length = C.size := rfl; omega))
end CircP
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
 ⟨[⟨GateOp.or, [2, 5]⟩,
 ⟨GateOp.or, [3, 6]⟩,
 ⟨GateOp.and, [10, 11]⟩,
 ⟨GateOp.or, [7, 12]⟩,
 ⟨GateOp.or, [10, 11]⟩,
 ⟨GateOp.or, [1, 14]⟩,
 ⟨GateOp.or, [4, 14]⟩,
 ⟨GateOp.and, [13, 15]⟩,
 ⟨GateOp.or, [8, 17]⟩,
 ⟨GateOp.and, [16, 18]⟩,
 ⟨GateOp.or, [16, 18]⟩,
 ⟨GateOp.not, [19]⟩,
 ⟨GateOp.and, [20, 21]⟩], 22⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_124019__k13_aux
theorem PEqualNP.Outside.V_meta_124019__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124019__k13_aux.wit, PEqualNP.Outside.V_meta_124019__k13_aux.legal, PEqualNP.Outside.V_meta_124019__k13_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124019__k13_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
