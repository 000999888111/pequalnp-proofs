import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas), #142044 (Junko Tambo), and #142075 (Uwe Schwarz), Apache-2.0.
-/

namespace PEqualNP.Outside.V_meta_125346__k14_aux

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
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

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
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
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
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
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
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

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
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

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
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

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
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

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
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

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
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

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
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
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
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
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

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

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
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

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

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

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
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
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

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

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
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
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
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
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
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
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

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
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
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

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
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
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
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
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
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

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
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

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
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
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
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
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

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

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

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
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
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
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
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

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
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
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
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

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
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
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
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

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
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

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
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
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
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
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
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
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
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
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
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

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
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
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
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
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
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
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
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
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
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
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
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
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
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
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
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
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
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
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
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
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

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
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
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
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
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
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
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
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
def TARGET_FULL : ℕ := 7350883323

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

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

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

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
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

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
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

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
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (7350883323 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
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
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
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
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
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
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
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
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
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
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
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
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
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
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  exact hRoots l hl_root zs hzs_le hpor'

theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : a = true := boolAndL (boolAndL h)
theorem boolAnd41 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : b = true := boolAndR (boolAndL h)
theorem boolAnd42 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : c = true := boolAndL (boolAndR h)
theorem boolAnd43 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : d = true := boolAndR (boolAndR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  let L1 := (avList M A).map (permGateWord xs)
  let L2 := avList M' A'
  L1.all (fun x => L2.contains x) && L2.all (fun x => L1.contains x)

theorem mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', land_eq]
  have hne : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro h he; subst he; simp at h
    · intro h; cases hb : a.beq b
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
  simp only [hne]

theorem transportAFast (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportA xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem noptF_step1 (cell target ngoal m60 guard k : ℕ) (st0 : St)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsL cell m60 guard (k + 2) st0).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    !noptF cell target ngoal m60 guard (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

theorem prove_rootFreeExactStep1 {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit (k + 3) lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (h1 : !isGoalW target (mkInpwA M target lanes A) = true)
    (h2 : (kidsL M m60 guard (k + 2) ⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩).all
      (fun s => !noptF M target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    RootFree M A (k + 3) A := by
  apply prove_rootFreeExact hchk hL
  dsimp only
  split_ifs
  · exact noptF_step1 M target ngoal m60 guard k _ h1 h2
  · rfl

abbrev L0 : List (ℕ × ℕ) := []
abbrev I0 : List W := mkInpwA 1365 337 L0 INP_ALL
abbrev f0 (k : ℕ) (s : St) : Bool := !noptF 1365 337 1028 0xff 0 k s.ls s.pz s.ws
abbrev r0 : List St := (I0.sublists.filter (okRoot 0xff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L3 : List (ℕ × ℕ) := []
abbrev I3 : List W := mkInpwA 3380 304 L3 INP_ALL
abbrev f3 (k : ℕ) (s : St) : Bool := !noptF 3380 304 3076 0x1ff 0 k s.ls s.pz s.ws
abbrev r3 : List St := (I3.sublists.filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L23 : List (ℕ × ℕ) := [(3380,4)]
abbrev I23 : List W := mkInpwA 3445 369 L23 INP_ALL
abbrev f23 (k : ℕ) (s : St) : Bool := !noptF 3445 369 3076 0x7fff 32 k s.ls s.pz s.ws
abbrev r23 : List St := (I23.sublists.filter (okRoot 0x7fff 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L26 : List (ℕ × ℕ) := [(83220,4)]
abbrev I26 : List W := mkInpwA 87381 69969 L26 INP_ALL
abbrev f26 (k : ℕ) (s : St) : Bool := !noptF 87381 69969 17412 0x3ffff 32 k s.ls s.pz s.ws
abbrev r26 : List St := (I26.sublists.filter (okRoot 0x3ffff 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L27 : List (ℕ × ℕ) := [(91520,4)]
abbrev I27 : List W := mkInpwA 91542 65938 L27 INP_ALL
abbrev f27 (k : ℕ) (s : St) : Bool := !noptF 91542 65938 25604 0xfffff 32 k s.ls s.pz s.ws
abbrev r27 : List St := (I27.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L28 : List (ℕ × ℕ) := [(2470,4)]
abbrev I28 : List W := mkInpwA 158118 418 L28 INP_ALL
abbrev f28 (k : ℕ) (s : St) : Bool := !noptF 158118 418 157700 0xfffff 32 k s.ls s.pz s.ws
abbrev r28 : List St := (I28.sublists.filter (okRoot 0xfffff 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L29 : List (ℕ × ℕ) := [(3380,4)]
abbrev I29 : List W := mkInpwA 216372 65840 L29 INP_ALL
abbrev f29 (k : ℕ) (s : St) : Bool := !noptF 216372 65840 150532 0xfffff 32 k s.ls s.pz s.ws
abbrev r29 : List St := (I29.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L30 : List (ℕ × ℕ) := [(1365,4)]
abbrev I30 : List W := mkInpwA 352322901 335544657 L30 INP_ALL
abbrev f30 (k : ℕ) (s : St) : Bool := !noptF 352322901 335544657 16778244 0x3ffff 32 k s.ls s.pz s.ws
abbrev r30 : List St := (I30.sublists.filter (okRoot 0x3ffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L59 : List (ℕ × ℕ) := [(91542,6),(87381,5)]
abbrev I59 : List W := mkInpwA 95703 70099 L59 INP_ALL
abbrev f59 (k : ℕ) (s : St) : Bool := !noptF 95703 70099 25604 0xffffffff 2080 k s.ls s.pz s.ws
abbrev r59 : List St := (I59.sublists.filter (okRoot 0xffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L60 : List (ℕ × ℕ) := [(158118,5)]
abbrev I60 : List W := mkInpwA 162279 4579 L60 INP_ALL
abbrev f60 (k : ℕ) (s : St) : Bool := !noptF 162279 4579 157700 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r60 : List St := (I60.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L61 : List (ℕ × ℕ) := [(216372,6)]
abbrev I61 : List W := mkInpwA 220533 70001 L61 INP_ALL
abbrev f61 (k : ℕ) (s : St) : Bool := !noptF 220533 70001 150532 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r61 : List St := (I61.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L62 : List (ℕ × ℕ) := [(91542,6),(216372,6)]
abbrev I62 : List W := mkInpwA 224694 65970 L62 INP_ALL
abbrev f62 (k : ℕ) (s : St) : Bool := !noptF 224694 65970 158724 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev r62 : List St := (I62.sublists.filter (okRoot 0xfffffffff 2080 2080 6)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev L63 : List (ℕ × ℕ) := [(117469191,6),(234938382,6),(184594443,5),(218103821,4),(218157056,4)]
abbrev I63 : List W := mkInpwA 251719695 100700171 L63 INP_ALL
abbrev f63 (k : ℕ) (s : St) : Bool := !noptF 251719695 100700171 151019524 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r63 : List St := (I63.sublists.filter (okRoot 0x7ffffffff 545392672 579475488 6)).map (fun l => ⟨0, Nat.sub 579475488 (sumC l), l⟩)
abbrev L67 : List (ℕ × ℕ) := [(20401173696,6),(37581109440,5)]
abbrev I67 : List W := mkInpwA 54761045184 2147553472 L67 INP_ALL
abbrev f67 (k : ℕ) (s : St) : Bool := !noptF 54761045184 2147553472 52613491712 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r67 : List St := (I67.sublists.filter (okRoot 0x7ffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L69 : List (ℕ × ℕ) := [(22554169344,6),(20406153216,6),(7518027776,4),(23622410240,4),(7516221440,4)]
abbrev I69 : List W := mkInpwA 24702185472 6442782720 L69 INP_ALL
abbrev f69 (k : ℕ) (s : St) : Bool := !noptF 24702185472 6442782720 18259402752 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r69 : List St := (I69.sublists.filter (okRoot 0x7ffffffff 545392672 579479584 6)).map (fun l => ⟨0, Nat.sub 579479584 (sumC l), l⟩)
abbrev L79 : List (ℕ × ℕ) := [(40349356032,6),(620908581,6),(39728599077,6),(40349204517,6),(83906565,4),(5368729605,4),(5452615680,4),(5452595205,4)]
abbrev I79 : List W := mkInpwA 40349356069 4898951201 L79 INP_ALL
abbrev f79 (k : ℕ) (s : St) : Bool := !noptF 40349356069 4898951201 35450404868 0xfffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r79 : List St := (I79.sublists.filter (okRoot 0xfffffffff 142971416741920 156374986528865 7)).map (fun l => ⟨0, Nat.sub 156374986528865 (sumC l), l⟩)
abbrev L85 : List (ℕ × ℕ) := [(587348195,7),(117469639,7),(620910912,6),(620759397,6),(117469191,6),(162279,6),(158118,5),(587348160,6),(620908581,6)]
abbrev I85 : List W := mkInpwA 654473703 637538787 L85 INP_ALL
abbrev f85 (k : ℕ) (s : St) : Bool := !noptF 654473703 637538787 16934916 0xfffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev r85 : List St := (I85.sublists.filter (okRoot 0xfffffffffffffff 9150170671482912 9722125057927265 8)).map (fun l => ⟨0, Nat.sub 9722125057927265 (sumC l), l⟩)
abbrev L86 : List (ℕ × ℕ) := [(889409589,7),(872631604,7),(822287473,7),(220533,7),(352408896,6),(620759397,6),(620910912,6),(352322901,6),(620908581,6),(822287424,6)]
abbrev I86 : List W := mkInpwA 889412981 872485233 L86 INP_ALL
abbrev f86 (k : ℕ) (s : St) : Bool := !noptF 889412981 872485233 16927748 0xfffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev r86 : List St := (I86.sublists.filter (okRoot 0xfffffffffffffff 585610922974906400 622211605660571745 8)).map (fun l => ⟨0, Nat.sub 622211605660571745 (sumC l), l⟩)
abbrev L88 : List (ℕ × ℕ) := [(7516221895,7),(95703,7),(20401173715,7),(24696063447,7),(22548665685,7),(23622411670,7),(7516221447,6),(22548579669,6),(22548665664,6),(91542,6),(23622410262,6),(20401173696,6)]
abbrev I88 : List W := mkInpwA 24696157655 6442521043 L88 INP_ALL
abbrev f88 (k : ℕ) (s : St) : Bool := !noptF 24696157655 6442521043 18253636612 0xfffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev r88 : List St := (I88.sublists.filter (okRoot 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8)).map (fun l => ⟨0, Nat.sub 2548578736785701869665 (sumC l), l⟩)
abbrev L90 : List (ℕ × ℕ) := [(22548665685,7),(220533,7),(55834791220,7),(56908537152,7),(55834787892,6),(22548579669,6),(39728599077,6),(39728449893,6),(216372,6),(87381,5),(5368729605,4)]
abbrev I90 : List W := mkInpwA 56908537205 4295037297 L90 INP_ALL
abbrev f90 (k : ℕ) (s : St) : Bool := !noptF 56908537205 4295037297 52613499908 0xffffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev r90 : List St := (I90.sublists.filter (okRoot 0xffffffffffffffff 37479099070394009632 42145400170016544865 8)).map (fun l => ⟨0, Nat.sub 42145400170016544865 (sumC l), l⟩)
abbrev L92 : List (ℕ × ℕ) := [(2470,4)]
abbrev I92 : List W := mkInpwA 158118 418 L92 (inpA 4094)
abbrev f92 (k : ℕ) (s : St) : Bool := !noptF 158118 418 157700 0xfffff 32 k s.ls s.pz s.ws
abbrev r92 : List St := (I92.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L93 : List (ℕ × ℕ) := [(22548578325,4)]
abbrev I93 : List W := mkInpwA 22548579669 4294967633 L93 (inpA 4094)
abbrev f93 (k : ℕ) (s : St) : Bool := !noptF 22548579669 4294967633 18253612036 0xfffff 32 k s.ls s.pz s.ws
abbrev r93 : List St := (I93.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L94 : List (ℕ × ℕ) := [(1430,4)]
abbrev I94 : List W := mkInpwA 23622321558 6442451346 L94 (inpA 4094)
abbrev f94 (k : ℕ) (s : St) : Bool := !noptF 23622321558 6442451346 17179870212 0x3ffff 32 k s.ls s.pz s.ws
abbrev r94 : List St := (I94.sublists.filter (okRoot 0x3ffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L97 : List (ℕ × ℕ) := [(22548579669,7),(23622321558,6)]
abbrev I97 : List W := mkInpwA 24696063447 6442451411 L97 (inpA 4094)
abbrev f97 (k : ℕ) (s : St) : Bool := !noptF 24696063447 6442451411 18253612036 0xffffffff 2080 k s.ls s.pz s.ws
abbrev r97 : List St := (I97.sublists.filter (okRoot 0xffffffff 2080 2144 7)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L98 : List (ℕ × ℕ) := [(22900899861,7),(22548579669,7),(352322901,6)]
abbrev I98 : List W := mkInpwA 22900901205 4630511953 L98 (inpA 4094)
abbrev f98 (k : ℕ) (s : St) : Bool := !noptF 22900901205 4630511953 18270389252 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r98 : List St := (I98.sublists.filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l => ⟨0, Nat.sub 141409 (sumC l), l⟩)
abbrev L101 : List (ℕ × ℕ) := [(3380,4)]
abbrev I101 : List W := mkInpwA 216372 65840 L101 (inpA 4093)
abbrev f101 (k : ℕ) (s : St) : Bool := !noptF 216372 65840 150532 0xfffff 32 k s.ls s.pz s.ws
abbrev r101 : List St := (I101.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L103 : List (ℕ × ℕ) := [(216372,7),(87381,6)]
abbrev I103 : List W := mkInpwA 220533 70001 L103 (inpA 4093)
abbrev f103 (k : ℕ) (s : St) : Bool := !noptF 220533 70001 150532 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r103 : List St := (I103.sublists.filter (okRoot 0x7ffffffff 2080 2144 7)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L104 : List (ℕ × ℕ) := [(95703,8),(117469639,7),(318846144,6),(352408896,6),(352322901,6),(91542,7),(87381,6)]
abbrev I104 : List W := mkInpwA 385971671 369168851 L104 (inpA 4093)
abbrev f104 (k : ℕ) (s : St) : Bool := !noptF 385971671 369168851 16802820 0x7fffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r104 : List St := (I104.sublists.filter (okRoot 0x7fffffffffffff 2233928386592 2442285430945 9)).map (fun l => ⟨0, Nat.sub 2442285430945 (sumC l), l⟩)
abbrev L110 : List (ℕ × ℕ) := [(20401173696,7),(22548665664,7),(91520,4),(7516221440,4),(23622410240,4)]
abbrev I110 : List W := mkInpwA 24696157632 6442521024 L110 (inpA 4091)
abbrev f110 (k : ℕ) (s : St) : Bool := !noptF 24696157632 6442521024 18253636608 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r110 : List St := (I110.sublists.filter (okRoot 0x7ffffffff 545392672 596523040 7)).map (fun l => ⟨0, Nat.sub 596523040 (sumC l), l⟩)
abbrev L111 : List (ℕ × ℕ) := [(20401173696,7)]
abbrev I111 : List W := mkInpwA 54761045184 2147553472 L111 (inpA 4091)
abbrev f111 (k : ℕ) (s : St) : Bool := !noptF 54761045184 2147553472 52613491712 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r111 : List St := (I111.sublists.filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L112 : List (ℕ × ℕ) := [(45801971712,7),(38168309760,7),(11811205120,4),(688033792,4),(184594432,4)]
abbrev I112 : List W := mkInpwA 46892494848 2717945856 L112 (inpA 4091)
abbrev f112 (k : ℕ) (s : St) : Bool := !noptF 46892494848 2717945856 44174548992 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r112 : List St := (I112.sublists.filter (okRoot 0x7ffffffff 545392672 596523040 7)).map (fun l => ⟨0, Nat.sub 596523040 (sumC l), l⟩)
abbrev L113 : List (ℕ × ℕ) := [(620910912,6),(620908581,6),(553785408,4),(83906565,4)]
abbrev I113 : List W := mkInpwA 620910949 603984225 L113 (inpA 4091)
abbrev f113 (k : ℕ) (s : St) : Bool := !noptF 620910949 603984225 16926724 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev r113 : List St := (I113.sublists.filter (okRoot 0x7ffffffff 8521760 9320545 7)).map (fun l => ⟨0, Nat.sub 9320545 (sumC l), l⟩)
abbrev L121 : List (ℕ × ℕ) := [(20724842496,7)]
abbrev I121 : List W := mkInpwA 20724843712 2449735872 L121 (inpA 4087)
abbrev f121 (k : ℕ) (s : St) : Bool := !noptF 20724843712 2449735872 18275107840 0xfffffffff 32 k s.ls s.pz s.ws
abbrev r121 : List St := (I121.sublists.filter (okRoot 0xfffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L124 : List (ℕ × ℕ) := [(822287424,7),(587348160,7),(318846144,6),(855641280,5),(855846912,5)]
abbrev I124 : List W := mkInpwA 855850176 838930624 L124 (inpA 4079)
abbrev f124 (k : ℕ) (s : St) : Bool := !noptF 855850176 838930624 16919552 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r124 : List St := (I124.sublists.filter (okRoot 0x7ffffffff 545392672 596519009 8)).map (fun l => ⟨0, Nat.sub 596519009 (sumC l), l⟩)
abbrev L131 : List (ℕ × ℕ) := [(24696156183,8),(23622410262,7),(24696157632,7),(24696063447,7),(7516221447,7),(20401173696,6),(22548579669,6),(22548665664,6)]
abbrev I131 : List W := mkInpwA 24696157655 6442521043 L131 (inpA 4063)
abbrev f131 (k : ℕ) (s : St) : Bool := !noptF 24696157655 6442521043 18253636612 0xfffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r131 : List St := (I131.sublists.filter (okRoot 0xfffffffffffffff 142971416741920 156374970017953 9)).map (fun l => ⟨0, Nat.sub 156374970017953 (sumC l), l⟩)
abbrev L167 : List (ℕ × ℕ) := [(855850176,8),(822287473,7),(587348195,7),(587345955,5),(822086769,5)]
abbrev I167 : List W := mkInpwA 855850227 838930675 L167 (inpA 2047)
abbrev f167 (k : ℕ) (s : St) : Bool := !noptF 855850227 838930675 16919552 0x7fffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r167 : List St := (I167.sublists.filter (okRoot 0x7fffffffffffff 545392672 596514912 8)).map (fun l => ⟨0, Nat.sub 596514912 (sumC l), l⟩)
abbrev L168 : List (ℕ × ℕ) := [(587204800,4)]
abbrev I168 : List W := mkInpwA 587204835 570425571 L168 (inpA 2047)
abbrev f168 (k : ℕ) (s : St) : Bool := !noptF 587204835 570425571 16779264 0x3fff 32 k s.ls s.pz s.ws
abbrev r168 : List St := (I168.sublists.filter (okRoot 0x3fff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L170 : List (ℕ × ℕ) := [(855850227,9),(889412981,9),(654473703,9),(889412928,8),(620759397,6),(224694,7),(220533,7),(872631604,7),(822284337,6),(587204835,6)]
abbrev I170 : List W := mkInpwA 922975735 906039795 L170 (inpA 2047)
abbrev f170 (k : ℕ) (s : St) : Bool := !noptF 922975735 906039795 16935940 0x7ffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev r170 : List St := (I170.sublists.filter (okRoot 0x7ffffffffffffffffffffff 585610922974906400 658807820506503265 10)).map (fun l => ⟨0, Nat.sub 658807820506503265 (sumC l), l⟩)
abbrev L171 : List (ℕ × ℕ) := [(20401172499,6)]
abbrev I171 : List W := mkInpwA 20406153235 2147815443 L171 (inpA 3966)
abbrev f171 (k : ℕ) (s : St) : Bool := !noptF 20406153235 2147815443 18258337792 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r171 : List St := (I171.sublists.filter (okRoot 0x7ffffffff 32 34 8)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L172 : List (ℕ × ℕ) := [(20724842496,7),(20406076608,6),(323749056,6)]
abbrev I172 : List W := mkInpwA 20724843712 2449735872 L172 (inpA 3959)
abbrev f172 (k : ℕ) (s : St) : Bool := !noptF 20724843712 2449735872 18275107840 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev r172 : List St := (I172.sublists.filter (okRoot 0xfffffffff 133152 141473 8)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
abbrev L185 : List (ℕ × ℕ) := [(323826880,9),(323749075,8),(323825683,8)]
abbrev I185 : List W := mkInpwA 323826899 302321875 L185 (inpA 3519)
abbrev f185 (k : ℕ) (s : St) : Bool := !noptF 323826899 302321875 21505024 0x3ffffffffffff 133152 k s.ls s.pz s.ws
abbrev r185 : List St := (I185.sublists.filter (okRoot 0x3ffffffffffff 133152 137312 9)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
abbrev L187 : List (ℕ × ℕ) := [(323825683,8),(119275527,7),(357826581,7),(117469191,7),(357912576,7)]
abbrev I187 : List W := mkInpwA 391999511 369430547 L187 (inpA 3519)
abbrev f187 (k : ℕ) (s : St) : Bool := !noptF 391999511 369430547 22568964 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r187 : List St := (I187.sublists.filter (okRoot 0x7fffffffffffffff 545392672 579479713 9)).map (fun l => ⟨0, Nat.sub 579479713 (sumC l), l⟩)
abbrev L189 : List (ℕ × ℕ) := [(7516221895,8),(7516221888,6),(37581109440,6),(7516221447,7),(39728599077,6),(39728601408,6),(39728449893,6)]
abbrev I189 : List W := mkInpwA 41876093415 6442455523 L189 (inpA 3519)
abbrev f189 (k : ℕ) (s : St) : Bool := !noptF 41876093415 6442455523 35433637892 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r189 : List St := (I189.sublists.filter (okRoot 0x7fffffffffffffff 2233928386592 2443358910689 9)).map (fun l => ⟨0, Nat.sub 2443358910689 (sumC l), l⟩)
abbrev L193 : List (ℕ × ℕ) := [(38168309795,8),(620908581,7),(40349356032,7),(7516221447,7),(117469191,7),(40349204517,6)]
abbrev I193 : List W := mkInpwA 42530402343 7079989283 L193 (inpA 3519)
abbrev f193 (k : ℕ) (s : St) : Bool := !noptF 42530402343 7079989283 35450413060 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r193 : List St := (I193.sublists.filter (okRoot 0x7fffffffffffffff 34905131040 38160443553 9)).map (fun l => ⟨0, Nat.sub 38160443553 (sumC l), l⟩)
abbrev L196 : List (ℕ × ℕ) := [(53448478720,8),(20724842496,7),(20406153216,6),(38168309760,7),(38177341440,7),(323825664,7)]
abbrev I196 : List W := mkInpwA 55630049280 2986676224 L196 (inpA 3519)
abbrev f196 (k : ℕ) (s : St) : Bool := !noptF 55630049280 2986676224 52643373056 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r196 : List St := (I196.sublists.filter (okRoot 0x7fffffffffffffff 34905131040 37086705825 9)).map (fun l => ⟨0, Nat.sub 37086705825 (sumC l), l⟩)
abbrev L198 : List (ℕ × ℕ) := [(22906404864,7),(22554083349,6),(357826581,6)]
abbrev I198 : List W := mkInpwA 22906404885 4630773777 L198 (inpA 3063)
abbrev f198 (k : ℕ) (s : St) : Bool := !noptF 22906404885 4630773777 18275631108 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev r198 : List St := (I198.sublists.filter (okRoot 0xfffffffff 133152 141473 8)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
abbrev L201 : List (ℕ × ℕ) := [(687868480,4),(419432000,4),(688033792,4)]
abbrev I201 : List W := mkInpwA 956538432 805409344 L201 (inpA 3503)
abbrev f201 (k : ℕ) (s : St) : Bool := !noptF 956538432 805409344 151129088 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r201 : List St := (I201.sublists.filter (okRoot 0x7ffffffff 133152 145635 7)).map (fun l => ⟨0, Nat.sub 145635 (sumC l), l⟩)
abbrev LM2015 : List (ℕ × ℕ) := [(40349356069,9)]
abbrev IM2015 : List W := mkInpwA 68719476735 7350883323 LM2015 (inpA 2015)
abbrev LM2031 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM2031 : List W := mkInpwA 68719476735 7350883323 LM2031 (inpA 2031)
abbrev LM2039 : List (ℕ × ℕ) := [(40358903845,9)]
abbrev IM2039 : List W := mkInpwA 68719476735 7350883323 LM2039 (inpA 2039)
abbrev LM2043 : List (ℕ × ℕ) := [(922975735,11)]
abbrev IM2043 : List W := mkInpwA 68719476735 7350883323 LM2043 (inpA 2043)
abbrev LM2045 : List (ℕ × ℕ) := [(922975735,11)]
abbrev IM2045 : List W := mkInpwA 68719476735 7350883323 LM2045 (inpA 2045)
abbrev LM2046 : List (ℕ × ℕ) := [(922975735,11)]
abbrev IM2046 : List W := mkInpwA 68719476735 7350883323 LM2046 (inpA 2046)
abbrev LM2047 : List (ℕ × ℕ) := [(922975735,11)]
abbrev IM2047 : List W := mkInpwA 68719476735 7350883323 LM2047 (inpA 2047)
abbrev LM3039 : List (ℕ × ℕ) := [(24696157655,10)]
abbrev IM3039 : List W := mkInpwA 68719476735 7350883323 LM3039 (inpA 3039)
abbrev LM3055 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM3055 : List W := mkInpwA 68719476735 7350883323 LM3055 (inpA 3055)
abbrev LM3063 : List (ℕ × ℕ) := [(22906404885,9)]
abbrev IM3063 : List W := mkInpwA 68719476735 7350883323 LM3063 (inpA 3063)
abbrev LM3067 : List (ℕ × ℕ) := [(20719940800,9)]
abbrev IM3067 : List W := mkInpwA 68719476735 7350883323 LM3067 (inpA 3067)
abbrev LM3069 : List (ℕ × ℕ) := [(385971671,10)]
abbrev IM3069 : List W := mkInpwA 68719476735 7350883323 LM3069 (inpA 3069)
abbrev LM3070 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM3070 : List W := mkInpwA 68719476735 7350883323 LM3070 (inpA 3070)
abbrev LM3071 : List (ℕ × ℕ) := [(385971671,10)]
abbrev IM3071 : List W := mkInpwA 68719476735 7350883323 LM3071 (inpA 3071)
abbrev LM3487 : List (ℕ × ℕ) := [(16106188815,8),(16110059535,8),(65447116800,10),(55630049280,10)]
abbrev IM3487 : List W := mkInpwA 68719476735 7350883323 LM3487 (inpA 3487)
abbrev LM3503 : List (ℕ × ℕ) := [(732695232,8),(766771245,8),(460173312,8),(956538432,8)]
abbrev IM3503 : List W := mkInpwA 68719476735 7350883323 LM3503 (inpA 3503)
abbrev LM3511 : List (ℕ × ℕ) := [(46903590912,8),(443131520,9),(49404185518,10),(749734700,9)]
abbrev IM3511 : List W := mkInpwA 68719476735 7350883323 LM3511 (inpA 3511)
abbrev LM3515 : List (ℕ × ℕ) := [(46892494848,8),(49392315310,10),(477218560,9)]
abbrev IM3515 : List W := mkInpwA 68719476735 7350883323 LM3515 (inpA 3515)
abbrev LM3517 : List (ℕ × ℕ) := [(973319808,9),(477103900,9),(749734700,9),(49392315310,10),(1006882560,9)]
abbrev IM3517 : List W := mkInpwA 68719476735 7350883323 LM3517 (inpA 3517)
abbrev LM3518 : List (ℕ × ℕ) := [(42530402343,10),(32220120990,10),(443131546,10),(42540466215,10),(903303221,10)]
abbrev IM3518 : List W := mkInpwA 68719476735 7350883323 LM3518 (inpA 3518)
abbrev LM3519 : List (ℕ × ℕ) := [(973319808,9),(749734700,9),(477218560,9),(32723435550,10),(41876093415,10)]
abbrev IM3519 : List W := mkInpwA 68719476735 7350883323 LM3519 (inpA 3519)
abbrev LM3551 : List (ℕ × ℕ) := [(47983017984,7),(45812809728,7),(15032442894,7)]
abbrev IM3551 : List W := mkInpwA 68719476735 7350883323 LM3551 (inpA 3551)
abbrev LM3567 : List (ℕ × ℕ) := [(973319808,9)]
abbrev IM3567 : List W := mkInpwA 68719476735 7350883323 LM3567 (inpA 3567)
abbrev LM3575 : List (ℕ × ℕ) := [(443129856,7),(749734656,7),(15036055566,7)]
abbrev IM3575 : List W := mkInpwA 68719476735 7350883323 LM3575 (inpA 3575)
abbrev LM3579 : List (ℕ × ℕ) := [(973319808,9)]
abbrev IM3579 : List W := mkInpwA 68719476735 7350883323 LM3579 (inpA 3579)
abbrev LM3581 : List (ℕ × ℕ) := [(973319808,9)]
abbrev IM3581 : List W := mkInpwA 68719476735 7350883323 LM3581 (inpA 3581)
abbrev LM3582 : List (ℕ × ℕ) := [(973319808,9),(749731884,7),(30064772892,7)]
abbrev IM3582 : List W := mkInpwA 68719476735 7350883323 LM3582 (inpA 3582)
abbrev LM3583 : List (ℕ × ℕ) := [(973319808,9)]
abbrev IM3583 : List W := mkInpwA 68719476735 7350883323 LM3583 (inpA 3583)
abbrev LM3807 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM3807 : List W := mkInpwA 68719476735 7350883323 LM3807 (inpA 3807)
abbrev LM3823 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM3823 : List W := mkInpwA 68719476735 7350883323 LM3823 (inpA 3823)
abbrev LM3831 : List (ℕ × ℕ) := [(22906406208,9)]
abbrev IM3831 : List W := mkInpwA 68719476735 7350883323 LM3831 (inpA 3831)
abbrev LM3835 : List (ℕ × ℕ) := [(216372,7),(47244820524,7),(22900985856,7),(57982279734,8)]
abbrev IM3835 : List W := mkInpwA 68719476735 7350883323 LM3835 (inpA 3835)
abbrev LM3837 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM3837 : List W := mkInpwA 68719476735 7350883323 LM3837 (inpA 3837)
abbrev LM3838 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM3838 : List W := mkInpwA 68719476735 7350883323 LM3838 (inpA 3838)
abbrev LM3839 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM3839 : List W := mkInpwA 68719476735 7350883323 LM3839 (inpA 3839)
abbrev LM3935 : List (ℕ × ℕ) := [(20719940800,9)]
abbrev IM3935 : List W := mkInpwA 68719476735 7350883323 LM3935 (inpA 3935)
abbrev LM3951 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM3951 : List W := mkInpwA 68719476735 7350883323 LM3951 (inpA 3951)
abbrev LM3959 : List (ℕ × ℕ) := [(20724843712,9)]
abbrev IM3959 : List W := mkInpwA 68719476735 7350883323 LM3959 (inpA 3959)
abbrev LM3963 : List (ℕ × ℕ) := [(20719940800,9)]
abbrev IM3963 : List W := mkInpwA 68719476735 7350883323 LM3963 (inpA 3963)
abbrev LM3965 : List (ℕ × ℕ) := [(20719940800,9)]
abbrev IM3965 : List W := mkInpwA 68719476735 7350883323 LM3965 (inpA 3965)
abbrev LM3966 : List (ℕ × ℕ) := [(20406153235,9)]
abbrev IM3966 : List W := mkInpwA 68719476735 7350883323 LM3966 (inpA 3966)
abbrev LM3967 : List (ℕ × ℕ) := [(20719940800,9)]
abbrev IM3967 : List W := mkInpwA 68719476735 7350883323 LM3967 (inpA 3967)
abbrev LM3999 : List (ℕ × ℕ) := [(24696157655,10)]
abbrev IM3999 : List W := mkInpwA 68719476735 7350883323 LM3999 (inpA 3999)
abbrev LM4015 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM4015 : List W := mkInpwA 68719476735 7350883323 LM4015 (inpA 4015)
abbrev LM4023 : List (ℕ × ℕ) := [(357827904,7),(596379840,7),(7518027783,7)]
abbrev IM4023 : List W := mkInpwA 68719476735 7350883323 LM4023 (inpA 4023)
abbrev LM4027 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM4027 : List W := mkInpwA 68719476735 7350883323 LM4027 (inpA 4027)
abbrev LM4029 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM4029 : List W := mkInpwA 68719476735 7350883323 LM4029 (inpA 4029)
abbrev LM4030 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM4030 : List W := mkInpwA 68719476735 7350883323 LM4030 (inpA 4030)
abbrev LM4031 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM4031 : List W := mkInpwA 68719476735 7350883323 LM4031 (inpA 4031)
abbrev LM4063 : List (ℕ × ℕ) := [(24696157655,10)]
abbrev IM4063 : List W := mkInpwA 68719476735 7350883323 LM4063 (inpA 4063)
abbrev LM4079 : List (ℕ × ℕ) := [(855850176,9)]
abbrev IM4079 : List W := mkInpwA 68719476735 7350883323 LM4079 (inpA 4079)
abbrev LM4087 : List (ℕ × ℕ) := [(45812809728,7),(357827925,8),(24702185495,9),(22906404864,7),(630458725,8)]
abbrev IM4087 : List W := mkInpwA 68719476735 7350883323 LM4087 (inpA 4087)
abbrev KM4087 : List St := kidsL 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 ⟨0, Nat.sub 630868326 (sumC IM4087), IM4087⟩
abbrev LM4091 : List (ℕ × ℕ) := [(20719940800,9)]
abbrev IM4091 : List W := mkInpwA 68719476735 7350883323 LM4091 (inpA 4091)
abbrev LM4093 : List (ℕ × ℕ) := [(385971671,10)]
abbrev IM4093 : List W := mkInpwA 68719476735 7350883323 LM4093 (inpA 4093)
abbrev LM4094 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IM4094 : List W := mkInpwA 68719476735 7350883323 LM4094 (inpA 4094)
abbrev LM4095 : List (ℕ × ℕ) := [(28360417280,8),(47983018028,8),(22906490880,8),(24696157655,9),(1006882620,9),(22906404885,8),(47994372140,8),(32212379550,9),(889412981,9)]
abbrev IM4095 : List W := mkInpwA 68719476735 7350883323 LM4095 (inpA 4095)
abbrev KM4095 : List St := kidsL 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 ⟨0, Nat.sub 10294011798640997 (sumC IM4095), IM4095⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : checkNodeS 1365 337 1028 0xff 0 0 3 L0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3 : checkNodeS 3380 304 3076 0x1ff 0 0 3 L3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23 : checkNodeS 3445 369 3076 0x7fff 32 32 4 L23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26 : checkNodeS 87381 69969 17412 0x3ffff 32 32 4 L26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27 : checkNodeS 91542 65938 25604 0xfffff 32 33 5 L27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28 : checkNodeS 158118 418 157700 0xfffff 32 32 4 L28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29 : checkNodeS 216372 65840 150532 0xfffff 32 33 5 L29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30 : checkNodeS 352322901 335544657 16778244 0x3ffff 32 33 5 L30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : checkNodeS 95703 70099 25604 0xffffffff 2080 2144 6 L59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c60 : checkNodeS 162279 4579 157700 0x7ffffffff 32 32 5 L60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c61 : checkNodeS 220533 70001 150532 0x7ffffffff 32 32 6 L61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c62 : checkNodeS 224694 65970 158724 0xfffffffff 2080 2080 6 L62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c63 : checkNodeS 251719695 100700171 151019524 0x7ffffffff 545392672 579475488 6 L63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c67 : checkNodeS 54761045184 2147553472 52613491712 0x7ffffffff 2080 2144 6 L67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69 : checkNodeS 24702185472 6442782720 18259402752 0x7ffffffff 545392672 579479584 6 L69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c79 : checkNodeS 40349356069 4898951201 35450404868 0xfffffffff 142971416741920 156374986528865 7 L79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c85 : checkNodeS 654473703 637538787 16934916 0xfffffffffffffff 9150170671482912 9722125057927265 8 L85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c86 : checkNodeS 889412981 872485233 16927748 0xfffffffffffffff 585610922974906400 622211605660571745 8 L86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c88 : checkNodeS 24696157655 6442521043 18253636612 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8 L88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c90 : checkNodeS 56908537205 4295037297 52613499908 0xffffffffffffffff 37479099070394009632 42145400170016544865 8 L90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c92 : checkNodeS 158118 418 157700 0xfffff 32 33 5 L92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c93 : checkNodeS 22548579669 4294967633 18253612036 0xfffff 32 34 6 L93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c94 : checkNodeS 23622321558 6442451346 17179870212 0x3ffff 32 33 5 L94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c97 : checkNodeS 24696063447 6442451411 18253612036 0xffffffff 2080 2144 7 L97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c98 : checkNodeS 22900901205 4630511953 18270389252 0x7ffffffff 133152 141409 8 L98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c101 : checkNodeS 216372 65840 150532 0xfffff 32 34 6 L101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c103 : checkNodeS 220533 70001 150532 0x7ffffffff 2080 2144 7 L103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c104 : checkNodeS 385971671 369168851 16802820 0x7fffffffffffff 2233928386592 2442285430945 9 L104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c110 : checkNodeS 24696157632 6442521024 18253636608 0x7ffffffff 545392672 596523040 7 L110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c111 : checkNodeS 54761045184 2147553472 52613491712 0x7ffffffff 32 32 7 L111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c112 : checkNodeS 46892494848 2717945856 44174548992 0x7ffffffff 545392672 596523040 7 L112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c113 : checkNodeS 620910949 603984225 16926724 0x7ffffffff 8521760 9320545 7 L113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c121 : checkNodeS 20724843712 2449735872 18275107840 0xfffffffff 32 32 7 L121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c124 : checkNodeS 855850176 838930624 16919552 0x7ffffffff 545392672 596519009 8 L124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c131 : checkNodeS 24696157655 6442521043 18253636612 0xfffffffffffffff 142971416741920 156374970017953 9 L131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c167 : checkNodeS 855850227 838930675 16919552 0x7fffffffffffff 545392672 596514912 8 L167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c168 : checkNodeS 587204835 570425571 16779264 0x3fff 32 33 5 L168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c170 : checkNodeS 922975735 906039795 16935940 0x7ffffffffffffffffffffff 585610922974906400 658807820506503265 10 L170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c171 : checkNodeS 20406153235 2147815443 18258337792 0x7ffffffff 32 34 8 L171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : checkNodeS 20724843712 2449735872 18275107840 0xfffffffff 133152 141473 8 L172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c185 : checkNodeS 323826899 302321875 21505024 0x3ffffffffffff 133152 137312 9 L185 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c187 : checkNodeS 391999511 369430547 22568964 0x7fffffffffffffff 545392672 579479713 9 L187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c189 : checkNodeS 41876093415 6442455523 35433637892 0x7fffffffffffffff 2233928386592 2443358910689 9 L189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c193 : checkNodeS 42530402343 7079989283 35450413060 0x7fffffffffffffff 34905131040 38160443553 9 L193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c196 : checkNodeS 55630049280 2986676224 52643373056 0x7fffffffffffffff 34905131040 37086705825 9 L196 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c198 : checkNodeS 22906404885 4630773777 18275631108 0xfffffffff 133152 141473 8 L198 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c201 : checkNodeS 956538432 805409344 151129088 0x7ffffffff 133152 145635 7 L201 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2015 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM2015 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2031 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM2031 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2039 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM2039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2043 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 LM2043 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2045 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 LM2045 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2046 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 LM2046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM2047 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 LM2047 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3039 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 LM3039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3055 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3055 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3063 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3063 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3067 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3067 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3069 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 LM3069 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3070 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3070 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3071 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 LM3071 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3487 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320805 13 LM3487 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3503 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 LM3503 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3511 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9582885 13 LM3511 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3515 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149733 13 LM3515 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3517 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613304612 13 LM3517 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3518 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 LM3518 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3519 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596527396 13 LM3519 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3551 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158118 13 LM3551 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3567 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3567 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3575 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158118 13 LM3575 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3579 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3579 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3581 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3581 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3582 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158116 13 LM3582 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3583 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3583 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3807 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3823 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3823 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3831 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3831 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3835 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9857446 13 LM3835 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3837 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3837 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3838 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3838 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3839 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3839 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3935 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3935 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3951 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3951 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3959 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3959 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3963 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3963 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3965 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3965 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3966 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3966 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3967 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM3967 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM3999 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 LM3999 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4015 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4015 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4023 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158118 13 LM4023 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4027 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4027 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4029 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4029 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4030 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4030 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4031 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4031 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4063 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 LM4063 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4079 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4079 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4087 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 630868326 13 LM4087 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4091 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4091 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4093 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 LM4093 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4094 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 LM4094 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cM4095 : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10294011798640997 13 LM4095 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch0 : (((checkTransportA [(6,7),(0,1)] 1430 1365 INP_ALL INP_ALL && checkTransportA [(10,11),(6,7),(4,5),(0,1)] 2470 1365 INP_ALL INP_ALL) && (checkTransportA [(8,11),(11,16),(10,2),(8,5),(2,4),(5,14),(4,13),(2,7)] 91520 3380 INP_ALL INP_ALL && checkTransportA [(8,10),(11,27),(10,26),(8,24),(3,5),(0,4)] 218103821 3380 INP_ALL INP_ALL)) && ((checkTransportA [(8,11),(11,28),(10,2),(2,5),(8,27),(2,4),(5,24),(4,9),(2,6)] 419432000 3380 INP_ALL INP_ALL && checkTransportA [(8,6),(6,10),(10,29),(8,25),(6,4),(4,24),(2,11),(0,7)] 587204800 1365 INP_ALL INP_ALL) && (checkTransportA [(8,11),(11,10),(11,2),(10,29),(2,5),(8,27),(2,4),(5,24),(4,9),(2,6)] 687868480 3380 INP_ALL INP_ALL && checkTransportA [(8,10),(2,4),(11,27),(10,25),(8,24),(5,15),(4,13),(2,12)] 184594432 3380 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch1 : (((checkTransportA [(8,10),(2,4),(11,27),(10,26),(8,24),(5,15),(4,14),(2,12)] 218157056 3380 INP_ALL INP_ALL && checkTransportA [(8,11),(8,10),(2,5),(2,4),(11,29),(10,27),(8,24),(5,17),(4,15),(2,12)] 688033792 3380 INP_ALL INP_ALL) && (checkTransportA [(8,10),(11,34),(10,32),(8,30),(0,5),(0,4)] 22548578325 3380 INP_ALL INP_ALL && checkTransportA [(5,11),(4,10),(2,8),(11,32),(10,31),(8,30),(5,14),(4,13),(2,12)] 7516221440 3380 INP_ALL INP_ALL)) && ((checkTransportA [(8,10),(2,4),(11,33),(10,31),(8,30),(5,15),(4,13),(2,12)] 11811205120 3380 INP_ALL INP_ALL && checkTransportA [(2,5),(5,4),(5,8),(4,11),(2,10),(11,34),(10,32),(8,31),(5,16),(4,14),(2,13)] 23622410240 3380 INP_ALL INP_ALL) && (checkTransportA [(5,11),(4,10),(2,8),(11,32),(10,31),(8,30),(5,20),(4,19),(2,18)] 7518027776 3380 INP_ALL INP_ALL && checkTransportA [(5,11),(11,16),(5,14),(2,10)] 83220 3380 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch2 : (((checkTransportA [(8,11),(11,26),(2,24),(8,14),(5,12),(2,10),(0,4)] 83906565 3380 INP_ALL INP_ALL && checkTransportA [(8,2),(2,11),(2,5),(11,10),(10,29),(8,24),(2,4),(5,17),(4,12),(2,6)] 553785408 3380 INP_ALL INP_ALL) && (checkTransportA [(8,11),(11,32),(2,30),(8,14),(5,12),(2,10),(0,4)] 5368729605 3380 INP_ALL INP_ALL && checkTransportA [(5,11),(5,10),(11,32),(10,30),(4,26),(5,24),(4,0),(0,8)] 5452595205 3380 INP_ALL INP_ALL)) && ((checkTransportA [(5,11),(5,10),(4,2),(2,8),(11,32),(10,30),(8,26),(5,24),(4,14),(2,12)] 5452615680 3380 INP_ALL INP_ALL && checkTransportA [(5,4),(4,0),(0,29),(0,6),(6,8),(5,28),(4,25),(2,24),(0,7)] 855641280 3445 INP_ALL INP_ALL) && (checkTransportA [(0,4),(4,2),(5,11),(4,6),(2,10),(0,8),(11,29),(10,28),(8,25),(6,24),(5,17),(4,16),(2,13),(0,12)] 855846912 3445 INP_ALL INP_ALL && checkTransportA [(28,29),(10,11),(4,5)] 620759397 352322901 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch3 : (((checkTransportA [(16,29),(4,28),(10,24),(4,14),(10,2),(4,11),(4,8),(2,12),(4,0),(2,5),(0,6)] 822086769 87381 INP_ALL INP_ALL && checkTransportA [(8,7),(8,10),(7,26),(7,16),(10,25),(8,24),(7,12),(0,4)] 117469191 91542 INP_ALL INP_ALL) && (checkTransportA [(14,8),(8,27),(8,16),(14,25),(2,10),(10,24),(8,15),(2,13),(4,3),(3,12),(2,1),(1,6)] 184594443 87381 INP_ALL INP_ALL && checkTransportA [(10,8),(8,7),(7,27),(7,16),(10,26),(8,25),(7,15),(3,4)] 234938382 91542 INP_ALL INP_ALL)) && ((checkTransportA [(4,14),(16,29),(14,25),(4,8),(10,24),(8,17),(2,13),(4,12),(4,5),(2,1),(1,0),(0,6)] 587345955 87381 INP_ALL INP_ALL && checkTransportA [(8,13),(7,29),(13,26),(7,16),(10,24),(8,17),(7,12),(1,5),(1,0),(0,4)] 620908581 91542 INP_ALL INP_ALL) && (checkTransportA [(26,25),(25,28),(10,6),(10,2),(8,16),(6,4),(6,0),(4,13),(2,12),(0,7)] 318846144 352322901 INP_ALL INP_ALL && checkTransportA [(26,28),(10,2),(8,4),(6,0),(4,16),(2,14),(0,12)] 352408896 352322901 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch4 : (((checkTransportA [(8,7),(8,14),(7,29),(14,25),(7,16),(10,24),(8,17),(7,1),(1,4),(4,12),(2,11),(1,6)] 587348160 91542 INP_ALL INP_ALL && checkTransportA [(7,14),(8,29),(14,13),(13,26),(8,16),(10,24),(8,1),(7,17),(1,4),(4,12),(2,11),(1,6)] 620910912 91542 INP_ALL INP_ALL) && (checkTransportA [(8,7),(8,10),(7,2),(2,29),(10,28),(2,14),(10,13),(8,24),(7,17),(1,16),(4,12),(2,11),(1,6)] 822287424 91542 INP_ALL INP_ALL && checkTransportA [(10,13),(8,14),(7,16),(16,28),(14,26),(13,24),(10,22),(8,20),(7,18),(1,0),(0,4)] 357826581 91542 INP_ALL INP_ALL)) && ((checkTransportA [(8,7),(7,10),(8,14),(7,13),(10,16),(16,28),(14,25),(13,24),(10,2),(8,22),(7,1),(1,4),(4,19),(2,18),(1,6)] 323749056 91542 INP_ALL INP_ALL && checkTransportA [(14,16),(16,34),(14,32),(13,30),(6,1),(4,8),(2,10),(1,0),(0,7)] 22548579669 91542 INP_ALL INP_ALL) && (checkTransportA [(14,16),(16,35),(14,32),(13,30),(2,11),(6,1),(4,8),(4,5),(2,10),(1,0),(0,7)] 39728449893 91542 INP_ALL INP_ALL && checkTransportA [(8,7),(8,10),(7,32),(7,16),(10,31),(8,30),(7,12),(0,4)] 7516221447 91542 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch5 : (((checkTransportA [(10,34),(8,32),(7,31)] 23622410262 91542 INP_ALL INP_ALL && checkTransportA [(11,8),(8,35),(8,16),(11,32),(10,30),(8,12),(0,4)] 39728599077 216372 INP_ALL INP_ALL) && (checkTransportA [(11,35),(10,34),(8,32)] 55834787892 216372 INP_ALL INP_ALL && checkTransportA [(16,8),(14,34),(13,10),(10,7),(10,2),(8,31),(7,4),(4,30),(2,12),(1,6)] 20401173696 91542 INP_ALL INP_ALL)) && ((checkTransportA [(14,16),(16,13),(16,8),(14,10),(13,34),(10,7),(10,2),(8,4),(7,32),(4,30),(2,12),(1,6)] 22548665664 91542 INP_ALL INP_ALL && checkTransportA [(14,35),(2,5),(11,13),(8,31),(5,30),(2,12),(1,6)] 37581109440 158118 INP_ALL INP_ALL) && (checkTransportA [(11,17),(10,14),(8,16),(17,34),(16,32),(14,30),(11,22),(10,20),(8,18),(0,5),(0,4)] 22554083349 216372 INP_ALL INP_ALL && checkTransportA [(11,10),(10,17),(8,14),(17,34),(16,5),(14,31),(2,4),(11,30),(10,22),(8,19),(5,18),(4,13),(2,12)] 20406153216 216372 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch6 : (((checkTransportA [(11,8),(8,17),(14,16),(17,34),(16,5),(14,2),(2,4),(11,32),(10,30),(8,22),(5,20),(4,18),(2,12)] 22554169344 216372 INP_ALL INP_ALL && checkTransportA [(13,16),(13,14),(1,4),(4,2),(16,35),(14,32),(13,30),(2,29),(1,26),(4,24),(4,7),(4,5),(2,10),(1,0),(0,8)] 40349204517 91542 INP_ALL INP_ALL) && (checkTransportA [(17,16),(5,4),(4,2),(17,11),(16,35),(14,10),(2,8),(11,32),(10,30),(8,29),(5,26),(4,24),(2,12)] 40349356032 216372 INP_ALL INP_ALL && checkTransportA [(7,6),(7,10),(6,13),(13,29),(12,16),(10,28),(8,26),(7,24),(6,17),(1,5),(0,4)] 889409589 95703 INP_ALL INP_ALL)) && ((checkTransportA [(14,16),(12,13),(16,34),(14,32),(13,31),(12,30),(4,8),(2,10),(1,6),(0,7)] 24696063447 95703 INP_ALL INP_ALL && checkTransportA [(14,34),(15,32),(12,31),(13,30),(15,26),(15,16),(14,27),(13,24),(12,25),(2,3),(0,1),(3,10),(2,8),(1,7),(0,6)] 24696157632 251719695 INP_ALL INP_ALL) && (checkTransportA [(31,32),(13,14),(7,8)] 56908537152 54761045184 INP_ALL INP_ALL && checkTransportA [(4,10),(16,26),(10,25),(8,12),(4,24),(2,13),(0,7)] 117469639 95703 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch7 : (((checkTransportA [(4,14),(16,29),(14,25),(4,2),(2,8),(4,13),(10,24),(8,17),(1,7),(2,12),(4,11),(2,5),(1,0),(0,6)] 587348195 95703 INP_ALL INP_ALL && checkTransportA [(16,4),(4,10),(16,13),(16,1),(10,29),(13,28),(1,7),(10,14),(10,2),(4,24),(7,17),(4,8),(1,12),(4,0),(2,11),(1,5),(0,6)] 822287473 95703 INP_ALL INP_ALL) && (checkTransportA [(0,6),(12,29),(11,14),(6,28),(5,16),(2,10),(0,26)] 872631604 220533 INP_ALL INP_ALL && checkTransportA [(4,10),(16,32),(10,31),(8,12),(4,30),(2,13),(0,7)] 7516221895 95703 INP_ALL INP_ALL)) && ((checkTransportA [(14,34),(10,13),(8,31),(4,12),(2,30),(1,6)] 20401173715 95703 INP_ALL INP_ALL && checkTransportA [(14,34),(26,32),(2,30),(2,16),(16,15),(15,10),(14,27),(10,8),(10,13),(8,25),(3,1),(1,12),(3,6),(2,24),(1,4)] 22548665685 251719695 INP_ALL INP_ALL) && (checkTransportA [(27,34),(15,32),(3,31),(15,16),(16,26),(15,10),(10,24),(8,12),(3,0),(0,25),(3,7),(2,13),(0,4)] 23622411670 251719695 INP_ALL INP_ALL && checkTransportA [(20,35),(20,17),(17,11),(20,10),(11,8),(17,22),(14,34),(10,4),(4,2),(11,19),(10,13),(8,31),(5,18),(4,12),(2,30)] 55834791220 24702185472 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch8 : (((checkTransportA [(14,33),(2,27),(17,35),(12,32),(14,30),(12,15),(5,29),(0,26),(2,24),(0,3)] 47983018028 40349356069 INP_ALL INP_ALL && checkTransportA [(34,35),(28,29),(17,22),(14,20),(12,18),(4,5)] 22906404885 40349356069 INP_ALL INP_ALL) && (checkTransportA [(14,12),(12,33),(2,27),(17,35),(14,32),(12,30),(17,23),(14,21),(12,20),(5,29),(0,26),(2,24),(0,3)] 47994372140 40349356069 INP_ALL INP_ALL && checkTransportA [(34,35),(28,29),(14,12),(17,22),(12,5),(14,2),(12,0),(5,20),(2,18),(0,16)] 22906490880 40349356069 INP_ALL INP_ALL)) && ((checkTransportA [(34,17),(14,33),(12,31),(28,5),(2,27),(0,25),(17,35),(14,32),(12,30),(17,22),(5,29),(2,26),(14,21),(0,24),(12,19),(5,16),(2,15),(0,13)] 28360417280 40349356069 INP_ALL INP_ALL && checkTransportA [(24,27),(12,15),(6,9),(0,3)] 1006882620 889412981 INP_ALL INP_ALL) && (checkTransportA [(30,33),(12,15),(6,9),(0,3)] 32212379550 24696157655 INP_ALL INP_ALL && checkTransportA [(31,8),(8,35),(8,11),(8,5),(17,22),(14,34),(5,10),(11,20),(10,19),(8,18),(5,13),(5,1),(4,12),(2,30),(1,6)] 24702185495 56908537205 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch9 : (((checkTransportA [(30,33),(6,9),(0,3)] 30064772892 22548579669 (inpA 4094) (inpA 4094) && checkTransportA [(30,34),(6,10),(10,28),(8,26),(6,24),(0,4)] 22900899861 22548579669 (inpA 4094) (inpA 4094)) && (checkTransportA [(16,14),(16,32),(14,34),(12,31),(6,1),(4,8),(2,10),(1,0),(0,7)] 87381 23622321558 (inpA 4093) (inpA 4094) && checkTransportA [(16,14),(16,32),(14,34),(13,30),(0,7),(4,8),(2,10),(0,6),(0,1)] 91542 22548579669 (inpA 4093) (inpA 4094))) && ((checkTransportA [(16,14),(13,12),(16,32),(14,34),(13,30),(12,31),(4,8),(2,10),(1,6),(0,7)] 95703 24696063447 (inpA 4093) (inpA 4094) && checkTransportA [(31,32),(4,2),(2,0),(0,16),(0,8),(4,13),(2,12),(0,7)] 20401173696 22548579669 (inpA 4091) (inpA 4094)) && (checkTransportA [(4,16),(2,14),(0,12)] 22548665664 22548579669 (inpA 4091) (inpA 4094) && checkTransportA [(30,34),(6,10),(0,4),(10,28),(8,26),(6,24),(4,16),(2,14),(0,12)] 22900985856 22548579669 (inpA 4091) (inpA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch10 : (((checkTransportA [(17,16),(17,14),(5,4),(5,2),(17,11),(16,35),(14,31),(4,10),(2,8),(11,30),(10,29),(8,25),(5,24),(4,13),(2,12)] 38168309760 216372 (inpA 4091) (inpA 4093) && checkTransportA [(17,16),(5,2),(5,4),(17,11),(16,35),(4,8),(14,33),(2,10),(11,31),(10,29),(8,27),(5,25),(4,15),(2,13)] 45801971712 216372 (inpA 4091) (inpA 4093)) && (checkTransportA [(31,32),(25,26),(4,2),(2,0),(0,16),(0,8),(4,13),(2,12),(0,7)] 20719940800 22900901205 (inpA 4091) (inpA 4094) && checkTransportA [(5,11),(4,10),(2,8),(17,34),(16,31),(14,30),(11,28),(10,25),(8,24),(5,22),(4,19),(2,18)] 20724842496 216372 (inpA 4087) (inpA 4093))) && ((checkTransportA [(5,11),(4,10),(2,8),(17,34),(16,32),(14,30),(11,28),(10,26),(8,24),(5,22),(4,20),(2,18)] 22906404864 216372 (inpA 4087) (inpA 4093) && checkTransportA [(14,16),(5,11),(4,8),(2,10),(17,35),(16,33),(14,31),(11,29),(10,27),(8,25),(5,23),(4,21),(2,19)] 45812809728 216372 (inpA 4087) (inpA 4093)) && (checkTransportA [(17,23),(15,21),(13,19),(12,18)] 46903590912 46892494848 (inpA 4087) (inpA 4091) && checkTransportA [(28,29),(17,22),(14,20),(12,18),(10,11),(4,5)] 357827925 620910949 (inpA 4087) (inpA 4091)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch11 : (((checkTransportA [(17,23),(14,20),(12,18)] 630458725 620910949 (inpA 4087) (inpA 4091) && checkTransportA [(29,25),(25,24),(29,4),(25,0),(24,2),(2,34),(0,30),(4,32),(2,10),(10,17),(0,13),(0,6),(6,8),(4,12),(2,11),(0,7)] 587348160 22548579669 (inpA 4079) (inpA 4094)) && (checkTransportA [(29,28),(29,4),(28,0),(24,2),(2,10),(4,6),(2,8),(0,34),(10,30),(8,17),(6,32),(4,16),(2,12),(0,11)] 822287424 22548579669 (inpA 4079) (inpA 4094) && checkTransportA [(31,0),(0,2),(2,34),(0,30),(4,32),(2,14),(0,13),(4,12),(4,1),(2,10),(1,6),(0,8)] 7516221447 22548579669 (inpA 4063) (inpA 4094))) && ((checkTransportA [(33,2),(2,4),(0,31),(2,32),(4,34),(0,30),(2,15),(4,14),(0,13),(4,3),(3,8),(2,10),(0,6),(0,1)] 15032442894 22548579669 (inpA 4063) (inpA 4094) && checkTransportA [(2,4),(0,31),(2,32),(4,34),(0,30),(2,16),(4,14),(0,13),(4,8),(2,10),(0,6),(0,1)] 23622410262 22548579669 (inpA 4063) (inpA 4094)) && (checkTransportA [(33,14),(16,15),(15,32),(14,34),(13,30),(12,31),(3,2),(1,0),(3,8),(2,10),(1,6),(0,7)] 16106188815 24696157632 (inpA 4063) (inpA 4091) && checkTransportA [(16,32),(14,34),(13,30),(12,31),(4,2),(1,0),(4,8),(2,10),(1,6),(0,7)] 24696156183 24696157632 (inpA 4063) (inpA 4091)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch12 : (((checkTransportA [(33,14),(16,32),(14,34),(13,30),(12,31),(16,21),(14,20),(13,19),(12,18),(3,2),(1,0),(3,8),(2,10),(1,6),(0,7)] 16110059535 24696157632 (inpA 4063) (inpA 4091) && checkTransportA [(26,25),(26,32),(25,8),(24,2),(8,34),(8,10),(10,14),(8,13),(4,12),(4,1),(2,30),(1,6)] 117469191 22548579669 (inpA 4031) (inpA 4094)) && (checkTransportA [(29,8),(26,32),(24,2),(8,34),(10,17),(8,14),(4,12),(4,6),(4,5),(2,30)] 620908581 22548579669 (inpA 4031) (inpA 4094) && checkTransportA [(26,25),(26,32),(25,8),(24,2),(8,34),(8,10),(10,20),(8,19),(4,18),(4,1),(2,30),(1,6)] 119275527 22548579669 (inpA 4031) (inpA 4094))) && ((checkTransportA [(28,8),(26,32),(24,2),(8,34),(10,22),(8,20),(4,18),(4,6),(2,30)] 357826581 22548579669 (inpA 4031) (inpA 4094) && checkTransportA [(28,26),(28,32),(26,8),(24,2),(8,34),(2,10),(8,4),(10,30),(8,6),(6,0),(4,22),(2,20),(0,18)] 357827904 22548579669 (inpA 4031) (inpA 4094)) && (checkTransportA [(29,25),(29,32),(25,8),(24,2),(8,34),(8,10),(2,30),(10,23),(8,19),(6,0),(4,18),(2,11),(0,7)] 596379840 22548579669 (inpA 4031) (inpA 4094) && checkTransportA [(28,8),(25,32),(24,2),(8,34),(4,6),(2,30),(10,22),(8,19),(6,18),(4,16),(2,13),(0,12)] 323825664 22548579669 (inpA 4031) (inpA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch13 : (((checkTransportA [(28,8),(26,32),(24,2),(8,34),(4,6),(2,30),(10,22),(8,20),(6,18),(4,16),(2,14),(0,12)] 357912576 22548579669 (inpA 4031) (inpA 4094) && checkTransportA [(31,8),(8,34),(8,10),(10,14),(8,13),(4,12),(4,1),(2,30),(1,6)] 7516221447 22548579669 (inpA 4031) (inpA 4094)) && (checkTransportA [(30,2),(2,34),(2,10),(2,4),(10,14),(8,31),(4,13),(2,12),(1,6)] 7516221888 23622321558 (inpA 4031) (inpA 4094) && checkTransportA [(14,35),(2,5),(11,13),(8,31),(5,30),(2,12),(1,6)] 37581109440 158118 (inpA 4031) (inpA 4094))) && ((checkTransportA [(14,11),(11,35),(2,5),(11,13),(8,7),(7,32),(5,30),(2,12),(1,6)] 39728601408 158118 (inpA 4031) (inpA 4094) && checkTransportA [(31,8),(8,34),(8,10),(10,20),(8,19),(4,18),(4,1),(2,30),(1,6)] 7518027783 22548579669 (inpA 4031) (inpA 4094)) && (checkTransportA [(17,5),(5,16),(5,10),(17,14),(16,35),(14,31),(4,2),(2,8),(11,30),(10,29),(8,25),(5,24),(4,13),(2,12)] 38168309760 216372 (inpA 4031) (inpA 4093) && checkTransportA [(5,11),(17,16),(5,4),(4,10),(17,14),(16,35),(14,2),(2,8),(11,32),(10,30),(8,29),(5,26),(4,24),(2,12)] 40349356032 216372 (inpA 4031) (inpA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch14 : (((checkTransportA [(5,11),(11,16),(4,10),(5,14),(4,2),(2,8),(17,34),(16,31),(14,30),(11,28),(10,25),(8,24),(5,22),(4,19),(2,18)] 20724842496 216372 (inpA 4031) (inpA 4093) && checkTransportA [(5,11),(11,16),(4,10),(5,14),(4,2),(2,8),(17,35),(16,31),(14,30),(11,29),(10,25),(8,24),(5,23),(4,19),(2,18)] 38177341440 216372 (inpA 4031) (inpA 4093)) && (checkTransportA [(29,25),(25,17),(29,32),(26,16),(25,8),(8,2),(17,34),(16,28),(8,10),(2,30),(10,24),(8,13),(6,0),(4,12),(2,11),(0,7)] 855850176 22900901205 (inpA 4031) (inpA 4094) && checkTransportA [(30,10),(10,32),(2,8),(10,16),(8,13),(2,12),(4,31),(2,0),(0,7)] 20401172499 23622321558 (inpA 3967) (inpA 4094))) && ((checkTransportA [(5,11),(11,14),(5,2),(5,8),(17,34),(14,31),(2,30),(11,22),(2,13),(8,19),(1,7),(5,18),(2,10),(1,6)] 20406076608 158118 (inpA 3967) (inpA 4094) && checkTransportA [(17,29),(29,34),(16,28),(17,31),(16,12),(10,24),(12,6),(11,30),(10,13),(6,25),(6,7)] 20719940800 855850176 (inpA 3967) (inpA 4079)) && (checkTransportA [(11,14),(5,16),(2,10)] 216372 216372 (inpA 3839) (inpA 4093) && checkTransportA [(14,2),(2,8),(8,35),(8,5),(14,11),(11,33),(2,32),(8,15),(5,16),(3,4),(2,10)] 47244820524 216372 (inpA 3839) (inpA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch15 : (((checkTransportA [(24,18),(18,6),(30,35),(24,32),(6,17),(24,16),(6,13),(18,5),(17,34),(16,28),(14,22),(13,10),(10,4),(6,2),(6,1),(5,31),(4,25),(2,19),(1,7)] 57982279734 20724843712 (inpA 3839) (inpA 4087) && checkTransportA [(17,29),(17,11),(29,34),(16,28),(11,32),(11,10),(17,30),(16,26),(10,8),(11,2),(10,13),(8,25),(0,7),(4,12),(2,24),(0,6)] 22900901205 855850176 (inpA 3839) (inpA 4079)) && (checkTransportA [(27,26),(29,8),(27,2),(26,32),(8,4),(4,34),(10,23),(8,21),(4,20),(4,6),(4,5),(2,30),(0,3)] 749731884 22548579669 (inpA 3583) (inpA 4094) && checkTransportA [(29,27),(27,26),(29,32),(27,2),(26,8),(8,34),(8,4),(4,10),(2,30),(10,23),(8,6),(6,21),(4,20),(2,11),(0,9)] 749734656 22548579669 (inpA 3583) (inpA 4094))) && ((checkTransportA [(27,25),(28,8),(27,2),(25,32),(8,4),(4,34),(4,6),(2,0),(0,30),(10,22),(8,21),(6,19),(4,16),(2,15),(0,13)] 443129856 22548579669 (inpA 3583) (inpA 4094) && checkTransportA [(33,2),(2,8),(2,31),(8,34),(4,10),(10,21),(8,20),(4,19),(4,3),(3,0),(2,30),(0,6),(0,1)] 15036055566 22548579669 (inpA 3583) (inpA 4094)) && (checkTransportA [(17,16),(5,10),(17,14),(16,35),(14,8),(14,2),(11,33),(10,32),(8,29),(5,27),(4,26),(2,15)] 47983017984 216372 (inpA 3583) (inpA 4093) && checkTransportA [(11,16),(5,14),(4,8),(17,35),(16,33),(14,31),(11,29),(10,27),(8,25),(5,23),(4,21),(2,19)] 45812809728 216372 (inpA 3583) (inpA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch16 : (((checkTransportA [(29,27),(29,32),(27,26),(27,2),(26,17),(25,8),(2,16),(17,34),(16,28),(8,4),(2,10),(4,30),(10,24),(2,0),(8,15),(0,6),(6,13),(4,11),(2,9),(0,7)] 973319808 22900901205 (inpA 3583) (inpA 4094) && checkTransportA [(12,26),(8,16),(6,28),(4,7),(2,13),(0,25)] 385971671 385971671 (inpA 3071) (inpA 4093)) && (checkTransportA [(0,28),(0,6),(0,5),(5,25),(5,11),(12,29),(11,14),(0,16),(0,8),(6,26),(5,13),(2,10),(0,7)] 855850176 620910949 (inpA 2047) (inpA 4091) && checkTransportA [(0,5),(12,29),(11,14),(0,2),(6,26),(5,28),(2,16),(0,10)] 889412928 620910949 (inpA 2047) (inpA 4091))) && ((checkTransportA [(25,28),(11,17),(7,16),(6,12),(1,4)] 822284337 587204835 (inpA 2047) (inpA 2047) && ((inpA 3966)).all (fun a => ((inpA 3967)).contains a)) && (((inpA 3959)).all (fun a => ((inpA 4087)).contains a) && ((inpA 3959)).all (fun a => ((inpA 3967)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch17 : (((checkTransportA [(31,32),(25,26),(19,20),(7,8)] 22906406208 20724843712 (inpA 3831) (inpA 3959) && checkTransportA [(29,27),(27,17),(29,32),(27,2),(26,8),(8,16),(17,34),(16,28),(8,4),(4,10),(2,30),(10,24),(8,6),(6,15),(4,14),(2,11),(0,9)] 1006882560 22900901205 (inpA 3519) (inpA 4094)) && (checkTransportA [(28,25),(25,22),(28,32),(25,8),(24,2),(22,34),(8,10),(2,4),(10,30),(8,19),(6,0),(4,31),(2,18),(0,7),(0,1)] 323749075 24696063447 (inpA 3519) (inpA 4094) && checkTransportA [(27,24),(6,26),(24,22),(22,17),(17,29),(17,21),(11,20),(6,9),(12,8),(11,4),(6,13),(9,25),(8,7),(7,3),(6,2),(4,16),(3,28),(2,10)] 477103900 855850176 (inpA 3519) (inpA 4079))) && ((checkTransportA [(12,27),(27,24),(6,26),(24,23),(23,17),(17,29),(6,11),(17,21),(6,20),(11,9),(12,8),(11,13),(6,5),(9,25),(8,7),(7,3),(6,2),(5,16),(3,28),(2,10)] 749734700 855850176 (inpA 3519) (inpA 4079) && checkTransportA [(28,22),(28,8),(25,32),(24,2),(22,10),(10,34),(8,4),(4,6),(6,30),(2,0),(10,19),(8,18),(4,16),(6,13),(4,7),(2,12),(0,31),(0,1)] 323825683 24696063447 (inpA 3519) (inpA 4094)) && (checkTransportA [(22,17),(17,11),(11,29),(17,19),(12,28),(11,18),(10,13),(6,25)] 323826880 855850176 (inpA 3519) (inpA 4079) && checkTransportA [(27,24),(24,22),(22,17),(17,29),(12,11),(17,21),(11,28),(12,19),(11,15),(10,13),(6,25),(6,9)] 443131520 855850176 (inpA 3519) (inpA 4079)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch18 : (((checkTransportA [(27,24),(6,26),(24,22),(22,17),(17,29),(17,21),(12,28),(11,10),(10,20),(12,15),(11,14),(10,13),(6,25),(6,7),(7,9),(6,8)] 477218560 855850176 (inpA 3519) (inpA 4079) && checkTransportA [(14,34),(10,13),(8,31),(4,12),(2,30),(1,6)] 7516221895 24696063447 (inpA 3519) (inpA 4094)) && (checkTransportA [(17,5),(5,16),(5,4),(4,10),(17,14),(16,35),(14,31),(4,2),(5,8),(11,30),(10,29),(8,25),(2,24),(5,12),(4,13),(2,1),(1,0),(0,6)] 38168309795 220533 (inpA 3519) (inpA 4093) && checkTransportA [(29,31),(11,7),(11,13),(7,34),(7,10),(17,30),(16,6),(13,28),(11,24),(10,23),(7,22),(6,18)] 53448478720 54761045184 (inpA 3519) (inpA 4091))) && ((checkTransportA [(24,27),(18,21),(12,15),(6,9),(0,3)] 443131546 323826899 (inpA 3519) (inpA 3519) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a)) && (((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch19 : (((((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && checkTransportA [(25,29),(19,23),(13,17),(1,5)] 903303221 391999511 (inpA 3519) (inpA 3519)) && (((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a))) && ((((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a)) && (checkTransportA [(30,33),(12,15),(6,9),(0,3)] 49392315310 41876093415 (inpA 3519) (inpA 3519) && checkTransportA [(34,35),(30,33),(12,14),(12,13),(17,22),(14,21),(13,20),(12,19),(10,11),(6,9),(4,5),(0,3)] 32220120990 41876093415 (inpA 3519) (inpA 3519)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch20 : (((checkTransportA [(30,33),(12,14),(12,13),(17,23),(14,21),(13,20),(12,19),(6,9),(0,3)] 49404185518 41876093415 (inpA 3519) (inpA 3519) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a)) && (((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && checkTransportA [(34,35),(30,33),(28,29),(24,27),(12,14),(12,13),(17,22),(14,21),(13,20),(12,19),(4,5),(0,3)] 32723435550 42530402343 (inpA 3519) (inpA 3519))) && ((checkTransportA [(17,23),(14,20),(13,19),(12,18)] 42540466215 42530402343 (inpA 3519) (inpA 3519) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a)) && (((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && ((inpA 3519)).all (fun a => ((inpA 4031)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch21 : (((((inpA 3519)).all (fun a => ((inpA 4031)).contains a) && checkTransportA [(30,31),(31,33),(30,32),(24,25),(25,27),(24,26),(18,19),(19,21),(18,20),(12,13),(13,15),(12,14)] 65447116800 55630049280 (inpA 3519) (inpA 3519)) && (((inpA 3063)).all (fun a => ((inpA 4087)).contains a) && checkTransportA [(34,35),(28,29),(22,23),(4,5)] 40358903845 22906404885 (inpA 2039) (inpA 3063))) && ((checkTransportA [(22,35),(4,29),(22,17),(20,14),(18,12),(17,34),(14,30),(12,32),(4,28),(4,5),(2,24),(0,26)] 40349356069 22906404885 (inpA 2015) (inpA 3063) && checkTransportA [(28,26),(26,29),(10,9),(10,11),(9,23),(11,21),(10,20),(6,18),(11,5),(10,3),(9,2),(6,0),(5,16),(3,15),(2,17),(0,12)] 766771245 956538432 (inpA 3503) (inpA 3503)) && (checkTransportA [(25,28),(9,10),(11,23),(10,21),(9,19),(6,18),(11,17),(10,7),(9,15),(7,16),(6,12)] 732695232 956538432 (inpA 3503) (inpA 3503) && checkTransportA [(25,29),(10,9),(10,11),(9,6),(6,22),(6,17),(11,21),(10,19),(9,18),(6,13)] 460173312 956538432 (inpA 3503) (inpA 3503)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch22 : (((((inpA 2031)).all (fun a => ((inpA 4079)).contains a) && ((inpA 2043)).all (fun a => ((inpA 2047)).contains a)) && (((inpA 2045)).all (fun a => ((inpA 2047)).contains a) && ((inpA 2046)).all (fun a => ((inpA 2047)).contains a))) && ((((inpA 3039)).all (fun a => ((inpA 4063)).contains a) && ((inpA 3055)).all (fun a => ((inpA 4079)).contains a)) && (((inpA 3067)).all (fun a => ((inpA 4091)).contains a) && ((inpA 3069)).all (fun a => ((inpA 4093)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch23 : (((((inpA 3070)).all (fun a => ((inpA 4094)).contains a) && ((inpA 3487)).all (fun a => ((inpA 4063)).contains a)) && (((inpA 3487)).all (fun a => ((inpA 4063)).contains a) && ((inpA 3487)).all (fun a => ((inpA 3519)).contains a))) && ((((inpA 3487)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3511)).all (fun a => ((inpA 4087)).contains a)) && (((inpA 3511)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3511)).all (fun a => ((inpA 3519)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch24 : (((((inpA 3511)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3515)).all (fun a => ((inpA 4091)).contains a)) && (((inpA 3515)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3515)).all (fun a => ((inpA 3519)).contains a))) && ((((inpA 3517)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3517)).all (fun a => ((inpA 3519)).contains a)) && (((inpA 3517)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3517)).all (fun a => ((inpA 3519)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch25 : (((((inpA 3517)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3518)).all (fun a => ((inpA 3519)).contains a)) && (((inpA 3518)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3518)).all (fun a => ((inpA 3519)).contains a))) && ((((inpA 3518)).all (fun a => ((inpA 3519)).contains a) && ((inpA 3518)).all (fun a => ((inpA 3519)).contains a)) && (((inpA 3519)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3551)).all (fun a => ((inpA 3583)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch26 : (((((inpA 3551)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3551)).all (fun a => ((inpA 4063)).contains a)) && (((inpA 3567)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3575)).all (fun a => ((inpA 3583)).contains a))) && ((((inpA 3575)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3575)).all (fun a => ((inpA 3583)).contains a)) && (((inpA 3579)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3581)).all (fun a => ((inpA 3583)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch27 : (((((inpA 3582)).all (fun a => ((inpA 3583)).contains a) && ((inpA 3582)).all (fun a => ((inpA 3583)).contains a)) && (((inpA 3582)).all (fun a => ((inpA 4094)).contains a) && ((inpA 3807)).all (fun a => ((inpA 3839)).contains a))) && ((((inpA 3823)).all (fun a => ((inpA 3839)).contains a) && ((inpA 3835)).all (fun a => ((inpA 3839)).contains a)) && (((inpA 3835)).all (fun a => ((inpA 3839)).contains a) && ((inpA 3835)).all (fun a => ((inpA 4091)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch28 : (((((inpA 3835)).all (fun a => ((inpA 3839)).contains a) && ((inpA 3837)).all (fun a => ((inpA 3839)).contains a)) && (((inpA 3838)).all (fun a => ((inpA 4094)).contains a) && ((inpA 3935)).all (fun a => ((inpA 3967)).contains a))) && ((((inpA 3951)).all (fun a => ((inpA 4079)).contains a) && ((inpA 3963)).all (fun a => ((inpA 4091)).contains a)) && (((inpA 3965)).all (fun a => ((inpA 3967)).contains a) && ((inpA 3999)).all (fun a => ((inpA 4063)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch29 : (((((inpA 4015)).all (fun a => ((inpA 4031)).contains a) && ((inpA 4023)).all (fun a => ((inpA 4031)).contains a)) && (((inpA 4023)).all (fun a => ((inpA 4031)).contains a) && ((inpA 4023)).all (fun a => ((inpA 4031)).contains a))) && ((((inpA 4027)).all (fun a => ((inpA 4031)).contains a) && ((inpA 4029)).all (fun a => ((inpA 4031)).contains a)) && (((inpA 4030)).all (fun a => ((inpA 4094)).contains a) && !isGoalW 7350883323 IM4087))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch30 : !isGoalW 7350883323 IM4095 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : r0.all (f0 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3 : r3.all (f3 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o23 : r23.all (f23 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o26 : r26.all (f26 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o27 : r27.all (f27 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o28 : r28.all (f28 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o29 : r29.all (f29 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o30 : r30.all (f30 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o59 : r59.all (f59 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o60 : r60.all (f60 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o61 : r61.all (f61 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o62 : r62.all (f62 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o63 : r63.all (f63 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o67 : r67.all (f67 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o69 : r69.all (f69 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o79 : r79.all (f79 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o85 : r85.all (f85 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o86 : r86.all (f86 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o88 : r88.all (f88 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o90 : r90.all (f90 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o92 : r92.all (f92 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o93 : r93.all (f93 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o94 : r94.all (f94 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o97 : r97.all (f97 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o98 : r98.all (f98 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o101 : r101.all (f101 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o103 : r103.all (f103 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j104_0 : (r104.take 1).all (f104 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j104_1 : ((r104.drop 1).take 1).all (f104 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j104_2 : ((r104.drop 2).take 1).all (f104 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j104_3 : ((r104.drop 3).take 1).all (f104 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j104_4 : (r104.drop 4).all (f104 9) = true := by decide +kernel
lemma o104 : r104.all (f104 9) = true := all_first r104 (f104 9) 1 j104_0 (all_next r104 (f104 9) 1 1 j104_1 (all_next r104 (f104 9) 2 1 j104_2 (all_next r104 (f104 9) 3 1 j104_3 j104_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o110 : r110.all (f110 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o111 : r111.all (f111 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o112 : r112.all (f112 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o113 : r113.all (f113 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o121 : r121.all (f121 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o124 : r124.all (f124 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j131_0 : (r131.take 1).all (f131 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j131_1 : ((r131.drop 1).take 1).all (f131 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j131_2 : ((r131.drop 2).take 1).all (f131 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j131_3 : ((r131.drop 3).take 1).all (f131 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j131_4 : (r131.drop 4).all (f131 9) = true := by decide +kernel
lemma o131 : r131.all (f131 9) = true := all_first r131 (f131 9) 1 j131_0 (all_next r131 (f131 9) 1 1 j131_1 (all_next r131 (f131 9) 2 1 j131_2 (all_next r131 (f131 9) 3 1 j131_3 j131_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o167 : r167.all (f167 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o168 : r168.all (f168 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j170_0 : (r170.take 2).all (f170 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j170_1 : ((r170.drop 2).take 1).all (f170 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j170_2 : ((r170.drop 3).take 1).all (f170 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j170_3 : (r170.drop 4).all (f170 10) = true := by decide +kernel
lemma o170 : r170.all (f170 10) = true := all_first r170 (f170 10) 2 j170_0 (all_next r170 (f170 10) 2 1 j170_1 (all_next r170 (f170 10) 3 1 j170_2 j170_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o171 : r171.all (f171 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172 : r172.all (f172 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o185 : r185.all (f185 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o187 : r187.all (f187 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j189_0 : (r189.take 1).all (f189 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j189_1 : ((r189.drop 1).take 1).all (f189 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j189_2 : ((r189.drop 2).take 1).all (f189 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j189_3 : ((r189.drop 3).take 1).all (f189 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j189_4 : (r189.drop 4).all (f189 9) = true := by decide +kernel
lemma o189 : r189.all (f189 9) = true := all_first r189 (f189 9) 1 j189_0 (all_next r189 (f189 9) 1 1 j189_1 (all_next r189 (f189 9) 2 1 j189_2 (all_next r189 (f189 9) 3 1 j189_3 j189_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o193 : r193.all (f193 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o196 : r196.all (f196 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o198 : r198.all (f198 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o201 : r201.all (f201 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2015 : (let inpw := IM2015; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2031 : (let inpw := IM2031; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2039 : (let inpw := IM2039; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2043 : (let inpw := IM2043; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2045 : (let inpw := IM2045; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2046 : (let inpw := IM2046; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2047 : (let inpw := IM2047; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 34 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3039 : (let inpw := IM3039; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3055 : (let inpw := IM3055; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3063 : (let inpw := IM3063; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3067 : (let inpw := IM3067; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3069 : (let inpw := IM3069; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3070 : (let inpw := IM3070; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3071 : (let inpw := IM3071; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3487 : (let inpw := IM3487; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9320805 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9320805 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3503 : (let inpw := IM3503; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9853285 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9853285 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3511 : (let inpw := IM3511; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9582885 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9582885 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3515 : (let inpw := IM3515; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 149733 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 13 0 (Nat.sub 149733 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3517 : (let inpw := IM3517; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 613304612 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 613304612 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3518 : (let inpw := IM3518; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596523235 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 596523235 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3519 : (let inpw := IM3519; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 596527396 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 13 0 (Nat.sub 596527396 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3551 : (let inpw := IM3551; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158118 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 13 0 (Nat.sub 158118 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3567 : (let inpw := IM3567; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3575 : (let inpw := IM3575; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158118 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 13 0 (Nat.sub 158118 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3579 : (let inpw := IM3579; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3581 : (let inpw := IM3581; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3582 : (let inpw := IM3582; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158116 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 13 0 (Nat.sub 158116 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3583 : (let inpw := IM3583; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3807 : (let inpw := IM3807; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3823 : (let inpw := IM3823; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3831 : (let inpw := IM3831; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3835 : (let inpw := IM3835; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9857446 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 13 0 (Nat.sub 9857446 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3837 : (let inpw := IM3837; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3838 : (let inpw := IM3838; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3839 : (let inpw := IM3839; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3935 : (let inpw := IM3935; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3951 : (let inpw := IM3951; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3959 : (let inpw := IM3959; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3963 : (let inpw := IM3963; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3965 : (let inpw := IM3965; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3966 : (let inpw := IM3966; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3967 : (let inpw := IM3967; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3999 : (let inpw := IM3999; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4015 : (let inpw := IM4015; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4023 : (let inpw := IM4023; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 158118 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 133152 13 0 (Nat.sub 158118 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4027 : (let inpw := IM4027; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4029 : (let inpw := IM4029; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4030 : (let inpw := IM4030; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4031 : (let inpw := IM4031; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4063 : (let inpw := IM4063; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4079 : (let inpw := IM4079; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_0 : (KM4087.take 14).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_1 : (KM4087.drop 14).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) = true := by decide +kernel
lemma oM4087 : KM4087.all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) = true := all_first KM4087 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 545392672 12 s.ls s.pz s.ws) 14 jM4087_0 jM4087_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4091 : (let inpw := IM4091; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4093 : (let inpw := IM4093; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 35 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4094 : (let inpw := IM4094; if okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 13 inpw then !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 13 0 (Nat.sub 36 (sumC inpw)) inpw else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_0 : (KM4095.take 7).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_1 : ((KM4095.drop 7).take 7).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_2 : ((KM4095.drop 14).take 1).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_3 : ((KM4095.drop 15).take 6).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_4 : ((KM4095.drop 21).take 5).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_5 : ((KM4095.drop 26).take 10).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_6 : (KM4095.drop 36).all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := by decide +kernel
lemma oM4095 : KM4095.all (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) = true := all_first KM4095 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) 7 jM4095_0 (all_next KM4095 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) 7 7 jM4095_1 (all_next KM4095 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) 14 1 jM4095_2 (all_next KM4095 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) 15 6 jM4095_3 (all_next KM4095 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) 21 5 jM4095_4 (all_next KM4095 (fun s => !noptF 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws) 26 10 jM4095_5 jM4095_6)))))

lemma s0 : SubRefuteFrom 1365 INP_ALL 3 := prove_submatAS c0 ball_nil o0
lemma s1 : SubRefuteFrom 1430 INP_ALL 3 := transportAFast (M' := 1365) (A' := INP_ALL) [(6,7),(0,1)] (boolAndL (boolAnd40 mBatch0)) s0
lemma s2 : SubRefuteFrom 2470 INP_ALL 3 := transportAFast (M' := 1365) (A' := INP_ALL) [(10,11),(6,7),(4,5),(0,1)] (boolAndR (boolAnd40 mBatch0)) s0
lemma s3 : SubRefuteFrom 3380 INP_ALL 3 := prove_submatAS c3 ball_nil o3
lemma s4 : SubRefuteFrom 91520 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,11),(11,16),(10,2),(8,5),(2,4),(5,14),(4,13),(2,7)] (boolAndL (boolAnd41 mBatch0)) s3
lemma s5 : SubRefuteFrom 218103821 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,10),(11,27),(10,26),(8,24),(3,5),(0,4)] (boolAndR (boolAnd41 mBatch0)) s3
lemma s6 : SubRefuteFrom 419432000 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,11),(11,28),(10,2),(2,5),(8,27),(2,4),(5,24),(4,9),(2,6)] (boolAndL (boolAnd42 mBatch0)) s3
lemma s7 : SubRefuteFrom 587204800 INP_ALL 3 := transportAFast (M' := 1365) (A' := INP_ALL) [(8,6),(6,10),(10,29),(8,25),(6,4),(4,24),(2,11),(0,7)] (boolAndR (boolAnd42 mBatch0)) s0
lemma s8 : SubRefuteFrom 687868480 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,11),(11,10),(11,2),(10,29),(2,5),(8,27),(2,4),(5,24),(4,9),(2,6)] (boolAndL (boolAnd43 mBatch0)) s3
lemma s9 : SubRefuteFrom 184594432 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,10),(2,4),(11,27),(10,25),(8,24),(5,15),(4,13),(2,12)] (boolAndR (boolAnd43 mBatch0)) s3
lemma s10 : SubRefuteFrom 218157056 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,10),(2,4),(11,27),(10,26),(8,24),(5,15),(4,14),(2,12)] (boolAndL (boolAnd40 mBatch1)) s3
lemma s11 : SubRefuteFrom 688033792 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,11),(8,10),(2,5),(2,4),(11,29),(10,27),(8,24),(5,17),(4,15),(2,12)] (boolAndR (boolAnd40 mBatch1)) s3
lemma s12 : SubRefuteFrom 22548578325 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,10),(11,34),(10,32),(8,30),(0,5),(0,4)] (boolAndL (boolAnd41 mBatch1)) s3
lemma s13 : SubRefuteFrom 7516221440 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(5,11),(4,10),(2,8),(11,32),(10,31),(8,30),(5,14),(4,13),(2,12)] (boolAndR (boolAnd41 mBatch1)) s3
lemma s14 : SubRefuteFrom 11811205120 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,10),(2,4),(11,33),(10,31),(8,30),(5,15),(4,13),(2,12)] (boolAndL (boolAnd42 mBatch1)) s3
lemma s15 : SubRefuteFrom 23622410240 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(2,5),(5,4),(5,8),(4,11),(2,10),(11,34),(10,32),(8,31),(5,16),(4,14),(2,13)] (boolAndR (boolAnd42 mBatch1)) s3
lemma s16 : SubRefuteFrom 7518027776 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(5,11),(4,10),(2,8),(11,32),(10,31),(8,30),(5,20),(4,19),(2,18)] (boolAndL (boolAnd43 mBatch1)) s3
lemma s17 : SubRefuteFrom 83220 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(5,11),(11,16),(5,14),(2,10)] (boolAndR (boolAnd43 mBatch1)) s3
lemma s18 : SubRefuteFrom 83906565 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,11),(11,26),(2,24),(8,14),(5,12),(2,10),(0,4)] (boolAndL (boolAnd40 mBatch2)) s3
lemma s19 : SubRefuteFrom 553785408 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,2),(2,11),(2,5),(11,10),(10,29),(8,24),(2,4),(5,17),(4,12),(2,6)] (boolAndR (boolAnd40 mBatch2)) s3
lemma s20 : SubRefuteFrom 5368729605 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(8,11),(11,32),(2,30),(8,14),(5,12),(2,10),(0,4)] (boolAndL (boolAnd41 mBatch2)) s3
lemma s21 : SubRefuteFrom 5452595205 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(5,11),(5,10),(11,32),(10,30),(4,26),(5,24),(4,0),(0,8)] (boolAndR (boolAnd41 mBatch2)) s3
lemma s22 : SubRefuteFrom 5452615680 INP_ALL 3 := transportAFast (M' := 3380) (A' := INP_ALL) [(5,11),(5,10),(4,2),(2,8),(11,32),(10,30),(8,26),(5,24),(4,14),(2,12)] (boolAndL (boolAnd42 mBatch2)) s3
lemma s23 : SubRefuteFrom 3445 INP_ALL 4 := prove_submatAS c23 (bc s3 ball_nil) o23
lemma s24 : SubRefuteFrom 855641280 INP_ALL 4 := transportAFast (M' := 3445) (A' := INP_ALL) [(5,4),(4,0),(0,29),(0,6),(6,8),(5,28),(4,25),(2,24),(0,7)] (boolAndR (boolAnd42 mBatch2)) s23
lemma s25 : SubRefuteFrom 855846912 INP_ALL 4 := transportAFast (M' := 3445) (A' := INP_ALL) [(0,4),(4,2),(5,11),(4,6),(2,10),(0,8),(11,29),(10,28),(8,25),(6,24),(5,17),(4,16),(2,13),(0,12)] (boolAndL (boolAnd43 mBatch2)) s23
lemma s26 : SubRefuteFrom 87381 INP_ALL 4 := prove_submatAS c26 (bc s17 ball_nil) o26
lemma s27 : SubRefuteFrom 91542 INP_ALL 5 := prove_submatAS c27 (bc s4 ball_nil) o27
lemma s28 : SubRefuteFrom 158118 INP_ALL 4 := prove_submatAS c28 (bc s2 ball_nil) o28
lemma s29 : SubRefuteFrom 216372 INP_ALL 5 := prove_submatAS c29 (bc s3 ball_nil) o29
lemma s30 : SubRefuteFrom 352322901 INP_ALL 5 := prove_submatAS c30 (bc s0 ball_nil) o30
lemma s31 : SubRefuteFrom 620759397 INP_ALL 5 := transportAFast (M' := 352322901) (A' := INP_ALL) [(28,29),(10,11),(4,5)] (boolAndR (boolAnd43 mBatch2)) s30
lemma s32 : SubRefuteFrom 822086769 INP_ALL 4 := transportAFast (M' := 87381) (A' := INP_ALL) [(16,29),(4,28),(10,24),(4,14),(10,2),(4,11),(4,8),(2,12),(4,0),(2,5),(0,6)] (boolAndL (boolAnd40 mBatch3)) s26
lemma s33 : SubRefuteFrom 117469191 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(8,7),(8,10),(7,26),(7,16),(10,25),(8,24),(7,12),(0,4)] (boolAndR (boolAnd40 mBatch3)) s27
lemma s34 : SubRefuteFrom 184594443 INP_ALL 4 := transportAFast (M' := 87381) (A' := INP_ALL) [(14,8),(8,27),(8,16),(14,25),(2,10),(10,24),(8,15),(2,13),(4,3),(3,12),(2,1),(1,6)] (boolAndL (boolAnd41 mBatch3)) s26
lemma s35 : SubRefuteFrom 234938382 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(10,8),(8,7),(7,27),(7,16),(10,26),(8,25),(7,15),(3,4)] (boolAndR (boolAnd41 mBatch3)) s27
lemma s36 : SubRefuteFrom 587345955 INP_ALL 4 := transportAFast (M' := 87381) (A' := INP_ALL) [(4,14),(16,29),(14,25),(4,8),(10,24),(8,17),(2,13),(4,12),(4,5),(2,1),(1,0),(0,6)] (boolAndL (boolAnd42 mBatch3)) s26
lemma s37 : SubRefuteFrom 620908581 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(8,13),(7,29),(13,26),(7,16),(10,24),(8,17),(7,12),(1,5),(1,0),(0,4)] (boolAndR (boolAnd42 mBatch3)) s27
lemma s38 : SubRefuteFrom 318846144 INP_ALL 5 := transportAFast (M' := 352322901) (A' := INP_ALL) [(26,25),(25,28),(10,6),(10,2),(8,16),(6,4),(6,0),(4,13),(2,12),(0,7)] (boolAndL (boolAnd43 mBatch3)) s30
lemma s39 : SubRefuteFrom 352408896 INP_ALL 5 := transportAFast (M' := 352322901) (A' := INP_ALL) [(26,28),(10,2),(8,4),(6,0),(4,16),(2,14),(0,12)] (boolAndR (boolAnd43 mBatch3)) s30
lemma s40 : SubRefuteFrom 587348160 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(8,7),(8,14),(7,29),(14,25),(7,16),(10,24),(8,17),(7,1),(1,4),(4,12),(2,11),(1,6)] (boolAndL (boolAnd40 mBatch4)) s27
lemma s41 : SubRefuteFrom 620910912 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(7,14),(8,29),(14,13),(13,26),(8,16),(10,24),(8,1),(7,17),(1,4),(4,12),(2,11),(1,6)] (boolAndR (boolAnd40 mBatch4)) s27
lemma s42 : SubRefuteFrom 822287424 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(8,7),(8,10),(7,2),(2,29),(10,28),(2,14),(10,13),(8,24),(7,17),(1,16),(4,12),(2,11),(1,6)] (boolAndL (boolAnd41 mBatch4)) s27
lemma s43 : SubRefuteFrom 357826581 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(10,13),(8,14),(7,16),(16,28),(14,26),(13,24),(10,22),(8,20),(7,18),(1,0),(0,4)] (boolAndR (boolAnd41 mBatch4)) s27
lemma s44 : SubRefuteFrom 323749056 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(8,7),(7,10),(8,14),(7,13),(10,16),(16,28),(14,25),(13,24),(10,2),(8,22),(7,1),(1,4),(4,19),(2,18),(1,6)] (boolAndL (boolAnd42 mBatch4)) s27
lemma s45 : SubRefuteFrom 22548579669 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(14,16),(16,34),(14,32),(13,30),(6,1),(4,8),(2,10),(1,0),(0,7)] (boolAndR (boolAnd42 mBatch4)) s27
lemma s46 : SubRefuteFrom 39728449893 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(14,16),(16,35),(14,32),(13,30),(2,11),(6,1),(4,8),(4,5),(2,10),(1,0),(0,7)] (boolAndL (boolAnd43 mBatch4)) s27
lemma s47 : SubRefuteFrom 7516221447 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(8,7),(8,10),(7,32),(7,16),(10,31),(8,30),(7,12),(0,4)] (boolAndR (boolAnd43 mBatch4)) s27
lemma s48 : SubRefuteFrom 23622410262 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(10,34),(8,32),(7,31)] (boolAndL (boolAnd40 mBatch5)) s27
lemma s49 : SubRefuteFrom 39728599077 INP_ALL 5 := transportAFast (M' := 216372) (A' := INP_ALL) [(11,8),(8,35),(8,16),(11,32),(10,30),(8,12),(0,4)] (boolAndR (boolAnd40 mBatch5)) s29
lemma s50 : SubRefuteFrom 55834787892 INP_ALL 5 := transportAFast (M' := 216372) (A' := INP_ALL) [(11,35),(10,34),(8,32)] (boolAndL (boolAnd41 mBatch5)) s29
lemma s51 : SubRefuteFrom 20401173696 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(16,8),(14,34),(13,10),(10,7),(10,2),(8,31),(7,4),(4,30),(2,12),(1,6)] (boolAndR (boolAnd41 mBatch5)) s27
lemma s52 : SubRefuteFrom 22548665664 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(14,16),(16,13),(16,8),(14,10),(13,34),(10,7),(10,2),(8,4),(7,32),(4,30),(2,12),(1,6)] (boolAndL (boolAnd42 mBatch5)) s27
lemma s53 : SubRefuteFrom 37581109440 INP_ALL 4 := transportAFast (M' := 158118) (A' := INP_ALL) [(14,35),(2,5),(11,13),(8,31),(5,30),(2,12),(1,6)] (boolAndR (boolAnd42 mBatch5)) s28
lemma s54 : SubRefuteFrom 22554083349 INP_ALL 5 := transportAFast (M' := 216372) (A' := INP_ALL) [(11,17),(10,14),(8,16),(17,34),(16,32),(14,30),(11,22),(10,20),(8,18),(0,5),(0,4)] (boolAndL (boolAnd43 mBatch5)) s29
lemma s55 : SubRefuteFrom 20406153216 INP_ALL 5 := transportAFast (M' := 216372) (A' := INP_ALL) [(11,10),(10,17),(8,14),(17,34),(16,5),(14,31),(2,4),(11,30),(10,22),(8,19),(5,18),(4,13),(2,12)] (boolAndR (boolAnd43 mBatch5)) s29
lemma s56 : SubRefuteFrom 22554169344 INP_ALL 5 := transportAFast (M' := 216372) (A' := INP_ALL) [(11,8),(8,17),(14,16),(17,34),(16,5),(14,2),(2,4),(11,32),(10,30),(8,22),(5,20),(4,18),(2,12)] (boolAndL (boolAnd40 mBatch6)) s29
lemma s57 : SubRefuteFrom 40349204517 INP_ALL 5 := transportAFast (M' := 91542) (A' := INP_ALL) [(13,16),(13,14),(1,4),(4,2),(16,35),(14,32),(13,30),(2,29),(1,26),(4,24),(4,7),(4,5),(2,10),(1,0),(0,8)] (boolAndR (boolAnd40 mBatch6)) s27
lemma s58 : SubRefuteFrom 40349356032 INP_ALL 5 := transportAFast (M' := 216372) (A' := INP_ALL) [(17,16),(5,4),(4,2),(17,11),(16,35),(14,10),(2,8),(11,32),(10,30),(8,29),(5,26),(4,24),(2,12)] (boolAndL (boolAnd41 mBatch6)) s29
lemma s59 : SubRefuteFrom 95703 INP_ALL 6 := prove_submatAS c59 (bc s27 (bc s26 ball_nil)) o59
lemma s60 : SubRefuteFrom 162279 INP_ALL 5 := prove_submatAS c60 (bc s28 ball_nil) o60
lemma s61 : SubRefuteFrom 220533 INP_ALL 6 := prove_submatAS c61 (bc s29 ball_nil) o61
lemma s62 : SubRefuteFrom 224694 INP_ALL 6 := prove_submatAS c62 (bc s27 (bc s29 ball_nil)) o62
lemma s63 : SubRefuteFrom 251719695 INP_ALL 6 := prove_submatAS c63 (bc s33 (bc s35 (bc s34 (bc s5 (bc s10 ball_nil))))) o63
lemma s64 : SubRefuteFrom 889409589 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(7,6),(7,10),(6,13),(13,29),(12,16),(10,28),(8,26),(7,24),(6,17),(1,5),(0,4)] (boolAndR (boolAnd41 mBatch6)) s59
lemma s65 : SubRefuteFrom 24696063447 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(14,16),(12,13),(16,34),(14,32),(13,31),(12,30),(4,8),(2,10),(1,6),(0,7)] (boolAndL (boolAnd42 mBatch6)) s59
lemma s66 : SubRefuteFrom 24696157632 INP_ALL 6 := transportAFast (M' := 251719695) (A' := INP_ALL) [(14,34),(15,32),(12,31),(13,30),(15,26),(15,16),(14,27),(13,24),(12,25),(2,3),(0,1),(3,10),(2,8),(1,7),(0,6)] (boolAndR (boolAnd42 mBatch6)) s63
lemma s67 : SubRefuteFrom 54761045184 INP_ALL 6 := prove_submatAS c67 (bc s51 (bc s53 ball_nil)) o67
lemma s68 : SubRefuteFrom 56908537152 INP_ALL 6 := transportAFast (M' := 54761045184) (A' := INP_ALL) [(31,32),(13,14),(7,8)] (boolAndL (boolAnd43 mBatch6)) s67
lemma s69 : SubRefuteFrom 24702185472 INP_ALL 6 := prove_submatAS c69 (bc s56 (bc s55 (bc s16 (bc s15 (bc s13 ball_nil))))) o69
lemma s70 : SubRefuteFrom 117469639 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(4,10),(16,26),(10,25),(8,12),(4,24),(2,13),(0,7)] (boolAndR (boolAnd43 mBatch6)) s59
lemma s71 : SubRefuteFrom 587348195 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(4,14),(16,29),(14,25),(4,2),(2,8),(4,13),(10,24),(8,17),(1,7),(2,12),(4,11),(2,5),(1,0),(0,6)] (boolAndL (boolAnd40 mBatch7)) s59
lemma s72 : SubRefuteFrom 822287473 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(16,4),(4,10),(16,13),(16,1),(10,29),(13,28),(1,7),(10,14),(10,2),(4,24),(7,17),(4,8),(1,12),(4,0),(2,11),(1,5),(0,6)] (boolAndR (boolAnd40 mBatch7)) s59
lemma s73 : SubRefuteFrom 872631604 INP_ALL 6 := transportAFast (M' := 220533) (A' := INP_ALL) [(0,6),(12,29),(11,14),(6,28),(5,16),(2,10),(0,26)] (boolAndL (boolAnd41 mBatch7)) s61
lemma s74 : SubRefuteFrom 7516221895 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(4,10),(16,32),(10,31),(8,12),(4,30),(2,13),(0,7)] (boolAndR (boolAnd41 mBatch7)) s59
lemma s75 : SubRefuteFrom 20401173715 INP_ALL 6 := transportAFast (M' := 95703) (A' := INP_ALL) [(14,34),(10,13),(8,31),(4,12),(2,30),(1,6)] (boolAndL (boolAnd42 mBatch7)) s59
lemma s76 : SubRefuteFrom 22548665685 INP_ALL 6 := transportAFast (M' := 251719695) (A' := INP_ALL) [(14,34),(26,32),(2,30),(2,16),(16,15),(15,10),(14,27),(10,8),(10,13),(8,25),(3,1),(1,12),(3,6),(2,24),(1,4)] (boolAndR (boolAnd42 mBatch7)) s63
lemma s77 : SubRefuteFrom 23622411670 INP_ALL 6 := transportAFast (M' := 251719695) (A' := INP_ALL) [(27,34),(15,32),(3,31),(15,16),(16,26),(15,10),(10,24),(8,12),(3,0),(0,25),(3,7),(2,13),(0,4)] (boolAndL (boolAnd43 mBatch7)) s63
lemma s78 : SubRefuteFrom 55834791220 INP_ALL 6 := transportAFast (M' := 24702185472) (A' := INP_ALL) [(20,35),(20,17),(17,11),(20,10),(11,8),(17,22),(14,34),(10,4),(4,2),(11,19),(10,13),(8,31),(5,18),(4,12),(2,30)] (boolAndR (boolAnd43 mBatch7)) s69
lemma s79 : SubRefuteFrom 40349356069 INP_ALL 7 := prove_submatAS c79 (bc s58 (bc s37 (bc s49 (bc s57 (bc s18 (bc s20 (bc s22 (bc s21 ball_nil)))))))) o79
lemma s80 : SubRefuteFrom 47983018028 INP_ALL 7 := transportAFast (M' := 40349356069) (A' := INP_ALL) [(14,33),(2,27),(17,35),(12,32),(14,30),(12,15),(5,29),(0,26),(2,24),(0,3)] (boolAndL (boolAnd40 mBatch8)) s79
lemma s81 : SubRefuteFrom 22906404885 INP_ALL 7 := transportAFast (M' := 40349356069) (A' := INP_ALL) [(34,35),(28,29),(17,22),(14,20),(12,18),(4,5)] (boolAndR (boolAnd40 mBatch8)) s79
lemma s82 : SubRefuteFrom 47994372140 INP_ALL 7 := transportAFast (M' := 40349356069) (A' := INP_ALL) [(14,12),(12,33),(2,27),(17,35),(14,32),(12,30),(17,23),(14,21),(12,20),(5,29),(0,26),(2,24),(0,3)] (boolAndL (boolAnd41 mBatch8)) s79
lemma s83 : SubRefuteFrom 22906490880 INP_ALL 7 := transportAFast (M' := 40349356069) (A' := INP_ALL) [(34,35),(28,29),(14,12),(17,22),(12,5),(14,2),(12,0),(5,20),(2,18),(0,16)] (boolAndR (boolAnd41 mBatch8)) s79
lemma s84 : SubRefuteFrom 28360417280 INP_ALL 7 := transportAFast (M' := 40349356069) (A' := INP_ALL) [(34,17),(14,33),(12,31),(28,5),(2,27),(0,25),(17,35),(14,32),(12,30),(17,22),(5,29),(2,26),(14,21),(0,24),(12,19),(5,16),(2,15),(0,13)] (boolAndL (boolAnd42 mBatch8)) s79
lemma s85 : SubRefuteFrom 654473703 INP_ALL 8 := prove_submatAS c85 (bc s71 (bc s70 (bc s41 (bc s31 (bc s33 (bc s60 (bc s28 (bc s40 (bc s37 ball_nil))))))))) o85
lemma s86 : SubRefuteFrom 889412981 INP_ALL 8 := prove_submatAS c86 (bc s64 (bc s73 (bc s72 (bc s61 (bc s39 (bc s31 (bc s41 (bc s30 (bc s37 (bc s42 ball_nil)))))))))) o86
lemma s87 : SubRefuteFrom 1006882620 INP_ALL 8 := transportAFast (M' := 889412981) (A' := INP_ALL) [(24,27),(12,15),(6,9),(0,3)] (boolAndR (boolAnd42 mBatch8)) s86
lemma s88 : SubRefuteFrom 24696157655 INP_ALL 8 := prove_submatAS c88 (bc s74 (bc s59 (bc s75 (bc s65 (bc s76 (bc s77 (bc s47 (bc s45 (bc s52 (bc s27 (bc s48 (bc s51 ball_nil)))))))))))) o88
lemma s89 : SubRefuteFrom 32212379550 INP_ALL 8 := transportAFast (M' := 24696157655) (A' := INP_ALL) [(30,33),(12,15),(6,9),(0,3)] (boolAndL (boolAnd43 mBatch8)) s88
lemma s90 : SubRefuteFrom 56908537205 INP_ALL 8 := prove_submatAS c90 (bc s76 (bc s61 (bc s78 (bc s68 (bc s50 (bc s45 (bc s49 (bc s46 (bc s29 (bc s26 (bc s20 ball_nil))))))))))) o90
lemma s91 : SubRefuteFrom 24702185495 INP_ALL 8 := transportAFast (M' := 56908537205) (A' := INP_ALL) [(31,8),(8,35),(8,11),(8,5),(17,22),(14,34),(5,10),(11,20),(10,19),(8,18),(5,13),(5,1),(4,12),(2,30),(1,6)] (boolAndR (boolAnd43 mBatch8)) s90
lemma s92 : SubRefuteFrom 158118 (inpA 4094) 5 := prove_submatAS c92 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s2)) ball_nil) o92
lemma s93 : SubRefuteFrom 22548579669 (inpA 4094) 6 := prove_submatAS c93 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s12)) ball_nil) o93
lemma s94 : SubRefuteFrom 23622321558 (inpA 4094) 5 := prove_submatAS c94 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s1)) ball_nil) o94
lemma s95 : SubRefuteFrom 30064772892 (inpA 4094) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(30,33),(6,9),(0,3)] (boolAndL (boolAnd40 mBatch9)) s93
lemma s96 : SubRefuteFrom 22900899861 (inpA 4094) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(30,34),(6,10),(10,28),(8,26),(6,24),(0,4)] (boolAndR (boolAnd40 mBatch9)) s93
lemma s97 : SubRefuteFrom 24696063447 (inpA 4094) 7 := prove_submatAS c97 (bc s93 (bc s94 ball_nil)) o97
lemma s98 : SubRefuteFrom 22900901205 (inpA 4094) 8 := prove_submatAS c98 (bc s96 (bc s93 (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s30)) ball_nil))) o98
lemma s99 : SubRefuteFrom 87381 (inpA 4093) 5 := transportAFast (M' := 23622321558) (A' := (inpA 4094)) [(16,14),(16,32),(14,34),(12,31),(6,1),(4,8),(2,10),(1,0),(0,7)] (boolAndL (boolAnd41 mBatch9)) s94
lemma s100 : SubRefuteFrom 91542 (inpA 4093) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(16,14),(16,32),(14,34),(13,30),(0,7),(4,8),(2,10),(0,6),(0,1)] (boolAndR (boolAnd41 mBatch9)) s93
lemma s101 : SubRefuteFrom 216372 (inpA 4093) 6 := prove_submatAS c101 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s3)) ball_nil) o101
lemma s102 : SubRefuteFrom 95703 (inpA 4093) 7 := transportAFast (M' := 24696063447) (A' := (inpA 4094)) [(16,14),(13,12),(16,32),(14,34),(13,30),(12,31),(4,8),(2,10),(1,6),(0,7)] (boolAndL (boolAnd42 mBatch9)) s97
lemma s103 : SubRefuteFrom 220533 (inpA 4093) 7 := prove_submatAS c103 (bc s101 (bc s99 ball_nil)) o103
lemma s104 : SubRefuteFrom 385971671 (inpA 4093) 9 := prove_submatAS c104 (bc s102 (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s70)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s38)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s39)) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s30)) (bc s100 (bc s99 ball_nil))))))) o104
lemma s105 : SubRefuteFrom 20401173696 (inpA 4091) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(31,32),(4,2),(2,0),(0,16),(0,8),(4,13),(2,12),(0,7)] (boolAndR (boolAnd42 mBatch9)) s93
lemma s106 : SubRefuteFrom 22548665664 (inpA 4091) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(4,16),(2,14),(0,12)] (boolAndL (boolAnd43 mBatch9)) s93
lemma s107 : SubRefuteFrom 22900985856 (inpA 4091) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(30,34),(6,10),(0,4),(10,28),(8,26),(6,24),(4,16),(2,14),(0,12)] (boolAndR (boolAnd43 mBatch9)) s93
lemma s108 : SubRefuteFrom 38168309760 (inpA 4091) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(17,16),(17,14),(5,4),(5,2),(17,11),(16,35),(14,31),(4,10),(2,8),(11,30),(10,29),(8,25),(5,24),(4,13),(2,12)] (boolAndL (boolAnd40 mBatch10)) s101
lemma s109 : SubRefuteFrom 45801971712 (inpA 4091) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(17,16),(5,2),(5,4),(17,11),(16,35),(4,8),(14,33),(2,10),(11,31),(10,29),(8,27),(5,25),(4,15),(2,13)] (boolAndR (boolAnd40 mBatch10)) s101
lemma s110 : SubRefuteFrom 24696157632 (inpA 4091) 7 := prove_submatAS c110 (bc s105 (bc s106 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s4)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s13)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s15)) ball_nil))))) o110
lemma s111 : SubRefuteFrom 54761045184 (inpA 4091) 7 := prove_submatAS c111 (bc s105 ball_nil) o111
lemma s112 : SubRefuteFrom 46892494848 (inpA 4091) 7 := prove_submatAS c112 (bc s109 (bc s108 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s14)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s11)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s9)) ball_nil))))) o112
lemma s113 : SubRefuteFrom 620910949 (inpA 4091) 7 := prove_submatAS c113 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s41)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s37)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s19)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s18)) ball_nil)))) o113
lemma s114 : SubRefuteFrom 20719940800 (inpA 4091) 8 := transportAFast (M' := 22900901205) (A' := (inpA 4094)) [(31,32),(25,26),(4,2),(2,0),(0,16),(0,8),(4,13),(2,12),(0,7)] (boolAndL (boolAnd41 mBatch10)) s98
lemma s115 : SubRefuteFrom 20724842496 (inpA 4087) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(5,11),(4,10),(2,8),(17,34),(16,31),(14,30),(11,28),(10,25),(8,24),(5,22),(4,19),(2,18)] (boolAndR (boolAnd41 mBatch10)) s101
lemma s116 : SubRefuteFrom 22906404864 (inpA 4087) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(5,11),(4,10),(2,8),(17,34),(16,32),(14,30),(11,28),(10,26),(8,24),(5,22),(4,20),(2,18)] (boolAndL (boolAnd42 mBatch10)) s101
lemma s117 : SubRefuteFrom 45812809728 (inpA 4087) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(14,16),(5,11),(4,8),(2,10),(17,35),(16,33),(14,31),(11,29),(10,27),(8,25),(5,23),(4,21),(2,19)] (boolAndR (boolAnd42 mBatch10)) s101
lemma s118 : SubRefuteFrom 46903590912 (inpA 4087) 7 := transportAFast (M' := 46892494848) (A' := (inpA 4091)) [(17,23),(15,21),(13,19),(12,18)] (boolAndL (boolAnd43 mBatch10)) s112
lemma s119 : SubRefuteFrom 357827925 (inpA 4087) 7 := transportAFast (M' := 620910949) (A' := (inpA 4091)) [(28,29),(17,22),(14,20),(12,18),(10,11),(4,5)] (boolAndR (boolAnd43 mBatch10)) s113
lemma s120 : SubRefuteFrom 630458725 (inpA 4087) 7 := transportAFast (M' := 620910949) (A' := (inpA 4091)) [(17,23),(14,20),(12,18)] (boolAndL (boolAnd40 mBatch11)) s113
lemma s121 : SubRefuteFrom 20724843712 (inpA 4087) 7 := prove_submatAS c121 (bc s115 ball_nil) o121
lemma s122 : SubRefuteFrom 587348160 (inpA 4079) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(29,25),(25,24),(29,4),(25,0),(24,2),(2,34),(0,30),(4,32),(2,10),(10,17),(0,13),(0,6),(6,8),(4,12),(2,11),(0,7)] (boolAndR (boolAnd40 mBatch11)) s93
lemma s123 : SubRefuteFrom 822287424 (inpA 4079) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(29,28),(29,4),(28,0),(24,2),(2,10),(4,6),(2,8),(0,34),(10,30),(8,17),(6,32),(4,16),(2,12),(0,11)] (boolAndL (boolAnd41 mBatch11)) s93
lemma s124 : SubRefuteFrom 855850176 (inpA 4079) 8 := prove_submatAS c124 (bc s123 (bc s122 (bc (subRefuteFrom_of_full 4079 (subRefute_of_all s38)) (bc (subRefuteFrom_of_full 4079 (subRefute_of_all s24)) (bc (subRefuteFrom_of_full 4079 (subRefute_of_all s25)) ball_nil))))) o124
lemma s125 : SubRefuteFrom 7516221447 (inpA 4063) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(31,0),(0,2),(2,34),(0,30),(4,32),(2,14),(0,13),(4,12),(4,1),(2,10),(1,6),(0,8)] (boolAndR (boolAnd41 mBatch11)) s93
lemma s126 : SubRefuteFrom 15032442894 (inpA 4063) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(33,2),(2,4),(0,31),(2,32),(4,34),(0,30),(2,15),(4,14),(0,13),(4,3),(3,8),(2,10),(0,6),(0,1)] (boolAndL (boolAnd42 mBatch11)) s93
lemma s127 : SubRefuteFrom 23622410262 (inpA 4063) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(2,4),(0,31),(2,32),(4,34),(0,30),(2,16),(4,14),(0,13),(4,8),(2,10),(0,6),(0,1)] (boolAndR (boolAnd42 mBatch11)) s93
lemma s128 : SubRefuteFrom 16106188815 (inpA 4063) 7 := transportAFast (M' := 24696157632) (A' := (inpA 4091)) [(33,14),(16,15),(15,32),(14,34),(13,30),(12,31),(3,2),(1,0),(3,8),(2,10),(1,6),(0,7)] (boolAndL (boolAnd43 mBatch11)) s110
lemma s129 : SubRefuteFrom 24696156183 (inpA 4063) 7 := transportAFast (M' := 24696157632) (A' := (inpA 4091)) [(16,32),(14,34),(13,30),(12,31),(4,2),(1,0),(4,8),(2,10),(1,6),(0,7)] (boolAndR (boolAnd43 mBatch11)) s110
lemma s130 : SubRefuteFrom 16110059535 (inpA 4063) 7 := transportAFast (M' := 24696157632) (A' := (inpA 4091)) [(33,14),(16,32),(14,34),(13,30),(12,31),(16,21),(14,20),(13,19),(12,18),(3,2),(1,0),(3,8),(2,10),(1,6),(0,7)] (boolAndL (boolAnd40 mBatch12)) s110
lemma s131 : SubRefuteFrom 24696157655 (inpA 4063) 9 := prove_submatAS c131 (bc s129 (bc s127 (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s66)) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s65)) (bc s125 (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s51)) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s45)) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s52)) ball_nil)))))))) o131
lemma s132 : SubRefuteFrom 117469191 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(26,25),(26,32),(25,8),(24,2),(8,34),(8,10),(10,14),(8,13),(4,12),(4,1),(2,30),(1,6)] (boolAndR (boolAnd40 mBatch12)) s93
lemma s133 : SubRefuteFrom 620908581 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(29,8),(26,32),(24,2),(8,34),(10,17),(8,14),(4,12),(4,6),(4,5),(2,30)] (boolAndL (boolAnd41 mBatch12)) s93
lemma s134 : SubRefuteFrom 119275527 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(26,25),(26,32),(25,8),(24,2),(8,34),(8,10),(10,20),(8,19),(4,18),(4,1),(2,30),(1,6)] (boolAndR (boolAnd41 mBatch12)) s93
lemma s135 : SubRefuteFrom 357826581 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(28,8),(26,32),(24,2),(8,34),(10,22),(8,20),(4,18),(4,6),(2,30)] (boolAndL (boolAnd42 mBatch12)) s93
lemma s136 : SubRefuteFrom 357827904 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(28,26),(28,32),(26,8),(24,2),(8,34),(2,10),(8,4),(10,30),(8,6),(6,0),(4,22),(2,20),(0,18)] (boolAndR (boolAnd42 mBatch12)) s93
lemma s137 : SubRefuteFrom 596379840 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(29,25),(29,32),(25,8),(24,2),(8,34),(8,10),(2,30),(10,23),(8,19),(6,0),(4,18),(2,11),(0,7)] (boolAndL (boolAnd43 mBatch12)) s93
lemma s138 : SubRefuteFrom 323825664 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(28,8),(25,32),(24,2),(8,34),(4,6),(2,30),(10,22),(8,19),(6,18),(4,16),(2,13),(0,12)] (boolAndR (boolAnd43 mBatch12)) s93
lemma s139 : SubRefuteFrom 357912576 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(28,8),(26,32),(24,2),(8,34),(4,6),(2,30),(10,22),(8,20),(6,18),(4,16),(2,14),(0,12)] (boolAndL (boolAnd40 mBatch13)) s93
lemma s140 : SubRefuteFrom 7516221447 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(31,8),(8,34),(8,10),(10,14),(8,13),(4,12),(4,1),(2,30),(1,6)] (boolAndR (boolAnd40 mBatch13)) s93
lemma s141 : SubRefuteFrom 7516221888 (inpA 4031) 5 := transportAFast (M' := 23622321558) (A' := (inpA 4094)) [(30,2),(2,34),(2,10),(2,4),(10,14),(8,31),(4,13),(2,12),(1,6)] (boolAndL (boolAnd41 mBatch13)) s94
lemma s142 : SubRefuteFrom 37581109440 (inpA 4031) 5 := transportAFast (M' := 158118) (A' := (inpA 4094)) [(14,35),(2,5),(11,13),(8,31),(5,30),(2,12),(1,6)] (boolAndR (boolAnd41 mBatch13)) s92
lemma s143 : SubRefuteFrom 39728601408 (inpA 4031) 5 := transportAFast (M' := 158118) (A' := (inpA 4094)) [(14,11),(11,35),(2,5),(11,13),(8,7),(7,32),(5,30),(2,12),(1,6)] (boolAndL (boolAnd42 mBatch13)) s92
lemma s144 : SubRefuteFrom 7518027783 (inpA 4031) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(31,8),(8,34),(8,10),(10,20),(8,19),(4,18),(4,1),(2,30),(1,6)] (boolAndR (boolAnd42 mBatch13)) s93
lemma s145 : SubRefuteFrom 38168309760 (inpA 4031) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(17,5),(5,16),(5,10),(17,14),(16,35),(14,31),(4,2),(2,8),(11,30),(10,29),(8,25),(5,24),(4,13),(2,12)] (boolAndL (boolAnd43 mBatch13)) s101
lemma s146 : SubRefuteFrom 40349356032 (inpA 4031) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(5,11),(17,16),(5,4),(4,10),(17,14),(16,35),(14,2),(2,8),(11,32),(10,30),(8,29),(5,26),(4,24),(2,12)] (boolAndR (boolAnd43 mBatch13)) s101
lemma s147 : SubRefuteFrom 20724842496 (inpA 4031) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(5,11),(11,16),(4,10),(5,14),(4,2),(2,8),(17,34),(16,31),(14,30),(11,28),(10,25),(8,24),(5,22),(4,19),(2,18)] (boolAndL (boolAnd40 mBatch14)) s101
lemma s148 : SubRefuteFrom 38177341440 (inpA 4031) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(5,11),(11,16),(4,10),(5,14),(4,2),(2,8),(17,35),(16,31),(14,30),(11,29),(10,25),(8,24),(5,23),(4,19),(2,18)] (boolAndR (boolAnd40 mBatch14)) s101
lemma s149 : SubRefuteFrom 855850176 (inpA 4031) 8 := transportAFast (M' := 22900901205) (A' := (inpA 4094)) [(29,25),(25,17),(29,32),(26,16),(25,8),(8,2),(17,34),(16,28),(8,10),(2,30),(10,24),(8,13),(6,0),(4,12),(2,11),(0,7)] (boolAndL (boolAnd41 mBatch14)) s98
lemma s150 : SubRefuteFrom 20401172499 (inpA 3967) 5 := transportAFast (M' := 23622321558) (A' := (inpA 4094)) [(30,10),(10,32),(2,8),(10,16),(8,13),(2,12),(4,31),(2,0),(0,7)] (boolAndR (boolAnd41 mBatch14)) s94
lemma s151 : SubRefuteFrom 20406076608 (inpA 3967) 5 := transportAFast (M' := 158118) (A' := (inpA 4094)) [(5,11),(11,14),(5,2),(5,8),(17,34),(14,31),(2,30),(11,22),(2,13),(8,19),(1,7),(5,18),(2,10),(1,6)] (boolAndL (boolAnd42 mBatch14)) s92
lemma s152 : SubRefuteFrom 20719940800 (inpA 3967) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(17,29),(29,34),(16,28),(17,31),(16,12),(10,24),(12,6),(11,30),(10,13),(6,25),(6,7)] (boolAndR (boolAnd42 mBatch14)) s124
lemma s153 : SubRefuteFrom 216372 (inpA 3839) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(11,14),(5,16),(2,10)] (boolAndL (boolAnd43 mBatch14)) s101
lemma s154 : SubRefuteFrom 47244820524 (inpA 3839) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(14,2),(2,8),(8,35),(8,5),(14,11),(11,33),(2,32),(8,15),(5,16),(3,4),(2,10)] (boolAndR (boolAnd43 mBatch14)) s101
lemma s155 : SubRefuteFrom 57982279734 (inpA 3839) 7 := transportAFast (M' := 20724843712) (A' := (inpA 4087)) [(24,18),(18,6),(30,35),(24,32),(6,17),(24,16),(6,13),(18,5),(17,34),(16,28),(14,22),(13,10),(10,4),(6,2),(6,1),(5,31),(4,25),(2,19),(1,7)] (boolAndL (boolAnd40 mBatch15)) s121
lemma s156 : SubRefuteFrom 22900901205 (inpA 3839) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(17,29),(17,11),(29,34),(16,28),(11,32),(11,10),(17,30),(16,26),(10,8),(11,2),(10,13),(8,25),(0,7),(4,12),(2,24),(0,6)] (boolAndR (boolAnd40 mBatch15)) s124
lemma s157 : SubRefuteFrom 749731884 (inpA 3583) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(27,26),(29,8),(27,2),(26,32),(8,4),(4,34),(10,23),(8,21),(4,20),(4,6),(4,5),(2,30),(0,3)] (boolAndL (boolAnd41 mBatch15)) s93
lemma s158 : SubRefuteFrom 749734656 (inpA 3583) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(29,27),(27,26),(29,32),(27,2),(26,8),(8,34),(8,4),(4,10),(2,30),(10,23),(8,6),(6,21),(4,20),(2,11),(0,9)] (boolAndR (boolAnd41 mBatch15)) s93
lemma s159 : SubRefuteFrom 443129856 (inpA 3583) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(27,25),(28,8),(27,2),(25,32),(8,4),(4,34),(4,6),(2,0),(0,30),(10,22),(8,21),(6,19),(4,16),(2,15),(0,13)] (boolAndL (boolAnd42 mBatch15)) s93
lemma s160 : SubRefuteFrom 15036055566 (inpA 3583) 6 := transportAFast (M' := 22548579669) (A' := (inpA 4094)) [(33,2),(2,8),(2,31),(8,34),(4,10),(10,21),(8,20),(4,19),(4,3),(3,0),(2,30),(0,6),(0,1)] (boolAndR (boolAnd42 mBatch15)) s93
lemma s161 : SubRefuteFrom 47983017984 (inpA 3583) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(17,16),(5,10),(17,14),(16,35),(14,8),(14,2),(11,33),(10,32),(8,29),(5,27),(4,26),(2,15)] (boolAndL (boolAnd43 mBatch15)) s101
lemma s162 : SubRefuteFrom 45812809728 (inpA 3583) 6 := transportAFast (M' := 216372) (A' := (inpA 4093)) [(11,16),(5,14),(4,8),(17,35),(16,33),(14,31),(11,29),(10,27),(8,25),(5,23),(4,21),(2,19)] (boolAndR (boolAnd43 mBatch15)) s101
lemma s163 : SubRefuteFrom 973319808 (inpA 3583) 8 := transportAFast (M' := 22900901205) (A' := (inpA 4094)) [(29,27),(29,32),(27,26),(27,2),(26,17),(25,8),(2,16),(17,34),(16,28),(8,4),(2,10),(4,30),(10,24),(2,0),(8,15),(0,6),(6,13),(4,11),(2,9),(0,7)] (boolAndL (boolAnd40 mBatch16)) s98
lemma s164 : SubRefuteFrom 385971671 (inpA 3071) 9 := transportAFast (M' := 385971671) (A' := (inpA 4093)) [(12,26),(8,16),(6,28),(4,7),(2,13),(0,25)] (boolAndR (boolAnd40 mBatch16)) s104
lemma s165 : SubRefuteFrom 855850176 (inpA 2047) 7 := transportAFast (M' := 620910949) (A' := (inpA 4091)) [(0,28),(0,6),(0,5),(5,25),(5,11),(12,29),(11,14),(0,16),(0,8),(6,26),(5,13),(2,10),(0,7)] (boolAndL (boolAnd41 mBatch16)) s113
lemma s166 : SubRefuteFrom 889412928 (inpA 2047) 7 := transportAFast (M' := 620910949) (A' := (inpA 4091)) [(0,5),(12,29),(11,14),(0,2),(6,26),(5,28),(2,16),(0,10)] (boolAndR (boolAnd41 mBatch16)) s113
lemma s167 : SubRefuteFrom 855850227 (inpA 2047) 8 := prove_submatAS c167 (bc s165 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s72)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s71)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s36)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s32)) ball_nil))))) o167
lemma s168 : SubRefuteFrom 587204835 (inpA 2047) 5 := prove_submatAS c168 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s7)) ball_nil) o168
lemma s169 : SubRefuteFrom 822284337 (inpA 2047) 5 := transportAFast (M' := 587204835) (A' := (inpA 2047)) [(25,28),(11,17),(7,16),(6,12),(1,4)] (boolAndL (boolAnd42 mBatch16)) s168
lemma s170 : SubRefuteFrom 922975735 (inpA 2047) 10 := prove_submatAS c170 (bc s167 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s86)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s85)) (bc s166 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s31)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s62)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s61)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s73)) (bc s169 (bc s168 ball_nil)))))))))) o170
lemma s171 : SubRefuteFrom 20406153235 (inpA 3966) 8 := prove_submatAS c171 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch16)) s150) ball_nil) o171
lemma s172 : SubRefuteFrom 20724843712 (inpA 3959) 8 := prove_submatAS c172 (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch16)) s115) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch16)) s151) (bc (subRefuteFrom_of_full 3959 (subRefute_of_all s44)) ball_nil))) o172
lemma s173 : SubRefuteFrom 22906406208 (inpA 3831) 8 := transportAFast (M' := 20724843712) (A' := (inpA 3959)) [(31,32),(25,26),(19,20),(7,8)] (boolAndL (boolAnd40 mBatch17)) s172
lemma s174 : SubRefuteFrom 1006882560 (inpA 3519) 8 := transportAFast (M' := 22900901205) (A' := (inpA 4094)) [(29,27),(27,17),(29,32),(27,2),(26,8),(8,16),(17,34),(16,28),(8,4),(4,10),(2,30),(10,24),(8,6),(6,15),(4,14),(2,11),(0,9)] (boolAndR (boolAnd40 mBatch17)) s98
lemma s175 : SubRefuteFrom 323749075 (inpA 3519) 7 := transportAFast (M' := 24696063447) (A' := (inpA 4094)) [(28,25),(25,22),(28,32),(25,8),(24,2),(22,34),(8,10),(2,4),(10,30),(8,19),(6,0),(4,31),(2,18),(0,7),(0,1)] (boolAndL (boolAnd41 mBatch17)) s97
lemma s176 : SubRefuteFrom 477103900 (inpA 3519) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(27,24),(6,26),(24,22),(22,17),(17,29),(17,21),(11,20),(6,9),(12,8),(11,4),(6,13),(9,25),(8,7),(7,3),(6,2),(4,16),(3,28),(2,10)] (boolAndR (boolAnd41 mBatch17)) s124
lemma s177 : SubRefuteFrom 749734700 (inpA 3519) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(12,27),(27,24),(6,26),(24,23),(23,17),(17,29),(6,11),(17,21),(6,20),(11,9),(12,8),(11,13),(6,5),(9,25),(8,7),(7,3),(6,2),(5,16),(3,28),(2,10)] (boolAndL (boolAnd42 mBatch17)) s124
lemma s178 : SubRefuteFrom 323825683 (inpA 3519) 7 := transportAFast (M' := 24696063447) (A' := (inpA 4094)) [(28,22),(28,8),(25,32),(24,2),(22,10),(10,34),(8,4),(4,6),(6,30),(2,0),(10,19),(8,18),(4,16),(6,13),(4,7),(2,12),(0,31),(0,1)] (boolAndR (boolAnd42 mBatch17)) s97
lemma s179 : SubRefuteFrom 323826880 (inpA 3519) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(22,17),(17,11),(11,29),(17,19),(12,28),(11,18),(10,13),(6,25)] (boolAndL (boolAnd43 mBatch17)) s124
lemma s180 : SubRefuteFrom 443131520 (inpA 3519) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(27,24),(24,22),(22,17),(17,29),(12,11),(17,21),(11,28),(12,19),(11,15),(10,13),(6,25),(6,9)] (boolAndR (boolAnd43 mBatch17)) s124
lemma s181 : SubRefuteFrom 477218560 (inpA 3519) 8 := transportAFast (M' := 855850176) (A' := (inpA 4079)) [(27,24),(6,26),(24,22),(22,17),(17,29),(17,21),(12,28),(11,10),(10,20),(12,15),(11,14),(10,13),(6,25),(6,7),(7,9),(6,8)] (boolAndL (boolAnd40 mBatch18)) s124
lemma s182 : SubRefuteFrom 7516221895 (inpA 3519) 7 := transportAFast (M' := 24696063447) (A' := (inpA 4094)) [(14,34),(10,13),(8,31),(4,12),(2,30),(1,6)] (boolAndR (boolAnd40 mBatch18)) s97
lemma s183 : SubRefuteFrom 38168309795 (inpA 3519) 7 := transportAFast (M' := 220533) (A' := (inpA 4093)) [(17,5),(5,16),(5,4),(4,10),(17,14),(16,35),(14,31),(4,2),(5,8),(11,30),(10,29),(8,25),(2,24),(5,12),(4,13),(2,1),(1,0),(0,6)] (boolAndL (boolAnd41 mBatch18)) s103
lemma s184 : SubRefuteFrom 53448478720 (inpA 3519) 7 := transportAFast (M' := 54761045184) (A' := (inpA 4091)) [(29,31),(11,7),(11,13),(7,34),(7,10),(17,30),(16,6),(13,28),(11,24),(10,23),(7,22),(6,18)] (boolAndR (boolAnd41 mBatch18)) s111
lemma s185 : SubRefuteFrom 323826899 (inpA 3519) 9 := prove_submatAS c185 (bc s179 (bc s175 (bc s178 ball_nil))) o185
lemma s186 : SubRefuteFrom 443131546 (inpA 3519) 9 := transportAFast (M' := 323826899) (A' := (inpA 3519)) [(24,27),(18,21),(12,15),(6,9),(0,3)] (boolAndL (boolAnd42 mBatch18)) s185
lemma s187 : SubRefuteFrom 391999511 (inpA 3519) 9 := prove_submatAS c187 (bc s178 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch18)) s134) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch18)) s135) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch18)) s132) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch19)) s139) ball_nil))))) o187
lemma s188 : SubRefuteFrom 903303221 (inpA 3519) 9 := transportAFast (M' := 391999511) (A' := (inpA 3519)) [(25,29),(19,23),(13,17),(1,5)] (boolAndR (boolAnd40 mBatch19)) s187
lemma s189 : SubRefuteFrom 41876093415 (inpA 3519) 9 := prove_submatAS c189 (bc s182 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch19)) s141) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch19)) s142) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch19)) s140) (bc (subRefuteFrom_of_full 3519 (subRefute_of_all s49)) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch19)) s143) (bc (subRefuteFrom_of_full 3519 (subRefute_of_all s46)) ball_nil))))))) o189
lemma s190 : SubRefuteFrom 49392315310 (inpA 3519) 9 := transportAFast (M' := 41876093415) (A' := (inpA 3519)) [(30,33),(12,15),(6,9),(0,3)] (boolAndL (boolAnd43 mBatch19)) s189
lemma s191 : SubRefuteFrom 32220120990 (inpA 3519) 9 := transportAFast (M' := 41876093415) (A' := (inpA 3519)) [(34,35),(30,33),(12,14),(12,13),(17,22),(14,21),(13,20),(12,19),(10,11),(6,9),(4,5),(0,3)] (boolAndR (boolAnd43 mBatch19)) s189
lemma s192 : SubRefuteFrom 49404185518 (inpA 3519) 9 := transportAFast (M' := 41876093415) (A' := (inpA 3519)) [(30,33),(12,14),(12,13),(17,23),(14,21),(13,20),(12,19),(6,9),(0,3)] (boolAndL (boolAnd40 mBatch20)) s189
lemma s193 : SubRefuteFrom 42530402343 (inpA 3519) 9 := prove_submatAS c193 (bc s183 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch20)) s133) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch20)) s146) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch19)) s140) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch18)) s132) (bc (subRefuteFrom_of_full 3519 (subRefute_of_all s57)) ball_nil)))))) o193
lemma s194 : SubRefuteFrom 32723435550 (inpA 3519) 9 := transportAFast (M' := 42530402343) (A' := (inpA 3519)) [(34,35),(30,33),(28,29),(24,27),(12,14),(12,13),(17,22),(14,21),(13,20),(12,19),(4,5),(0,3)] (boolAndR (boolAnd41 mBatch20)) s193
lemma s195 : SubRefuteFrom 42540466215 (inpA 3519) 9 := transportAFast (M' := 42530402343) (A' := (inpA 3519)) [(17,23),(14,20),(13,19),(12,18)] (boolAndL (boolAnd42 mBatch20)) s193
lemma s196 : SubRefuteFrom 55630049280 (inpA 3519) 9 := prove_submatAS c196 (bc s184 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch20)) s147) (bc (subRefuteFrom_of_full 3519 (subRefute_of_all s55)) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch20)) s145) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch20)) s148) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch21)) s138) ball_nil)))))) o196
lemma s197 : SubRefuteFrom 65447116800 (inpA 3519) 9 := transportAFast (M' := 55630049280) (A' := (inpA 3519)) [(30,31),(31,33),(30,32),(24,25),(25,27),(24,26),(18,19),(19,21),(18,20),(12,13),(13,15),(12,14)] (boolAndR (boolAnd40 mBatch21)) s196
lemma s198 : SubRefuteFrom 22906404885 (inpA 3063) 8 := prove_submatAS c198 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch21)) s116) (bc (subRefuteFrom_of_full 3063 (subRefute_of_all s54)) (bc (subRefuteFrom_of_full 3063 (subRefute_of_all s43)) ball_nil))) o198
lemma s199 : SubRefuteFrom 40358903845 (inpA 2039) 8 := transportAFast (M' := 22906404885) (A' := (inpA 3063)) [(34,35),(28,29),(22,23),(4,5)] (boolAndR (boolAnd41 mBatch21)) s198
lemma s200 : SubRefuteFrom 40349356069 (inpA 2015) 8 := transportAFast (M' := 22906404885) (A' := (inpA 3063)) [(22,35),(4,29),(22,17),(20,14),(18,12),(17,34),(14,30),(12,32),(4,28),(4,5),(2,24),(0,26)] (boolAndL (boolAnd42 mBatch21)) s198
lemma s201 : SubRefuteFrom 956538432 (inpA 3503) 7 := prove_submatAS c201 (bc (subRefuteFrom_of_full 3503 (subRefute_of_all s8)) (bc (subRefuteFrom_of_full 3503 (subRefute_of_all s6)) (bc (subRefuteFrom_of_full 3503 (subRefute_of_all s11)) ball_nil))) o201
lemma s202 : SubRefuteFrom 766771245 (inpA 3503) 7 := transportAFast (M' := 956538432) (A' := (inpA 3503)) [(28,26),(26,29),(10,9),(10,11),(9,23),(11,21),(10,20),(6,18),(11,5),(10,3),(9,2),(6,0),(5,16),(3,15),(2,17),(0,12)] (boolAndR (boolAnd42 mBatch21)) s201
lemma s203 : SubRefuteFrom 732695232 (inpA 3503) 7 := transportAFast (M' := 956538432) (A' := (inpA 3503)) [(25,28),(9,10),(11,23),(10,21),(9,19),(6,18),(11,17),(10,7),(9,15),(7,16),(6,12)] (boolAndL (boolAnd43 mBatch21)) s201
lemma s204 : SubRefuteFrom 460173312 (inpA 3503) 7 := transportAFast (M' := 956538432) (A' := (inpA 3503)) [(25,29),(10,9),(10,11),(9,6),(6,22),(6,17),(11,21),(10,19),(9,18),(6,13)] (boolAndR (boolAnd43 mBatch21)) s201
lemma tM2015 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := prove_rootFreeExact cM2015 (bc s200 ball_nil) oM2015
lemma tM2031 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := prove_rootFreeExact cM2031 (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch22)) s124) ball_nil) oM2031
lemma tM2039 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := prove_rootFreeExact cM2039 (bc s199 ball_nil) oM2039
lemma tM2043 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := prove_rootFreeExact cM2043 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch22)) s170) ball_nil) oM2043
lemma tM2045 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := prove_rootFreeExact cM2045 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch22)) s170) ball_nil) oM2045
lemma tM2046 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := prove_rootFreeExact cM2046 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch22)) s170) ball_nil) oM2046
lemma tM2047 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := prove_rootFreeExact cM2047 (bc s170 ball_nil) oM2047
lemma tM3039 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := prove_rootFreeExact cM3039 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch22)) s131) ball_nil) oM3039
lemma tM3055 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := prove_rootFreeExact cM3055 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch22)) s124) ball_nil) oM3055
lemma tM3063 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := prove_rootFreeExact cM3063 (bc s198 ball_nil) oM3063
lemma tM3067 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := prove_rootFreeExact cM3067 (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch22)) s114) ball_nil) oM3067
lemma tM3069 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := prove_rootFreeExact cM3069 (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch22)) s104) ball_nil) oM3069
lemma tM3070 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := prove_rootFreeExact cM3070 (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch23)) s98) ball_nil) oM3070
lemma tM3071 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := prove_rootFreeExact cM3071 (bc s164 ball_nil) oM3071
lemma tM3487 : RootFree 68719476735 (inpA 3487) 13 (inpA 3487) := prove_rootFreeExact cM3487 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch23)) s128) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch23)) s130) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch23)) s197) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch23)) s196) ball_nil)))) oM3487
lemma tM3503 : RootFree 68719476735 (inpA 3503) 13 (inpA 3503) := prove_rootFreeExact cM3503 (bc s203 (bc s202 (bc s204 (bc s201 ball_nil)))) oM3503
lemma tM3511 : RootFree 68719476735 (inpA 3511) 13 (inpA 3511) := prove_rootFreeExact cM3511 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch23)) s118) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch23)) s180) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch23)) s192) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch24)) s177) ball_nil)))) oM3511
lemma tM3515 : RootFree 68719476735 (inpA 3515) 13 (inpA 3515) := prove_rootFreeExact cM3515 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch24)) s112) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch24)) s190) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch24)) s181) ball_nil))) oM3515
lemma tM3517 : RootFree 68719476735 (inpA 3517) 13 (inpA 3517) := prove_rootFreeExact cM3517 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch24)) s163) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch24)) s176) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch24)) s177) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch24)) s190) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch25)) s174) ball_nil))))) oM3517
lemma tM3518 : RootFree 68719476735 (inpA 3518) 13 (inpA 3518) := prove_rootFreeExact cM3518 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch25)) s193) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch25)) s191) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch25)) s186) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch25)) s195) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch25)) s188) ball_nil))))) oM3518
lemma tM3519 : RootFree 68719476735 (inpA 3519) 13 (inpA 3519) := prove_rootFreeExact cM3519 (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch25)) s163) (bc s177 (bc s181 (bc s194 (bc s189 ball_nil))))) oM3519
lemma tM3551 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := prove_rootFreeExact cM3551 (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch25)) s161) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch26)) s162) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch26)) s126) ball_nil))) oM3551
lemma tM3567 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := prove_rootFreeExact cM3567 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch26)) s163) ball_nil) oM3567
lemma tM3575 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := prove_rootFreeExact cM3575 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch26)) s159) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch26)) s158) (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch26)) s160) ball_nil))) oM3575
lemma tM3579 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := prove_rootFreeExact cM3579 (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch26)) s163) ball_nil) oM3579
lemma tM3581 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := prove_rootFreeExact cM3581 (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch26)) s163) ball_nil) oM3581
lemma tM3582 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := prove_rootFreeExact cM3582 (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch27)) s163) (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch27)) s157) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch27)) s95) ball_nil))) oM3582
lemma tM3583 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := prove_rootFreeExact cM3583 (bc s163 ball_nil) oM3583
lemma tM3807 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := prove_rootFreeExact cM3807 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch27)) s156) ball_nil) oM3807
lemma tM3823 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := prove_rootFreeExact cM3823 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch27)) s156) ball_nil) oM3823
lemma tM3831 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := prove_rootFreeExact cM3831 (bc s173 ball_nil) oM3831
lemma tM3835 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := prove_rootFreeExact cM3835 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch27)) s153) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch27)) s154) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch27)) s107) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch28)) s155) ball_nil)))) oM3835
lemma tM3837 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := prove_rootFreeExact cM3837 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch28)) s156) ball_nil) oM3837
lemma tM3838 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := prove_rootFreeExact cM3838 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch28)) s98) ball_nil) oM3838
lemma tM3839 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := prove_rootFreeExact cM3839 (bc s156 ball_nil) oM3839
lemma tM3935 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := prove_rootFreeExact cM3935 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch28)) s152) ball_nil) oM3935
lemma tM3951 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := prove_rootFreeExact cM3951 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch28)) s124) ball_nil) oM3951
lemma tM3959 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := prove_rootFreeExact cM3959 (bc s172 ball_nil) oM3959
lemma tM3963 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := prove_rootFreeExact cM3963 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch28)) s114) ball_nil) oM3963
lemma tM3965 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := prove_rootFreeExact cM3965 (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch28)) s152) ball_nil) oM3965
lemma tM3966 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := prove_rootFreeExact cM3966 (bc s171 ball_nil) oM3966
lemma tM3967 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := prove_rootFreeExact cM3967 (bc s152 ball_nil) oM3967
lemma tM3999 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := prove_rootFreeExact cM3999 (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch28)) s131) ball_nil) oM3999
lemma tM4015 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := prove_rootFreeExact cM4015 (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch29)) s149) ball_nil) oM4015
lemma tM4023 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := prove_rootFreeExact cM4023 (bc (subRefuteFrom_mono (boolAndR (boolAnd40 mBatch29)) s136) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch29)) s137) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch29)) s144) ball_nil))) oM4023
lemma tM4027 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := prove_rootFreeExact cM4027 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch29)) s149) ball_nil) oM4027
lemma tM4029 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := prove_rootFreeExact cM4029 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch29)) s149) ball_nil) oM4029
lemma tM4030 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := prove_rootFreeExact cM4030 (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch29)) s98) ball_nil) oM4030
lemma tM4031 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := prove_rootFreeExact cM4031 (bc s149 ball_nil) oM4031
lemma tM4063 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := prove_rootFreeExact cM4063 (bc s131 ball_nil) oM4063
lemma tM4079 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := prove_rootFreeExact cM4079 (bc s124 ball_nil) oM4079
lemma tM4087 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := prove_rootFreeExactStep1 (k := 10) cM4087 (bc s117 (bc s119 (bc (subRefuteFrom_of_full 4087 (subRefute_of_all s91)) (bc s116 (bc s120 ball_nil))))) (boolAndR (boolAnd43 mBatch29)) oM4087
lemma tM4091 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := prove_rootFreeExact cM4091 (bc s114 ball_nil) oM4091
lemma tM4093 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := prove_rootFreeExact cM4093 (bc s104 ball_nil) oM4093
lemma tM4094 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := prove_rootFreeExact cM4094 (bc s98 ball_nil) oM4094
lemma tM4095 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := prove_rootFreeExactStep1 (k := 10) cM4095 (bc s84 (bc s80 (bc s83 (bc s88 (bc s87 (bc s81 (bc s82 (bc s89 (bc s86 ball_nil))))))))) mBatch30 oM4095
abbrev allMasks : List ℕ := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3487,3503,3511,3515,3517,3518,3519,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev allRootW : List W := mkInpwA 68719476735 7350883323 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 7350883323 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RootFree 68719476735 (inpA m) 13 (inpA m)) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 68719476735 7350883323 61368593412 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute : SubRefute 68719476735 13 := fullRefute (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2015 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2031 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2039 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2043 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2045 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2046 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2047 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3039 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3055 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3063 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3067 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3069 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3070 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3071 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3487 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3503 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3511 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3515 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3517 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3518 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3519 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3551 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3567 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3575 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3579 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3581 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3582 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3583 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3807 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3823 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3831 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3835 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3837 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3838 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3839 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3935 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3951 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3959 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3963 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3965 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3966 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3967 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3999 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4015 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4023 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4027 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4029 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4030 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4031 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4063 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4079 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4087 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4091 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4093 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4094 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (7350883323 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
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
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (7350883323 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125346__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 19]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [19, 22]⟩, ⟨.not, [20]⟩, ⟨.and, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125346__k14_aux

open PEqualNP.Outside.V_meta_125346__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125346__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7350883323 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7350883323 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
