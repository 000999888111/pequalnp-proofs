import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas), #142044 (Junko Tambo), and #142075 (Uwe Schwarz), Apache-2.0.
Native wire conversion adapted from PR #142044, including the projected-wire route replayed by Lycurgus t2q.
-/

namespace PEqualNP.Outside.V_meta_125384__k14_aux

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

def rawPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_rawPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ rawPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [rawPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

def neighboring (pq : ℕ × ℕ) : Bool := pq.1 / 6 == pq.2 / 6 || pq.1 % 6 == pq.2 % 6
def truncatePairs : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => p :: ((ps.filter neighboring ++ ps.filter (fun q => !(neighboring q))).take 61)
theorem truncatePairs_mem {ps : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ truncatePairs ps) : q ∈ ps := by
  cases ps with
  | nil => exact hq
  | cons p ps =>
    rcases List.mem_cons.mp hq with eq | hm
    · exact List.mem_cons.mpr (Or.inl eq)
    · apply List.mem_cons.mpr
      apply Or.inr
      rcases List.mem_append.mp (List.mem_of_mem_take hm) with h | h
      · exact (List.mem_filter.mp h).1
      · exact (List.mem_filter.mp h).1
theorem truncatePairs_pos {ps : List (ℕ × ℕ)} (h : 0 < ps.length) : 0 < (truncatePairs ps).length := by
  cases ps with
  | nil => exact h
  | cons _ _ => simp [truncatePairs]
def useSmallPairs (M : ℕ) : Bool := ([7190235,11451115,13581555,15445690,721599211,869219520,973319866,988524218,28998108891,28998219456,54774414579,55616683200,55630049331,55630052544,63265312384,64340868800] : List ℕ).contains M
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  if useSmallPairs M then truncatePairs (rawPairs M target cells) else rawPairs M target cells
theorem mkPairs_pos {M target : ℕ} {cells : List ℕ}
    (h : 0 < (rawPairs M target cells).length) : 0 < (mkPairs M target cells).length := by
  unfold mkPairs
  split
  · exact truncatePairs_pos h
  · exact h
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hp
  apply valid_rawPairs M target cells pq
  unfold mkPairs at hp
  split at hp
  · exact truncatePairs_mem hp
  · exact hp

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
def TARGET_FULL : ℕ := 10195993049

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
lemma hGOAL_eq : enc (allCells.map (fun p => (10195993049 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
        have hmem : (p, q) ∈ rawPairs M target (List.range NM) := by
          simp only [rawPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact mkPairs_pos (List.length_pos_of_mem hmem)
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
        have hmem : (p, q) ∈ rawPairs M target (List.range NM) := by
          simp only [rawPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact mkPairs_pos (List.length_pos_of_mem hmem)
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

theorem projectionRoot {M D K k : ℕ} {A : List ℕ} {lanes : List (ℕ × ℕ)}
    (hsub : D &&& M = D)
    (h0 : (TARGET_FULL &&& M) &&& D ≠ 0)
    (h1 : (TARGET_FULL &&& M) &&& D ≠ D)
    (hc : K ≤ k + ((avMA M A).filter (fun w => isFlatOn D w = true)).card)
    (hp : (D, k + 1) ∈ lanes)
    (hl : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) : RootFree M A K A := by
  intro zs S hlen hs hreq hpor
  have heq : S = avMA M A := Finset.Subset.antisymm hs (by
    intro w hw
    obtain ⟨⟨u, hu, rfl⟩, _⟩ := (show (∃ u ∈ A, u &&& M = w) ∧ w ≠ 0 ∧ w ≠ M by
      simpa only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] using hw)
    exact hreq u hu)
  subst S
  have hav : ∀ w ∈ avMA M A, inAvailM D (avMA D A) (w &&& D) := by
    intro w hw
    obtain ⟨⟨a, ha, rfl⟩, _⟩ := (show (∃ a ∈ A, a &&& M = w) ∧ w ≠ 0 ∧ w ≠ M by
      simpa only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] using hw)
    rw [Nat.and_assoc, Nat.and_comm M D, hsub]
    by_cases hz : a &&& D = 0
    · exact Or.inl hz
    by_cases ho : a &&& D = D
    · exact Or.inr (Or.inl ho)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨a, ha, rfl⟩), hz, ho⟩))
  obtain ⟨m, hc', hb⟩ := liveTrace_proj_submat hsub h0 h1 zs (avMA M A) (avMA D A) (livePor_to_trace hpor) hav
  rw [Nat.and_assoc, Nat.and_comm M D, hsub] at hb
  have href : SubRefuteFrom D A k := by simpa using hl (D, k + 1) hp
  exact href (build_mono hb (by omega))

theorem rootFreeComputed {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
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

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {input : List W}
    (hchkA : checkNodeA M target ngoal m60 guard binit K lanes input A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := input
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((input).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ input, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ input, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = input := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

def wZ0 : W := ⟨14,7,219,4,220,0,0,0⟩
def wZ1 : W := ⟨896,504,292,216,220,0,0,0⟩
def wZ2 : W := ⟨130,56,73,48,113,0,0,0⟩
def wZ3 : W := ⟨260,448,146,320,338,0,0,0⟩
def wZ4 : W := ⟨520,7,292,3,291,0,0,0⟩
def wZ5 : W := ⟨26,1023,33825,990,34782,0,0,0⟩
def wZ6 : W := ⟨1664,31744,202950,25600,222406,0,0,0⟩
def wZ7 : W := ⟨106496,1015808,811800,229376,254744,1,0,1⟩
def wZ8 : W := ⟨8322,31744,304425,22528,317737,0,0,0⟩
def wZ9 : W := ⟨33288,1015839,67650,950301,952413,0,0,0⟩
def wZ10 : W := ⟨66576,992,676500,352,676212,0,0,0⟩
def wZ11 : W := ⟨11,255,69905,238,70126,1,0,1⟩
def wZ12 : W := ⟨704,65280,139810,56576,187682,0,0,0⟩
def wZ13 : W := ⟨45056,983040,838860,196608,249036,0,0,0⟩
def wZ14 : W := ⟨4161,3855,279620,2827,281419,0,0,0⟩
def wZ15 : W := ⟨8322,61440,629145,24576,616857,0,0,0⟩
def wZ16 : W := ⟨33288,983280,139810,852176,860882,0,0,0⟩
def wZ17 : W := ⟨30,255,13107,204,13260,0,0,0⟩
def wZ18 : W := ⟨1920,65280,52428,13056,13260,0,0,0⟩
def wZ19 : W := ⟨130,3840,4369,3584,7697,0,0,0⟩
def wZ20 : W := ⟨260,61440,8738,53248,53794,1,0,1⟩
def wZ21 : W := ⟨520,15,17476,11,17483,0,0,0⟩
def wZ22 : W := ⟨1040,240,34952,112,34936,64,0,64⟩
def wZ23 : W := ⟨43,4095,3272356035,3900,3272359740,16777216,0,16777216⟩
def wZ24 : W := ⟨2752,16773120,13089424140,13578240,13099807500,0,0,0⟩
def wZ25 : W := ⟨176128,68702699520,52357696560,16357785600,16370568240,0,0,0⟩
def wZ26 : W := ⟨4161,258111,17452565520,192559,17452692527,1,0,1⟩
def wZ27 : W := ⟨8322,16515072,35995916385,7864320,35995129953,262144,0,262144⟩
def wZ28 : W := ⟨33288,1056968640,4363141380,989859520,5285891780,64,0,64⟩
def wZ29 : W := ⟨133152,67645734912,10907853450,56908316672,57078751882,4096,0,4096⟩
def wZ30 : W := ⟨43,1023,3325135971,924,3325136796,0,0,0⟩
def wZ31 : W := ⟨176128,1047552,13300543884,642048,13300780428,0,0,0⟩
def wZ32 : W := ⟨11272192,34358689792,17734058512,16625172480,16625713680,0,0,0⟩
def wZ33 : W := ⟨266241,31,22167573140,11,22167573131,0,0,0⟩
def wZ34 : W := ⟨532482,32505856,9975407913,23068672,9989039401,0,0,0⟩
def wZ35 : W := ⟨2129928,1040220128,0,1040220128,1040220128,1,0,1⟩
def wZ36 : W := ⟨8519712,33287012352,2216757314,31139463168,31208671298,0,0,0⟩
def wZ37 : W := ⟨43,136365211775,0x8c4996008440833,136365211724,0x8c4997fc844084c,1073741824,0,1073741824⟩
def wZ38 : W := ⟨2752,8658654101376,0x11192002d208b1c0,8658654088704,0x111927e2d208ce40,262144,0,262144⟩
def wZ39 : W := ⟨176128,0x3f800003f8000,0x2620028d00b34204,0x3f800000c8000,0x2623fa8d008cc204,16777216,0,16777216⟩
def wZ40 : W := ⟨11272192,0x3ffc00003fc00000,637786084344840,0x3ffc00001ac00000,0x3ffe44101ac00408,1,0,1⟩
def wZ41 : W := ⟨266305,969588869007,0x222246142511060c,969588867459,0x222246f5e5110183,4096,0,4096⟩
def wZ42 : W := ⟨532610,0x3c070001c07800,0xc4088a900e24811,0x3c070001003000,0xc7c8fa901223011,16777216,0,16777216⟩
def wZ43 : W := ⟨2130440,0x7c0781e06038070,0x10090000420090c0,0x7c0781e04030030,0x17c9781e440310b0,64,0,64⟩
def wZ44 : W := ⟨8521760,0x38038000383c0000,0x1943142980c2122,0x3803800020300000,0x3997b142a0302122,1073741824,0,1073741824⟩
def wZ45 : W := ⟨7,7,112347,4,112348,0,0,0⟩
def wZ46 : W := ⟨448,4088,0,4088,4088,1,0,1⟩
def wZ47 : W := ⟨1835008,258048,149796,110592,112932,0,0,0⟩
def wZ48 : W := ⟨262209,63,149796,27,149787,0,0,0⟩
def wZ49 : W := ⟨524418,29120,37449,24960,58249,0,0,0⟩
def wZ50 : W := ⟨1048836,232960,74898,166400,174738,0,0,0⟩
def wZ51 : W := ⟨43,255,858993459,204,858993612,0,0,0⟩
def wZ52 : W := ⟨11272192,1048320,1145324612,768768,1145813828,0,0,0⟩
def wZ53 : W := ⟨721420288,4293918720,2290649224,2003828736,2004387976,0,0,0⟩
def wZ54 : W := ⟨17039361,15728655,1145324612,11534347,1152664651,0,0,0⟩
def wZ55 : W := ⟨34078722,251662080,286331153,234884608,504438289,64,0,64⟩
def wZ56 : W := ⟨136314888,4026593520,0,4026593520,4026593520,1,0,1⟩
def wZ57 : W := ⟨545259552,983040,2863311530,327680,2862983850,0,0,0⟩
def wZ58 : W := ⟨23,1023,3325135971,924,3325136796,0,0,0⟩
def wZ59 : W := ⟨1472,33553408,4433514628,29223936,4458409092,16777216,0,16777216⟩
def wZ60 : W := ⟨6029312,34326183936,26601087768,7751073792,7777051416,262144,0,262144⟩
def wZ61 : W := ⟨262209,31775,8867029256,23575,8867044631,17039360,0,17039360⟩
def wZ62 : W := ⟨524418,1041203200,1108378657,1007616000,2082407457,1,0,1⟩
def wZ63 : W := ⟨1048836,33318502400,2216757314,31168921600,31236098114,64,0,64⟩
def wZ64 : W := ⟨4195344,992,22167573140,352,22167572852,4096,0,4096⟩
def wZ65 : W := ⟨2752,4095,0xc30c30c30c30c3,3900,0xc30c30c30c3f3c,0x1000000000000040,0,0x1000000000000040⟩
def wZ66 : W := ⟨176128,16773120,0x30c30c30c30c30c,13578240,0x30c30c30ccf330c,68719738880,0,68719738880⟩
def wZ67 : W := ⟨11272192,4398029733888,0x410410410410410,3281069801472,0x41042fbef410410,0x40040000001000000,0,0x40040000001000000⟩
def wZ68 : W := ⟨721420288,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,285873023221760,0,285873023221760⟩
def wZ69 : W := ⟨17043520,0xfc000000003f,0x514514514514514,0xac000000002b,0x514ad451451452b,0x40000000000001000,0,0x40000000000001000⟩
def wZ70 : W := ⟨34087040,0x3f00003f000fc0,0x208208208208208,0x37000037000dc0,0x237208237208dc8,0x40001000000000,0,0x40001000000000⟩
def wZ71 : W := ⟨136348160,0xfc0000fc003f000,0x41041041041041,0xf80000f8003e000,0xf81041f8107e041,0x1000040040000000,0,0x1000040040000000⟩
def wZ72 : W := ⟨545392640,4329343549440,0x8a28a28a28a28a2,1992872427520,0x8a289d8a27628a2,281474976710657,0,281474976710657⟩
def wZ73 : W := ⟨43,68451041343,0xc4699300081021b,68451041316,0xc46993ff0810224,1090523136,0,1090523136⟩
def wZ74 : W := ⟨2752,8727373553600,0x1199200134022ce0,8727373550336,0x119927f134023320,68719738880,0,68719738880⟩
def wZ75 : W := ⟨176128,554153862488064,0x22200246412cd104,554153861652480,0x2221fa4641333104,0,0,0⟩
def wZ76 : W := ⟨721420288,0x3ffe00000fe00000,75353226739712,0x3ffe000005a00000,0x3ffe448885b00000,1,0,1⟩
def wZ77 : W := ⟨16781377,0x3e00f0f06001c7,0x2200020200244104,0x3e00f0f04000c3,0x223e02f2f04440c3,1073741824,0,1073741824⟩
def wZ78 : W := ⟨33562754,0x3c0070003801e00,0x422885441889209,0x3c0070002000c00,0x7e28f5442088c09,16777216,0,16777216⟩
def wZ79 : W := ⟨134251016,0x3c00780f0c00e038,0x89000014002460,0x3c00780f0800c018,0x3c89780f1800c458,68719476736,0,68719476736⟩
def wZ80 : W := ⟨537004064,422212467097600,0x195475a9aa530892,422212465852416,0x1955f5a9aa4c0892,64,0,64⟩
def wZ81 : W := ⟨43,4095,0xc30c30c30c30c3,3900,0xc30c30c30c3f3c,4096,0,4096⟩
def wZ82 : W := ⟨176128,16773120,0x30c30c30c30c30c,13578240,0x30c30c30ccf330c,16777216,0,16777216⟩
def wZ83 : W := ⟨11272192,4398029733888,0x410410410410410,3281069801472,0x41042fbef410410,64,0,64⟩
def wZ84 : W := ⟨721420288,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,262144,0,262144⟩
def wZ85 : W := ⟨17043457,0xfc000000003f,0x514514514514514,0xac000000002b,0x514ad451451452b,0,0,0⟩
def wZ86 : W := ⟨34086914,0x3f00003f000000,0x249249249249249,0x36000036000000,0x276249276249249,0,0,0⟩
def wZ87 : W := ⟨136347656,0xfc0000fc003ffc0,0,0xfc0000fc003ffc0,0xfc0000fc003ffc0,1,0,1⟩
def wZ88 : W := ⟨545390624,4329343549440,0x8a28a28a28a28a2,1992872427520,0x8a289d8a27628a2,0,0,0⟩
def wZ89 : W := ⟨11,15,85,10,90,0,0,0⟩
def wZ90 : W := ⟨704,240,170,80,90,0,0,0⟩
def wZ91 : W := ⟨65,51,0,51,51,0,0,0⟩
def wZ92 : W := ⟨130,192,85,128,149,0,0,0⟩
def wZ93 : W := ⟨520,12,170,4,166,0,0,0⟩
def wZ94 : W := ⟨11,63,37449,54,37494,0,0,0⟩
def wZ95 : W := ⟨704,4032,74898,2880,76626,0,0,0⟩
def wZ96 : W := ⟨2883584,258048,149796,110592,112932,1,0,1⟩
def wZ97 : W := ⟨262209,455,149796,195,149731,0,0,0⟩
def wZ98 : W := ⟨524418,32256,37449,27648,60489,0,0,0⟩
def wZ99 : W := ⟨2097672,229432,74898,163880,173226,0,0,0⟩
def wZ100 : W := ⟨43,4095,0xc30c30c30c30c3,3900,0xc30c30c30c3f3c,16777217,0,16777217⟩
def wZ101 : W := ⟨2752,16773120,0x30c30c30c30c30c,13578240,0x30c30c30ccf330c,68719476800,0,68719476800⟩
def wZ102 : W := ⟨11272192,4398029733888,0x410410410410410,3281069801472,0x41042fbef410410,0,0,0⟩
def wZ103 : W := ⟨721420288,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,1074008064,0,1074008064⟩
def wZ104 : W := ⟨17039425,0xfc000003f03f,0x410410410410410,0xbc000002f02f,0x410bd041042f42f,0,0,0⟩
def wZ105 : W := ⟨34078850,0x3f00003ffc0000,0x41041041041041,0x3e00003ef80000,0x7e04107ef81041,1090519040,0,1090519040⟩
def wZ106 : W := ⟨136315400,0xfc0000fc0000fc0,73201365371863300,0xec0000ec0000ec0,0xec4104ec4104ec4,68719738880,0,68719738880⟩
def wZ107 : W := ⟨545261600,4329327034368,0xaaaaaaaaaaaaaaa,1443109011456,0xaaaa95aaaaaaaaa,4096,0,4096⟩
def wZ108 : W := ⟨43,65535,0x30303030303030303030303,64764,0x3030303030303030303fcfc,0x1000040040040000000040,0,0x1000040040040000000040⟩
def wZ109 : W := ⟨2752,4294901760,0xc0c0c0c0c0c0c0c0c0c0c0c,4092788736,0xc0c0c0c0c0c0c0cf3f30c0c,0x40040000000000040040000,0,0x40040000000000040040000⟩
def wZ110 : W := ⟨176128,0xffff00000000,0x303030303030303030303030,0xcfcf00000000,0x303030303030cfcf30303030,0x40000001001000001000000,0,0x40000001001000001000000⟩
def wZ111 : W := ⟨11272192,0xffffff000000000000,0x404040404040404040404040,0xbfbfbf000000000000,0x404040bfbfbf404040404040,0x40000040040000001000,0,0x40000040040000001000⟩
def wZ112 : W := ⟨721420288,0xffffff000000000000000000,0x808080808080808080808080,0x7f7f7f000000000000000000,0x7f7f7f808080808080808080,0x1001001001000000001,0,0x1001001001000000001⟩
def wZ113 : W := ⟨17043521,0xff000000000000ff00ff,0x505050505050505050505050,0xaf000000000000af00af,0x5050af505050505050af50af,0x1000040000000000000,0,0x1000040000000000000⟩
def wZ114 : W := ⟨34087042,0xff000000ff0000ff000000,0x212121212121212121212121,0xde000000de0000de000000,0x21de212121de2121de212121,0x1000040000000000,0,0x1000040000000000⟩
def wZ115 : W := ⟨136348168,0xff000000ff0000ff0000ff00,0x40404040404040404040404,0xfb000000fb0000fb0000fb00,0xfb040404fb0404fb0404fb04,0x41040000000001040000000,0,0x41040000000001040000000⟩
def wZ116 : W := ⟨545392672,0xff0000ff0000000000,0x8a8a8a8a8a8a8a8a8a8a8a8a,0x750000750000000000,0x8a8a8a758a8a758a8a8a8a8a,0x40001000000000000,0,0x40001000000000000⟩
def wZ117 : W := ⟨27,262143,1090785345,257982,1091039166,0,0,0⟩
def wZ118 : W := ⟨1728,1073479680,6544712070,971243520,7413719430,0,0,0⟩
def wZ119 : W := ⟨110592,67645734912,61083979320,7516192768,8470629944,0,0,0⟩
def wZ120 : W := ⟨4161,16515135,8726282760,14417975,8738603575,0,0,0⟩
def wZ121 : W := ⟨8322,1056964608,18543350865,771751936,19029890129,0,0,0⟩
def wZ122 : W := ⟨33288,67645738944,2181570690,65498255168,65532342082,0,0,0⟩
def wZ123 : W := ⟨66576,258048,39268272420,110592,39268235556,1,0,1⟩
def wZ124 : W := ⟨51,16383,811647363,15996,811662972,0,0,0⟩
def wZ125 : W := ⟨3264,268419072,3246589452,243056640,3464283660,0,0,0⟩
def wZ126 : W := ⟨208896,34091302912,30301501552,4026531840,4263262320,0,0,0⟩
def wZ127 : W := ⟨4161,2080895,4328785936,1818735,4330342511,0,0,0⟩
def wZ128 : W := ⟨8322,266338304,8928120993,197132288,9056047265,1,0,1⟩
def wZ129 : W := ⟨66576,16256,18397340228,7552,18397339076,64,0,64⟩
def wZ130 : W := ⟨133152,34091302912,2705491210,31406948352,31428085002,0,0,0⟩
def wZ131 : W := ⟨58,562400197607679,0x86200004421011b,562400197607652,0x863ff80442101e4,4096,0,4096⟩
def wZ132 : W := ⟨3712,8444249301327616,0x3180618a09022e24,8444249301324032,0x319e618a09023124,1,0,1⟩
def wZ133 : W := ⟨237568,0x3fe00000001fe000,0x48610804cd040,0x3fe0000000132000,0x3fe4861080533040,64,0,64⟩
def wZ134 : W := ⟨15204352,1071644672,0x208082012800080,761266176,0x20808202d600080,16781312,0,16781312⟩
def wZ135 : W := ⟨973078528,548682072064,0x411104520100000,252329328640,0x411103ae0100000,1074004032,0,1074004032⟩
def wZ136 : W := ⟨34087042,8444256832200448,0x8208200c0645109,8444253604679168,0x83e820100844e09,0,0,0⟩
def wZ137 : W := ⟨136348168,0x7e01f860300e007,0x1000200201002204,0x7e01f840200c003,0x17e03f840200c203,262144,0,262144⟩
def wZ138 : W := ⟨272696336,528280977408248,0x228c0cb8128884e0,528040459239448,0x228decc012888418,16777216,0,16777216⟩
def wZ139 : W := ⟨545392672,0x380000003c1f0000,0x55351452c130812,0x38000000100c0000,0x3d535145100c0812,1073741824,0,1073741824⟩
def wZ140 : W := ⟨19,1023,33825,990,34782,0,0,0⟩
def wZ141 : W := ⟨1216,1047552,67650,979968,980034,0,0,0⟩
def wZ142 : W := ⟨77824,0,947100,0,947100,1,0,1⟩
def wZ143 : W := ⟨4161,31775,135300,27675,158875,0,0,0⟩
def wZ144 : W := ⟨8322,1015808,304425,720896,730409,0,0,0⟩
def wZ145 : W := ⟨66576,992,608850,416,608690,0,0,0⟩
def wZ146 : W := ⟨1728,16383,811647363,15996,811662972,0,0,0⟩
def wZ147 : W := ⟨110592,2080768,7575375388,1622016,7576538652,0,0,0⟩
def wZ148 : W := ⟨7077888,34357641216,25972715616,8386510848,8388096096,0,0,0⟩
def wZ149 : W := ⟨266304,127,9739768356,91,9739768411,64,0,64⟩
def wZ150 : W := ⟨532608,266354560,2164392968,249576320,2397191048,0,0,0⟩
def wZ151 : W := ⟨2130432,34093383680,270549121,33824931840,33827029121,0,0,0⟩
def wZ152 : W := ⟨4260864,0,22185027922,0,22185027922,1,0,1⟩
def wZ153 : W := ⟨51,548682072575,0x422118004422033,548682072524,0x42211ffc44221cc,262144,0,262144⟩
def wZ154 : W := ⟨3264,562400197737984,0x8c40008c804c640,562400197687296,0x8c5ff88c8053840,16777216,0,16777216⟩
def wZ155 : W := ⟨208896,8444249305382912,0x3300663300b90884,8444249301712896,0x331e663300870884,64,0,64⟩
def wZ156 : W := ⟨13369344,0x3fe000003fc00000,7186700912562440,0x3fe000000cc00000,0x3ff988440cc01108,1073741824,0,1073741824⟩
def wZ157 : W := ⟨266305,0xf87c0001e0f,0x1108a0501108180c,0xf87c0000603,0x1108afd7d1080603,16777216,0,16777216⟩
def wZ158 : W := ⟨532610,0x3e1f00003c1e000,0x240202a100d12011,0x3e1f0000300c000,0x27e3f2a10310c011,1073741824,0,1073741824⟩
def wZ159 : W := ⟨4260880,515396076016,0xa554c06622043c0,515396075568,0xa554c7e62204230,1,0,1⟩
def wZ160 : W := ⟨8521760,0x3c1e00003c3e0000,0xa011088c068422,0x3c1e000030380000,0x3cbe1108b0388422,4096,0,4096⟩
def wZ161 : W := ⟨30,16383,811647363,15996,811662972,4096,0,4096⟩
def wZ162 : W := ⟨1920,268419072,3246589452,243056640,3464283660,0,0,0⟩
def wZ163 : W := ⟨122880,34091302912,30301501552,4026531840,4263262320,17039360,0,17039360⟩
def wZ164 : W := ⟨8322,2080768,4599335057,1802240,4600858769,1,0,1⟩
def wZ165 : W := ⟨16644,266338304,9198670114,195035136,9322402082,64,0,64⟩
def wZ166 : W := ⟨33288,34091303039,1082196484,33017561211,33026015867,262144,0,262144⟩
def wZ167 : W := ⟨66576,16256,19479536712,7040,19479534536,16781312,0,16781312⟩
def wZ168 : W := ⟨3264,137170518143,0x10c62320010080b3,137170518092,0x10c6233ff10080cc,4399120252928,0,4399120252928⟩
def wZ169 : W := ⟨208896,962072678272,0x2319cc0332481744,962072676480,0x2319cce3324818c4,68719476800,0,68719476800⟩
def wZ170 : W := ⟨13369344,561850442313728,0xc2000cc44136008,561850442092544,0xc21ffcc44149008,281474993487872,0,281474993487872⟩
def wZ171 : W := ⟨855638016,0x3ffe00000ff80000,17663197972480,0x3ffe000007580000,0x3ffe1010875c0800,262144,0,262144⟩
def wZ172 : W := ⟨17043520,0x3e0000f038000f,0x250044450019210c,0x3e0000f0200003,0x253e4445f0212103,4398063288320,0,4398063288320⟩
def wZ173 : W := ⟨34087040,0xfc01f1f00c07070,0x8800010401240,0xfc01f1f00806030,0xfc89f1f10806230,281543696191488,0,281543696191488⟩
def wZ174 : W := ⟨272696320,0x300000000f000000,0xa7329aa67024411,0x3000000008000000,0x3a7329aa68024411,1073741825,0,1073741825⟩
def wZ175 : W := ⟨545392640,528727654502272,0x1084121088a488a2,528727654205184,0x1085f2f088a30722,0,0,0⟩
def wZ176 : W := ⟨59,8589934591,0x180300600c0180300600c0180300600c01803,8577345532,0x180300600c0180300600c01803007ff3fe7fc,0x40001001000001000000,0,0x40001001000001000000⟩
def wZ177 : W := ⟨3776,0x7ffffe00000000,0xe01c0380700e01c0380700e01c0380700e01c,0x7e3fc600000000,0xe01c0380700e01c0380700e7e3fc60700e01c,1073741824,0,1073741824⟩
def wZ178 : W := ⟨241664,0x1fffff80000000000000,0x700e01c0380700e01c0380700e01c0380700e0,0x1c7f8f80000000000000,0x700e01c0380700e01c1c7f8f8e01c0380700e0,0x1000040000000000040000,0,0x1000040000000000040000⟩
def wZ179 : W := ⟨15466496,0x3fffffffe0000000000000000000,0x180300600c0180300600c0180300600c0180300,0x27fcff9fe0000000000000000000,0x180300600c027fcff9fec0180300600c0180300,0x41001000041000000000,0,0x41001000041000000000⟩
def wZ180 : W := ⟨989855744,0x3ffffffffffc000000000000000000000000000,0x200400801002004008010020040080100200400,0x1ffbff7feffc000000000000000000000000000,0x1ffbff7feffe004008010020040080100200400,0x1000040040041000001000,0,0x1000040040041000001000⟩
def wZ181 : W := ⟨17043521,0x1ffc0000000000000000ffe000007ff,0x90120240480901202404809012024048090120,0x1b7c0000000000000000dbe000006df,0x90120241b7c9012024048090120dbe480906df,0x1041000001040000040,0,0x1041000001040000040⟩
def wZ182 : W := ⟨34087042,0xffe00000000ffe000007ff00000000000,0x20841082104208410821042084108210420841,0xf7c00000000f7c000007be00000000000,0x20841f7c10420841f7c10420fbe08210420841,0x1040000001040000000000,0,0x1040000001040000000000⟩
def wZ183 : W := ⟨136348168,0x7ff000000007ff000003ff800000003ff800,0x2004008010020040080100200400801002004,0x7fb000000007fb000003fd800000003fd800,0x27fb008010027fb008013fd804008013fd804,0x1040000041040041041000,0,0x1040000041040041041000⟩
def wZ184 : W := ⟨272696336,0x3ff8000000000000000000000000001ffc00000,0x144288510a2144288510a2144288510a2144288,0x2bb80000000000000000000000000015dc00000,0x2bba88510a2144288510a21442885115dd44288,1,0,1⟩
def wZ185 : W := ⟨545392672,0x3ff800001ffc0000000000000000,0x20941282504a0941282504a0941282504a09412,0x1f6800000fb40000000000000000,0x209412825049f6c12824fb60941282504a09412,0x1040040001000000000,0,0x1040040001000000000⟩
def wZ186 : W := ⟨1728,4095,3272356035,3900,3272359740,0,0,0⟩
def wZ187 : W := ⟨7077888,16773120,13089424140,13578240,13099807500,0,0,0⟩
def wZ188 : W := ⟨28991029248,68702699520,52357696560,16357785600,16370568240,0,0,0⟩
def wZ189 : W := ⟨1074004032,1056964671,4363141380,989855803,5285888315,64,0,64⟩
def wZ190 : W := ⟨2148008064,262080,17452565520,195520,17452694480,4096,0,4096⟩
def wZ191 : W := ⟨8592032256,67662249984,1090785345,66588246016,66605027393,262144,0,262144⟩
def wZ192 : W := ⟨17184064512,0,45812984490,0,45812984490,1,0,1⟩
def wZ193 : W := ⟨27,2198754820351,0x888020000008815,2198754820330,0x88803fff00088ea,262208,0,262208⟩
def wZ194 : W := ⟨1728,0xfe0000007f00,0x1313004232083328,0xfe0000004c00,0x1313fe4232084c28,16781312,0,16781312⟩
def wZ195 : W := ⟨7077888,0x7f0000003f8000,0x2400648c40730442,0x7f0000000c8000,0x247f648c404c8442,68719476737,0,68719476737⟩
def wZ196 : W := ⟨28991029248,0x3f8000000fc00000,0x6499318d844080,0x3f80000002400000,0x3fe4993182444080,285874096963584,0,285874096963584⟩
def wZ197 : W := ⟨1074004033,0x7801e01f1c00703,0x2000208400510402,0x7801e01f1800301,0x27803e85f1910301,4466765987840,0,4466765987840⟩
def wZ198 : W := ⟨2148008066,0x7e0000007f800,0x8a80b108484c815,0x7e00000033000,0x8afeb1084833015,0,0,0⟩
def wZ199 : W := ⟨8592032264,0x3878003e0e38000c,72339344195064072,0x3878003e0c300004,0x3979007e1c301104,281474993487872,0,281474993487872⟩
def wZ200 : W := ⟨17184064528,1924145348848,0x1656d42b692222e0,1924145348624,0x1656d5eb69222210,1074003968,0,1074003968⟩
def wZ201 : W := ⟨1728,68652368127,0x230461000810133,68652368076,0x230461ffc8101cc,0,0,0⟩
def wZ202 : W := ⟨110592,2130303782656,0x1cc398018c081e44,2130303779072,0x1cc399f18c081144,1,0,1⟩
def wZ203 : W := ⟨7077888,0xffe000007f000,0x2100006610166008,0xffe0000019000,0x210ffe6610119008,0,0,0⟩
def wZ204 : W := ⟨28991029248,0x3ff0000003f80000,0xc218863608080,0x3ff0000000980000,0x3ffc218860988080,64,0,64⟩
def wZ205 : W := ⟨1074008128,0x1f000007c78000f,0x24008822801a220c,0x1f000007c600003,0x25f08822fc622203,0,0,0⟩
def wZ206 : W := ⟨2148016256,68236292976880,0x8450080252094c0,68236292939824,0x8453e8fa5206430,0,0,0⟩
def wZ207 : W := ⟨8592065024,0x3e0fc1f003870f00,4505798659080465,0x3e0fc1f003060e00,0x3e1fc3f003060e11,0,0,0⟩
def wZ208 : W := ⟨17184130048,0,0x13aa755d5a444822,0,0x13aa755d5a444822,64,0,64⟩
def wZ209 : W := ⟨27,1073741823,0x40100401004010040100401,1072692222,0x4010040100401007feffbfe,64,0,64⟩
def wZ210 : W := ⟨1728,0x3ffffc0000000,0x180601806018060180601806,0x3f9fe40000000,0x18060180601bf9fe40601806,262144,0,262144⟩
def wZ211 : W := ⟨110592,0xffc000000000000,0xe0380e0380e0380e0380e038,0xf1c000000000000,0xe0380e038f1c380e0380e038,262145,0,262145⟩
def wZ212 : W := ⟨7077888,0xfffff000000000000000,0x300c0300c0300c0300c0300c0,0xcff3f000000000000000,0x300c0cff3f300c0300c0300c0,1090519040,0,1090519040⟩
def wZ213 : W := ⟨28991029248,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,1090523136,0,1090523136⟩
def wZ214 : W := ⟨1074008129,0x3ff0000000000ffc00003ff,0x1204812048120481204812048,0x3b70000000000edc00003b7,0x123b71204812048edc48123b7,1073741824,0,1073741824⟩
def wZ215 : W := ⟨2148016258,0x3ff003ff0000000000,0x4451144511445114451144511,0x2ee002ee0000000000,0x44511446ee446ee4451144511,0,0,0⟩
def wZ216 : W := ⟨8592065032,0xffc00ffc00ffc0000000ffc00,0x80200802008020080200802,0xff400ff400ff40000000ff400,0xff402ff402ff40200802ff402,266240,0,266240⟩
def wZ217 : W := ⟨17184130064,1072693248,0xa92a4a92a4a92a4a92a4a92a4,363855872,0xa92a4a92a4a92a4a915ba92a4,16777216,0,16777216⟩
def wZ218 : W := ⟨51,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,64,0,64⟩
def wZ219 : W := ⟨208896,1072693248,0x701c0701c0701c,1043333120,0x701c073e30701c,4096,0,4096⟩
def wZ220 : W := ⟨13369344,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩
def wZ221 : W := ⟨54760833024,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩
def wZ222 : W := ⟨1074008065,0xffc0000000003ff,0x90240902409024,0xf6c0000000003db,0xf6c2409024093db,1,0,1⟩
def wZ223 : W := ⟨2148016130,0xffc0000000,0x224892248922489,951335256064,0x22489dd88922489,4096,0,4096⟩
def wZ224 : W := ⟨17184129040,1047552,0x541505415054150,703488,0x5415054150abd50,64,0,64⟩
def wZ225 : W := ⟨34368258080,0x3ff003ff00000,0x80a0280a0280a02,559651952263168,0x809fd809fd80a02,0,0,0⟩
def wZ226 : W := ⟨51,0x3ffe00000001ff,0x840000010108233,0x3ffe00000001cc,0x87ffe00101083cc,69793218561,0,69793218561⟩
def wZ227 : W := ⟨208896,0x7c0000000007e00,0x3003061122011c44,0x7c0000000006200,0x37c3061122016244,1074003968,0,1074003968⟩
def wZ228 : W := ⟨13369344,0x3800000001ff8000,0x184082204660088,0x3800000001998000,0x3984082205998088,68719476736,0,68719476736⟩
def wZ229 : W := ⟨855638016,68685922304,0x8100448802000,50298093568,0x8100bb6802000,4096,0,4096⟩
def wZ230 : W := ⟨54760833024,2130303778816,0x630e1c881084100,206158430208,0x630e03881084100,16777280,0,16777280⟩
def wZ231 : W := ⟨1090785281,0xfff00e00000f,0x108500300622040c,0xffc008000003,0x1085ffc008220403,64,0,64⟩
def wZ232 : W := ⟨2181570562,0x38000000f00f8000,0x2522240b0098811,0x3800000040060000,0x3a52224040060811,69793218560,0,69793218560⟩
def wZ233 : W := ⟨17452564496,0x3f000f000001f0,0x25004c8b004411c0,0x3f000400000030,0x253f4c8400441030,16777217,0,16777217⟩
def wZ234 : W := ⟨34905128992,0x7c0000001f07e00,0x828910449906222,0x7c0000000601c00,0xfe8910448601c22,262144,0,262144⟩
def wZ235 : W := ⟨59,8589934591,0x300600c0180300600c01803,8577345532,0x300600c01803007ff3fe7fc,64,0,64⟩
def wZ236 : W := ⟨3776,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,262144,0,262144⟩
def wZ237 : W := ⟨241664,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,1073741824,0,1073741824⟩
def wZ238 : W := ⟨63350767616,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,16781313,0,16781313⟩
def wZ239 : W := ⟨1073745985,0xffe00000000ffe000007ff,0x200400801002004008010020,0xfbe00000000fbe000007df,0x20fbe08010020fbe080107df,1090519040,0,1090519040⟩
def wZ240 : W := ⟨2147491970,0x7ff00000000000,0x141282504a0941282504a0941,0x6be00000000000,0x141282504a0ebe282504a0941,266240,0,266240⟩
def wZ241 : W := ⟨8589967880,0x7ff000003ff800000003ff800,0x40080100200400801002004,0x7fb000003fd800000003fd800,0x7fb008013fd804008013fd804,266240,0,266240⟩
def wZ242 : W := ⟨17179935760,8585740288,0x288510a2144288510a2144288,5867831296,0x288510a21442885115dd44288,65,0,65⟩
def wZ243 : W := ⟨34359871520,0x1ffc0000000000000000,0x41282504a0941282504a09412,0xfb40000000000000000,0x412824fb60941282504a09412,1090519040,0,1090519040⟩
def wZ244 : W := ⟨51,0x3fff00000003ff,0xc0000042084033,0x3fff00000003cc,0xffff00420843cc,64,0,64⟩
def wZ245 : W := ⟨3264,0x3fc000000007fc00,284775660227648,0x3fc0000000067000,0x3fc1030080167040,266240,0,266240⟩
def wZ246 : W := ⟨208896,33030144,0x3060c0804e21084,18350080,0x3060c08051a1084,4096,0,4096⟩
def wZ247 : W := ⟨13369344,34326183936,0x408101318002108,21038628864,0x4081014e6002108,262144,0,262144⟩
def wZ248 : W := ⟨54760833024,0xf800000000,0x3830e0e421040200,103079215104,0x3830e01c21040200,1,0,1⟩
def wZ249 : W := ⟨1074008129,0x3fc0fff800003c0f,0xa00190820300c,0x3fc0ffe000000c03,0x3fcaffe108200c03,0,0,0⟩
def wZ250 : W := ⟨2148016258,1040695296,0x954242026464011,402751488,0x954242018418011,262144,0,262144⟩
def wZ251 : W := ⟨17184130064,0x3f0000000003f0,0x16005942108087c0,0x3f000000000030,0x163f594210808430,64,0,64⟩
def wZ252 : W := ⟨34368260128,33319026688,0x20a18284c1190822,12899581952,0x20a1828300e10822,4096,0,4096⟩
def wZ253 : W := ⟨3264,9006649498927359,0xc20000020040133,9006649498927308,0xc3fff80200401cc,4160,0,4160⟩
def wZ254 : W := ⟨208896,0x3e0000000003f00,0x3000c18444804e44,0x3e0000000003100,0x33e0c18444807144,64,0,64⟩
def wZ255 : W := ⟨13369344,0x3c000000007fc000,0xc3020881198008,0x3c00000000664000,0x3cc3020881664008,4096,0,4096⟩
def wZ256 : W := ⟨855638016,17171480576,0x404010a201000,12708741120,0x40402f5a01000,1,0,1⟩
def wZ257 : W := ⟨54760833024,532575944704,0x318387210422080,51539607552,0x318380e10422080,262144,0,262144⟩
def wZ258 : W := ⟨1090785344,70351623028751,0x1041400c0188820c,70300058255363,0x10417ff002088203,0,0,0⟩
def wZ259 : W := ⟨2181570688,0x3c1fc0001c03c0f0,72067008941933760,0x3c1fc00008018030,0x3d1fc89008018430,4096,0,4096⟩
def wZ260 : W := ⟨17452565504,16642998272,0x26aa9322e0110811,4294967296,0x26aa932100110811,1,0,1⟩
def wZ261 : W := ⟨34905131008,0x3e00000007c3f00,0x81424410a643122,0x3e0000000180e00,0xbf424410a180e22,0,0,0⟩
def wZ262 : W := ⟨3712,251658255,0x330c730c70114147,251658248,0x330c730c7f114148,64,0,64⟩
def wZ263 : W := ⟨15204352,0xffff0000ff0,4644337132634768,0xffff0000d60,4661929050246496,4096,0,4096⟩
def wZ264 : W := ⟨973078528,0xffff000000ff000,70900814848,0xffff000000b6000,0xffff010820b6400,1,0,1⟩
def wZ265 : W := ⟨62277025792,0x3000000000f00000,0xce30ce30ce82828,0x3000000000100000,0x3ce30ce30c182828,262144,0,262144⟩
def wZ266 : W := ⟨2181562496,0x3f003ff00303f,0x420042000202028,0x3f003ff001017,0x423f423ff201017,262144,0,262144⟩
def wZ267 : W := ⟨8726249984,0x30fc00fc00f0c0c0,72076286005100609,0x30fc00fc00e08080,0x31fc11fc10e08081,64,0,64⟩
def wZ268 : W := ⟨17452499968,0xf000000000f0000,0x1055aa45254b0292,0xf00000000040000,0x1f55aa4525440292,4096,0,4096⟩
def wZ269 : W := ⟨34904999936,0xf0000000f00,0x2a8a409aca849d04,0xf0000000200,0x2a8a4f9aca849204,1,0,1⟩
def wZ270 : W := ⟨59,4398046511103,0xc003000c003000c003000c003000c003000c003000c003000c003,4397241155580,0xc003000c003000c003000c003000c003000c003000fffcfff3ffc,0x1040041000000040,0,0x1040041000000040⟩
def wZ271 : W := ⟨3776,0x3ffffffc0000000000,0x7001c007001c007001c007001c007001c007001c007001c007001c,0x3fe3ff8c0000000000,0x7001c007001c007001c007001c007001c0073fe3ff8c01c007001c,0x1001000000040000,0,0x1001000000040000⟩
def wZ272 : W := ⟨241664,0x3ffffffc00000000000000000,0x3800e003800e003800e003800e003800e003800e003800e003800e0,0x3f1ffc7c00000000000000000,0x3800e003800e003800e003800e00383f1ffc7c0e003800e003800e0,0x41040000000000,0,0x41040000000000⟩
def wZ273 : W := ⟨15466496,0xffffffffffc000000000000000000000000,0xc003000c003000c003000c003000c003000c003000c003000c00300,0xf3ffcfff3fc000000000000000000000000,0xc003000c003000c00300f3ffcfff3fc3000c003000c003000c00300,16777216,0,16777216⟩
def wZ274 : W := ⟨989855744,0xffffffffffffff00000000000000000000000000000000000,0x10004001000400100040010004001000400100040010004001000400,0xefffbffefffbff00000000000000000000000000000000000,0x1000400efffbffefffbff10004001000400100040010004001000400,0x41000041001000,0,0x41000041001000⟩
def wZ275 : W := ⟨63350767616,0xfffffff0000000000000000000000000000000000000000000000000,0xe003800e003800e003800e003800e003800e003800e003800e003800,0x1ffc7ff0000000000000000000000000000000000000000000000000,0x1ffc7ffe003800e003800e003800e003800e003800e003800e003800,1,0,1⟩
def wZ276 : W := ⟨1090785345,0x3fff00000000003fff000000000000000000000fffc0000003fff,0x4801200480120048012004801200480120048012004801200480120,0x3edf00000000003edf000000000000000000000fb7c0000003edf,0x483edf04801200483edf048012004801200480120fb7c1200483edf,4398046511104,0,4398046511104⟩
def wZ277 : W := ⟨2181570690,0xfffc0000000000fffc0000003fff00000000000000,0x21048412104841210484121048412104841210484121048412104841,0xdef80000000000def800000037be00000000000000,0x21048412104841def88412104841def884121077be21048412104841,0x1040000000000000,0,0x1040000000000000⟩
def wZ278 : W := ⟨8726282760,0xfffc0000003fff00000000003fff0000000fffc0000000000fffc000,0x100040010004001000400100040010004001000400100040010004,0xffec0000003ffb00000000003ffb0000000ffec0000000000ffec000,0xffec0040013ffb00100040013ffb0010004ffec0040010004ffec004,0x1000001040040000,0,0x1000001040040000⟩
def wZ279 : W := ⟨17452565520,0xfffc00000000000000000000000000000000003fff0000000,0x4a212884a212884a212884a212884a212884a212884a212884a21288,0xb5dc00000000000000000000000000000000002d770000000,0x4a21288b5dd2884a212884a212884a212884a212884a22d774a21288,64,0,64⟩
def wZ280 : W := ⟨34905131040,0xfffc0000003fff000000000000000000000,0x904a412904a412904a412904a412904a412904a412904a412904a412,0x6fb40000001bed000000000000000000000,0x904a412904a412904a4126fb64129049bed904a412904a412904a412,281474976714752,0,281474976714752⟩
def wZ281 : W := ⟨106496,1015808,811800,229376,254744,0,0,0⟩
def wZ282 : W := ⟨66576,992,676500,352,676212,1,0,1⟩
def wZ283 : W := ⟨2752,4095,3272356035,3900,3272359740,0,0,0⟩
def wZ284 : W := ⟨176128,16773120,13089424140,13578240,13099807500,0,0,0⟩
def wZ285 : W := ⟨1073745984,1056964671,4363141380,989855803,5285888315,1,0,1⟩
def wZ286 : W := ⟨8589967872,67645992960,1090785345,66572247040,66589286465,64,0,64⟩
def wZ287 : W := ⟨34359871488,16515072,37086701730,7602176,37085391010,4096,0,4096⟩
def wZ288 : W := ⟨3776,562675075514879,0x3986000405002277,562675075514760,0x3987ffc405002388,0,0,0⟩
def wZ289 : W := ⟨241664,0x7fe00000007fe00,53602402557064,0x7fe000000062200,0x7fe30c0482e2288,0,0,0⟩
def wZ290 : W := ⟨989855744,0x380000003ff80000,0x8410012520000,0x380000002da80000,0x380841002daa0000,1,0,1⟩
def wZ291 : W := ⟨1090523200,0x38000fc3c018000f,17593260327944,0x38000fc380100007,0x38001fc380104407,0,0,0⟩
def wZ292 : W := ⟨8724185600,0x7e003c03001e00,0x880000401000211,0x7e003802001c00,0x8fe003802001c11,0,0,0⟩
def wZ293 : W := ⟨17448371200,1006632960,0x1522a4912c011022,268435456,0x1522a49110011022,1,0,1⟩
def wZ294 : W := ⟨34896742400,0x78000000007e000,0x204d492212562044,0x78000000001c000,0x27cd49221251c044,0,0,0⟩
def wZ295 : W := ⟨176128,4095,0xc30c30c30c30c3,3900,0xc30c30c30c3f3c,0,0,0⟩
def wZ296 : W := ⟨11272192,1073737728,73201365371863300,1005563904,73201366309253380,0,0,0⟩
def wZ297 : W := ⟨721420288,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0,0,0⟩
def wZ298 : W := ⟨1090785280,0x3f000fc0000000,91501706714829125,0x3a000e80000000,0x17a145e85145145,0,0,0⟩
def wZ299 : W := ⟨8726282240,0xfc0fc0000fc003f,0,0xfc0fc0000fc003f,0xfc0fc0000fc003f,1,0,1⟩
def wZ300 : W := ⟨34905128960,1056968640,0xa28a28a28a28a28,385877440,0xa28a28a17a285e8,0,0,0⟩
def wZ301 : W := ⟨3264,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,0,0,0⟩
def wZ302 : W := ⟨208896,1072693248,0x701c0701c0701c,1043333120,0x701c073e30701c,0,0,0⟩
def wZ303 : W := ⟨1074008128,0xffc0000000003ff,0x90240902409024,0xf6c0000000003db,0xf6c2409024093db,0,0,0⟩
def wZ304 : W := ⟨17184130048,0,0x545515455154551,0,0x545515455154551,1,0,1⟩
def wZ305 : W := ⟨34368260096,0x3ff003ff00000,0x80a0280a0280a02,559651952263168,0x809fd809fd80a02,0,0,0⟩
def wZ306 : W := ⟨1664,31,101475,28,101500,0,0,0⟩
def wZ307 : W := ⟨106496,992,405900,608,406124,0,0,0⟩
def wZ308 : W := ⟨6815744,1047552,541200,506880,507408,0,0,0⟩
def wZ309 : W := ⟨2130432,1016800,33825,984000,985025,0,0,0⟩
def wZ310 : W := ⟨4260864,0,879450,0,879450,1,0,1⟩
def wZ311 : W := ⟨3200,127,811647363,124,811647484,0,0,0⟩
def wZ312 : W := ⟨13107200,2097024,1082196484,2030976,1084161412,0,0,0⟩
def wZ313 : W := ⟨838860800,34357641216,2164392968,32193380352,32193512456,0,0,0⟩
def wZ314 : W := ⟨17452499968,34091302912,10010317477,24159191040,24237396645,0,0,0⟩
def wZ315 : W := ⟨34904999936,2080768,20020634954,868352,20020290890,0,0,0⟩
def wZ316 : W := ⟨3712,251658255,0x330c730c70114147,251658248,0x330c730c7f114148,1,0,1⟩
def wZ317 : W := ⟨973078528,0xffff000000ff000,70900814848,0xffff000000b6000,0xffff010820b6400,64,0,64⟩
def wZ318 : W := ⟨8726249984,0x30fc00fc00f0c0c0,72076286005100609,0x30fc00fc00e08080,0x31fc11fc10e08081,262145,0,262145⟩
def wZ319 : W := ⟨34904999936,0xf0000000f00,0x2a8a409aca849d04,0xf0000000200,0x2a8a4f9aca849204,64,0,64⟩
def wZ320 : W := ⟨3264,137371844735,0xc2183200004009b,137371844708,0xc21833ffc0400e4,0,0,0⟩
def wZ321 : W := ⟨208896,962072682368,0x30c60c030c48a724,962072680576,0x30c60ce30c48b8a4,0,0,0⟩
def wZ322 : W := ⟨855638016,0x3ffff00003fe000,17449437184,0x3ffff00002ea000,0x3ffff04102ea800,1,0,1⟩
def wZ323 : W := ⟨1090523200,0x3c007f00ffc06007,0x42000100402104,0x3c007f00ff804003,0x3c427f01ff804103,0,0,0⟩
def wZ324 : W := ⟨17448371200,0x3e00000003c0000,0x240ca9aa492c0409,0x3e0000000100000,0x27eca9aa49100409,1,0,1⟩
def wZ325 : W := ⟨34896742400,962072682368,0xa31421492115892,962072676096,0xa3142f492114712,0,0,0⟩
def wZ326 : W := ⟨3776,16777215,0x7007007007007007007007007007007007007,16748536,0x7007007007007007007007007007007ff8ff8,64,0,64⟩
def wZ327 : W := ⟨241664,0xffffff000000,0x38038038038038038038038038038038038038,0xfc7fc7000000,0x38038038038038038038038038fc7fc7038038,0x40041040001040000,0,0x40041040001040000⟩
def wZ328 : W := ⟨15466496,0xfffffffff000000000000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0,0xf3ff3ff3f000000000000,0xc00c00c00c00c00c0f3ff3ff3f0c00c00c00c0,0x41000001040000001,0,0x41000001040000001⟩
def wZ329 : W := ⟨989855744,0xffffffffffff000000000000000000000,0x100100100100100100100100100100100100100,0xeffeffeffeff000000000000000000000,0x100100effeffeffeff100100100100100100100,285942833221632,0,285942833221632⟩
def wZ330 : W := ⟨1090785344,0xfff000000000fff000000000000000000fff,0x48048048048048048048048048048048048048,0xfb7000000000fb7000000000000000000fb7,0x48fb7048048048fb7048048048048048048fb7,0x40001000040040000,0,0x40001000040040000⟩
def wZ331 : W := ⟨8726282752,0xfff000000fff000000000fff000000fff000000,0x1001001001001001001001001001001001001,0xffe000000ffe000000000ffe000000ffe000000,0xffe001001ffe001001001ffe001001ffe001001,0x1000041000001000,0,0x1000041000001000⟩
def wZ332 : W := ⟨17452565504,0xfff000000000000000000000000000000,0x4a24a24a24a24a24a24a24a24a24a24a24a24a2,0xb5d000000000000000000000000000000,0x4a24a2b5d4a24a24a24a24a24a24a24a24a24a2,0x40040001041000040,0,0x40040001041000040⟩
def wZ333 : W := ⟨34905131008,0xfff000000fff000000000,0x904904904904904904904904904904904904904,0x6fb0000006fb000000000,0x9049049049049049046fb9049046fb904904904,285873039998976,0,285873039998976⟩
def wZ334 : W := ⟨19,255,69905,238,70126,0,0,0⟩
def wZ335 : W := ⟨1216,65280,139810,56576,187682,0,0,0⟩
def wZ336 : W := ⟨4980736,983040,838860,196608,249036,0,0,0⟩
def wZ337 : W := ⟨262209,3855,279620,2827,281419,1,0,1⟩
def wZ338 : W := ⟨4195344,240,699050,80,698970,0,0,0⟩
def wZ339 : W := ⟨42,63,3272356035,60,3272356092,1,0,1⟩
def wZ340 : W := ⟨2688,4032,13089424140,3264,13089426636,0,0,0⟩
def wZ341 : W := ⟨172032,16773120,17452565520,12513280,17460818960,64,0,64⟩
def wZ342 : W := ⟨134251016,67645993023,4363141380,63351009339,63419167035,0,0,0⟩
def wZ343 : W := ⟨537004064,16515072,45812984490,5505024,45807479466,0,0,0⟩
def wZ344 : W := ⟨2688,7,112347,4,112348,0,0,0⟩
def wZ345 : W := ⟨172032,504,149796,216,149724,0,0,0⟩
def wZ346 : W := ⟨11010048,261632,0,261632,261632,0,0,0⟩
def wZ347 : W := ⟨2130432,28728,37449,24624,57969,0,0,0⟩
def wZ348 : W := ⟨8521728,229824,74898,164160,173394,1,0,1⟩
def wZ349 : W := ⟨26,1023,1108378657,990,1108379614,0,0,0⟩
def wZ350 : W := ⟨1664,31744,6650271942,25600,6650291398,0,0,0⟩
def wZ351 : W := ⟨106496,1015808,26601087768,229376,26600530712,1,0,1⟩
def wZ352 : W := ⟨134251016,1041203231,2216757314,974028829,3123611741,0,0,0⟩
def wZ353 : W := ⟨268502032,33285997536,22167573140,11811160416,12503896436,0,0,0⟩
def wZ354 : W := ⟨50,127,811647363,124,811647484,64,0,64⟩
def wZ355 : W := ⟨3200,16256,3246589452,14720,3246602636,1,0,1⟩
def wZ356 : W := ⟨204800,2080768,12986357808,1294336,12986865712,4096,0,4096⟩
def wZ357 : W := ⟨268502032,34091303039,9739768356,24427626587,24503718491,0,0,0⟩
def wZ358 : W := ⟨537004064,2080768,20020634954,868352,20020290890,0,0,0⟩
def wZ359 : W := ⟨58,4095,3272356035,3900,3272359740,0,0,0⟩
def wZ360 : W := ⟨3712,258048,30541989660,143360,30542018332,0,0,0⟩
def wZ361 : W := ⟨15204352,68719214592,34905131040,33814216704,33814349856,0,0,0⟩
def wZ362 : W := ⟨2097672,1056964671,4363141380,989855803,5285888315,0,0,0⟩
def wZ363 : W := ⟨4195344,4032,43631413800,1472,43631412712,0,0,0⟩
def wZ364 : W := ⟨8390688,67645734912,19634136210,48318382080,48625165458,1,0,1⟩
def wZ365 : W := ⟨58,137170518143,0x186123200010809b,137170518116,0x1861233ff01080e4,4398046773248,0,4398046773248⟩
def wZ366 : W := ⟨3712,962072678272,0x218ecc0632811724,962072676480,0x218ecce6328118a4,1073741824,0,1073741824⟩
def wZ367 : W := ⟨237568,0xff00000ff000,0x6100048c4266840,0xff0000099000,0x610ff48c4299840,68736253952,0,68736253952⟩
def wZ368 : W := ⟨134251016,0x7e01f01f1807007,0x2002400200801104,0x7e01f01f1006003,0x27e25f03f1006103,4399137034240,0,4399137034240⟩
def wZ369 : W := ⟨268502032,0x3800001e0e000078,0x494844096044260,0x3800001e08000018,0x3c94845e98044218,68719476737,0,68719476737⟩
def wZ370 : W := ⟨537004064,0xe000000f8000,0x11491ab529498412,0xe00000060000,0x1149fab529460412,64,0,64⟩
def wZ371 : W := ⟨50,63,12483,60,12540,0,0,0⟩
def wZ372 : W := ⟨3200,4032,49932,3264,52428,0,0,0⟩
def wZ373 : W := ⟨204800,258048,199728,61440,64560,0,0,0⟩
def wZ374 : W := ⟨66576,63,149796,27,149787,0,0,0⟩
def wZ375 : W := ⟨133152,258048,41610,217088,217738,0,0,0⟩
def wZ376 : W := ⟨58,16383,811647363,15996,811662972,0,0,0⟩
def wZ377 : W := ⟨3712,2080768,7575375388,1622016,7576538652,0,0,0⟩
def wZ378 : W := ⟨237568,34357641216,25972715616,8386510848,8388096096,0,0,0⟩
def wZ379 : W := ⟨33288,266338431,1082196484,257949819,1331757691,4096,0,4096⟩
def wZ380 : W := ⟨66576,16256,19479536712,7040,19479534536,1,0,1⟩
def wZ381 : W := ⟨133152,34091302912,4869884178,29259464704,29297510674,64,0,64⟩
def wZ382 : W := ⟨42,31,3325135971,28,3325135996,0,0,0⟩
def wZ383 : W := ⟨2688,992,13300543884,608,13300544108,0,0,0⟩
def wZ384 : W := ⟨172032,1047552,17734058512,506880,17734024720,0,0,0⟩
def wZ385 : W := ⟨11010048,34358689792,0,34358689792,34358689792,1,0,1⟩
def wZ386 : W := ⟨2130440,1040219167,4433514628,905997339,5205290139,0,0,0⟩
def wZ387 : W := ⟨8521760,33287012352,11083786570,22549266432,22895307082,0,0,0⟩
def wZ388 : W := ⟨58,68451041535,0x86111900211011b,68451041508,0x861119ff21101e4,16777216,0,16777216⟩
def wZ389 : W := ⟨3712,481036345088,0x318e660634822e24,481036341504,0x318e667634823124,262144,0,262144⟩
def wZ390 : W := ⟨237568,0xff80000fe000,0x6100028c02cd040,0xff8000032000,0x610ffa8c0233040,4096,0,4096⟩
def wZ391 : W := ⟨15204352,0x3fff00000ff00000,0x884109400080,0x3fff000006b00000,0x3fff884106b00080,1,0,1⟩
def wZ392 : W := ⟨2130440,0x7e00f81f180e007,0x1002200200802204,0x7e00f81f100c003,0x17e22f83f100c203,262144,0,262144⟩
def wZ393 : W := ⟨4260880,60129542392,0x2494ca61994884e0,60129542168,0x2494ca6f99488418,64,0,64⟩
def wZ394 : W := ⟨8521760,0x3800f0000e0f0000,92610851433023506,0x3800f000080c0000,0x3949f514280c0812,16781312,0,16781312⟩
def wZ395 : W := ⟨27,32767,1108378657,31710,1108409310,0,0,0⟩
def wZ396 : W := ⟨1728,33521664,6650271942,27033600,6670817478,0,0,0⟩
def wZ397 : W := ⟨7077888,34326183936,26601087768,7751073792,7777051416,0,0,0⟩
def wZ398 : W := ⟨262209,1015839,8867029256,753687,8867520791,1,0,1⟩
def wZ399 : W := ⟨2097672,33285997536,2216757314,31138513824,31207787426,64,0,64⟩
def wZ400 : W := ⟨4195344,31744,22167573140,11264,22167563924,4096,0,4096⟩
def wZ401 : W := ⟨19,16383,270549121,16254,270565246,0,0,0⟩
def wZ402 : W := ⟨1216,268419072,541098242,264192000,801063170,0,0,0⟩
def wZ403 : W := ⟨77824,0,7575375388,0,7575375388,1,0,1⟩
def wZ404 : W := ⟨4980736,34091302912,25972715616,8321499136,8524410976,0,0,0⟩
def wZ405 : W := ⟨266305,2080895,9739768356,1491035,9740669531,0,0,0⟩
def wZ406 : W := ⟨4260880,16256,22185027922,5760,22185023186,0,0,0⟩
def wZ407 : W := ⟨27,8795824587263,0x808080000202029,8795824587222,0x8080ffff02021d6,262144,0,262144⟩
def wZ408 : W := ⟨1728,0x7f8000001fe00,0x119000823202c650,0x7f80000013800,0x1197f88232033850,0,0,0⟩
def wZ409 : W := ⟨110592,0x780000001e0000,0x2601b31cc05d0882,0x78000000020000,0x2679b31cc0430882,1,0,1⟩
def wZ410 : W := ⟨7077888,0x3f8000000fe00000,0x6644610d801104,0x3f80000002600000,0x3fe6446102601104,4096,0,4096⟩
def wZ411 : W := ⟨266305,0x7801f0001e07,0x2222852404841806,0x7801f0000601,0x2222fd25f4840601,4096,0,4096⟩
def wZ412 : W := ⟨2130440,0x3878007e0e1e0018,0x80008012024210,0x3878007e0c1c0008,0x38f800fe1c1c4208,64,0,64⟩
def wZ413 : W := ⟨4260880,8246337208800,0x15556053a91085c0,8246337208352,0x155567d3a9108420,262144,0,262144⟩
def wZ414 : W := ⟨2752,8658654101376,0x11192002d208b1c0,8658654088704,0x111927e2d208ce40,4096,0,4096⟩
def wZ415 : W := ⟨11272192,0x3ffc00003fc00000,637786084344840,0x3ffc00001ac00000,0x3ffe44101ac00408,4466766249984,0,4466766249984⟩
def wZ416 : W := ⟨266305,969588869007,0x222246142511060c,969588867459,0x222246f5e5110183,262145,0,262145⟩
def wZ417 : W := ⟨2130440,0x7c0781e06038070,0x10090000420090c0,0x7c0781e04030030,0x17c9781e440310b0,68719476800,0,68719476800⟩
def wZ418 : W := ⟨8521760,0x38038000383c0000,0x1943142980c2122,0x3803800020300000,0x3997b142a0302122,4399137030144,0,4399137030144⟩
def wZ419 : W := ⟨51,548682072575,0x422118004422033,548682072524,0x42211ffc44221cc,4398046511104,0,4398046511104⟩
def wZ420 : W := ⟨208896,8444249305382912,0x3300663300b90884,8444249301712896,0x331e663300870884,69793222656,0,69793222656⟩
def wZ421 : W := ⟨13369344,0x3fe000003fc00000,7186700912562440,0x3fe000000cc00000,0x3ff988440cc01108,262144,0,262144⟩
def wZ422 : W := ⟨266305,0xf87c0001e0f,0x1108a0501108180c,0xf87c0000603,0x1108afd7d1080603,4466783027200,0,4466783027200⟩
def wZ423 : W := ⟨4260880,515396076016,0xa554c06622043c0,515396075568,0xa554c7e62204230,1073741888,0,1073741888⟩
def wZ424 : W := ⟨8521760,0x3c1e00003c3e0000,0xa011088c068422,0x3c1e000030380000,0x3cbe1108b0388422,4097,0,4097⟩
def wZ425 : W := ⟨51,255,13107,204,13260,0,0,0⟩
def wZ426 : W := ⟨3264,65280,52428,13056,13260,0,0,0⟩
def wZ427 : W := ⟨65,3855,0,3855,3855,0,0,0⟩
def wZ428 : W := ⟨1040,240,17476,176,17588,0,0,0⟩
def wZ429 : W := ⟨2080,0,43690,0,43690,0,0,0⟩
def wZ430 : W := ⟨43,255,13107,204,13260,0,0,0⟩
def wZ431 : W := ⟨2752,65280,52428,13056,13260,0,0,0⟩
def wZ432 : W := ⟨520,240,17476,176,17588,0,0,0⟩
def wZ433 : W := ⟨59,1073741823,0xc0300c0300c0300c0300c03,1070593020,0xc0300c0300c0300ffcff3fc,4398046511104,0,4398046511104⟩
def wZ434 : W := ⟨3776,0x3ffffc0000000,0x701c0701c0701c0701c0701c,0x3e3f8c0000000,0x701c0701c073e3f8c1c0701c,68719476736,0,68719476736⟩
def wZ435 : W := ⟨241664,0x3ffffc000000000000,0x380e0380e0380e0380e0380e0,0x31fc7c000000000000,0x380e03831fc7ce0380e0380e0,0x41040040000001000000,0,0x41040040000001000000⟩
def wZ436 : W := ⟨15466496,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,0x41001001000040000000,0,0x41001001000040000000⟩
def wZ437 : W := ⟨266305,0xffc00003ff,0x4812048120481204812048120,789200241375,0x481204812048120b7d20482df,0x41001040000001,0,0x41001040000001⟩
def wZ438 : W := ⟨2130440,0x3ff00000ffc0000000ffc00,0x100401004010040100401004,0x3fb00000fec0000000fec00,0x13fb01004fec0401004fec04,0x1041000001000040000,0,0x1041000001000040000⟩
def wZ439 : W := ⟨4260880,1072693248,0xa2288a2288a2288a2288a2288,393216000,0xa2288a2288a2288a2177a2288,0x40041000040000001000,0,0x40041000040000001000⟩
def wZ440 : W := ⟨8521760,0xffc00003ff000000000000000,0x481204812048120481204812,0xfb400003ed000000000000000,0xfb41204bed048120481204812,0x41040001000040,0,0x41040001000040⟩
abbrev L0 : List (ℕ × ℕ) := []
def I0 : List W := [wZ0,wZ1,wZ2,wZ3,wZ4]
abbrev f0 (k : ℕ) (s : St) : Bool := !noptF 910 392 518 0x1ff 0 k s.ls s.pz s.ws
abbrev r0 : List St := (I0.sublists.filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L2 : List (ℕ × ℕ) := [(1690,4)]
def I2 : List W := [wZ5,wZ6,wZ7,wZ8,wZ9,wZ10]
abbrev f2 (k : ℕ) (s : St) : Bool := !noptF 108186 32920 75266 0xfffff 32 k s.ls s.pz s.ws
abbrev r2 : List St := (I2.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L6 : List (ℕ × ℕ) := [(45760,4)]
def I6 : List W := [wZ11,wZ12,wZ13,wZ14,wZ15,wZ16]
abbrev f6 (k : ℕ) (s : St) : Bool := !noptF 45771 32969 12802 0xfffff 32 k s.ls s.pz s.ws
abbrev r6 : List St := (I6.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L8 : List (ℕ × ℕ) := [(1690,4),(910,4)]
def I8 : List W := [wZ17,wZ18,wZ19,wZ20,wZ21,wZ22]
abbrev f8 (k : ℕ) (s : St) : Bool := !noptF 1950 408 1542 0xffff 2080 k s.ls s.pz s.ws
abbrev r8 : List St := (I8.sublists.filter (okRoot 0xffff 2080 2080 4)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev L10 : List (ℕ × ℕ) := [(174762,6),(145635,6),(45771,6),(170601,6),(178880,5)]
def I10 : List W := [wZ23,wZ24,wZ25,wZ26,wZ27,wZ28,wZ29]
abbrev f10 (k : ℕ) (s : St) : Bool := !noptF 178923 164041 14882 0xfffffffff 545392672 k s.ls s.pz s.ws
abbrev r10 : List St := (I10.sublists.filter (okRoot 0xfffffffff 545392672 579213409 7)).map (fun l => ⟨0, Nat.sub 579213409 (sumC l), l⟩)
abbrev L13 : List (ℕ × ℕ) := [(9318435,6)]
def I13 : List W := [wZ30,wZ31,wZ32,wZ33,wZ34,wZ35,wZ36]
abbrev f13 (k : ℕ) (s : St) : Bool := !noptF 11448363 11173897 274466 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r13 : List St := (I13.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L17 : List (ℕ × ℕ) := [(178923,8),(9320675,8),(11184810,7),(11448363,7),(10750569,6),(2929344,6)]
def I17 : List W := [wZ37,wZ38,wZ39,wZ40,wZ41,wZ42,wZ43,wZ44]
abbrev f17 (k : ℕ) (s : St) : Bool := !noptF 11451115 11174089 277026 0x3fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r17 : List St := (I17.sublists.filter (okRoot 0x3fffffffffffffff 34905131040 37086435360 8)).map (fun l => ⟨0, Nat.sub 37086435360 (sumC l), l⟩)
abbrev L20 : List (ℕ × ℕ) := [(1835015,4)]
def I20 : List W := [wZ45,wZ46,wZ47,wZ48,wZ49,wZ50]
abbrev f20 (k : ℕ) (s : St) : Bool := !noptF 1835463 1573313 262150 0x3ffff 32 k s.ls s.pz s.ws
abbrev r20 : List St := (I20.sublists.filter (okRoot 0x3ffff 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L22 : List (ℕ × ℕ) := [(596377635,6),(698613801,5)]
def I22 : List W := [wZ51,wZ52,wZ53,wZ54,wZ55,wZ56,wZ57]
abbrev f22 (k : ℕ) (s : St) : Bool := !noptF 732692523 195559433 537133090 0xffffffff 2080 k s.ls s.pz s.ws
abbrev r22 : List St := (I22.sublists.filter (okRoot 0xffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L31 : List (ℕ × ℕ) := [(5506389,6),(4981971,6),(1835463,5),(1430,4),(5767190,4)]
def I31 : List W := [wZ58,wZ59,wZ60,wZ61,wZ62,wZ63,wZ64]
abbrev f31 (k : ℕ) (s : St) : Bool := !noptF 6030807 1573329 4457478 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r31 : List St := (I31.sublists.filter (okRoot 0x7ffffffff 545392672 579475488 6)).map (fun l => ⟨0, Nat.sub 579475488 (sumC l), l⟩)
abbrev L39 : List (ℕ × ℕ) := [(187478720,7),(732868608,7),(715827840,7),(732695232,7),(721599168,7),(596523200,7),(698616384,6),(9320640,6),(2929344,6),(688036416,6),(596520960,6),(704817792,6)]
def I39 : List W := [wZ65,wZ66,wZ67,wZ68,wZ69,wZ70,wZ71,wZ72]
abbrev f39 (k : ℕ) (s : St) : Bool := !noptF 732871360 195723456 537147904 0xfffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev r39 : List St := (I39.sublists.filter (okRoot 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8)).map (fun l => ⟨0, Nat.sub 2548578736785701869665 (sumC l), l⟩)
abbrev L43 : List (ℕ × ℕ) := [(178923,8),(184595147,7),(721599168,7),(721596459,7),(688036416,6),(704817792,6),(587345955,6)]
def I43 : List W := [wZ73,wZ74,wZ75,wZ76,wZ77,wZ78,wZ79,wZ80]
abbrev f43 (k : ℕ) (s : St) : Bool := !noptF 721599211 184713417 536885794 0x3fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r43 : List St := (I43.sublists.filter (okRoot 0x3fffffffffffffff 2233928386592 2373548644448 8)).map (fun l => ⟨0, Nat.sub 2373548644448 (sumC l), l⟩)
abbrev L45 : List (ℕ × ℕ) := [(596520995,8),(721596459,7),(732868608,7),(11448363,7),(732692523,7)]
def I45 : List W := [wZ81,wZ82,wZ83,wZ84,wZ85,wZ86,wZ87,wZ88]
abbrev f45 (k : ℕ) (s : St) : Bool := !noptF 732868651 195723273 537145378 0xfffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r45 : List St := (I45.sublists.filter (okRoot 0xfffffffffffffff 545392672 562436192 8)).map (fun l => ⟨0, Nat.sub 562436192 (sumC l), l⟩)
abbrev L46 : List (ℕ × ℕ) := []
def I46 : List W := [wZ89,wZ90,wZ91,wZ92,wZ93]
abbrev f46 (k : ℕ) (s : St) : Bool := !noptF 715 201 514 0xff 0 k s.ls s.pz s.ws
abbrev r46 : List St := (I46.sublists.filter (okRoot 0xff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L47 : List (ℕ × ℕ) := [(715,4)]
def I47 : List W := [wZ94,wZ95,wZ96,wZ97,wZ98,wZ99]
abbrev f47 (k : ℕ) (s : St) : Bool := !noptF 2884299 2621641 262658 0x3ffff 32 k s.ls s.pz s.ws
abbrev r47 : List St := (I47.sublists.filter (okRoot 0x3ffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L49 : List (ℕ × ℕ) := [(732695232,7),(732692523,7),(2884299,6),(9177315,6),(698616384,6),(10750569,6),(596377635,6)]
def I49 : List W := [wZ100,wZ101,wZ102,wZ103,wZ104,wZ105,wZ106,wZ107]
abbrev f49 (k : ℕ) (s : St) : Bool := !noptF 732695275 195559625 537135650 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r49 : List St := (I49.sublists.filter (okRoot 0xfffffffffffffff 2233928386592 2373548910689 8)).map (fun l => ⟨0, Nat.sub 2373548910689 (sumC l), l⟩)
abbrev L50 : List (ℕ × ℕ) := [(11451115,9),(732871360,9),(721599211,9),(732868651,9),(732695275,9),(596520995,8),(9320675,8),(688036416,6),(2884299,6),(704817792,6),(10750569,6),(187478720,7),(11184810,7),(587345955,6),(596523200,7),(596377635,6)]
def I50 : List W := [wZ108,wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115,wZ116]
abbrev f50 (k : ℕ) (s : St) : Bool := !noptF 732871403 195723465 537147938 0xffffffffffffffffffffffff 40242876197721568301482641440 k s.ls s.pz s.ws
def r50 : List St := [⟨0,41500470876207310928856877089,[wZ108,wZ109,wZ110,wZ111,wZ113,wZ114,wZ115]⟩,⟨0,41500768384160547464758302752,[wZ108,wZ109,wZ110,wZ112,wZ113,wZ114,wZ115]⟩,⟨0,42738406193126208265408088096,[wZ108,wZ109,wZ111,wZ112,wZ113,wZ114,wZ115]⟩,⟨0,42738708423427908944175433760,[wZ108,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115]⟩,⟨0,41519809039606454169098127456,[wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115]⟩,⟨0,41500466152687625010908629024,[wZ108,wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115]⟩,⟨0,42758055886274171227823278113,[wZ108,wZ109,wZ110,wZ111,wZ113,wZ114,wZ116]⟩,⟨0,42758353394227407763724703776,[wZ108,wZ109,wZ110,wZ112,wZ113,wZ114,wZ116]⟩,⟨0,43995991203193068564374489120,[wZ108,wZ109,wZ111,wZ112,wZ113,wZ114,wZ116]⟩,⟨0,43996293433494769243141834784,[wZ108,wZ110,wZ111,wZ112,wZ113,wZ114,wZ116]⟩,⟨0,42777394049673314468064528480,[wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ116]⟩,⟨0,42758051162754485309875030048,[wZ108,wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ116]⟩,⟨0,41500470803572979061695318049,[wZ108,wZ109,wZ110,wZ111,wZ113,wZ115,wZ116]⟩,⟨0,41500768311526215597596743712,[wZ108,wZ109,wZ110,wZ112,wZ113,wZ115,wZ116]⟩,⟨0,42738406120491876398246529056,[wZ108,wZ109,wZ111,wZ112,wZ113,wZ115,wZ116]⟩,⟨0,42738708350793577077013874720,[wZ108,wZ110,wZ111,wZ112,wZ113,wZ115,wZ116]⟩,⟨0,41519808966972122301936568416,[wZ109,wZ110,wZ111,wZ112,wZ113,wZ115,wZ116]⟩,⟨0,41500466080053293143747069984,[wZ108,wZ109,wZ110,wZ111,wZ112,wZ113,wZ115,wZ116]⟩,⟨0,41500475524804550427196655649,[wZ108,wZ109,wZ110,wZ111,wZ114,wZ115,wZ116]⟩,⟨0,41500773032757786963098081312,[wZ108,wZ109,wZ110,wZ112,wZ114,wZ115,wZ116]⟩,⟨0,42738410841723447763747866656,[wZ108,wZ109,wZ111,wZ112,wZ114,wZ115,wZ116]⟩,⟨0,42738713072025148442515212320,[wZ108,wZ110,wZ111,wZ112,wZ114,wZ115,wZ116]⟩,⟨0,41519813688203693667437906016,[wZ109,wZ110,wZ111,wZ112,wZ114,wZ115,wZ116]⟩,⟨0,41500470801284864509248407584,[wZ108,wZ109,wZ110,wZ111,wZ112,wZ114,wZ115,wZ116]⟩,⟨0,41500470802420053159041959969,[wZ108,wZ109,wZ110,wZ111,wZ113,wZ114,wZ115,wZ116]⟩,⟨0,41500768310373289694943385632,[wZ108,wZ109,wZ110,wZ112,wZ113,wZ114,wZ115,wZ116]⟩,⟨0,42738406119338950495593170976,[wZ108,wZ109,wZ111,wZ112,wZ113,wZ114,wZ115,wZ116]⟩,⟨0,42738708349640651174360516640,[wZ108,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115,wZ116]⟩,⟨0,41519808965819196399283210336,[wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115,wZ116]⟩,⟨0,41500466078900367241093711904,[wZ108,wZ109,wZ110,wZ111,wZ112,wZ113,wZ114,wZ115,wZ116]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq50 : (I50.sublists.filter (okRoot 0xffffffffffffffffffffffff 40242876197721568301482641440 45253888113169470968251684961 10)).map (fun l => ⟨0, Nat.sub 45253888113169470968251684961 (sumC l), l⟩) = r50 := by decide +kernel
abbrev L55 : List (ℕ × ℕ) := [(45771,6)]
def I55 : List W := [wZ117,wZ118,wZ119,wZ120,wZ121,wZ122,wZ123]
abbrev f55 (k : ℕ) (s : St) : Bool := !noptF 112347 32985 79362 0xfffffffff 32 k s.ls s.pz s.ws
abbrev r55 : List St := (I55.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L59 : List (ℕ × ℕ) := [(203889,6),(145635,6)]
def I59 : List W := [wZ124,wZ125,wZ126,wZ127,wZ128,wZ129,wZ130]
abbrev f59 (k : ℕ) (s : St) : Bool := !noptF 212211 131281 80930 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r59 : List St := (I59.sublists.filter (okRoot 0x7ffffffff 2080 2080 6)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev L63 : List (ℕ × ℕ) := [(988520506,9),(15208122,7),(973319808,7),(13315250,7),(704817834,7),(6923930,7)]
def I63 : List W := [wZ131,wZ132,wZ133,wZ134,wZ135,wZ136,wZ137,wZ138,wZ139]
abbrev f63 (k : ℕ) (s : St) : Bool := !noptF 988524218 447381656 541142562 0x3fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r63 : List St := (I63.sublists.filter (okRoot 0x3fffffffffffffff 34905131040 37086701728 9)).map (fun l => ⟨0, Nat.sub 37086701728 (sumC l), l⟩)
abbrev L66 : List (ℕ × ℕ) := [(1235,4)]
def I66 : List W := [wZ140,wZ141,wZ142,wZ143,wZ144,wZ145]
abbrev f66 (k : ℕ) (s : St) : Bool := !noptF 79059 209 78850 0xfffff 32 k s.ls s.pz s.ws
abbrev r66 : List St := (I66.sublists.filter (okRoot 0xfffff 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L68 : List (ℕ × ℕ) := [(2929344,6),(6923904,5)]
def I68 : List W := [wZ146,wZ147,wZ148,wZ149,wZ150,wZ151,wZ152]
abbrev f68 (k : ℕ) (s : St) : Bool := !noptF 7190208 2654400 4535808 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev r68 : List St := (I68.sublists.filter (okRoot 0x7ffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L72 : List (ℕ × ℕ) := [(9320675,8),(13372659,8),(5059795,7),(13581504,7),(13312050,6),(203889,6)]
def I72 : List W := [wZ153,wZ154,wZ155,wZ156,wZ157,wZ158,wZ159,wZ160]
abbrev f72 (k : ℕ) (s : St) : Bool := !noptF 13581555 9044177 4537378 0x3fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r72 : List St := (I72.sublists.filter (okRoot 0x3fffffffffffffff 34905131040 37086435360 8)).map (fun l => ⟨0, Nat.sub 37086435360 (sumC l), l⟩)
abbrev L77 : List (ℕ × ℕ) := [(116508,6),(108186,6),(58240,4),(1430,4),(910,4)]
def I77 : List W := [wZ161,wZ162,wZ163,wZ164,wZ165,wZ166,wZ167]
abbrev f77 (k : ℕ) (s : St) : Bool := !noptF 124830 33176 91654 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev r77 : List St := (I77.sublists.filter (okRoot 0x7ffffffff 545392672 579479584 6)).map (fun l => ⟨0, Nat.sub 579479584 (sumC l), l⟩)
abbrev L83 : List (ℕ × ℕ) := [(596523200,7),(869010624,7),(835132480,7),(13581504,7),(839068800,6),(596520960,6),(834931776,6),(852172800,6),(822287424,6)]
def I83 : List W := [wZ168,wZ169,wZ170,wZ171,wZ172,wZ173,wZ174,wZ175]
abbrev f83 (k : ℕ) (s : St) : Bool := !noptF 869219520 327811264 541408256 0x3fffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev r83 : List St := (I83.sublists.filter (okRoot 0x3fffffffffffffff 9150170671482912 9722056338184289 8)).map (fun l => ⟨0, Nat.sub 9722056338184289 (sumC l), l⟩)
abbrev L89 : List (ℕ × ℕ) := [(732871403,11),(988524218,10),(13581555,9),(869010675,9),(869219520,9),(852172850,8),(108186,6),(203889,6),(835132480,7),(5059795,7),(973319808,7),(6817434,6),(436315802,7),(822287424,6),(12848241,6)]
def I89 : List W := [wZ176,wZ177,wZ178,wZ179,wZ180,wZ181,wZ182,wZ183,wZ184,wZ185]
abbrev f89 (k : ℕ) (s : St) : Bool := !noptF 1005567739 464158937 541408802 0x3ffffffffffffffffffffffffffffffffffffff 628794940589399504710666272 k s.ls s.pz s.ws
def r89 : List St := [⟨0,667787669401647465051068448,[wZ176,wZ177,wZ178,wZ179,wZ181,wZ182,wZ183,wZ185]⟩,⟨0,648751737457130736453814304,[wZ176,wZ177,wZ178,wZ180,wZ181,wZ182,wZ183,wZ185]⟩,⟨0,667787669383628599775856672,[wZ176,wZ177,wZ179,wZ180,wZ181,wZ182,wZ183,wZ185]⟩,⟨0,648444782482818239215831072,[wZ176,wZ178,wZ179,wZ180,wZ181,wZ182,wZ183,wZ185]⟩,⟨0,648747015090924875036100640,[wZ177,wZ178,wZ179,wZ180,wZ181,wZ182,wZ183,wZ185]⟩,⟨0,648444782482818238142089248,[wZ176,wZ177,wZ178,wZ179,wZ180,wZ181,wZ182,wZ183,wZ185]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq89 : (I89.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 628794940589399504710666272 727039426518792927384840288 11)).map (fun l => ⟨0, Nat.sub 727039426518792927384840288 (sumC l), l⟩) = r89 := by decide +kernel
abbrev L95 : List (ℕ × ℕ) := [(11814044352,6),(27924104832,5),(26850100800,5),(20406076608,5)]
def I95 : List W := [wZ186,wZ187,wZ188,wZ189,wZ190,wZ191,wZ192]
abbrev f95 (k : ℕ) (s : St) : Bool := !noptF 28998108864 9666298048 19331810816 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev r95 : List St := (I95.sublists.filter (okRoot 0xfffffffff 8521760 8788064 6)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
abbrev L99 : List (ℕ × ℕ) := [(28991031003,7),(28998108864,7),(28998107163,7),(11814044352,6),(20406075411,6),(2884299,6),(27917289114,6),(6817434,6),(4981971,6)]
def I99 : List W := [wZ193,wZ194,wZ195,wZ196,wZ197,wZ198,wZ199,wZ200]
abbrev f99 (k : ℕ) (s : St) : Bool := !noptF 28998108891 9666298073 19331810818 0x3fffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev r99 : List St := (I99.sublists.filter (okRoot 0x3fffffffffffffff 9150170671482912 9722056338446433 8)).map (fun l => ⟨0, Nat.sub 9722056338446433 (sumC l), l⟩)
abbrev L100 : List (ℕ × ℕ) := [(28998108864,7),(2929344,6)]
def I100 : List W := [wZ201,wZ202,wZ203,wZ204,wZ205,wZ206,wZ207,wZ208]
abbrev f100 (k : ℕ) (s : St) : Bool := !noptF 28998219456 9666330816 19331888640 0x3fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r100 : List St := (I100.sublists.filter (okRoot 0x3fffffffffffffff 2080 2144 7)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev L101 : List (ℕ × ℕ) := [(28998108891,9),(28998219456,8),(5059795,7),(20406075411,6),(45771,6),(108186,6)]
def I101 : List W := [wZ209,wZ210,wZ211,wZ212,wZ213,wZ214,wZ215,wZ216,wZ217]
abbrev f101 (k : ℕ) (s : St) : Bool := !noptF 28998219483 9666330841 19331888642 0xfffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r101 : List St := (I101.sublists.filter (okRoot 0xfffffffffffffffffffffffff 34905131040 38177482848 9)).map (fun l => ⟨0, Nat.sub 38177482848 (sumC l), l⟩)
abbrev L105 : List (ℕ × ℕ) := [(13312050,6),(37590282240,6),(52626194481,6)]
def I105 : List W := [wZ218,wZ219,wZ220,wZ221,wZ222,wZ223,wZ224,wZ225]
abbrev f105 (k : ℕ) (s : St) : Bool := !noptF 54774411315 1082785809 53691625506 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r105 : List St := (I105.sublists.filter (okRoot 0xfffffffffffffff 133152 137313 7)).map (fun l => ⟨0, Nat.sub 137313 (sumC l), l⟩)
abbrev L109 : List (ℕ × ℕ) := [(38177484800,8),(852172850,8),(54774411315,8),(20724842515,7),(596520995,8),(53448278016,6),(53435633664,6)]
def I109 : List W := [wZ226,wZ227,wZ228,wZ229,wZ230,wZ231,wZ232,wZ233,wZ234]
abbrev f109 (k : ℕ) (s : St) : Bool := !noptF 55630049331 1401552913 54228496418 0x3fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r109 : List St := (I109.sublists.filter (okRoot 0x3fffffffffffffff 2233928386592 2443325347937 9)).map (fun l => ⟨0, Nat.sub 2443325347937 (sumC l), l⟩)
abbrev L112 : List (ℕ × ℕ) := [(178923,8),(46171077312,8),(203889,6),(52613550129,6),(108186,6),(27917289114,6)]
def I112 : List W := [wZ235,wZ236,wZ237,wZ238,wZ239,wZ240,wZ241,wZ242,wZ243]
abbrev f112 (k : ℕ) (s : St) : Bool := !noptF 63351013115 9663840473 53687172642 0x7ffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r112 : List St := (I112.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 34905131040 38177486945 9)).map (fun l => ⟨0, Nat.sub 38177486945 (sumC l), l⟩)
abbrev L114 : List (ℕ × ℕ) := [(13581555,9),(37590284480,8),(20406075411,6),(52613550129,6)]
def I114 : List W := [wZ244,wZ245,wZ246,wZ247,wZ248,wZ249,wZ250,wZ251,wZ252]
abbrev f114 (k : ℕ) (s : St) : Bool := !noptF 54774414579 1082786001 53691628578 0x3fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r114 : List St := (I114.sublists.filter (okRoot 0x3fffffffffffffff 8521760 9320544 9)).map (fun l => ⟨0, Nat.sub 9320544 (sumC l), l⟩)
abbrev L116 : List (ℕ × ℕ) := [(37590284480,8),(55629840384,7),(53435633664,6),(869219520,9)]
def I116 : List W := [wZ253,wZ254,wZ255,wZ256,wZ257,wZ258,wZ259,wZ260,wZ261]
abbrev f116 (k : ℕ) (s : St) : Bool := !noptF 55630052544 1401553088 54228499456 0x3fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r116 : List St := (I116.sublists.filter (okRoot 0x3fffffffffffffff 8521760 8534177 9)).map (fun l => ⟨0, Nat.sub 8534177 (sumC l), l⟩)
abbrev L120 : List (ℕ × ℕ) := [(27924104832,5),(54539059200,5),(45801802368,5),(954207744,5)]
def I120 : List W := [wZ262,wZ263,wZ264,wZ265,wZ266,wZ267,wZ268,wZ269]
abbrev f120 (k : ℕ) (s : St) : Bool := !noptF 63265312384 9037152384 54228160000 0x3fffffffffffffff 8521760 k s.ls s.pz s.ws
def r120 : List St := [⟨0,9050210,[wZ262,wZ263,wZ264,wZ266,wZ267,wZ268]⟩,⟨0,8788067,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ268]⟩,⟨0,8792162,[wZ262,wZ264,wZ265,wZ266,wZ267,wZ268]⟩,⟨0,8788130,[wZ263,wZ264,wZ265,wZ266,wZ267,wZ268]⟩,⟨0,8788066,[wZ262,wZ263,wZ264,wZ265,wZ266,wZ267,wZ268]⟩,⟨0,9054305,[wZ262,wZ263,wZ264,wZ266,wZ267,wZ269]⟩,⟨0,8792162,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ269]⟩,⟨0,8796257,[wZ262,wZ264,wZ265,wZ266,wZ267,wZ269]⟩,⟨0,8792225,[wZ263,wZ264,wZ265,wZ266,wZ267,wZ269]⟩,⟨0,8792161,[wZ262,wZ263,wZ264,wZ265,wZ266,wZ267,wZ269]⟩,⟨0,9050273,[wZ262,wZ263,wZ264,wZ266,wZ268,wZ269]⟩,⟨0,8788130,[wZ262,wZ263,wZ265,wZ266,wZ268,wZ269]⟩,⟨0,8792225,[wZ262,wZ264,wZ265,wZ266,wZ268,wZ269]⟩,⟨0,8788193,[wZ263,wZ264,wZ265,wZ266,wZ268,wZ269]⟩,⟨0,8788129,[wZ262,wZ263,wZ264,wZ265,wZ266,wZ268,wZ269]⟩,⟨0,9312353,[wZ262,wZ263,wZ264,wZ267,wZ268,wZ269]⟩,⟨0,9050210,[wZ262,wZ263,wZ265,wZ267,wZ268,wZ269]⟩,⟨0,9054305,[wZ262,wZ264,wZ265,wZ267,wZ268,wZ269]⟩,⟨0,9050273,[wZ263,wZ264,wZ265,wZ267,wZ268,wZ269]⟩,⟨0,9050209,[wZ262,wZ263,wZ264,wZ265,wZ267,wZ268,wZ269]⟩,⟨0,9050209,[wZ262,wZ263,wZ264,wZ266,wZ267,wZ268,wZ269]⟩,⟨0,8788066,[wZ262,wZ263,wZ265,wZ266,wZ267,wZ268,wZ269]⟩,⟨0,8792161,[wZ262,wZ264,wZ265,wZ266,wZ267,wZ268,wZ269]⟩,⟨0,8788129,[wZ263,wZ264,wZ265,wZ266,wZ267,wZ268,wZ269]⟩,⟨0,8788065,[wZ262,wZ263,wZ264,wZ265,wZ266,wZ267,wZ268,wZ269]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq120 : (I120.sublists.filter (okRoot 0x3fffffffffffffff 8521760 9320675 8)).map (fun l => ⟨0, Nat.sub 9320675 (sumC l), l⟩) = r120 := by decide +kernel
abbrev L123 : List (ℕ × ℕ) := [(1005567739,12),(46903769792,11),(28998219483,10),(55630049331,10),(63351013115,10),(54774414579,10),(55630052544,10),(63265312384,9),(28998107163,7),(61218229824,7),(53448478720,7)]
def I123 : List W := [wZ270,wZ271,wZ272,wZ273,wZ274,wZ275,wZ276,wZ277,wZ278,wZ279,wZ280]
abbrev f123 (k : ℕ) (s : St) : Bool := !noptF 64356335355 10127835353 54228500002 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev r123 : List St := (I123.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 37479099070394009632 43335199294619265120 12)).map (fun l => ⟨0, Nat.sub 43335199294619265120 (sumC l), l⟩)
abbrev L126 : List (ℕ × ℕ) := [(41610,4)]
def I126 : List W := [wZ5,wZ6,wZ281,wZ9,wZ282]
abbrev f126 (k : ℕ) (s : St) : Bool := !noptF 108186 32920 75266 0xfffff 32 k s.ls s.pz s.ws
abbrev r126 : List St := (I126.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L130 : List (ℕ × ℕ) := [(45097331328,7),(37581109440,6),(11811205824,6)]
def I130 : List W := [wZ283,wZ284,wZ285,wZ286,wZ287]
abbrev f130 (k : ℕ) (s : St) : Bool := !noptF 46171077312 9663840448 36507236864 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev r130 : List St := (I130.sublists.filter (okRoot 0xfffffffff 133152 141473 8)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
abbrev L131 : List (ℕ × ℕ) := [(46171077312,9)]
def I131 : List W := [wZ288,wZ289,wZ290,wZ291,wZ292,wZ293,wZ294]
abbrev f131 (k : ℕ) (s : St) : Bool := !noptF 64340868800 10116825280 54224043520 0x3fffffffffffffff 32 k s.ls s.pz s.ws
abbrev r131 : List St := (I131.sublists.filter (okRoot 0x3fffffffffffffff 32 33 10)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L133 : List (ℕ × ℕ) := [(38177484800,9)]
def I133 : List W := [wZ295,wZ296,wZ297,wZ298,wZ299,wZ300]
abbrev f133 (k : ℕ) (s : St) : Bool := !noptF 46903767040 9859399680 37044367360 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev r133 : List St := (I133.sublists.filter (okRoot 0xfffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L135 : List (ℕ × ℕ) := [(37590284480,9)]
def I135 : List W := [wZ301,wZ302,wZ220,wZ303,wZ304,wZ305]
abbrev f135 (k : ℕ) (s : St) : Bool := !noptF 54774414528 1082785984 53691628544 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev r135 : List St := (I135.sublists.filter (okRoot 0xfffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L137 : List (ℕ × ℕ) := [(2663040,4)]
def I137 : List W := [wZ306,wZ307,wZ308,wZ309,wZ310]
abbrev f137 (k : ℕ) (s : St) : Bool := !noptF 6923904 2654336 4269568 0xfffff 32 k s.ls s.pz s.ws
abbrev r137 : List St := (I137.sublists.filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L140 : List (ℕ × ℕ) := []
def I140 : List W := [wZ311,wZ312,wZ313,wZ314,wZ315]
abbrev f140 (k : ℕ) (s : St) : Bool := !noptF 54539062400 310902912 54228159488 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev r140 : List St := (I140.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L141 : List (ℕ × ℕ) := [(54539059200,5),(27924104832,6),(45801802368,6),(54539062400,7)]
def I141 : List W := [wZ316,wZ263,wZ317,wZ318,wZ268,wZ319]
abbrev f141 (k : ℕ) (s : St) : Bool := !noptF 63265312384 9037152384 54228160000 0x3fffffffffffffff 8521760 k s.ls s.pz s.ws
def r141 : List St := [⟨0,8788066,[wZ316,wZ263,wZ317,wZ318,wZ268,wZ319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq141 : (I141.sublists.filter (okRoot 0x3fffffffffffffff 8521760 9058532 9)).map (fun l => ⟨0, Nat.sub 9058532 (sumC l), l⟩) = r141 := by decide +kernel
abbrev L144 : List (ℕ × ℕ) := [(37581109440,6)]
def I144 : List W := [wZ320,wZ321,wZ322,wZ323,wZ324,wZ325]
abbrev f144 (k : ℕ) (s : St) : Bool := !noptF 55616683200 1392640192 54224043008 0x3fffffffffffffff 32 k s.ls s.pz s.ws
abbrev r144 : List St := (I144.sublists.filter (okRoot 0x3fffffffffffffff 32 34 8)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L145 : List (ℕ × ℕ) := [(64340868800,11),(46903767040,10),(54774414528,10),(63265312384,10),(11814044352,6),(45097331328,7),(37581109440,6),(20406076608,6),(27924104832,6),(46903593664,9),(55616683200,9),(45801802368,6)]
def I145 : List W := [wZ326,wZ327,wZ328,wZ329,wZ330,wZ331,wZ332,wZ333]
abbrev f145 (k : ℕ) (s : St) : Bool := !noptF 64356335296 10127835328 54228499968 0xfffffffffffffffffffffffffffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
def r145 : List St := [⟨0,2547407800882602051616,[wZ326,wZ327,wZ328,wZ329,wZ330,wZ331,wZ332,wZ333]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq145 : (I145.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 2398662340505216616480 2844898721639520938145 12)).map (fun l => ⟨0, Nat.sub 2844898721639520938145 (sumC l), l⟩) = r145 := by decide +kernel
abbrev K145 : List St := r145.flatMap (kidsL 64356335296 0xfffffffffffffffffffffffffffffffffffffff 2398662340505216616480 11)
abbrev L147 : List (ℕ × ℕ) := [(4719762,4)]
def I147 : List W := [wZ334,wZ335,wZ336,wZ337,wZ338]
abbrev f147 (k : ℕ) (s : St) : Bool := !noptF 4981971 524497 4457474 0xfffff 32 k s.ls s.pz s.ws
abbrev r147 : List St := (I147.sublists.filter (okRoot 0xfffff 32 34 6)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L150 : List (ℕ × ℕ) := [(704817792,7),(704645802,6)]
def I150 : List W := [wZ339,wZ340,wZ341,wZ342,wZ343]
abbrev f150 (k : ℕ) (s : St) : Bool := !noptF 704817834 167936136 536881698 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev r150 : List St := (I150.sublists.filter (okRoot 0xfffffffff 2080 2209 8)).map (fun l => ⟨0, Nat.sub 2209 (sumC l), l⟩)
abbrev L151 : List (ℕ × ℕ) := [(2663040,4)]
def I151 : List W := [wZ344,wZ345,wZ346,wZ347,wZ348]
abbrev f151 (k : ℕ) (s : St) : Bool := !noptF 11184768 11174016 10752 0x3ffff 32 k s.ls s.pz s.ws
abbrev r151 : List St := (I151.sublists.filter (okRoot 0x3ffff 32 33 5)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev L153 : List (ℕ × ℕ) := [(436209306,6)]
def I153 : List W := [wZ349,wZ350,wZ351,wZ352,wZ353]
abbrev f153 (k : ℕ) (s : St) : Bool := !noptF 436315802 436240536 75266 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r153 : List St := (I153.sublists.filter (okRoot 0x7ffffffff 32 34 8)).map (fun l => ⟨0, Nat.sub 34 (sumC l), l⟩)
abbrev L156 : List (ℕ × ℕ) := [(839065650,6),(839068800,6),(838864050,6)]
def I156 : List W := [wZ354,wZ355,wZ356,wZ357,wZ358]
abbrev f156 (k : ℕ) (s : St) : Bool := !noptF 839068850 302121104 536947746 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r156 : List St := (I156.sublists.filter (okRoot 0x7ffffffff 133152 137313 7)).map (fun l => ⟨0, Nat.sub 137313 (sumC l), l⟩)
abbrev L158 : List (ℕ × ℕ) := [(6817434,7)]
def I158 : List W := [wZ359,wZ360,wZ361,wZ362,wZ363,wZ364]
abbrev f158 (k : ℕ) (s : St) : Bool := !noptF 15208122 11010200 4197922 0xfffffffff 32 k s.ls s.pz s.ws
abbrev r158 : List St := (I158.sublists.filter (okRoot 0xfffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L160 : List (ℕ × ℕ) := [(704817834,9),(436315802,9),(839068850,8),(973319808,8),(838864050,6),(839065650,6),(704645802,6),(839068800,6)]
def I160 : List W := [wZ365,wZ366,wZ367,wZ368,wZ369,wZ370]
abbrev f160 (k : ℕ) (s : St) : Bool := !noptF 973319866 436371608 536948258 0x3fffffffffffffff 142971416741920 k s.ls s.pz s.ws
def r160 : List St := [⟨0,151907130021920,[wZ365,wZ366,wZ367,wZ368,wZ369,wZ370]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq160 : (I160.sublists.filter (okRoot 0x3fffffffffffffff 142971416741920 160842843301985 10)).map (fun l => ⟨0, Nat.sub 160842843301985 (sumC l), l⟩) = r160 := by decide +kernel
abbrev K160 : List St := r160.flatMap (kidsL 973319866 0x3fffffffffffffff 142971416741920 9)
abbrev L162 : List (ℕ × ℕ) := []
def I162 : List W := [wZ371,wZ372,wZ373,wZ374,wZ375]
abbrev f162 (k : ℕ) (s : St) : Bool := !noptF 208050 131216 76834 0x3ffff 0 k s.ls s.pz s.ws
abbrev r162 : List St := (I162.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L163 : List (ℕ × ℕ) := [(174762,7),(108186,7),(208050,6)]
def I163 : List W := [wZ376,wZ377,wZ378,wZ379,wZ380,wZ381]
abbrev f163 (k : ℕ) (s : St) : Bool := !noptF 241338 163992 77346 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r163 : List St := (I163.sublists.filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l => ⟨0, Nat.sub 141409 (sumC l), l⟩)
abbrev L164 : List (ℕ × ℕ) := [(174762,7)]
def I164 : List W := [wZ382,wZ383,wZ384,wZ385,wZ386,wZ387]
abbrev f164 (k : ℕ) (s : St) : Bool := !noptF 11184810 11174024 10786 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r164 : List St := (I164.sublists.filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L165 : List (ℕ × ℕ) := [(241338,9),(11184810,8),(6817434,7),(13312050,6),(6923904,6)]
def I165 : List W := [wZ388,wZ389,wZ390,wZ391,wZ392,wZ393,wZ394]
abbrev f165 (k : ℕ) (s : St) : Bool := !noptF 15445690 11174040 4271650 0x3fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r165 : List St := (I165.sublists.filter (okRoot 0x3fffffffffffffff 545392672 596519008 9)).map (fun l => ⟨0, Nat.sub 596519008 (sumC l), l⟩)
abbrev L166 : List (ℕ × ℕ) := [(6817434,7),(4981971,7),(2884299,6)]
def I166 : List W := [wZ395,wZ396,wZ397,wZ398,wZ399,wZ400]
abbrev f166 (k : ℕ) (s : St) : Bool := !noptF 7079643 2621657 4457986 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev r166 : List St := (I166.sublists.filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l => ⟨0, Nat.sub 141409 (sumC l), l⟩)
abbrev L167 : List (ℕ × ℕ) := [(4981971,7)]
def I167 : List W := [wZ401,wZ402,wZ403,wZ404,wZ405,wZ406]
abbrev f167 (k : ℕ) (s : St) : Bool := !noptF 5059795 524497 4535298 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev r167 : List St := (I167.sublists.filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev L168 : List (ℕ × ℕ) := [(7079643,9),(5059795,8),(108186,7),(2929344,6)]
def I168 : List W := [wZ407,wZ408,wZ409,wZ410,wZ411,wZ412,wZ413]
abbrev f168 (k : ℕ) (s : St) : Bool := !noptF 7190235 2654425 4535810 0x3fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r168 : List St := (I168.sublists.filter (okRoot 0x3fffffffffffffff 8521760 9316448 9)).map (fun l => ⟨0, Nat.sub 9316448 (sumC l), l⟩)
abbrev L169 : List (ℕ × ℕ) := [(11184810,8),(9320675,8),(11448363,7),(174762,7),(2884299,6),(2929344,6),(145635,6),(45771,6)]
def I169 : List W := [wZ37,wZ414,wZ39,wZ415,wZ416,wZ417,wZ418]
abbrev f169 (k : ℕ) (s : St) : Bool := !noptF 11451115 11174089 277026 0x3fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r169 : List St := (I169.sublists.filter (okRoot 0x3fffffffffffffff 142971416741920 156374986795105 9)).map (fun l => ⟨0, Nat.sub 156374986795105 (sumC l), l⟩)
abbrev L172 : List (ℕ × ℕ) := [(5059795,8),(9320675,8),(4981971,7),(208050,6),(13312050,6),(9177315,6),(13110450,6),(13315200,6)]
def I172 : List W := [wZ419,wZ154,wZ420,wZ421,wZ422,wZ423,wZ424]
abbrev f172 (k : ℕ) (s : St) : Bool := !noptF 13581555 9044177 4537378 0x3fffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r172 : List St := (I172.sublists.filter (okRoot 0x3fffffffffffffff 142971416741920 156374987057249 9)).map (fun l => ⟨0, Nat.sub 156374987057249 (sumC l), l⟩)
abbrev L173 : List (ℕ × ℕ) := []
def I173 : List W := [wZ425,wZ426,wZ427,wZ428,wZ429]
abbrev f173 (k : ℕ) (s : St) : Bool := !noptF 3315 209 3106 0xffff 0 k s.ls s.pz s.ws
abbrev r173 : List St := (I173.sublists.filter (okRoot 0xffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L174 : List (ℕ × ℕ) := []
def I174 : List W := [wZ430,wZ431,wZ427,wZ432,wZ429]
abbrev f174 (k : ℕ) (s : St) : Bool := !noptF 2795 201 2594 0xffff 0 k s.ls s.pz s.ws
abbrev r174 : List St := (I174.sublists.filter (okRoot 0xffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev L175 : List (ℕ × ℕ) := [(15445690,10),(7190235,10),(11451115,10),(13581555,10),(7079643,9),(241338,9),(13312050,6),(2929344,6),(108186,7),(6817434,7),(145635,6),(9177315,6),(3315,6),(2795,6)]
def I175 : List W := [wZ433,wZ434,wZ435,wZ436,wZ437,wZ438,wZ439,wZ440]
abbrev f175 (k : ℕ) (s : St) : Bool := !noptF 15711995 11174105 4537890 0xfffffffffffffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
def r175 : List St := [⟨0,10745933462172334643349536,[wZ433,wZ434,wZ435,wZ437,wZ438,wZ439,wZ440]⟩,⟨0,10746006113960047350515744,[wZ433,wZ434,wZ436,wZ437,wZ438,wZ439,wZ440]⟩,⟨0,10438978487582895766636576,[wZ433,wZ435,wZ436,wZ437,wZ438,wZ439,wZ440]⟩,⟨0,10438978487587225093670944,[wZ434,wZ435,wZ436,wZ437,wZ438,wZ439,wZ440]⟩,⟨0,10438978487582827047159840,[wZ433,wZ434,wZ435,wZ436,wZ437,wZ438,wZ439,wZ440]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rEq175 : (I175.sublists.filter (okRoot 0xfffffffffffffffffffffffff 9824920946709367261104160 11360064826336829136836705 11)).map (fun l => ⟨0, Nat.sub 11360064826336829136836705 (sumC l), l⟩) = r175 := by decide +kernel
abbrev LM2015 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM2031 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM2039 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM2043 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM2045 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM2046 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM2047 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM3039 : List (ℕ × ℕ) := [(64356335355,13)]
abbrev LM3055 : List (ℕ × ℕ) := [(1039654781,12)]
abbrev LM3063 : List (ℕ × ℕ) := [(1039654781,12)]
abbrev LM3067 : List (ℕ × ℕ) := [(1039654781,12)]
abbrev LM3069 : List (ℕ × ℕ) := [(1039654781,12)]
abbrev LM3070 : List (ℕ × ℕ) := [(1005567739,12)]
abbrev LM3071 : List (ℕ × ℕ) := [(1005567739,12)]
abbrev LM3551 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM3567 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM3575 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM3579 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM3581 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM3582 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM3583 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM3679 : List (ℕ × ℕ) := [(64356335296,13)]
abbrev LM3695 : List (ℕ × ℕ) := [(973319866,11)]
abbrev LM3703 : List (ℕ × ℕ) := [(15711995,12)]
abbrev LM3707 : List (ℕ × ℕ) := [(15711995,12)]
abbrev LM3709 : List (ℕ × ℕ) := [(15711995,12)]
abbrev LM3710 : List (ℕ × ℕ) := [(15711995,12)]
abbrev LM3711 : List (ℕ × ℕ) := [(15711995,12)]
abbrev LM3807 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM3823 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM3831 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM3835 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM3837 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM3838 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM3839 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM3935 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM3951 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM3959 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM3963 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM3965 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM3966 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM3967 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM3999 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM4015 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM4023 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM4027 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM4029 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM4030 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM4031 : List (ℕ × ℕ) := [(732871403,11)]
abbrev LM4063 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM4079 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM4087 : List (ℕ × ℕ) := [(46903769792,11)]
abbrev LM4091 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM4093 : List (ℕ × ℕ) := [(49085340480,11)]
abbrev LM4094 : List (ℕ × ℕ) := [(766958445,11)]
abbrev LM4095 : List (ℕ × ℕ) := [(732871403,11)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : checkNodeA 910 392 518 0x1ff 0 0 3 L0 I0 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2 : checkNodeA 108186 32920 75266 0xfffff 32 33 5 L2 I2 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6 : checkNodeA 45771 32969 12802 0xfffff 32 33 5 L6 I6 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8 : checkNodeA 1950 408 1542 0xffff 2080 2080 4 L8 I8 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10 : checkNodeA 178923 164041 14882 0xfffffffff 545392672 579213409 7 L10 I10 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : checkNodeA 11448363 11173897 274466 0x7ffffffff 32 32 6 L13 I13 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17 : checkNodeA 11451115 11174089 277026 0x3fffffffffffffff 34905131040 37086435360 8 L17 I17 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20 : checkNodeA 1835463 1573313 262150 0x3ffff 32 32 4 L20 I20 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22 : checkNodeA 732692523 195559433 537133090 0xffffffff 2080 2144 6 L22 I22 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31 : checkNodeA 6030807 1573329 4457478 0x7ffffffff 545392672 579475488 6 L31 I31 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c39 : checkNodeA 732871360 195723456 537147904 0xfffffffffffffff 2398662340505216616480 2548578736785701869665 8 L39 I39 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c43 : checkNodeA 721599211 184713417 536885794 0x3fffffffffffffff 2233928386592 2373548644448 8 L43 I43 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c45 : checkNodeA 732868651 195723273 537145378 0xfffffffffffffff 545392672 562436192 8 L45 I45 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c46 : checkNodeA 715 201 514 0xff 0 0 3 L46 I46 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c47 : checkNodeA 2884299 2621641 262658 0x3ffff 32 33 5 L47 I47 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c49 : checkNodeA 732695275 195559625 537135650 0xfffffffffffffff 2233928386592 2373548910689 8 L49 I49 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c50 : checkNodeA 732871403 195723465 537147938 0xffffffffffffffffffffffff 40242876197721568301482641440 45253888113169470968251684961 10 L50 I50 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c55 : checkNodeA 112347 32985 79362 0xfffffffff 32 32 6 L55 I55 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : checkNodeA 212211 131281 80930 0x7ffffffff 2080 2080 6 L59 I59 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c63 : checkNodeA 988524218 447381656 541142562 0x3fffffffffffffff 34905131040 37086701728 9 L63 I63 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c66 : checkNodeA 79059 209 78850 0xfffff 32 32 4 L66 I66 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c68 : checkNodeA 7190208 2654400 4535808 0x7ffffffff 2080 2144 6 L68 I68 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c72 : checkNodeA 13581555 9044177 4537378 0x3fffffffffffffff 34905131040 37086435360 8 L72 I72 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c77 : checkNodeA 124830 33176 91654 0x7ffffffff 545392672 579479584 6 L77 I77 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c83 : checkNodeA 869219520 327811264 541408256 0x3fffffffffffffff 9150170671482912 9722056338184289 8 L83 I83 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c89 : checkNodeA 1005567739 464158937 541408802 0x3ffffffffffffffffffffffffffffffffffffff 628794940589399504710666272 727039426518792927384840288 11 L89 I89 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c95 : checkNodeA 28998108864 9666298048 19331810816 0xfffffffff 8521760 8788064 6 L95 I95 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c99 : checkNodeA 28998108891 9666298073 19331810818 0x3fffffffffffffff 9150170671482912 9722056338446433 8 L99 I99 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c100 : checkNodeA 28998219456 9666330816 19331888640 0x3fffffffffffffff 2080 2144 7 L100 I100 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c101 : checkNodeA 28998219483 9666330841 19331888642 0xfffffffffffffffffffffffff 34905131040 38177482848 9 L101 I101 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c105 : checkNodeA 54774411315 1082785809 53691625506 0xfffffffffffffff 133152 137313 7 L105 I105 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c109 : checkNodeA 55630049331 1401552913 54228496418 0x3fffffffffffffff 2233928386592 2443325347937 9 L109 I109 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c112 : checkNodeA 63351013115 9663840473 53687172642 0x7ffffffffffffffffffffffff 34905131040 38177486945 9 L112 I112 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c114 : checkNodeA 54774414579 1082786001 53691628578 0x3fffffffffffffff 8521760 9320544 9 L114 I114 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c116 : checkNodeA 55630052544 1401553088 54228499456 0x3fffffffffffffff 8521760 8534177 9 L116 I116 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c120 : checkNodeA 63265312384 9037152384 54228160000 0x3fffffffffffffff 8521760 9320675 8 L120 I120 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c123 : checkNodeA 64356335355 10127835353 54228500002 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 37479099070394009632 43335199294619265120 12 L123 I123 INP_ALL = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c126 : checkNodeA 108186 32920 75266 0xfffff 32 34 6 L126 I126 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : checkNodeA 46171077312 9663840448 36507236864 0xfffffffff 133152 141473 8 L130 I130 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c131 : checkNodeA 64340868800 10116825280 54224043520 0x3fffffffffffffff 32 33 10 L131 I131 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c133 : checkNodeA 46903767040 9859399680 37044367360 0xfffffffffffffff 32 32 9 L133 I133 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c135 : checkNodeA 54774414528 1082785984 53691628544 0xfffffffffffffff 32 32 9 L135 I135 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c137 : checkNodeA 6923904 2654336 4269568 0xfffff 32 33 5 L137 I137 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c140 : checkNodeA 54539062400 310902912 54228159488 0x7ffffffff 0 0 6 L140 I140 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c141 : checkNodeA 63265312384 9037152384 54228160000 0x3fffffffffffffff 8521760 9058532 9 L141 I141 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c144 : checkNodeA 55616683200 1392640192 54224043008 0x3fffffffffffffff 32 34 8 L144 I144 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c145 : checkNodeA 64356335296 10127835328 54228499968 0xfffffffffffffffffffffffffffffffffffffff 2398662340505216616480 2844898721639520938145 12 L145 I145 (inpA 3679) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c147 : checkNodeA 4981971 524497 4457474 0xfffff 32 34 6 L147 I147 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c150 : checkNodeA 704817834 167936136 536881698 0xfffffffff 2080 2209 8 L150 I150 (inpA 3695) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c151 : checkNodeA 11184768 11174016 10752 0x3ffff 32 33 5 L151 I151 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c153 : checkNodeA 436315802 436240536 75266 0x7ffffffff 32 34 8 L153 I153 (inpA 3695) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c156 : checkNodeA 839068850 302121104 536947746 0x7ffffffff 133152 137313 7 L156 I156 (inpA 3695) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c158 : checkNodeA 15208122 11010200 4197922 0xfffffffff 32 32 7 L158 I158 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c160 : checkNodeA 973319866 436371608 536948258 0x3fffffffffffffff 142971416741920 160842843301985 10 L160 I160 (inpA 3695) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c162 : checkNodeA 208050 131216 76834 0x3ffff 0 0 5 L162 I162 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c163 : checkNodeA 241338 163992 77346 0x7ffffffff 133152 141409 8 L163 I163 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c164 : checkNodeA 11184810 11174024 10786 0x7ffffffff 32 32 7 L164 I164 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c165 : checkNodeA 15445690 11174040 4271650 0x3fffffffffffffff 545392672 596519008 9 L165 I165 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c166 : checkNodeA 7079643 2621657 4457986 0x7ffffffff 133152 141409 8 L166 I166 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c167 : checkNodeA 5059795 524497 4535298 0x7ffffffff 32 32 7 L167 I167 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c168 : checkNodeA 7190235 2654425 4535810 0x3fffffffffffffff 8521760 9316448 9 L168 I168 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c169 : checkNodeA 11451115 11174089 277026 0x3fffffffffffffff 142971416741920 156374986795105 9 L169 I169 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : checkNodeA 13581555 9044177 4537378 0x3fffffffffffffff 142971416741920 156374987057249 9 L172 I172 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c173 : checkNodeA 3315 209 3106 0xffff 0 0 5 L173 I173 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c174 : checkNodeA 2795 201 2594 0xffff 0 0 5 L174 I174 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c175 : checkNodeA 15711995 11174105 4537890 0xfffffffffffffffffffffffff 9824920946709367261104160 11360064826336829136836705 11 L175 I175 (inpA 3711) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch0 : (((checkTransportA [(2,10),(2,8),(3,7),(2,4),(1,9)] 1690 910 INP_ALL INP_ALL && checkTransportA [(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] 174762 108186 INP_ALL INP_ALL) && (checkTransportA [(7,17),(7,10),(12,9),(10,1),(10,11),(9,6),(7,4),(6,3),(4,13),(4,5),(3,0),(1,16),(0,15)] 145635 108186 INP_ALL INP_ALL && checkTransportA [(3,2),(2,1),(1,15),(1,8),(1,7),(3,13),(2,12),(1,6)] 45760 910 INP_ALL INP_ALL)) && ((checkTransportA [(7,17),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] 170601 45771 INP_ALL INP_ALL && checkTransportA [(8,7),(7,10),(10,17),(9,1),(8,15),(7,4),(1,3),(4,13),(3,12),(2,11),(1,6)] 178880 1950 INP_ALL INP_ALL) && (checkTransportA [(3,9),(15,23),(11,12),(9,19),(5,13),(3,18),(0,7)] 9320675 178923 INP_ALL INP_ALL && checkTransportA [(4,15),(3,23),(15,19),(3,16),(3,13),(1,18),(4,17),(3,12),(4,9),(4,5),(3,0),(1,10),(0,7)] 9318435 108186 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch1 : (((checkTransportA [(15,23),(11,9),(11,12),(9,18),(5,13),(3,19),(0,7)] 11184810 11448363 INP_ALL INP_ALL && checkTransportA [(7,6),(6,23),(7,21),(9,18),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] 10750569 45771 INP_ALL INP_ALL) && (checkTransportA [(0,1),(12,13),(6,7),(3,21),(1,19),(0,18)] 2929344 45771 INP_ALL INP_ALL && checkTransportA [(1,0),(1,3),(7,6),(6,9),(0,29),(3,25),(1,24),(9,23),(7,19),(6,18),(3,13),(3,5),(1,12),(0,15)] 596377635 45771 INP_ALL INP_ALL)) && ((checkTransportA [(8,7),(7,9),(9,20),(8,19),(7,18),(0,3)] 1835015 910 INP_ALL INP_ALL && checkTransportA [(2,8),(8,20),(2,0),(20,29),(0,27),(8,24),(2,23),(6,21),(2,1),(1,7),(2,5),(1,3),(0,19)] 698613801 1835463 INP_ALL INP_ALL) && (checkTransportA [(21,27),(15,13),(21,19),(19,25),(3,1),(15,23),(13,29),(3,18),(1,24),(5,12),(3,9),(1,7),(0,6)] 187478720 732692523 INP_ALL INP_ALL && checkTransportA [(23,24),(21,27),(19,25),(18,29),(0,5),(5,17),(3,15),(1,13),(0,12)] 732868608 732692523 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch2 : (((checkTransportA [(25,19),(17,3),(19,27),(19,21),(3,15),(17,0),(15,24),(3,18),(3,5),(1,29),(0,23),(5,13),(3,11),(1,9),(0,7)] 715827840 732692523 INP_ALL INP_ALL && checkTransportA [(25,27),(19,21),(1,3),(5,11),(3,9),(1,7),(0,6)] 732695232 732692523 INP_ALL INP_ALL) && (checkTransportA [(13,15),(15,22),(13,20),(12,18),(1,10),(3,8),(3,7),(3,4),(1,9),(1,2),(0,6)] 5506389 45771 INP_ALL INP_ALL && checkTransportA [(13,15),(15,22),(13,19),(12,18),(1,10),(3,7),(3,4),(1,9),(0,6)] 4981971 45771 INP_ALL INP_ALL)) && ((checkTransportA [(9,10),(3,4)] 1430 910 INP_ALL INP_ALL && checkTransportA [(9,22),(8,20),(7,19),(3,4)] 5767190 910 INP_ALL INP_ALL) && (checkTransportA [(6,8),(8,7),(10,29),(7,27),(6,25),(8,24),(10,4),(8,0),(4,2),(2,1),(1,22),(10,17),(0,18),(8,15),(7,20),(6,19),(4,13),(2,12),(1,11),(0,9)] 721599168 6030807 INP_ALL INP_ALL && checkTransportA [(2,8),(2,20),(8,0),(0,29),(20,25),(2,10),(0,22),(0,1),(10,24),(8,23),(6,19),(4,17),(2,13),(1,12),(0,11)] 596523200 6030807 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch3 : (((checkTransportA [(1,3),(3,6),(1,9),(6,29),(0,27),(9,24),(0,13),(9,12),(7,23),(6,15),(3,21),(1,18),(0,11)] 698616384 45771 INP_ALL INP_ALL && checkTransportA [(3,1),(1,15),(15,23),(12,13),(0,9),(9,19),(6,7),(3,18),(1,17),(0,11)] 9320640 45771 INP_ALL INP_ALL) && (checkTransportA [(1,0),(1,7),(0,29),(0,13),(9,12),(7,27),(6,15),(3,24),(1,17),(0,11)] 688036416 45771 INP_ALL INP_ALL && checkTransportA [(9,6),(6,3),(3,0),(0,15),(15,29),(12,13),(9,25),(7,24),(6,23),(3,19),(1,18),(0,17)] 596520960 45771 INP_ALL INP_ALL)) && ((checkTransportA [(1,0),(1,7),(7,6),(0,9),(9,29),(0,13),(9,12),(7,15),(6,27),(3,25),(1,17),(0,11)] 704817792 45771 INP_ALL INP_ALL && checkTransportA [(15,21),(15,27),(15,13),(21,12),(3,9),(9,7),(15,23),(13,5),(12,29),(9,18),(7,0),(5,24),(5,6),(3,19),(0,25)] 184595147 732692523 INP_ALL INP_ALL) && (checkTransportA [(18,23),(23,29),(21,27),(19,25),(18,24),(5,12),(3,15),(1,13),(0,17)] 721596459 11448363 INP_ALL INP_ALL && checkTransportA [(4,3),(1,29),(3,25),(4,10),(7,9),(10,24),(9,17),(7,12),(4,13),(4,5),(3,0),(1,16),(0,15)] 587345955 108186 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch4 : (((checkTransportA [(12,0),(0,15),(6,3),(3,9),(15,29),(12,11),(11,25),(9,24),(0,23),(6,19),(5,13),(3,18),(0,7)] 596520995 178923 INP_ALL INP_ALL && checkTransportA [(7,23),(6,19),(9,18),(9,1),(9,11),(7,0),(6,3),(3,13),(3,5),(1,12),(0,15)] 9177315 45771 INP_ALL INP_ALL) && (checkTransportA [(5,25),(25,35),(3,19),(19,33),(1,13),(13,32),(0,7),(7,30),(5,26),(3,20),(1,14),(0,8)] 49085340480 732871403 INP_ALL INP_ALL && checkTransportA [(5,35),(3,33),(1,31),(0,30)] 46903769792 732871403 INP_ALL INP_ALL)) && ((checkTransportA [(25,26),(19,20),(13,14),(7,8),(1,2)] 766958445 732871403 INP_ALL INP_ALL && checkTransportA [(24,28),(18,22),(12,16),(0,4)] 988520506 732868651 INP_ALL INP_ALL) && (checkTransportA [(4,1),(1,3),(3,23),(4,22),(0,21),(1,19),(3,16),(0,13),(1,12),(4,15),(3,11),(0,10),(4,7),(3,6),(1,9),(0,5)] 15208122 112347 INP_ALL INP_ALL && checkTransportA [(1,4),(4,0),(1,7),(7,6),(0,9),(9,29),(0,13),(10,16),(9,12),(7,15),(6,28),(4,27),(3,25),(1,17),(0,11)] 973319808 112347 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch5 : (((checkTransportA [(7,17),(12,9),(9,13),(10,16),(9,11),(7,6),(6,15),(1,5),(1,0),(0,3)] 203889 108186 INP_ALL INP_ALL && checkTransportA [(6,12),(13,1),(12,23),(1,10),(10,16),(7,4),(6,22),(1,11),(4,17),(1,5),(0,19)] 13315250 212211 INP_ALL INP_ALL) && (checkTransportA [(12,0),(6,15),(0,29),(15,3),(3,9),(12,27),(3,13),(9,25),(9,1),(6,17),(0,16),(3,11),(3,4),(1,10),(0,5)] 704817834 112347 INP_ALL INP_ALL && checkTransportA [(0,6),(12,22),(10,13),(6,21),(4,15),(1,9),(0,19)] 6923930 112347 INP_ALL INP_ALL)) && ((checkTransportA [(13,15),(17,23),(15,22),(13,19),(12,18),(1,10),(5,11),(3,7),(3,4),(1,9),(0,6)] 13372659 178923 INP_ALL INP_ALL && checkTransportA [(9,10),(3,4)] 1235 715 INP_ALL INP_ALL) && (checkTransportA [(0,13),(13,7),(13,1),(12,22),(0,16),(0,10),(7,4),(6,21),(4,19),(1,15),(0,9)] 6923904 79059 INP_ALL INP_ALL && checkTransportA [(4,1),(12,22),(10,13),(1,0),(6,19),(4,15),(1,9),(0,21)] 5059795 7190208 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch6 : (((checkTransportA [(21,23),(15,17),(9,11)] 13581504 7190208 INP_ALL INP_ALL && checkTransportA [(3,4),(4,15),(15,23),(13,16),(1,22),(3,19),(4,17),(3,9),(4,7),(3,5),(1,10)] 13312050 108186 INP_ALL INP_ALL) && (checkTransportA [(25,28),(25,27),(13,15),(17,23),(15,22),(13,19),(12,18),(1,10),(5,11),(3,7),(3,4),(1,9),(0,6)] 869010675 721599211 INP_ALL INP_ALL && checkTransportA [(18,21),(19,23),(23,0),(18,1),(21,29),(19,3),(18,5),(0,28),(1,25),(3,24),(5,22),(5,12),(3,13),(1,15),(0,17),(5,11),(3,10),(1,7),(0,6)] 869010624 11448363 INP_ALL INP_ALL)) && ((checkTransportA [(13,14),(7,8),(1,2)] 116508 108186 INP_ALL INP_ALL && checkTransportA [(3,15),(2,14),(1,13)] 58240 910 INP_ALL INP_ALL) && (checkTransportA [(9,15),(9,8),(8,14),(3,2),(3,7),(2,13),(15,29),(14,28),(13,24),(3,1),(2,10),(10,16),(9,23),(8,22),(7,18),(1,4),(4,17),(3,12),(2,11),(1,6)] 835132480 124830 INP_ALL INP_ALL && checkTransportA [(1,4),(4,3),(3,7),(7,29),(1,9),(1,13),(10,16),(9,28),(7,15),(4,25),(3,17),(1,11)] 839068800 108186 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch7 : (((checkTransportA [(1,4),(4,7),(7,10),(4,9),(10,29),(1,28),(3,24),(3,13),(10,16),(9,23),(7,22),(1,15),(4,18),(3,11),(1,6)] 834931776 108186 INP_ALL INP_ALL && checkTransportA [(9,6),(7,3),(6,1),(3,0),(1,15),(0,13),(15,29),(13,12),(12,28),(9,25),(7,23),(6,22),(3,19),(1,17),(0,16)] 852172800 45771 INP_ALL INP_ALL) && (checkTransportA [(4,3),(1,29),(3,28),(4,9),(3,13),(10,16),(9,24),(7,17),(1,15),(4,12),(3,11),(1,6)] 822287424 108186 INP_ALL INP_ALL && checkTransportA [(12,6),(6,0),(0,15),(0,9),(6,3),(3,11),(15,29),(12,28),(11,25),(9,23),(0,22),(6,19),(5,13),(0,7),(3,16),(0,4)] 852172850 178923 INP_ALL INP_ALL)) && ((checkTransportA [(1,0),(1,3),(0,22),(3,21),(1,19),(3,13),(1,12),(0,15),(3,10),(0,7),(3,6),(1,9),(0,4)] 6817434 45771 INP_ALL INP_ALL && checkTransportA [(15,3),(3,28),(21,27),(15,25),(16,10),(16,13),(15,19),(13,1),(10,9),(10,12),(9,18),(1,0),(1,7),(0,17),(3,23),(1,5),(0,4)] 436315802 11448363 INP_ALL INP_ALL) && (checkTransportA [(4,3),(1,29),(3,28),(4,9),(3,13),(10,16),(9,24),(7,17),(1,15),(4,12),(3,11),(1,6)] 822287424 108186 INP_ALL INP_ALL && checkTransportA [(7,10),(10,23),(7,22),(9,18),(9,13),(10,16),(9,11),(7,6),(6,15),(1,5),(1,0),(0,3)] 12848241 108186 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch8 : (((checkTransportA [(13,17),(17,12),(17,15),(12,34),(13,33),(15,31),(17,30),(17,10),(15,9),(13,7),(12,6),(10,1),(9,5),(7,0),(6,3),(5,4),(4,19),(3,23),(1,18),(0,21)] 28991031003 11448363 INP_ALL INP_ALL && checkTransportA [(21,7),(19,6),(18,9),(9,1),(7,0),(6,3),(3,33),(1,31),(0,30)] 11814044352 2884299 INP_ALL INP_ALL) && (checkTransportA [(13,7),(7,1),(7,12),(7,6),(1,0),(0,34),(13,33),(12,31),(0,16),(0,10),(7,4),(6,22),(4,21),(1,19),(0,9)] 27924104832 79059 INP_ALL INP_ALL && checkTransportA [(12,0),(6,13),(6,7),(0,34),(13,33),(12,30),(0,16),(0,10),(7,22),(6,4),(4,21),(1,18),(0,9)] 26850100800 79059 INP_ALL INP_ALL)) && ((checkTransportA [(10,4),(4,13),(7,1),(16,34),(13,31),(10,30),(10,12),(7,6),(6,0),(4,22),(1,19),(0,18)] 20406076608 79059 INP_ALL INP_ALL && checkTransportA [(13,15),(15,12),(13,17),(12,34),(12,1),(1,0),(1,5),(17,33),(15,31),(13,30),(12,22),(5,4),(4,19),(3,21),(1,18),(0,23)] 28998107163 11448363 INP_ALL INP_ALL) && (checkTransportA [(13,15),(7,9),(16,34),(15,31),(13,30),(10,22),(9,19),(7,18),(0,3)] 20406075411 108186 INP_ALL INP_ALL && checkTransportA [(16,34),(15,33),(13,31)] 27917289114 108186 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch9 : (((checkTransportA [(13,1),(13,7),(7,12),(13,0),(13,6),(1,15),(1,3),(0,9),(15,35),(13,5),(12,11),(11,31),(9,30),(7,29),(6,25),(5,24),(3,23),(1,19),(0,18)] 38177484800 178923 INP_ALL INP_ALL && checkTransportA [(9,10),(10,7),(9,3),(7,4),(4,1),(3,15),(1,35),(15,31),(1,16),(1,13),(10,30),(9,23),(7,19),(4,18),(3,17),(1,12)] 37590282240 108186 INP_ALL INP_ALL) && (checkTransportA [(13,16),(13,15),(7,10),(7,9),(16,35),(15,34),(13,30),(10,23),(9,22),(7,18),(1,5),(1,0),(0,3)] 52626194481 108186 INP_ALL INP_ALL && checkTransportA [(13,19),(13,3),(1,21),(19,34),(1,12),(21,31),(19,0),(3,30),(15,28),(13,25),(12,24),(1,22),(3,17),(3,4),(1,5),(0,23)] 20724842515 11448363 INP_ALL INP_ALL)) && ((checkTransportA [(13,16),(13,15),(1,4),(4,3),(4,7),(3,10),(1,9),(16,35),(15,34),(13,30),(10,29),(9,28),(7,24),(4,23),(3,22),(1,18)] 53448278016 108186 INP_ALL INP_ALL && checkTransportA [(13,16),(16,15),(4,3),(3,7),(16,10),(15,35),(13,34),(1,9),(10,30),(9,29),(7,28),(4,24),(3,17),(1,12)] 53435633664 108186 INP_ALL INP_ALL) && (checkTransportA [(5,35),(3,33),(1,31),(0,30)] 46171077312 178923 INP_ALL INP_ALL && checkTransportA [(13,16),(16,15),(16,10),(15,35),(13,34),(7,9),(10,30),(9,17),(7,12),(1,5),(1,0),(0,3)] 52613550129 108186 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch10 : (((checkTransportA [(13,1),(13,7),(1,15),(1,3),(7,9),(15,35),(13,5),(11,12),(9,31),(7,0),(5,30),(3,23),(1,19),(0,18)] 37590284480 178923 INP_ALL INP_ALL && checkTransportA [(13,16),(13,12),(12,15),(4,0),(1,3),(4,7),(3,10),(1,6),(0,9),(16,35),(15,34),(13,31),(12,30),(10,29),(9,28),(7,25),(6,24),(4,23),(3,22),(1,19),(0,18)] 55629840384 112347 INP_ALL INP_ALL) && (checkTransportA [(16,35),(13,34),(12,31),(10,29),(7,28),(6,25),(4,23),(1,22),(0,19)] 54539059200 79059 INP_ALL INP_ALL && checkTransportA [(13,7),(7,1),(7,12),(7,0),(1,35),(13,33),(12,31),(1,16),(0,29),(0,10),(7,4),(6,27),(4,25),(1,11),(0,9)] 45801802368 79059 INP_ALL INP_ALL)) && ((checkTransportA [(10,7),(7,6),(7,4),(6,1),(4,0),(1,29),(10,28),(0,27),(1,16),(10,13),(0,12),(7,23),(6,22),(4,21),(1,11),(0,9)] 954207744 79059 INP_ALL INP_ALL && checkTransportA [(18,19),(18,21),(21,6),(22,10),(21,7),(19,35),(18,9),(10,34),(6,33),(9,30),(7,23),(7,12),(10,16),(9,13),(7,11),(6,15)] 61218229824 7190208 INP_ALL INP_ALL) && (checkTransportA [(16,4),(10,9),(9,15),(3,8),(4,14),(3,2),(2,7),(16,13),(15,35),(14,34),(13,30),(10,29),(9,28),(8,24),(7,23),(4,22),(3,18),(2,17),(1,12)] 53448478720 124830 INP_ALL INP_ALL && checkTransportA [(25,26),(19,20),(13,14),(7,8),(1,2)] 1039654781 1005567739 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch11 : (((checkTransportA [(8,15),(3,7),(2,13)] 41610 910 INP_ALL INP_ALL && checkTransportA [(15,13),(15,4),(16,35),(15,3),(13,1),(1,10),(10,33),(4,31),(3,17),(1,11)] 45097331328 108186 (inpA 3711) (inpA 3711)) && (checkTransportA [(13,16),(13,15),(16,35),(15,31),(13,10),(7,9),(10,30),(9,17),(7,4),(1,3),(4,12),(3,11),(1,6)] 37581109440 108186 INP_ALL INP_ALL && checkTransportA [(3,33),(1,31),(0,30)] 11811205824 45771 INP_ALL INP_ALL)) && ((((inpA 3679)).all (fun a => ((inpA 3711)).contains a) && checkTransportA [(29,7),(29,12),(12,30),(12,6),(6,15),(7,33),(6,9),(15,25),(13,35),(12,11),(11,24),(9,23),(7,19),(6,18)] 38177484800 46171077312 (inpA 3679) (inpA 3679)) && (checkTransportA [(23,15),(15,33),(15,19),(13,35),(11,12),(9,18),(7,30)] 37590284480 46171077312 (inpA 3679) (inpA 3679) && checkTransportA [(0,7),(0,1),(7,3),(6,21),(3,19),(1,15),(0,13)] 2663040 715 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch12 : (((checkTransportA [(16,34),(15,33),(13,31)] 27924104832 6923904 (inpA 3711) (inpA 3711) && checkTransportA [(16,22),(15,21),(13,19),(22,35),(21,33),(19,31),(16,29),(15,27),(13,25),(10,11)] 45801802368 6923904 (inpA 3711) (inpA 3711)) && (((inpA 3679)).all (fun a => ((inpA 3711)).contains a) && ((inpA 3679)).all (fun a => ((inpA 3711)).contains a))) && ((checkTransportA [(16,13),(13,34),(13,9),(16,31),(15,30),(13,18),(10,22),(9,6),(7,19),(6,21)] 20406076608 6923904 (inpA 3711) (inpA 3711) && checkTransportA [(5,35),(3,33),(1,31),(0,30)] 46903593664 732695275 INP_ALL INP_ALL) && (((inpA 3679)).all (fun a => ((inpA 3711)).contains a) && checkTransportA [(2,1),(1,22),(8,19),(2,3),(3,10),(2,4),(1,9)] 4719762 910 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch13 : (((checkTransportA [(6,7),(10,29),(7,27),(6,25),(10,4),(6,0),(4,1),(1,22),(10,17),(0,18),(7,19),(6,15),(4,13),(1,11),(0,9)] 704817792 4981971 (inpA 3711) (inpA 3711) && checkTransportA [(22,29),(21,27),(19,25),(11,5),(11,3),(11,10),(10,1),(5,16),(3,15),(1,13)] 704645802 6923904 (inpA 3711) (inpA 3711)) && (((inpA 3695)).all (fun a => ((inpA 3711)).contains a) && ((inpA 3695)).all (fun a => ((inpA 3711)).contains a))) && ((checkTransportA [(23,28),(21,27),(19,25),(10,4),(10,3),(10,1),(10,11),(4,17),(3,15),(1,13)] 436209306 11184768 (inpA 3711) (inpA 3711) && ((inpA 3695)).all (fun a => ((inpA 3711)).contains a)) && (checkTransportA [(1,4),(1,9),(4,29),(3,10),(10,28),(9,25),(7,17),(3,13),(4,15),(3,5),(1,16)] 839065650 108186 INP_ALL INP_ALL && checkTransportA [(22,29),(21,28),(19,25),(11,5),(11,4),(11,10),(10,9),(9,1),(5,16),(4,15),(1,13)] 838864050 6923904 (inpA 3711) (inpA 3711)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch14 : (((((inpA 3695)).all (fun a => ((inpA 3711)).contains a) && checkTransportA [(6,21),(10,22),(6,18),(7,19),(6,9),(0,3)] 6817434 4981971 (inpA 3711) (inpA 3711)) && (checkTransportA [(22,23),(23,29),(22,28),(21,27),(19,25),(4,5),(10,11),(5,17),(4,16),(3,15),(1,13)] 973319808 15208122 (inpA 3711) (inpA 3711) && ((inpA 3695)).all (fun a => ((inpA 3711)).contains a))) && ((checkTransportA [(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] 174762 108186 (inpA 3711) (inpA 3711) && checkTransportA [(4,1),(1,23),(4,22),(3,19),(1,16),(3,13),(1,11),(4,15),(3,10),(4,7),(3,5),(1,9)] 13110450 108186 INP_ALL INP_ALL) && (checkTransportA [(21,23),(15,17),(9,11)] 13315200 6923904 (inpA 3711) (inpA 3711) && ((inpA 3703)).all (fun a => ((inpA 3711)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch15 : (((inpA 3707)).all (fun a => ((inpA 3711)).contains a) && (((inpA 3709)).all (fun a => ((inpA 3711)).contains a) && ((inpA 3710)).all (fun a => ((inpA 3711)).contains a))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : r0.all (f0 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2 : r2.all (f2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6 : r6.all (f6 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8 : r8.all (f8 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o10 : r10.all (f10 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o13 : r13.all (f13 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o17 : r17.all (f17 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o20 : r20.all (f20 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o22 : r22.all (f22 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o31 : r31.all (f31 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o39 : r39.all (f39 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o43 : r43.all (f43 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o45 : r45.all (f45 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o46 : r46.all (f46 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o47 : r47.all (f47 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o49 : r49.all (f49 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j50_0 : (r50.take 8).all (f50 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j50_1 : ((r50.drop 8).take 8).all (f50 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j50_2 : ((r50.drop 16).take 8).all (f50 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j50_3 : (r50.drop 24).all (f50 10) = true := by decide +kernel
lemma o50 : r50.all (f50 10) = true := all_first r50 (f50 10) 8 j50_0 (all_next r50 (f50 10) 8 8 j50_1 (all_next r50 (f50 10) 16 8 j50_2 j50_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o55 : r55.all (f55 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o59 : r59.all (f59 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o63 : r63.all (f63 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o66 : r66.all (f66 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o68 : r68.all (f68 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o72 : r72.all (f72 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o77 : r77.all (f77 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o83 : r83.all (f83 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j89_0 : (r89.take 1).all (f89 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j89_1 : ((r89.drop 1).take 1).all (f89 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j89_2 : ((r89.drop 2).take 1).all (f89 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j89_3 : ((r89.drop 3).take 1).all (f89 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j89_4 : ((r89.drop 4).take 1).all (f89 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j89_5 : (r89.drop 5).all (f89 11) = true := by decide +kernel
lemma o89 : r89.all (f89 11) = true := all_first r89 (f89 11) 1 j89_0 (all_next r89 (f89 11) 1 1 j89_1 (all_next r89 (f89 11) 2 1 j89_2 (all_next r89 (f89 11) 3 1 j89_3 (all_next r89 (f89 11) 4 1 j89_4 j89_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o95 : r95.all (f95 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o99 : r99.all (f99 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100 : r100.all (f100 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o101 : r101.all (f101 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o105 : r105.all (f105 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o109 : r109.all (f109 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o112 : r112.all (f112 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o114 : r114.all (f114 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o116 : r116.all (f116 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j120_0 : (r120.take 13).all (f120 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j120_1 : (r120.drop 13).all (f120 8) = true := by decide +kernel
lemma o120 : r120.all (f120 8) = true := all_first r120 (f120 8) 13 j120_0 j120_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o123 : r123.all (f123 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o126 : r126.all (f126 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130 : r130.all (f130 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o131 : r131.all (f131 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o133 : r133.all (f133 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o135 : r135.all (f135 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o137 : r137.all (f137 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o140 : r140.all (f140 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o141 : r141.all (f141 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o144 : r144.all (f144 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g145 : r145.all (fun s => !isGoalW 10127835328 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK145_0 : (K145.take 1).all (f145 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK145_1 : ((K145.drop 1).take 2).all (f145 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK145_2 : ((K145.drop 3).take 4).all (f145 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK145_3 : (K145.drop 7).all (f145 11) = true := by decide +kernel
lemma oK145 : K145.all (f145 11) = true := all_first K145 (f145 11) 1 jK145_0 (all_next K145 (f145 11) 1 2 jK145_1 (all_next K145 (f145 11) 3 4 jK145_2 jK145_3))
lemma o145 : r145.all (f145 12) = true := expand_refute 64356335296 10127835328 54228499968 0xfffffffffffffffffffffffffffffffffffffff 2398662340505216616480 9 r145 g145 oK145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147 : r147.all (f147 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o150 : r150.all (f150 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o151 : r151.all (f151 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153 : r153.all (f153 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o156 : r156.all (f156 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o158 : r158.all (f158 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g160 : r160.all (fun s => !isGoalW 436371608 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK160_0 : (K160.take 11).all (f160 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK160_1 : (K160.drop 11).all (f160 9) = true := by decide +kernel
lemma oK160 : K160.all (f160 9) = true := all_first K160 (f160 9) 11 jK160_0 jK160_1
lemma o160 : r160.all (f160 10) = true := expand_refute 973319866 436371608 536948258 0x3fffffffffffffff 142971416741920 7 r160 g160 oK160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o162 : r162.all (f162 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o163 : r163.all (f163 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o164 : r164.all (f164 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o165 : r165.all (f165 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o166 : r166.all (f166 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o167 : r167.all (f167 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o168 : r168.all (f168 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o169 : r169.all (f169 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172 : r172.all (f172 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o173 : r173.all (f173 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o174 : r174.all (f174 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j175_0 : (r175.take 1).all (f175 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j175_1 : ((r175.drop 1).take 1).all (f175 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j175_2 : ((r175.drop 2).take 1).all (f175 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j175_3 : ((r175.drop 3).take 1).all (f175 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j175_4 : (r175.drop 4).all (f175 11) = true := by decide +kernel
lemma o175 : r175.all (f175 11) = true := all_first r175 (f175 11) 1 j175_0 (all_next r175 (f175 11) 1 1 j175_1 (all_next r175 (f175 11) 2 1 j175_2 (all_next r175 (f175 11) 3 1 j175_3 j175_4)))

lemma s0 : SubRefuteFrom 910 INP_ALL 3 := prove_submatA c0 ball_nil o0
lemma s1 : SubRefuteFrom 1690 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(2,10),(2,8),(3,7),(2,4),(1,9)] (boolAndL (boolAnd40 mBatch0)) s0
lemma s2 : SubRefuteFrom 108186 INP_ALL 5 := prove_submatA c2 (bc s1 ball_nil) o2
lemma s3 : SubRefuteFrom 174762 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] (boolAndR (boolAnd40 mBatch0)) s2
lemma s4 : SubRefuteFrom 145635 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(7,17),(7,10),(12,9),(10,1),(10,11),(9,6),(7,4),(6,3),(4,13),(4,5),(3,0),(1,16),(0,15)] (boolAndL (boolAnd41 mBatch0)) s2
lemma s5 : SubRefuteFrom 45760 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(3,2),(2,1),(1,15),(1,8),(1,7),(3,13),(2,12),(1,6)] (boolAndR (boolAnd41 mBatch0)) s0
lemma s6 : SubRefuteFrom 45771 INP_ALL 5 := prove_submatA c6 (bc s5 ball_nil) o6
lemma s7 : SubRefuteFrom 170601 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(7,17),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] (boolAndL (boolAnd42 mBatch0)) s6
lemma s8 : SubRefuteFrom 1950 INP_ALL 4 := prove_submatA c8 (bc s1 (bc s0 ball_nil)) o8
lemma s9 : SubRefuteFrom 178880 INP_ALL 4 := transportAFast (M' := 1950) (A' := INP_ALL) [(8,7),(7,10),(10,17),(9,1),(8,15),(7,4),(1,3),(4,13),(3,12),(2,11),(1,6)] (boolAndR (boolAnd42 mBatch0)) s8
lemma s10 : SubRefuteFrom 178923 INP_ALL 7 := prove_submatA c10 (bc s3 (bc s4 (bc s6 (bc s7 (bc s9 ball_nil))))) o10
lemma s11 : SubRefuteFrom 9320675 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(3,9),(15,23),(11,12),(9,19),(5,13),(3,18),(0,7)] (boolAndL (boolAnd43 mBatch0)) s10
lemma s12 : SubRefuteFrom 9318435 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(4,15),(3,23),(15,19),(3,16),(3,13),(1,18),(4,17),(3,12),(4,9),(4,5),(3,0),(1,10),(0,7)] (boolAndR (boolAnd43 mBatch0)) s2
lemma s13 : SubRefuteFrom 11448363 INP_ALL 6 := prove_submatA c13 (bc s12 ball_nil) o13
lemma s14 : SubRefuteFrom 11184810 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(15,23),(11,9),(11,12),(9,18),(5,13),(3,19),(0,7)] (boolAndL (boolAnd40 mBatch1)) s13
lemma s15 : SubRefuteFrom 10750569 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(7,6),(6,23),(7,21),(9,18),(7,13),(9,12),(7,11),(6,15),(1,5),(0,3)] (boolAndR (boolAnd40 mBatch1)) s6
lemma s16 : SubRefuteFrom 2929344 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(0,1),(12,13),(6,7),(3,21),(1,19),(0,18)] (boolAndL (boolAnd41 mBatch1)) s6
lemma s17 : SubRefuteFrom 11451115 INP_ALL 8 := prove_submatA c17 (bc s10 (bc s11 (bc s14 (bc s13 (bc s15 (bc s16 ball_nil)))))) o17
lemma s18 : SubRefuteFrom 596377635 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(1,0),(1,3),(7,6),(6,9),(0,29),(3,25),(1,24),(9,23),(7,19),(6,18),(3,13),(3,5),(1,12),(0,15)] (boolAndR (boolAnd41 mBatch1)) s6
lemma s19 : SubRefuteFrom 1835015 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(8,7),(7,9),(9,20),(8,19),(7,18),(0,3)] (boolAndL (boolAnd42 mBatch1)) s0
lemma s20 : SubRefuteFrom 1835463 INP_ALL 4 := prove_submatA c20 (bc s19 ball_nil) o20
lemma s21 : SubRefuteFrom 698613801 INP_ALL 4 := transportAFast (M' := 1835463) (A' := INP_ALL) [(2,8),(8,20),(2,0),(20,29),(0,27),(8,24),(2,23),(6,21),(2,1),(1,7),(2,5),(1,3),(0,19)] (boolAndR (boolAnd42 mBatch1)) s20
lemma s22 : SubRefuteFrom 732692523 INP_ALL 6 := prove_submatA c22 (bc s18 (bc s21 ball_nil)) o22
lemma s23 : SubRefuteFrom 187478720 INP_ALL 6 := transportAFast (M' := 732692523) (A' := INP_ALL) [(21,27),(15,13),(21,19),(19,25),(3,1),(15,23),(13,29),(3,18),(1,24),(5,12),(3,9),(1,7),(0,6)] (boolAndL (boolAnd43 mBatch1)) s22
lemma s24 : SubRefuteFrom 732868608 INP_ALL 6 := transportAFast (M' := 732692523) (A' := INP_ALL) [(23,24),(21,27),(19,25),(18,29),(0,5),(5,17),(3,15),(1,13),(0,12)] (boolAndR (boolAnd43 mBatch1)) s22
lemma s25 : SubRefuteFrom 715827840 INP_ALL 6 := transportAFast (M' := 732692523) (A' := INP_ALL) [(25,19),(17,3),(19,27),(19,21),(3,15),(17,0),(15,24),(3,18),(3,5),(1,29),(0,23),(5,13),(3,11),(1,9),(0,7)] (boolAndL (boolAnd40 mBatch2)) s22
lemma s26 : SubRefuteFrom 732695232 INP_ALL 6 := transportAFast (M' := 732692523) (A' := INP_ALL) [(25,27),(19,21),(1,3),(5,11),(3,9),(1,7),(0,6)] (boolAndR (boolAnd40 mBatch2)) s22
lemma s27 : SubRefuteFrom 5506389 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(13,15),(15,22),(13,20),(12,18),(1,10),(3,8),(3,7),(3,4),(1,9),(1,2),(0,6)] (boolAndL (boolAnd41 mBatch2)) s6
lemma s28 : SubRefuteFrom 4981971 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(13,15),(15,22),(13,19),(12,18),(1,10),(3,7),(3,4),(1,9),(0,6)] (boolAndR (boolAnd41 mBatch2)) s6
lemma s29 : SubRefuteFrom 1430 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(9,10),(3,4)] (boolAndL (boolAnd42 mBatch2)) s0
lemma s30 : SubRefuteFrom 5767190 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(9,22),(8,20),(7,19),(3,4)] (boolAndR (boolAnd42 mBatch2)) s0
lemma s31 : SubRefuteFrom 6030807 INP_ALL 6 := prove_submatA c31 (bc s27 (bc s28 (bc s20 (bc s29 (bc s30 ball_nil))))) o31
lemma s32 : SubRefuteFrom 721599168 INP_ALL 6 := transportAFast (M' := 6030807) (A' := INP_ALL) [(6,8),(8,7),(10,29),(7,27),(6,25),(8,24),(10,4),(8,0),(4,2),(2,1),(1,22),(10,17),(0,18),(8,15),(7,20),(6,19),(4,13),(2,12),(1,11),(0,9)] (boolAndL (boolAnd43 mBatch2)) s31
lemma s33 : SubRefuteFrom 596523200 INP_ALL 6 := transportAFast (M' := 6030807) (A' := INP_ALL) [(2,8),(2,20),(8,0),(0,29),(20,25),(2,10),(0,22),(0,1),(10,24),(8,23),(6,19),(4,17),(2,13),(1,12),(0,11)] (boolAndR (boolAnd43 mBatch2)) s31
lemma s34 : SubRefuteFrom 698616384 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(1,3),(3,6),(1,9),(6,29),(0,27),(9,24),(0,13),(9,12),(7,23),(6,15),(3,21),(1,18),(0,11)] (boolAndL (boolAnd40 mBatch3)) s6
lemma s35 : SubRefuteFrom 9320640 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(3,1),(1,15),(15,23),(12,13),(0,9),(9,19),(6,7),(3,18),(1,17),(0,11)] (boolAndR (boolAnd40 mBatch3)) s6
lemma s36 : SubRefuteFrom 688036416 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(1,0),(1,7),(0,29),(0,13),(9,12),(7,27),(6,15),(3,24),(1,17),(0,11)] (boolAndL (boolAnd41 mBatch3)) s6
lemma s37 : SubRefuteFrom 596520960 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(9,6),(6,3),(3,0),(0,15),(15,29),(12,13),(9,25),(7,24),(6,23),(3,19),(1,18),(0,17)] (boolAndR (boolAnd41 mBatch3)) s6
lemma s38 : SubRefuteFrom 704817792 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(1,0),(1,7),(7,6),(0,9),(9,29),(0,13),(9,12),(7,15),(6,27),(3,25),(1,17),(0,11)] (boolAndL (boolAnd42 mBatch3)) s6
lemma s39 : SubRefuteFrom 732871360 INP_ALL 8 := prove_submatA c39 (bc s23 (bc s24 (bc s25 (bc s26 (bc s32 (bc s33 (bc s34 (bc s35 (bc s16 (bc s36 (bc s37 (bc s38 ball_nil)))))))))))) o39
lemma s40 : SubRefuteFrom 184595147 INP_ALL 6 := transportAFast (M' := 732692523) (A' := INP_ALL) [(15,21),(15,27),(15,13),(21,12),(3,9),(9,7),(15,23),(13,5),(12,29),(9,18),(7,0),(5,24),(5,6),(3,19),(0,25)] (boolAndR (boolAnd42 mBatch3)) s22
lemma s41 : SubRefuteFrom 721596459 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(18,23),(23,29),(21,27),(19,25),(18,24),(5,12),(3,15),(1,13),(0,17)] (boolAndL (boolAnd43 mBatch3)) s13
lemma s42 : SubRefuteFrom 587345955 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(4,3),(1,29),(3,25),(4,10),(7,9),(10,24),(9,17),(7,12),(4,13),(4,5),(3,0),(1,16),(0,15)] (boolAndR (boolAnd43 mBatch3)) s2
lemma s43 : SubRefuteFrom 721599211 INP_ALL 8 := prove_submatA c43 (bc s10 (bc s40 (bc s32 (bc s41 (bc s36 (bc s38 (bc s42 ball_nil))))))) o43
lemma s44 : SubRefuteFrom 596520995 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(12,0),(0,15),(6,3),(3,9),(15,29),(12,11),(11,25),(9,24),(0,23),(6,19),(5,13),(3,18),(0,7)] (boolAndL (boolAnd40 mBatch4)) s10
lemma s45 : SubRefuteFrom 732868651 INP_ALL 8 := prove_submatA c45 (bc s44 (bc s41 (bc s24 (bc s13 (bc s22 ball_nil))))) o45
lemma s46 : SubRefuteFrom 715 INP_ALL 3 := prove_submatA c46 ball_nil o46
lemma s47 : SubRefuteFrom 2884299 INP_ALL 5 := prove_submatA c47 (bc s46 ball_nil) o47
lemma s48 : SubRefuteFrom 9177315 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(7,23),(6,19),(9,18),(9,1),(9,11),(7,0),(6,3),(3,13),(3,5),(1,12),(0,15)] (boolAndR (boolAnd40 mBatch4)) s6
lemma s49 : SubRefuteFrom 732695275 INP_ALL 8 := prove_submatA c49 (bc s26 (bc s22 (bc s47 (bc s48 (bc s34 (bc s15 (bc s18 ball_nil))))))) o49
lemma s50 : SubRefuteFrom 732871403 INP_ALL 10 := by
  apply prove_submatA c50 (bc s17 (bc s39 (bc s43 (bc s45 (bc s49 (bc s44 (bc s11 (bc s36 (bc s47 (bc s38 (bc s15 (bc s23 (bc s14 (bc s42 (bc s33 (bc s18 ball_nil))))))))))))))))
  rw [rEq50]
  exact o50
lemma s51 : SubRefuteFrom 49085340480 INP_ALL 10 := transportAFast (M' := 732871403) (A' := INP_ALL) [(5,25),(25,35),(3,19),(19,33),(1,13),(13,32),(0,7),(7,30),(5,26),(3,20),(1,14),(0,8)] (boolAndL (boolAnd41 mBatch4)) s50
lemma s52 : SubRefuteFrom 46903769792 INP_ALL 10 := transportAFast (M' := 732871403) (A' := INP_ALL) [(5,35),(3,33),(1,31),(0,30)] (boolAndR (boolAnd41 mBatch4)) s50
lemma s53 : SubRefuteFrom 766958445 INP_ALL 10 := transportAFast (M' := 732871403) (A' := INP_ALL) [(25,26),(19,20),(13,14),(7,8),(1,2)] (boolAndL (boolAnd42 mBatch4)) s50
lemma s54 : SubRefuteFrom 988520506 INP_ALL 8 := transportAFast (M' := 732868651) (A' := INP_ALL) [(24,28),(18,22),(12,16),(0,4)] (boolAndR (boolAnd42 mBatch4)) s45
lemma s55 : SubRefuteFrom 112347 INP_ALL 6 := prove_submatA c55 (bc s6 ball_nil) o55
lemma s56 : SubRefuteFrom 15208122 INP_ALL 6 := transportAFast (M' := 112347) (A' := INP_ALL) [(4,1),(1,3),(3,23),(4,22),(0,21),(1,19),(3,16),(0,13),(1,12),(4,15),(3,11),(0,10),(4,7),(3,6),(1,9),(0,5)] (boolAndL (boolAnd43 mBatch4)) s55
lemma s57 : SubRefuteFrom 973319808 INP_ALL 6 := transportAFast (M' := 112347) (A' := INP_ALL) [(1,4),(4,0),(1,7),(7,6),(0,9),(9,29),(0,13),(10,16),(9,12),(7,15),(6,28),(4,27),(3,25),(1,17),(0,11)] (boolAndR (boolAnd43 mBatch4)) s55
lemma s58 : SubRefuteFrom 203889 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(7,17),(12,9),(9,13),(10,16),(9,11),(7,6),(6,15),(1,5),(1,0),(0,3)] (boolAndL (boolAnd40 mBatch5)) s2
lemma s59 : SubRefuteFrom 212211 INP_ALL 6 := prove_submatA c59 (bc s58 (bc s4 ball_nil)) o59
lemma s60 : SubRefuteFrom 13315250 INP_ALL 6 := transportAFast (M' := 212211) (A' := INP_ALL) [(6,12),(13,1),(12,23),(1,10),(10,16),(7,4),(6,22),(1,11),(4,17),(1,5),(0,19)] (boolAndR (boolAnd40 mBatch5)) s59
lemma s61 : SubRefuteFrom 704817834 INP_ALL 6 := transportAFast (M' := 112347) (A' := INP_ALL) [(12,0),(6,15),(0,29),(15,3),(3,9),(12,27),(3,13),(9,25),(9,1),(6,17),(0,16),(3,11),(3,4),(1,10),(0,5)] (boolAndL (boolAnd41 mBatch5)) s55
lemma s62 : SubRefuteFrom 6923930 INP_ALL 6 := transportAFast (M' := 112347) (A' := INP_ALL) [(0,6),(12,22),(10,13),(6,21),(4,15),(1,9),(0,19)] (boolAndR (boolAnd41 mBatch5)) s55
lemma s63 : SubRefuteFrom 988524218 INP_ALL 9 := prove_submatA c63 (bc s54 (bc s56 (bc s57 (bc s60 (bc s61 (bc s62 ball_nil)))))) o63
lemma s64 : SubRefuteFrom 13372659 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(13,15),(17,23),(15,22),(13,19),(12,18),(1,10),(5,11),(3,7),(3,4),(1,9),(0,6)] (boolAndL (boolAnd42 mBatch5)) s10
lemma s65 : SubRefuteFrom 1235 INP_ALL 3 := transportAFast (M' := 715) (A' := INP_ALL) [(9,10),(3,4)] (boolAndR (boolAnd42 mBatch5)) s46
lemma s66 : SubRefuteFrom 79059 INP_ALL 4 := prove_submatA c66 (bc s65 ball_nil) o66
lemma s67 : SubRefuteFrom 6923904 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(0,13),(13,7),(13,1),(12,22),(0,16),(0,10),(7,4),(6,21),(4,19),(1,15),(0,9)] (boolAndL (boolAnd43 mBatch5)) s66
lemma s68 : SubRefuteFrom 7190208 INP_ALL 6 := prove_submatA c68 (bc s16 (bc s67 ball_nil)) o68
lemma s69 : SubRefuteFrom 5059795 INP_ALL 6 := transportAFast (M' := 7190208) (A' := INP_ALL) [(4,1),(12,22),(10,13),(1,0),(6,19),(4,15),(1,9),(0,21)] (boolAndR (boolAnd43 mBatch5)) s68
lemma s70 : SubRefuteFrom 13581504 INP_ALL 6 := transportAFast (M' := 7190208) (A' := INP_ALL) [(21,23),(15,17),(9,11)] (boolAndL (boolAnd40 mBatch6)) s68
lemma s71 : SubRefuteFrom 13312050 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(3,4),(4,15),(15,23),(13,16),(1,22),(3,19),(4,17),(3,9),(4,7),(3,5),(1,10)] (boolAndR (boolAnd40 mBatch6)) s2
lemma s72 : SubRefuteFrom 13581555 INP_ALL 8 := prove_submatA c72 (bc s11 (bc s64 (bc s69 (bc s70 (bc s71 (bc s58 ball_nil)))))) o72
lemma s73 : SubRefuteFrom 869010675 INP_ALL 8 := transportAFast (M' := 721599211) (A' := INP_ALL) [(25,28),(25,27),(13,15),(17,23),(15,22),(13,19),(12,18),(1,10),(5,11),(3,7),(3,4),(1,9),(0,6)] (boolAndL (boolAnd41 mBatch6)) s43
lemma s74 : SubRefuteFrom 869010624 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(18,21),(19,23),(23,0),(18,1),(21,29),(19,3),(18,5),(0,28),(1,25),(3,24),(5,22),(5,12),(3,13),(1,15),(0,17),(5,11),(3,10),(1,7),(0,6)] (boolAndR (boolAnd41 mBatch6)) s13
lemma s75 : SubRefuteFrom 116508 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,14),(7,8),(1,2)] (boolAndL (boolAnd42 mBatch6)) s2
lemma s76 : SubRefuteFrom 58240 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(3,15),(2,14),(1,13)] (boolAndR (boolAnd42 mBatch6)) s0
lemma s77 : SubRefuteFrom 124830 INP_ALL 6 := prove_submatA c77 (bc s75 (bc s2 (bc s76 (bc s29 (bc s0 ball_nil))))) o77
lemma s78 : SubRefuteFrom 835132480 INP_ALL 6 := transportAFast (M' := 124830) (A' := INP_ALL) [(9,15),(9,8),(8,14),(3,2),(3,7),(2,13),(15,29),(14,28),(13,24),(3,1),(2,10),(10,16),(9,23),(8,22),(7,18),(1,4),(4,17),(3,12),(2,11),(1,6)] (boolAndL (boolAnd43 mBatch6)) s77
lemma s79 : SubRefuteFrom 839068800 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(1,4),(4,3),(3,7),(7,29),(1,9),(1,13),(10,16),(9,28),(7,15),(4,25),(3,17),(1,11)] (boolAndR (boolAnd43 mBatch6)) s2
lemma s80 : SubRefuteFrom 834931776 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(1,4),(4,7),(7,10),(4,9),(10,29),(1,28),(3,24),(3,13),(10,16),(9,23),(7,22),(1,15),(4,18),(3,11),(1,6)] (boolAndL (boolAnd40 mBatch7)) s2
lemma s81 : SubRefuteFrom 852172800 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(9,6),(7,3),(6,1),(3,0),(1,15),(0,13),(15,29),(13,12),(12,28),(9,25),(7,23),(6,22),(3,19),(1,17),(0,16)] (boolAndR (boolAnd40 mBatch7)) s6
lemma s82 : SubRefuteFrom 822287424 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(4,3),(1,29),(3,28),(4,9),(3,13),(10,16),(9,24),(7,17),(1,15),(4,12),(3,11),(1,6)] (boolAndL (boolAnd41 mBatch7)) s2
lemma s83 : SubRefuteFrom 869219520 INP_ALL 8 := prove_submatA c83 (bc s33 (bc s74 (bc s78 (bc s70 (bc s79 (bc s37 (bc s80 (bc s81 (bc s82 ball_nil))))))))) o83
lemma s84 : SubRefuteFrom 852172850 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(12,6),(6,0),(0,15),(0,9),(6,3),(3,11),(15,29),(12,28),(11,25),(9,23),(0,22),(6,19),(5,13),(0,7),(3,16),(0,4)] (boolAndR (boolAnd41 mBatch7)) s10
lemma s85 : SubRefuteFrom 6817434 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(1,0),(1,3),(0,22),(3,21),(1,19),(3,13),(1,12),(0,15),(3,10),(0,7),(3,6),(1,9),(0,4)] (boolAndL (boolAnd42 mBatch7)) s6
lemma s86 : SubRefuteFrom 436315802 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(15,3),(3,28),(21,27),(15,25),(16,10),(16,13),(15,19),(13,1),(10,9),(10,12),(9,18),(1,0),(1,7),(0,17),(3,23),(1,5),(0,4)] (boolAndR (boolAnd42 mBatch7)) s13
lemma s87 : SubRefuteFrom 822287424 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(4,3),(1,29),(3,28),(4,9),(3,13),(10,16),(9,24),(7,17),(1,15),(4,12),(3,11),(1,6)] (boolAndL (boolAnd43 mBatch7)) s2
lemma s88 : SubRefuteFrom 12848241 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(7,10),(10,23),(7,22),(9,18),(9,13),(10,16),(9,11),(7,6),(6,15),(1,5),(1,0),(0,3)] (boolAndR (boolAnd43 mBatch7)) s2
lemma s89 : SubRefuteFrom 1005567739 INP_ALL 11 := by
  apply prove_submatA c89 (bc s50 (bc s63 (bc s72 (bc s73 (bc s83 (bc s84 (bc s2 (bc s58 (bc s78 (bc s69 (bc s57 (bc s85 (bc s86 (bc s87 (bc s88 ball_nil)))))))))))))))
  rw [rEq89]
  exact o89
lemma s90 : SubRefuteFrom 28991031003 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(13,17),(17,12),(17,15),(12,34),(13,33),(15,31),(17,30),(17,10),(15,9),(13,7),(12,6),(10,1),(9,5),(7,0),(6,3),(5,4),(4,19),(3,23),(1,18),(0,21)] (boolAndL (boolAnd40 mBatch8)) s13
lemma s91 : SubRefuteFrom 11814044352 INP_ALL 5 := transportAFast (M' := 2884299) (A' := INP_ALL) [(21,7),(19,6),(18,9),(9,1),(7,0),(6,3),(3,33),(1,31),(0,30)] (boolAndR (boolAnd40 mBatch8)) s47
lemma s92 : SubRefuteFrom 27924104832 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(13,7),(7,1),(7,12),(7,6),(1,0),(0,34),(13,33),(12,31),(0,16),(0,10),(7,4),(6,22),(4,21),(1,19),(0,9)] (boolAndL (boolAnd41 mBatch8)) s66
lemma s93 : SubRefuteFrom 26850100800 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(12,0),(6,13),(6,7),(0,34),(13,33),(12,30),(0,16),(0,10),(7,22),(6,4),(4,21),(1,18),(0,9)] (boolAndR (boolAnd41 mBatch8)) s66
lemma s94 : SubRefuteFrom 20406076608 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(10,4),(4,13),(7,1),(16,34),(13,31),(10,30),(10,12),(7,6),(6,0),(4,22),(1,19),(0,18)] (boolAndL (boolAnd42 mBatch8)) s66
lemma s95 : SubRefuteFrom 28998108864 INP_ALL 6 := prove_submatA c95 (bc s91 (bc s92 (bc s93 (bc s94 ball_nil)))) o95
lemma s96 : SubRefuteFrom 28998107163 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(13,15),(15,12),(13,17),(12,34),(12,1),(1,0),(1,5),(17,33),(15,31),(13,30),(12,22),(5,4),(4,19),(3,21),(1,18),(0,23)] (boolAndR (boolAnd42 mBatch8)) s13
lemma s97 : SubRefuteFrom 20406075411 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,15),(7,9),(16,34),(15,31),(13,30),(10,22),(9,19),(7,18),(0,3)] (boolAndL (boolAnd43 mBatch8)) s2
lemma s98 : SubRefuteFrom 27917289114 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(16,34),(15,33),(13,31)] (boolAndR (boolAnd43 mBatch8)) s2
lemma s99 : SubRefuteFrom 28998108891 INP_ALL 8 := prove_submatA c99 (bc s90 (bc s95 (bc s96 (bc s91 (bc s97 (bc s47 (bc s98 (bc s85 (bc s28 ball_nil))))))))) o99
lemma s100 : SubRefuteFrom 28998219456 INP_ALL 7 := prove_submatA c100 (bc s95 (bc s16 ball_nil)) o100
lemma s101 : SubRefuteFrom 28998219483 INP_ALL 9 := prove_submatA c101 (bc s99 (bc s100 (bc s69 (bc s97 (bc s6 (bc s2 ball_nil)))))) o101
lemma s102 : SubRefuteFrom 38177484800 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(13,1),(13,7),(7,12),(13,0),(13,6),(1,15),(1,3),(0,9),(15,35),(13,5),(12,11),(11,31),(9,30),(7,29),(6,25),(5,24),(3,23),(1,19),(0,18)] (boolAndL (boolAnd40 mBatch9)) s10
lemma s103 : SubRefuteFrom 37590282240 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(9,10),(10,7),(9,3),(7,4),(4,1),(3,15),(1,35),(15,31),(1,16),(1,13),(10,30),(9,23),(7,19),(4,18),(3,17),(1,12)] (boolAndR (boolAnd40 mBatch9)) s2
lemma s104 : SubRefuteFrom 52626194481 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,16),(13,15),(7,10),(7,9),(16,35),(15,34),(13,30),(10,23),(9,22),(7,18),(1,5),(1,0),(0,3)] (boolAndL (boolAnd41 mBatch9)) s2
lemma s105 : SubRefuteFrom 54774411315 INP_ALL 7 := prove_submatA c105 (bc s71 (bc s103 (bc s104 ball_nil))) o105
lemma s106 : SubRefuteFrom 20724842515 INP_ALL 6 := transportAFast (M' := 11448363) (A' := INP_ALL) [(13,19),(13,3),(1,21),(19,34),(1,12),(21,31),(19,0),(3,30),(15,28),(13,25),(12,24),(1,22),(3,17),(3,4),(1,5),(0,23)] (boolAndR (boolAnd41 mBatch9)) s13
lemma s107 : SubRefuteFrom 53448278016 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,16),(13,15),(1,4),(4,3),(4,7),(3,10),(1,9),(16,35),(15,34),(13,30),(10,29),(9,28),(7,24),(4,23),(3,22),(1,18)] (boolAndL (boolAnd42 mBatch9)) s2
lemma s108 : SubRefuteFrom 53435633664 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,16),(16,15),(4,3),(3,7),(16,10),(15,35),(13,34),(1,9),(10,30),(9,29),(7,28),(4,24),(3,17),(1,12)] (boolAndR (boolAnd42 mBatch9)) s2
lemma s109 : SubRefuteFrom 55630049331 INP_ALL 9 := prove_submatA c109 (bc s102 (bc s84 (bc s105 (bc s106 (bc s44 (bc s107 (bc s108 ball_nil))))))) o109
lemma s110 : SubRefuteFrom 46171077312 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(5,35),(3,33),(1,31),(0,30)] (boolAndL (boolAnd43 mBatch9)) s10
lemma s111 : SubRefuteFrom 52613550129 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,16),(16,15),(16,10),(15,35),(13,34),(7,9),(10,30),(9,17),(7,12),(1,5),(1,0),(0,3)] (boolAndR (boolAnd43 mBatch9)) s2
lemma s112 : SubRefuteFrom 63351013115 INP_ALL 9 := prove_submatA c112 (bc s10 (bc s110 (bc s58 (bc s111 (bc s2 (bc s98 ball_nil)))))) o112
lemma s113 : SubRefuteFrom 37590284480 INP_ALL 7 := transportAFast (M' := 178923) (A' := INP_ALL) [(13,1),(13,7),(1,15),(1,3),(7,9),(15,35),(13,5),(11,12),(9,31),(7,0),(5,30),(3,23),(1,19),(0,18)] (boolAndL (boolAnd40 mBatch10)) s10
lemma s114 : SubRefuteFrom 54774414579 INP_ALL 9 := prove_submatA c114 (bc s72 (bc s113 (bc s97 (bc s111 ball_nil)))) o114
lemma s115 : SubRefuteFrom 55629840384 INP_ALL 6 := transportAFast (M' := 112347) (A' := INP_ALL) [(13,16),(13,12),(12,15),(4,0),(1,3),(4,7),(3,10),(1,6),(0,9),(16,35),(15,34),(13,31),(12,30),(10,29),(9,28),(7,25),(6,24),(4,23),(3,22),(1,19),(0,18)] (boolAndR (boolAnd40 mBatch10)) s55
lemma s116 : SubRefuteFrom 55630052544 INP_ALL 9 := prove_submatA c116 (bc s113 (bc s115 (bc s108 (bc s83 ball_nil)))) o116
lemma s117 : SubRefuteFrom 54539059200 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(16,35),(13,34),(12,31),(10,29),(7,28),(6,25),(4,23),(1,22),(0,19)] (boolAndL (boolAnd41 mBatch10)) s66
lemma s118 : SubRefuteFrom 45801802368 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(13,7),(7,1),(7,12),(7,0),(1,35),(13,33),(12,31),(1,16),(0,29),(0,10),(7,4),(6,27),(4,25),(1,11),(0,9)] (boolAndR (boolAnd41 mBatch10)) s66
lemma s119 : SubRefuteFrom 954207744 INP_ALL 4 := transportAFast (M' := 79059) (A' := INP_ALL) [(10,7),(7,6),(7,4),(6,1),(4,0),(1,29),(10,28),(0,27),(1,16),(10,13),(0,12),(7,23),(6,22),(4,21),(1,11),(0,9)] (boolAndL (boolAnd42 mBatch10)) s66
lemma s120 : SubRefuteFrom 63265312384 INP_ALL 8 := by
  apply prove_submatA c120 (bc s92 (bc s117 (bc s118 (bc s119 ball_nil))))
  rw [rEq120]
  exact o120
lemma s121 : SubRefuteFrom 61218229824 INP_ALL 6 := transportAFast (M' := 7190208) (A' := INP_ALL) [(18,19),(18,21),(21,6),(22,10),(21,7),(19,35),(18,9),(10,34),(6,33),(9,30),(7,23),(7,12),(10,16),(9,13),(7,11),(6,15)] (boolAndR (boolAnd42 mBatch10)) s68
lemma s122 : SubRefuteFrom 53448478720 INP_ALL 6 := transportAFast (M' := 124830) (A' := INP_ALL) [(16,4),(10,9),(9,15),(3,8),(4,14),(3,2),(2,7),(16,13),(15,35),(14,34),(13,30),(10,29),(9,28),(8,24),(7,23),(4,22),(3,18),(2,17),(1,12)] (boolAndL (boolAnd43 mBatch10)) s77
lemma s123 : SubRefuteFrom 64356335355 INP_ALL 12 := prove_submatA c123 (bc s89 (bc s52 (bc s101 (bc s109 (bc s112 (bc s114 (bc s116 (bc s120 (bc s96 (bc s121 (bc s122 ball_nil))))))))))) o123
lemma s124 : SubRefuteFrom 1039654781 INP_ALL 11 := transportAFast (M' := 1005567739) (A' := INP_ALL) [(25,26),(19,20),(13,14),(7,8),(1,2)] (boolAndR (boolAnd43 mBatch10)) s89
lemma s125 : SubRefuteFrom 41610 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(8,15),(3,7),(2,13)] (boolAndL (boolAnd40 mBatch11)) s0
lemma s126 : SubRefuteFrom 108186 (inpA 3711) 6 := prove_submatA c126 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s125)) ball_nil) o126
lemma s127 : SubRefuteFrom 45097331328 (inpA 3711) 6 := transportAFast (M' := 108186) (A' := (inpA 3711)) [(15,13),(15,4),(16,35),(15,3),(13,1),(1,10),(10,33),(4,31),(3,17),(1,11)] (boolAndR (boolAnd40 mBatch11)) s126
lemma s128 : SubRefuteFrom 37581109440 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(13,16),(13,15),(16,35),(15,31),(13,10),(7,9),(10,30),(9,17),(7,4),(1,3),(4,12),(3,11),(1,6)] (boolAndL (boolAnd41 mBatch11)) s2
lemma s129 : SubRefuteFrom 11811205824 INP_ALL 5 := transportAFast (M' := 45771) (A' := INP_ALL) [(3,33),(1,31),(0,30)] (boolAndR (boolAnd41 mBatch11)) s6
lemma s130 : SubRefuteFrom 46171077312 (inpA 3679) 8 := prove_submatA c130 (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch11)) s127) (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s128)) (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s129)) ball_nil))) o130
lemma s131 : SubRefuteFrom 64340868800 (inpA 3679) 10 := prove_submatA c131 (bc s130 ball_nil) o131
lemma s132 : SubRefuteFrom 38177484800 (inpA 3679) 8 := transportAFast (M' := 46171077312) (A' := (inpA 3679)) [(29,7),(29,12),(12,30),(12,6),(6,15),(7,33),(6,9),(15,25),(13,35),(12,11),(11,24),(9,23),(7,19),(6,18)] (boolAndR (boolAnd42 mBatch11)) s130
lemma s133 : SubRefuteFrom 46903767040 (inpA 3679) 9 := prove_submatA c133 (bc s132 ball_nil) o133
lemma s134 : SubRefuteFrom 37590284480 (inpA 3679) 8 := transportAFast (M' := 46171077312) (A' := (inpA 3679)) [(23,15),(15,33),(15,19),(13,35),(11,12),(9,18),(7,30)] (boolAndL (boolAnd43 mBatch11)) s130
lemma s135 : SubRefuteFrom 54774414528 (inpA 3679) 9 := prove_submatA c135 (bc s134 ball_nil) o135
lemma s136 : SubRefuteFrom 2663040 INP_ALL 3 := transportAFast (M' := 715) (A' := INP_ALL) [(0,7),(0,1),(7,3),(6,21),(3,19),(1,15),(0,13)] (boolAndR (boolAnd43 mBatch11)) s46
lemma s137 : SubRefuteFrom 6923904 (inpA 3711) 5 := prove_submatA c137 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s136)) ball_nil) o137
lemma s138 : SubRefuteFrom 27924104832 (inpA 3711) 5 := transportAFast (M' := 6923904) (A' := (inpA 3711)) [(16,34),(15,33),(13,31)] (boolAndL (boolAnd40 mBatch12)) s137
lemma s139 : SubRefuteFrom 45801802368 (inpA 3711) 5 := transportAFast (M' := 6923904) (A' := (inpA 3711)) [(16,22),(15,21),(13,19),(22,35),(21,33),(19,31),(16,29),(15,27),(13,25),(10,11)] (boolAndR (boolAnd40 mBatch12)) s137
lemma s140 : SubRefuteFrom 54539062400 (inpA 3679) 6 := prove_submatA c140 ball_nil o140
lemma s141 : SubRefuteFrom 63265312384 (inpA 3679) 9 := by
  apply prove_submatA c141 (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s117)) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch12)) s138) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch12)) s139) (bc s140 ball_nil))))
  rw [rEq141]
  exact o141
lemma s142 : SubRefuteFrom 20406076608 (inpA 3711) 5 := transportAFast (M' := 6923904) (A' := (inpA 3711)) [(16,13),(13,34),(13,9),(16,31),(15,30),(13,18),(10,22),(9,6),(7,19),(6,21)] (boolAndL (boolAnd42 mBatch12)) s137
lemma s143 : SubRefuteFrom 46903593664 INP_ALL 8 := transportAFast (M' := 732695275) (A' := INP_ALL) [(5,35),(3,33),(1,31),(0,30)] (boolAndR (boolAnd42 mBatch12)) s49
lemma s144 : SubRefuteFrom 55616683200 (inpA 3679) 8 := prove_submatA c144 (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s128)) ball_nil) o144
lemma s145 : SubRefuteFrom 64356335296 (inpA 3679) 12 := by
  apply prove_submatA c145 (bc s131 (bc s133 (bc s135 (bc s141 (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s91)) (bc (subRefuteFrom_mono (boolAndL (boolAnd42 mBatch11)) s127) (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s128)) (bc (subRefuteFrom_mono (boolAndL (boolAnd43 mBatch12)) s142) (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch12)) s138) (bc (subRefuteFrom_of_full 3679 (subRefute_of_all s143)) (bc s144 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch12)) s139) ball_nil))))))))))))
  rw [rEq145]
  exact o145
lemma s146 : SubRefuteFrom 4719762 INP_ALL 3 := transportAFast (M' := 910) (A' := INP_ALL) [(2,1),(1,22),(8,19),(2,3),(3,10),(2,4),(1,9)] (boolAndR (boolAnd43 mBatch12)) s0
lemma s147 : SubRefuteFrom 4981971 (inpA 3711) 6 := prove_submatA c147 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s146)) ball_nil) o147
lemma s148 : SubRefuteFrom 704817792 (inpA 3711) 6 := transportAFast (M' := 4981971) (A' := (inpA 3711)) [(6,7),(10,29),(7,27),(6,25),(10,4),(6,0),(4,1),(1,22),(10,17),(0,18),(7,19),(6,15),(4,13),(1,11),(0,9)] (boolAndL (boolAnd40 mBatch13)) s147
lemma s149 : SubRefuteFrom 704645802 (inpA 3711) 5 := transportAFast (M' := 6923904) (A' := (inpA 3711)) [(22,29),(21,27),(19,25),(11,5),(11,3),(11,10),(10,1),(5,16),(3,15),(1,13)] (boolAndR (boolAnd40 mBatch13)) s137
lemma s150 : SubRefuteFrom 704817834 (inpA 3695) 8 := prove_submatA c150 (bc (subRefuteFrom_mono (boolAndL (boolAnd41 mBatch13)) s148) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch13)) s149) ball_nil)) o150
lemma s151 : SubRefuteFrom 11184768 (inpA 3711) 5 := prove_submatA c151 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s136)) ball_nil) o151
lemma s152 : SubRefuteFrom 436209306 (inpA 3711) 5 := transportAFast (M' := 11184768) (A' := (inpA 3711)) [(23,28),(21,27),(19,25),(10,4),(10,3),(10,1),(10,11),(4,17),(3,15),(1,13)] (boolAndL (boolAnd42 mBatch13)) s151
lemma s153 : SubRefuteFrom 436315802 (inpA 3695) 8 := prove_submatA c153 (bc (subRefuteFrom_mono (boolAndR (boolAnd42 mBatch13)) s152) ball_nil) o153
lemma s154 : SubRefuteFrom 839065650 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(1,4),(1,9),(4,29),(3,10),(10,28),(9,25),(7,17),(3,13),(4,15),(3,5),(1,16)] (boolAndL (boolAnd43 mBatch13)) s2
lemma s155 : SubRefuteFrom 838864050 (inpA 3711) 5 := transportAFast (M' := 6923904) (A' := (inpA 3711)) [(22,29),(21,28),(19,25),(11,5),(11,4),(11,10),(10,9),(9,1),(5,16),(4,15),(1,13)] (boolAndR (boolAnd43 mBatch13)) s137
lemma s156 : SubRefuteFrom 839068850 (inpA 3695) 7 := prove_submatA c156 (bc (subRefuteFrom_of_full 3695 (subRefute_of_all s154)) (bc (subRefuteFrom_of_full 3695 (subRefute_of_all s79)) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch14)) s155) ball_nil))) o156
lemma s157 : SubRefuteFrom 6817434 (inpA 3711) 6 := transportAFast (M' := 4981971) (A' := (inpA 3711)) [(6,21),(10,22),(6,18),(7,19),(6,9),(0,3)] (boolAndR (boolAnd40 mBatch14)) s147
lemma s158 : SubRefuteFrom 15208122 (inpA 3711) 7 := prove_submatA c158 (bc s157 ball_nil) o158
lemma s159 : SubRefuteFrom 973319808 (inpA 3711) 7 := transportAFast (M' := 15208122) (A' := (inpA 3711)) [(22,23),(23,29),(22,28),(21,27),(19,25),(4,5),(10,11),(5,17),(4,16),(3,15),(1,13)] (boolAndL (boolAnd41 mBatch14)) s158
lemma s160 : SubRefuteFrom 973319866 (inpA 3695) 10 := by
  apply prove_submatA c160 (bc s150 (bc s153 (bc s156 (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch14)) s159) (bc (subRefuteFrom_mono (boolAndL (boolAnd40 mBatch14)) s155) (bc (subRefuteFrom_of_full 3695 (subRefute_of_all s154)) (bc (subRefuteFrom_mono (boolAndR (boolAnd41 mBatch13)) s149) (bc (subRefuteFrom_of_full 3695 (subRefute_of_all s79)) ball_nil))))))))
  rw [rEq160]
  exact o160
lemma s161 : SubRefuteFrom 174762 (inpA 3711) 6 := transportAFast (M' := 108186) (A' := (inpA 3711)) [(4,17),(10,11),(4,16),(4,5),(3,15),(1,13)] (boolAndL (boolAnd42 mBatch14)) s126
lemma s162 : SubRefuteFrom 208050 (inpA 3711) 5 := prove_submatA c162 ball_nil o162
lemma s163 : SubRefuteFrom 241338 (inpA 3711) 8 := prove_submatA c163 (bc s161 (bc s126 (bc s162 ball_nil))) o163
lemma s164 : SubRefuteFrom 11184810 (inpA 3711) 7 := prove_submatA c164 (bc s161 ball_nil) o164
lemma s165 : SubRefuteFrom 15445690 (inpA 3711) 9 := prove_submatA c165 (bc s163 (bc s164 (bc s157 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s71)) (bc s137 ball_nil))))) o165
lemma s166 : SubRefuteFrom 7079643 (inpA 3711) 8 := prove_submatA c166 (bc s157 (bc s147 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s47)) ball_nil))) o166
lemma s167 : SubRefuteFrom 5059795 (inpA 3711) 7 := prove_submatA c167 (bc s147 ball_nil) o167
lemma s168 : SubRefuteFrom 7190235 (inpA 3711) 9 := prove_submatA c168 (bc s166 (bc s167 (bc s126 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s16)) ball_nil)))) o168
lemma s169 : SubRefuteFrom 11451115 (inpA 3711) 9 := prove_submatA c169 (bc s164 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s11)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s13)) (bc s161 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s47)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s16)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s4)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s6)) ball_nil)))))))) o169
lemma s170 : SubRefuteFrom 13110450 INP_ALL 5 := transportAFast (M' := 108186) (A' := INP_ALL) [(4,1),(1,23),(4,22),(3,19),(1,16),(3,13),(1,11),(4,15),(3,10),(4,7),(3,5),(1,9)] (boolAndR (boolAnd42 mBatch14)) s2
lemma s171 : SubRefuteFrom 13315200 (inpA 3711) 5 := transportAFast (M' := 6923904) (A' := (inpA 3711)) [(21,23),(15,17),(9,11)] (boolAndL (boolAnd43 mBatch14)) s137
lemma s172 : SubRefuteFrom 13581555 (inpA 3711) 9 := prove_submatA c172 (bc s167 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s11)) (bc s147 (bc s162 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s71)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s48)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s170)) (bc s171 ball_nil)))))))) o172
lemma s173 : SubRefuteFrom 3315 (inpA 3711) 5 := prove_submatA c173 ball_nil o173
lemma s174 : SubRefuteFrom 2795 (inpA 3711) 5 := prove_submatA c174 ball_nil o174
lemma s175 : SubRefuteFrom 15711995 (inpA 3711) 11 := by
  apply prove_submatA c175 (bc s165 (bc s168 (bc s169 (bc s172 (bc s166 (bc s163 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s71)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s16)) (bc s126 (bc s157 (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s4)) (bc (subRefuteFrom_of_full 3711 (subRefute_of_all s48)) (bc s173 (bc s174 ball_nil))))))))))))))
  rw [rEq175]
  exact o175
lemma tM2015 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM2015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2015 (subRefute_of_all s51)) ball_nil)
lemma tM2031 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM2031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2031 (subRefute_of_all s52)) ball_nil)
lemma tM2039 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM2039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2039 (subRefute_of_all s52)) ball_nil)
lemma tM2043 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM2043) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2043 (subRefute_of_all s51)) ball_nil)
lemma tM2045 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM2045) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2045 (subRefute_of_all s51)) ball_nil)
lemma tM2046 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := projectionRoot (D := 732871403) (k := 10) (lanes := LM2046) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2046 (subRefute_of_all s50)) ball_nil)
lemma tM2047 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := projectionRoot (D := 766958445) (k := 10) (lanes := LM2047) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s53)) ball_nil)
lemma tM3039 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := projectionRoot (D := 64356335355) (k := 12) (lanes := LM3039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3039 (subRefute_of_all s123)) ball_nil)
lemma tM3055 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := projectionRoot (D := 1039654781) (k := 11) (lanes := LM3055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3055 (subRefute_of_all s124)) ball_nil)
lemma tM3063 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := projectionRoot (D := 1039654781) (k := 11) (lanes := LM3063) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3063 (subRefute_of_all s124)) ball_nil)
lemma tM3067 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := projectionRoot (D := 1039654781) (k := 11) (lanes := LM3067) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3067 (subRefute_of_all s124)) ball_nil)
lemma tM3069 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := projectionRoot (D := 1039654781) (k := 11) (lanes := LM3069) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3069 (subRefute_of_all s124)) ball_nil)
lemma tM3070 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := projectionRoot (D := 1005567739) (k := 11) (lanes := LM3070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3070 (subRefute_of_all s89)) ball_nil)
lemma tM3071 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := projectionRoot (D := 1005567739) (k := 11) (lanes := LM3071) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s89)) ball_nil)
lemma tM3551 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3551) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3551 (subRefute_of_all s51)) ball_nil)
lemma tM3567 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := projectionRoot (D := 732871403) (k := 10) (lanes := LM3567) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3567 (subRefute_of_all s50)) ball_nil)
lemma tM3575 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM3575) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3575 (subRefute_of_all s52)) ball_nil)
lemma tM3579 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := projectionRoot (D := 766958445) (k := 10) (lanes := LM3579) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3579 (subRefute_of_all s53)) ball_nil)
lemma tM3581 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3581) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3581 (subRefute_of_all s51)) ball_nil)
lemma tM3582 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := projectionRoot (D := 732871403) (k := 10) (lanes := LM3582) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3582 (subRefute_of_all s50)) ball_nil)
lemma tM3583 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := projectionRoot (D := 766958445) (k := 10) (lanes := LM3583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3583 (subRefute_of_all s53)) ball_nil)
lemma tM3679 : RootFree 68719476735 (inpA 3679) 13 (inpA 3679) := projectionRoot (D := 64356335296) (k := 12) (lanes := LM3679) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s145 ball_nil)
lemma tM3695 : RootFree 68719476735 (inpA 3695) 13 (inpA 3695) := projectionRoot (D := 973319866) (k := 10) (lanes := LM3695) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s160 ball_nil)
lemma tM3703 : RootFree 68719476735 (inpA 3703) 13 (inpA 3703) := projectionRoot (D := 15711995) (k := 11) (lanes := LM3703) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAnd43 mBatch14)) s175) ball_nil)
lemma tM3707 : RootFree 68719476735 (inpA 3707) 13 (inpA 3707) := projectionRoot (D := 15711995) (k := 11) (lanes := LM3707) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL mBatch15) s175) ball_nil)
lemma tM3709 : RootFree 68719476735 (inpA 3709) 13 (inpA 3709) := projectionRoot (D := 15711995) (k := 11) (lanes := LM3709) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndL (boolAndR mBatch15)) s175) ball_nil)
lemma tM3710 : RootFree 68719476735 (inpA 3710) 13 (inpA 3710) := projectionRoot (D := 15711995) (k := 11) (lanes := LM3710) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_mono (boolAndR (boolAndR mBatch15)) s175) ball_nil)
lemma tM3711 : RootFree 68719476735 (inpA 3711) 13 (inpA 3711) := projectionRoot (D := 15711995) (k := 11) (lanes := LM3711) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s175 ball_nil)
lemma tM3807 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3807) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3807 (subRefute_of_all s51)) ball_nil)
lemma tM3823 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := projectionRoot (D := 766958445) (k := 10) (lanes := LM3823) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3823 (subRefute_of_all s53)) ball_nil)
lemma tM3831 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3831 (subRefute_of_all s51)) ball_nil)
lemma tM3835 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3835) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3835 (subRefute_of_all s51)) ball_nil)
lemma tM3837 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3837) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3837 (subRefute_of_all s51)) ball_nil)
lemma tM3838 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := projectionRoot (D := 766958445) (k := 10) (lanes := LM3838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3838 (subRefute_of_all s53)) ball_nil)
lemma tM3839 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := projectionRoot (D := 766958445) (k := 10) (lanes := LM3839) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3839 (subRefute_of_all s53)) ball_nil)
lemma tM3935 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM3935) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3935 (subRefute_of_all s52)) ball_nil)
lemma tM3951 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := projectionRoot (D := 732871403) (k := 10) (lanes := LM3951) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3951 (subRefute_of_all s50)) ball_nil)
lemma tM3959 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM3959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3959 (subRefute_of_all s52)) ball_nil)
lemma tM3963 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := projectionRoot (D := 732871403) (k := 10) (lanes := LM3963) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3963 (subRefute_of_all s50)) ball_nil)
lemma tM3965 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM3965) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3965 (subRefute_of_all s52)) ball_nil)
lemma tM3966 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := projectionRoot (D := 732871403) (k := 10) (lanes := LM3966) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3966 (subRefute_of_all s50)) ball_nil)
lemma tM3967 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := projectionRoot (D := 732871403) (k := 10) (lanes := LM3967) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s50)) ball_nil)
lemma tM3999 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM3999) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 3999 (subRefute_of_all s51)) ball_nil)
lemma tM4015 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM4015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4015 (subRefute_of_all s52)) ball_nil)
lemma tM4023 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := projectionRoot (D := 766958445) (k := 10) (lanes := LM4023) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4023 (subRefute_of_all s53)) ball_nil)
lemma tM4027 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := projectionRoot (D := 766958445) (k := 10) (lanes := LM4027) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4027 (subRefute_of_all s53)) ball_nil)
lemma tM4029 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM4029) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4029 (subRefute_of_all s51)) ball_nil)
lemma tM4030 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := projectionRoot (D := 766958445) (k := 10) (lanes := LM4030) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4030 (subRefute_of_all s53)) ball_nil)
lemma tM4031 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := projectionRoot (D := 732871403) (k := 10) (lanes := LM4031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4031 (subRefute_of_all s50)) ball_nil)
lemma tM4063 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM4063) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4063 (subRefute_of_all s51)) ball_nil)
lemma tM4079 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM4079) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4079 (subRefute_of_all s52)) ball_nil)
lemma tM4087 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := projectionRoot (D := 46903769792) (k := 10) (lanes := LM4087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4087 (subRefute_of_all s52)) ball_nil)
lemma tM4091 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM4091) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s51)) ball_nil)
lemma tM4093 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := projectionRoot (D := 49085340480) (k := 10) (lanes := LM4093) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4093 (subRefute_of_all s51)) ball_nil)
lemma tM4094 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := projectionRoot (D := 766958445) (k := 10) (lanes := LM4094) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc (subRefuteFrom_of_full 4094 (subRefute_of_all s53)) ball_nil)
lemma tM4095 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := projectionRoot (D := 732871403) (k := 10) (lanes := LM4095) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc s50 ball_nil)
abbrev allMasks : List ℕ := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3679,3695,3703,3707,3709,3710,3711,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev allRootW : List W := mkInpwA 68719476735 10195993049 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 10195993049 0 zs (inpA m).toFinset := by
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
  have chk : checkNodeS 68719476735 10195993049 58523483686 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute : SubRefute 68719476735 13 := fullRefute (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2015 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2031 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2039 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2043 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2045 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2046 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM2047 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3039 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3055 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3063 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3067 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3069 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3070 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3071 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3551 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3567 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3575 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3579 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3581 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3582 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3583 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3679 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3695 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3703 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3707 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3709 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3710 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3711 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3807 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3823 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3831 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3835 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3837 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3838 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3839 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3935 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3951 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3959 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3963 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3965 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3966 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3967 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM3999 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4015 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4023 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4027 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4029 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4030 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4031 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4063 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4079 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4087 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4091 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4093 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4094 (bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tM4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (10195993049 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (10195993049 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125384__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 11]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [18, 21]⟩, ⟨.not, [19]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125384__k14_aux

open PEqualNP.Outside.V_meta_125384__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125384__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10195993049 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
