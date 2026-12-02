import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124693__k14_aux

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

abbrev W := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev W.tt (w : W) : ℕ := w.1
abbrev W.lo (w : W) : ℕ := w.2.1
abbrev W.hi (w : W) : ℕ := w.2.2.1
abbrev W.s0 (w : W) : ℕ := w.2.2.2.1
abbrev W.s1 (w : W) : ℕ := w.2.2.2.2.1
abbrev W.a (w : W) : ℕ := w.2.2.2.2.2.1
abbrev W.b (w : W) : ℕ := w.2.2.2.2.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2.2.2.2.2

abbrev St := ℕ × ℕ × List W
abbrev St.ls (w : St) : ℕ := w.1
abbrev St.pz (w : St) : ℕ := w.2.1
abbrev St.ws (w : St) : List W := w.2.2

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
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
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

def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧
  (w.lo = loOf pairs w.tt) ∧
  (w.hi = hiOf pairs w.tt) ∧
  (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  (bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)) ∧
  (bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)) ∧
  (w.c = w.a ||| w.b)
lemma WWF.sub {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
lemma WWF.hlo {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
lemma WWF.hhi {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
lemma WWF.hs1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
lemma WWF.hs0 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
lemma WWF.ha {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
lemma WWF.hb {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
lemma WWF.hc {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2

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
  · change (M ^^^ a.tt) &&& M = M ^^^ a.tt
    apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · change a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) ^^^ ((2 ^ pairs.length - 1) ^^^ a.hi)
    rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · change a.hi &&& a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) &&& a.s1
    rw [ha.hs1, ha.hlo, ha.hhi]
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
    exact ⟨Nat.pow_pos (by decide : 0 < 64), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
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
def TARGET_FULL : ℕ := 2016188240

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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (2016188240 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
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
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))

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
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)


end CircP

def countedFlat (M D : Nat) (req : List Nat) : Finset Nat :=
  (req.map (· &&& M)).toFinset.filter (fun w => isFlatOn D w = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem restrictRoot {M D k q : Nat} {A req : List Nat}
    (hdom : D &&& M = D) (h0 : TARGET_FULL &&& D ≠ 0) (h1 : TARGET_FULL &&& D ≠ D)
    (hn : k ≤ q + (countedFlat M D req).card)
    (hd : SubRefuteFrom D A q) : RootFree M A k req := by
  intro zs S hlen hS hreq hp
  have ht : (TARGET_FULL &&& M) &&& D = TARGET_FULL &&& D := by
    rw [Nat.and_assoc, Nat.and_comm M D, hdom]
  have ht0 : (TARGET_FULL &&& M) &&& D ≠ 0 := by simpa only [ht] using h0
  have ht1 : (TARGET_FULL &&& M) &&& D ≠ D := by simpa only [ht] using h1
  have hav : ∀ w ∈ S, inAvailM D (avMA D A) (w &&& D) := by
    intro w hw
    obtain ⟨hm, _, _⟩ := Finset.mem_filter.mp (hS hw)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    rw [Nat.and_assoc, Nat.and_comm M D, hdom]
    by_cases hzero : a &&& D = 0
    · exact Or.inl hzero
    by_cases hone : a &&& D = D
    · exact Or.inr (Or.inl hone)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), hzero, hone⟩))
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submat hdom ht0 ht1 zs S (avMA D A) (livePor_to_trace hp) hav
  have hs : countedFlat M D req ⊆ S.filter (fun w => isFlatOn D w = true) := by
    intro w hw
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_filter.mpr ⟨hreq a ha, hf⟩
  have hcard := Finset.card_le_card hs
  rw [ht] at hb
  exact hd (build_mono hb (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem restrictSub {M D k : Nat} {A : List Nat}
    (hdom : D &&& M = D) (h0 : TARGET_FULL &&& D ≠ 0) (h1 : TARGET_FULL &&& D ≠ D)
    (hd : SubRefuteFrom D A k) : SubRefuteFrom M A k :=
  subRefuteFrom_of_rootFree (restrictRoot hdom h0 h1 (by simp [countedFlat]) hd)

structure SearchData where
  dom : ℕ
  target : ℕ
  other : ℕ
  pairs : ℕ
  guard : ℕ
  start : ℕ
  budget : ℕ
  lanes : List (ℕ × ℕ)
  inputs : List ℕ

def searchDataSound (d : SearchData) : Bool :=
  checkNodeS d.dom d.target d.other d.pairs d.guard d.start d.budget d.lanes

def checkSearch (d : SearchData) (root : Bool) : Bool :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  let roots := if root then input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)
    else input.sublists.filter good
  let starts := roots.map (fun l => (⟨0, d.start - sumC l, l⟩ : St))
  starts.all (fun (s : St) => !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compactSub {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d false) = true) :
    SubRefuteFrom d.dom d.inputs d.budget := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_submatAS h.1 hs h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compactRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d true) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_rootFreeS h.1 hs h.2

def searchStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  (input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))

def searchKids (d : SearchData) : List St :=
  (searchStarts d).flatMap (kidsL d.dom d.pairs d.guard 12)

def searchLeaf (d : SearchData) (s : St) : Bool :=
  !noptF d.dom d.target d.other d.pairs d.guard 12 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stagedRoot {d : SearchData} (hd : d.budget = 13)
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true)
    (ng : (searchStarts d).all (fun (s : St) => !isGoalW d.target s.ws) = true)
    (children : (searchKids d).all (searchLeaf d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws) = true
  rw [hd]
  exact expand_refute d.dom d.target d.other d.pairs d.guard 10 (searchStarts d) ng children

def singleStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  if okRoot d.pairs d.guard d.start d.budget input then
    [⟨0, d.start - sumC input, input⟩]
  else []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem starts_single_subset (d : SearchData) : searchStarts d ⊆ singleStarts d := by
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  intro s hs
  change s ∈ ((input.sublists.filter (fun l => reqIn d.dom d.inputs l &&
    okRoot d.pairs d.guard d.start d.budget l)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))) at hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl, hgood⟩ := List.mem_filter.mp hl
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true_iff.mp hgood
  have sub : l.Sublist input := List.mem_sublists.mp hl
  have hn : (input.map W.tt).Nodup := by
    dsimp only [input]
    rw [mkInpwA_tt]
    exact dedupNat_nodup _ _ List.nodup_nil
  have covered : input.map W.tt ⊆ l.map W.tt := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
  have same : l = input := sub.eq_of_length_le (by
    simpa only [List.length_map] using hn.length_le_of_subset covered)
  subst l
  change _ ∈ (if okRoot d.pairs d.guard d.start d.budget input then [_] else [])
  simp [hok] <;> exact ⟨rfl, rfl⟩

def singleCheck (d : SearchData) : Bool :=
  (singleStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)

def singleKids (d : SearchData) : List St :=
  (singleStarts d).flatMap (kidsL d.dom d.pairs d.guard 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true) (h : singleCheck d = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all _ = true
  exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mp h s (starts_single_subset d hs))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleCompact {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && singleCheck d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs :=
  singleRoot hs (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleStaged {d : SearchData} (hd : d.budget = 13)
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true)
    (ng : (singleStarts d).all (fun (s : St) => !isGoalW d.target s.ws) = true)
    (children : (singleKids d).all (searchLeaf d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply singleRoot hs hc
  unfold singleCheck
  rw [hd]
  exact expand_refute d.dom d.target d.other d.pairs d.guard 10 (singleStarts d) ng children


def plainStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  (input.sublists.filter (okRoot d.pairs d.guard d.start d.budget)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plainSub {d : SearchData}
    (hs : ∀ p ∈ d.lanes, SubRefuteFrom p.1 d.inputs (p.2 - 1))
    (hc : searchDataSound d = true)
    (check : (plainStarts d).all (fun s => !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws) = true) :
    SubRefuteFrom d.dom d.inputs d.budget := prove_submatAS hc hs check
abbrev c689 : SearchData := ⟨604179764,536872208,67307556,16777215,0,0,6,[],inpA 2043⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1453 : SubRefuteFrom 604179764 (inpA 2043) 6 := compactSub (d := c689) ball_nil (by decide +kernel)
abbrev c690 : SearchData := ⟨620759296,536871168,83888128,63,0,0,4,[],inpA 2031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1454 : SubRefuteFrom 620759296 (inpA 2031) 4 := compactSub (d := c690) ball_nil (by decide +kernel)
abbrev c701 : SearchData := ⟨0x865000000,1610612736,0x805000000,63,0,0,4,[],inpA 2031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1465 : SubRefuteFrom 36054237184 (inpA 2031) 4 := compactSub (d := c701) ball_nil (by decide +kernel)
abbrev c712 : SearchData := ⟨603982080,536871168,67110912,15,0,0,3,[],inpA 3823⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1476 : SubRefuteFrom 603982080 (inpA 3823) 3 := compactSub (d := c712) ball_nil (by decide +kernel)
abbrev c723 : SearchData := ⟨0x9e70009c0,1610613056,0x987000880,4294967295,0,0,6,[],inpA 3807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1487 : SubRefuteFrom 42530245056 (inpA 3807) 6 := compactSub (d := c723) ball_nil (by decide +kernel)
abbrev c730 : SearchData := ⟨0x440000451,1073742928,0x400000001,255,0,0,4,[],inpA 3039⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1494 : SubRefuteFrom 18253612113 (inpA 3039) 4 := compactSub (d := c730) ball_nil (by decide +kernel)
abbrev c731 : SearchData := ⟨0xc61000c40,1610613824,0xc01000800,65535,0,0,5,[],inpA 3039⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1495 : SubRefuteFrom 53167000640 (inpA 3039) 5 := compactSub (d := c731) ball_nil (by decide +kernel)
abbrev c732 : SearchData := ⟨0x450000011,1342177296,0x400000001,63,0,0,4,[],inpA 3039⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1496 : SubRefuteFrom 18522046481 (inpA 3039) 4 := compactSub (d := c732) ball_nil (by decide +kernel)
abbrev c733 : SearchData := ⟨4718610,524304,4194306,15,0,0,3,[],inpA 3063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1497 : SubRefuteFrom 4718610 (inpA 3063) 3 := compactSub (d := c733) ball_nil (by decide +kernel)
abbrev c734 : SearchData := ⟨408944664,404750352,4194312,255,0,0,4,[],inpA 3063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1498 : SubRefuteFrom 408944664 (inpA 3063) 4 := compactSub (d := c734) ball_nil (by decide +kernel)
abbrev c691 : SearchData := ⟨323748032,269221952,54526080,65535,0,0,6,[],inpA 3069⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1455 : SubRefuteFrom 323748032 (inpA 3069) 6 := compactSub (d := c691) ball_nil (by decide +kernel)
abbrev c692 : SearchData := ⟨13110400,525312,12585088,255,0,0,4,[],inpA 3069⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1456 : SubRefuteFrom 13110400 (inpA 3069) 4 := compactSub (d := c692) ball_nil (by decide +kernel)
abbrev c693 : SearchData := ⟨9814671360,1207959552,8606711808,15,0,0,3,[],inpA 3551⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1457 : SubRefuteFrom 9814671360 (inpA 3551) 3 := compactSub (d := c693) ball_nil (by decide +kernel)
abbrev c694 : SearchData := ⟨715653120,673710080,41943040,255,0,0,4,[],inpA 3567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1458 : SubRefuteFrom 715653120 (inpA 3567) 4 := compactSub (d := c694) ball_nil (by decide +kernel)
abbrev c695 : SearchData := ⟨738200320,671089408,67110912,255,0,0,4,[],inpA 3567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1459 : SubRefuteFrom 738200320 (inpA 3567) 4 := compactSub (d := c695) ball_nil (by decide +kernel)
abbrev c696 : SearchData := ⟨715653120,673710080,41943040,255,0,0,4,[],inpA 3575⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1460 : SubRefuteFrom 715653120 (inpA 3575) 4 := compactSub (d := c696) ball_nil (by decide +kernel)
abbrev c697 : SearchData := ⟨6817408,2622976,4194432,255,0,0,4,[],inpA 3575⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1461 : SubRefuteFrom 6817408 (inpA 3575) 4 := compactSub (d := c697) ball_nil (by decide +kernel)
abbrev c698 : SearchData := ⟨229432,32784,196648,255,0,0,4,[],inpA 3579⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1462 : SubRefuteFrom 229432 (inpA 3579) 4 := compactSub (d := c698) ball_nil (by decide +kernel)
abbrev c699 : SearchData := ⟨688033800,671125504,16908296,4095,0,0,5,[],inpA 3579⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1463 : SubRefuteFrom 688033800 (inpA 3579) 5 := compactSub (d := c699) ball_nil (by decide +kernel)
abbrev c700 : SearchData := ⟨486658072,402690064,83968008,33554431,0,0,7,[],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1464 : SubRefuteFrom 486658072 (inpA 3835) 7 := compactSub (d := c700) ball_nil (by decide +kernel)
abbrev c702 : SearchData := ⟨889412928,805311808,84101120,0xfffffffff,0,0,6,[],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1466 : SubRefuteFrom 889412928 (inpA 3835) 6 := compactSub (d := c702) ball_nil (by decide +kernel)
abbrev c703 : SearchData := ⟨889409585,805310480,84099105,268435455,0,0,6,[],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1467 : SubRefuteFrom 889409585 (inpA 3835) 6 := compactSub (d := c703) ball_nil (by decide +kernel)
abbrev c704 : SearchData := ⟨469878528,402687744,67190784,262143,0,0,4,[],inpA 3837⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1468 : SubRefuteFrom 469878528 (inpA 3837) 4 := compactSub (d := c704) ball_nil (by decide +kernel)
abbrev c705 : SearchData := ⟨201327372,134218496,67108876,511,0,0,3,[],inpA 3837⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1469 : SubRefuteFrom 201327372 (inpA 3837) 3 := compactSub (d := c705) ball_nil (by decide +kernel)
abbrev c706 : SearchData := ⟨851971072,805831680,46139392,65535,0,0,6,[],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1470 : SubRefuteFrom 851971072 (inpA 3967) 6 := compactSub (d := c706) ball_nil (by decide +kernel)
abbrev c707 : SearchData := ⟨13110400,525312,12585088,255,0,0,4,[],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1471 : SubRefuteFrom 13110400 (inpA 3967) 4 := compactSub (d := c707) ball_nil (by decide +kernel)
abbrev c708 : SearchData := ⟨9961856,524544,9437312,63,0,0,4,[],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1472 : SubRefuteFrom 9961856 (inpA 3967) 4 := compactSub (d := c708) ball_nil (by decide +kernel)
abbrev c709 : SearchData := ⟨341312896,268961024,72351872,65535,0,0,6,[],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1473 : SubRefuteFrom 341312896 (inpA 3967) 6 := compactSub (d := c709) ball_nil (by decide +kernel)
abbrev c710 : SearchData := ⟨580386816,537395200,42991616,63,0,0,4,[],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1474 : SubRefuteFrom 580386816 (inpA 3967) 4 := compactSub (d := c710) ball_nil (by decide +kernel)
abbrev c711 : SearchData := ⟨9814672064,1207960128,8606711936,4095,0,0,4,[],inpA 4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1475 : SubRefuteFrom 9814672064 (inpA 4093) 4 := compactSub (d := c711) ball_nil (by decide +kernel)
abbrev c713 : SearchData := ⟨0x61c00031c,402653968,0x60400000c,33554431,0,0,5,[],inpA 4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1477 : SubRefuteFrom 26239566620 (inpA 4093) 5 := compactSub (d := c713) ball_nil (by decide +kernel)
abbrev c714 : SearchData := ⟨0x71401c300,268468992,0x704014000,16777215,0,0,5,[],inpA 4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1478 : SubRefuteFrom 30400430848 (inpA 4093) 5 := compactSub (d := c714) ball_nil (by decide +kernel)
abbrev c715 : SearchData := ⟨872631552,805307648,67323904,1048575,0,0,4,[],inpA 4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1479 : SubRefuteFrom 872631552 (inpA 4091) 4 := compactSub (d := c715) ball_nil (by decide +kernel)
abbrev c716 : SearchData := ⟨216372,1296,215076,262143,0,0,3,[],inpA 4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1480 : SubRefuteFrom 216372 (inpA 4091) 3 := compactSub (d := c716) ball_nil (by decide +kernel)
abbrev c717 : SearchData := ⟨0x34d00d000,1207996416,0x305004000,1048575,0,0,4,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1481 : SubRefuteFrom 14176800768 (inpA 3839) 4 := compactSub (d := c717) ball_nil (by decide +kernel)
abbrev c718 : SearchData := ⟨391999511,269226000,122773511,0x7fffffffffffff,0,0,6,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1482 : SubRefuteFrom 391999511 (inpA 3839) 6 := compactSub (d := c718) ball_nil (by decide +kernel)
abbrev c719 : SearchData := ⟨0x74075d01d,1076138000,0x70051400d,0xfffffffffffffff,0,0,6,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1483 : SubRefuteFrom 31146233885 (inpA 3839) 6 := compactSub (d := c719) ball_nil (by decide +kernel)
abbrev c720 : SearchData := ⟨35127680,524544,34603136,63,0,0,4,[],inpA 4087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1484 : SubRefuteFrom 35127680 (inpA 4087) 4 := compactSub (d := c720) ball_nil (by decide +kernel)
abbrev c721 : SearchData := ⟨738200364,671089408,67110956,1048575,0,0,4,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1485 : SubRefuteFrom 738200364 (inpA 4095) 4 := compactSub (d := c721) ball_nil (by decide +kernel)
abbrev c722 : SearchData := ⟨469876764,402685968,67190796,1048575,0,0,4,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1486 : SubRefuteFrom 469876764 (inpA 4095) 4 := compactSub (d := c722) ball_nil (by decide +kernel)
abbrev c724 : SearchData := ⟨233016,34320,198696,1048575,0,0,4,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1488 : SubRefuteFrom 233016 (inpA 4095) 4 := compactSub (d := c724) ball_nil (by decide +kernel)
abbrev c725 : SearchData := ⟨872631552,805307648,67323904,1048575,0,0,4,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1489 : SubRefuteFrom 872631552 (inpA 4095) 4 := compactSub (d := c725) ball_nil (by decide +kernel)
abbrev c726 : SearchData := ⟨738200380,671089424,67110956,33554431,0,0,5,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1490 : SubRefuteFrom 738200380 (inpA 4095) 5 := compactSub (d := c726) ball_nil (by decide +kernel)
abbrev c727 : SearchData := ⟨738380588,671122176,67258412,0x7ffffffff,0,0,5,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1491 : SubRefuteFrom 738380588 (inpA 4095) 5 := compactSub (d := c727) ball_nil (by decide +kernel)
abbrev c728 : SearchData := ⟨249660,34576,215084,0x7ffffffff,0,0,5,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1492 : SubRefuteFrom 249660 (inpA 4095) 5 := compactSub (d := c728) ball_nil (by decide +kernel)
abbrev c729 : SearchData := ⟨289669136,268697616,20971520,63,0,0,3,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1493 : SubRefuteFrom 289669136 (inpA 4095) 3 := compactSub (d := c729) ball_nil (by decide +kernel)
abbrev c622 : SearchData := ⟨620910912,536875328,84035584,1048575,0,0,6,[],inpA 2043⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1042 : SubRefuteFrom 620910912 (inpA 2043) 6 := compactSub (d := c622) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1450 : SubRefuteFrom 620910912 (inpA 2043) 6 := c1042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1451 : SubRefuteFrom 822284337 (inpA 2043) 6 := transportA (M' := 620910912) (A' := inpA 2043) [(0,26),(28,6),(4,8),(16,11),(29,12),(5,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1452 : SubRefuteFrom 604179764 (inpA 2043) 6 := c1453
abbrev c688 : SearchData := ⟨889412981,805311824,84101157,0x7fffffffffffffff,133152,141474,9,[(620910912,7),(822284337,7),(604179764,7)],inpA 2043⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1449 : SubRefuteFrom 889412981 (inpA 2043) 9 := compactSub (d := c688) (bc c1450 (bc c1451 (bc c1452 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1075 : SubRefuteFrom 620759296 (inpA 2031) 4 := c1454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1076 : SubRefuteFrom 36054237184 (inpA 2031) 4 := c1465
abbrev c646 : SearchData := ⟨0x965000940,1610613056,0x905000800,1048575,2080,2210,7,[(620759296,5),(36054237184,5)],inpA 2031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1074 : SubRefuteFrom 40349206848 (inpA 2031) 7 := compactSub (d := c646) (bc c1075 (bc c1076 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1070 : SubRefuteFrom 603982080 (inpA 3823) 3 := c1476
abbrev c644 : SearchData := ⟨647498112,537395456,110102656,262143,32,35,7,[(603982080,4)],inpA 3823⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1069 : SubRefuteFrom 647498112 (inpA 3823) 7 := compactSub (d := c644) (bc c1070 ball_nil) (by decide +kernel)
abbrev c618 : SearchData := ⟨0xe40000e79,1073743440,0xe00000829,0x7ffffffff,0,0,6,[],inpA 2046⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1038 : SubRefuteFrom 61203287673 (inpA 2046) 6 := compactSub (d := c618) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1197 : SubRefuteFrom 1006878780 (inpA 3838) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(28,10),(27,6),(29,9),(26,11),(16,34),(15,30),(17,33),(14,35),(2,0),(2,3),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1198 : SubRefuteFrom 738380588 (inpA 3838) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(15,10),(27,6),(15,9),(14,11),(11,34),(29,30),(17,33),(2,35),(8,4),(26,0),(14,3),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
abbrev c671 : SearchData := ⟨1006882620,939558672,67323948,0xffffffffffffffff,2080,2145,8,[(1006878780,7),(738380588,7)],inpA 3838⟩
abbrev c1515 (k : Nat) (s : St) : Bool := !noptF c671.dom c671.target c671.other c671.pairs c671.guard k s.ls s.pz s.ws
abbrev c1539 := plainStarts c671
abbrev c1209 : W := ⟨3840,4294967040,0x808080808080808,4160222976,0x8080808f7f7f708,1,0,1⟩
abbrev c1210 : W := ⟨245760,0xff00000000,0x7070707070707070,0x8f00000000,0x7070708f70707070,0,0,0⟩
abbrev c1211 : W := ⟨1006632960,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩
abbrev c1212 : W := ⟨134251016,0xffff00ff0000,0x202020202020202,0xfdfd00fd0000,0x202fdfd02fd0202,0,0,0⟩
abbrev c1213 : W := ⟨268502032,0xff0000ff0000ff,0x2020202020202020,0xdf0000df0000df,0x20df2020df2020df,64,0,64⟩
abbrev c1214 : W := ⟨537004064,0xff00000000000000,0x4c4c4c4c4c4c4c4c,0xb300000000000000,0xb34c4c4c4c4c4c4c,0,0,0⟩
abbrev c1201 : List St := [⟨0,2080,[c1209,c1210,c1211,c1212,c1213,c1214]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1202 : c1539 = c1201 := by decide +kernel
abbrev c1203 := c1201.flatMap (kidsL c671.dom c671.pairs c671.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1204 : c1201.all (fun s => !isGoalW c671.target s.ws) = true := by decide +kernel
abbrev c1206 := (c1203.take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1207 : c1206.all (c1515 7) = true := by decide +kernel
abbrev c1208 := (c1203.drop 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1200 : c1208.all (c1515 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1205 : c1203.all (c1515 7) = true := (all_first c1203 (c1515 7) 8 c1207 c1200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1199 : c1539.all (c1515 8) = true := by rw [c1202]; exact expand_refute c671.dom c671.target c671.other c671.pairs c671.guard 5 c1201 c1204 c1205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1196 : SubRefuteFrom 1006882620 (inpA 3838) 8 := plainSub (d := c671) (bc c1197 (bc c1198 ball_nil)) (by decide +kernel) c1199
abbrev c683 : SearchData := ⟨0x9a6980980,537395456,0x986900880,134217727,0,0,6,[],inpA 3807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1315 : SubRefuteFrom 41449687424 (inpA 3807) 6 := compactSub (d := c683) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1185 : SubRefuteFrom 647498150 (inpA 3966) 6 := transportA (M' := 41449687424) (A' := inpA 3807) [(11,23),(5,35),(2,31),(19,8),(7,20),(25,26),(1,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1186 : SubRefuteFrom 238551950 (inpA 3966) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(21,10),(27,6),(27,9),(25,11),(20,34),(8,30),(26,33),(2,35),(19,4),(7,0),(25,3),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1187 : SubRefuteFrom 715655850 (inpA 3966) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(21,10),(27,6),(7,11),(23,34),(29,30),(11,33),(1,35),(19,4),(25,0),(7,3),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
abbrev c667 : SearchData := ⟨783813550,673710848,110102702,0xfffffffffffffff,133152,137313,8,[(647498150,7),(238551950,7),(715655850,7)],inpA 3966⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1184 : SubRefuteFrom 783813550 (inpA 3966) 8 := compactSub (d := c667) (bc c1185 (bc c1186 (bc c1187 ball_nil))) (by decide +kernel)
abbrev c626 : SearchData := ⟨0x965000940,1610613056,0x905000800,1048575,0,0,5,[],inpA 3807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1046 : SubRefuteFrom 40349206848 (inpA 3807) 5 := compactSub (d := c626) ball_nil (by decide +kernel)
abbrev c619 : SearchData := ⟨486658077,402690064,83968013,0x7ffffffff,0,0,6,[],inpA 3838⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1039 : SubRefuteFrom 486658077 (inpA 3838) 6 := compactSub (d := c619) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1216 : SubRefuteFrom 20406075411 (inpA 3935) 5 := transportA (M' := 40349206848) (A' := inpA 3807) [(18,6),(22,11),(19,8),(0,24),(4,29),(1,26),(34,35),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1217 : SubRefuteFrom 27924104858 (inpA 3935) 6 := transportA (M' := 486658077) (A' := inpA 3838) [(22,16),(10,15),(19,12),(34,14),(21,28),(9,27),(7,24),(33,26),(19,4),(7,3),(1,0),(31,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1218 : SubRefuteFrom 28991031003 (inpA 3935) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(10,6),(7,11),(1,35),(30,4),(34,0),(33,3),(31,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
abbrev c672 : SearchData := ⟨0x6c06c06db,1076627024,0x68040008b,0xffffffffffffffff,133152,137314,8,[(20406075411,6),(27924104858,7),(28991031003,7)],inpA 3935⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1215 : SubRefuteFrom 28998108891 (inpA 3935) 8 := compactSub (d := c672) (bc c1216 (bc c1217 (bc c1218 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c751 : SubRefuteFrom 16361718720 (inpA 3807) 8 := transportA (M' := 1006882620) (A' := inpA 3838) [(6,10),(7,11),(18,28),(21,27),(19,29),(20,26),(24,16),(27,15),(25,17),(26,14),(30,4),(33,3),(31,5),(32,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c752 : SubRefuteFrom 50175937408 (inpA 3807) 8 := transportA (M' := 783813550) (A' := inpA 3966) [(21,9),(33,3),(23,11),(35,5),(31,2),(8,19),(20,7),(26,25),(32,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c753 : SubRefuteFrom 49085156160 (inpA 3807) 8 := transportA (M' := 28998108891) (A' := inpA 3935) [(18,6),(11,0),(8,30),(24,22),(27,10),(29,4),(26,34),(18,21),(21,9),(23,3),(20,33),(30,19),(33,7),(35,1),(32,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c754 : SubRefuteFrom 42530245056 (inpA 3807) 6 := c1487
abbrev c613 : SearchData := ⟨0xbefbc0bc0,1747714880,0xb87900880,0x7ffffffffffffffffffffffff,8521760,9312353,10,[(16361718720,9),(50175937408,9),(49085156160,9),(42530245056,7)],inpA 3807⟩
abbrev c1506 (k : Nat) (s : St) : Bool := !noptF c613.dom c613.target c613.other c613.pairs c613.guard k s.ls s.pz s.ws
abbrev c1530 := plainStarts c613
abbrev c782 : W := ⟨3008,8589934591,0x300600c0180300600c01803,8577345532,0x300600c01803007ff3fe7fc,0,0,0⟩
abbrev c783 : W := ⟨12320768,0x3fffffffe00000000,0xc0180300600c0180300600c,0x3f9ff3fe600000000,0xc018033f9ff3fe60300600c,262144,0,262144⟩
abbrev c784 : W := ⟨788529152,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,0,0,0⟩
abbrev c785 : W := ⟨1090781248,0x7ff00000000000ffe000007ff,0x100200400801002004008010,0x7ef00000000000fde000007ef,0x7ef02004008010fde040087ef,64,0,64⟩
abbrev c786 : W := ⟨2181562496,0x7ff00000000000,0xa1142284508a1142284508a1,0x75e00000000000,0xa114228450f5e142284508a1,4096,0,4096⟩
abbrev c787 : W := ⟨8726249984,0x1fffff800001ffc00000,0x2004008010020040080100200,0x17feff8000017fc00000,0x2004017feffa004017fd00200,262144,0,262144⟩
abbrev c788 : W := ⟨0x820800800,0xffe0000000000000000000,0x40a81502a0540a81502a0540a,0x7ea0000000000000000000,0x40a7eb02a0540a81502a0540a,1,0,1⟩
abbrev c766 : List St := [⟨0,8783904,[c782,c783,c784,c785,c786,c787,c788]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c775 : c1530 = c766 := by decide +kernel
abbrev c776 := c766.flatMap (kidsL c613.dom c613.pairs c613.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c777 : c766.all (fun s => !isGoalW c613.target s.ws) = true := by decide +kernel
abbrev c779 := (c776.take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c780 : c779.all (c1506 9) = true := by decide +kernel
abbrev c781 := ((c776.drop 5).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c756 : c781.all (c1506 9) = true := by decide +kernel
abbrev c757 := ((c776.drop 7).take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c758 : c757.all (c1506 9) = true := by decide +kernel
abbrev c759 := ((c776.drop 15).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c760 : c759.all (c1506 9) = true := by decide +kernel
abbrev c761 := ((c776.drop 16).take 1)
abbrev c789 : W := ⟨2936537216,0xfffffc007ff00000000000,0xf11e23c4788f11e23c4788f1,0xe1dc380070e00000000000,0xf1e1dc3878f0e1e23c4788f1,0,0,0⟩
abbrev c763 : List St := [⟨2936537216,8783904,[c789,c782,c783,c785,c787,c788]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c764 : c761 = c763 := by decide +kernel
abbrev c765 := c763.flatMap (kidsL c613.dom c613.pairs c613.guard 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c767 : c763.all (fun s => !isGoalW c613.target s.ws) = true := by decide +kernel
abbrev c769 := (c765.take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c770 : c769.all (c1506 8) = true := by decide +kernel
abbrev c771 := (c765.drop 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c772 : c771.all (c1506 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c768 : c765.all (c1506 8) = true := (all_first c765 (c1506 8) 8 c770 c772)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c762 : c761.all (c1506 9) = true := by rw [c764]; exact expand_refute c613.dom c613.target c613.other c613.pairs c613.guard 6 c763 c767 c768
abbrev c773 := (c776.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c774 : c773.all (c1506 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c778 : c776.all (c1506 9) = true := (all_first c776 (c1506 9) 5 c780 (all_next c776 (c1506 9) 5 2 c756 (all_next c776 (c1506 9) 7 8 c758 (all_next c776 (c1506 9) 15 1 c760 (all_next c776 (c1506 9) 16 1 c762 c774)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c755 : c1530.all (c1506 10) = true := by rw [c775]; exact expand_refute c613.dom c613.target c613.other c613.pairs c613.guard 7 c766 c777 c778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c750 : SubRefuteFrom 51266718656 (inpA 3807) 10 := plainSub (d := c613) (bc c751 (bc c752 (bc c753 (bc c754 ball_nil)))) (by decide +kernel) c755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1106 : SubRefuteFrom 18253612113 (inpA 3039) 4 := c1494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1107 : SubRefuteFrom 53167000640 (inpA 3039) 5 := c1495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1108 : SubRefuteFrom 18522046481 (inpA 3039) 4 := c1496
abbrev c660 : SearchData := ⟨0xc71000c71,1879049296,0xc01000821,0xfffffffff,133152,145571,8,[(18253612113,5),(53167000640,6),(18522046481,5)],inpA 3039⟩
abbrev c1511 (k : Nat) (s : St) : Bool := !noptF c660.dom c660.target c660.other c660.pairs c660.guard k s.ls s.pz s.ws
abbrev c1535 := plainStarts c660
abbrev c1119 : W := ⟨49,63,3272356035,60,3272356092,64,0,64⟩
abbrev c1120 : W := ⟨3136,262080,4363141380,245440,4363370180,4096,0,4096⟩
abbrev c1121 : W := ⟨822083584,1073479680,8726282760,937164800,9527132680,1,0,1⟩
abbrev c1122 : W := ⟨1090519105,0xfc0000fc0,9817068105,0xd80000d80,0xd89249d89,0,0,0⟩
abbrev c1123 : W := ⟨0x820000820,1056964608,0x9a69a69a6,419430400,0x9999a69a6,4097,0,4097⟩
abbrev c1111 : List St := [⟨0,137313,[c1119,c1120,c1121,c1122,c1123]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1112 : c1535 = c1111 := by decide +kernel
abbrev c1113 := c1111.flatMap (kidsL c660.dom c660.pairs c660.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1114 : c1111.all (fun s => !isGoalW c660.target s.ws) = true := by decide +kernel
abbrev c1116 := (c1113.take 27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1117 : c1116.all (c1511 7) = true := by decide +kernel
abbrev c1118 := (c1113.drop 27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1110 : c1118.all (c1511 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1115 : c1113.all (c1511 7) = true := (all_first c1113 (c1511 7) 27 c1117 c1110)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1109 : c1535.all (c1511 8) = true := by rw [c1112]; exact expand_refute c660.dom c660.target c660.other c660.pairs c660.guard 5 c1111 c1114 c1115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1105 : SubRefuteFrom 53435436145 (inpA 3039) 8 := plainSub (d := c660) (bc c1106 (bc c1107 (bc c1108 ball_nil))) (by decide +kernel) c1109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1072 : SubRefuteFrom 4718610 (inpA 3063) 3 := c1497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1073 : SubRefuteFrom 408944664 (inpA 3063) 4 := c1498
abbrev c645 : SearchData := ⟨443023386,405274640,37748746,1048575,2080,2211,7,[(4718610,4),(408944664,5)],inpA 3063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1071 : SubRefuteFrom 443023386 (inpA 3063) 7 := compactSub (d := c645) (bc c1072 (bc c1073 ball_nil)) (by decide +kernel)
abbrev c623 : SearchData := ⟨834931776,805569600,29362176,1048575,0,0,6,[],inpA 3069⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1043 : SubRefuteFrom 834931776 (inpA 3069) 6 := compactSub (d := c623) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1125 : SubRefuteFrom 834931776 (inpA 3069) 6 := c1043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1126 : SubRefuteFrom 323748032 (inpA 3069) 6 := c1455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1127 : SubRefuteFrom 13110400 (inpA 3069) 4 := c1456
abbrev c661 : SearchData := ⟨869010624,806093888,62916736,0xfffffffff,133152,145505,8,[(834931776,7),(323748032,7),(13110400,5)],inpA 3069⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1124 : SubRefuteFrom 869010624 (inpA 3069) 8 := compactSub (d := c661) (bc c1125 (bc c1126 (bc c1127 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1103 : SubRefuteFrom 27262976025 (inpA 3551) 6 := transportA (M' := 620910912) (A' := inpA 2043) [(0,26),(30,29),(28,6),(4,8),(34,11),(27,12),(3,14),(33,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1104 : SubRefuteFrom 9814671360 (inpA 3551) 3 := c1457
abbrev c659 : SearchData := ⟨0x659640019,1478754320,0x601400009,0xfffffffff,2080,2337,8,[(27262976025,7),(9814671360,4)],inpA 3551⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1102 : SubRefuteFrom 27269529625 (inpA 3551) 8 := compactSub (d := c659) (bc c1103 (bc c1104 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1148 : SubRefuteFrom 715653120 (inpA 3567) 4 := c1458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1149 : SubRefuteFrom 738200320 (inpA 3567) 4 := c1459
abbrev c663 : SearchData := ⟨783813504,673710848,110102656,0xfffffffff,2080,2275,8,[(715653120,5),(738200320,5)],inpA 3567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1147 : SubRefuteFrom 783813504 (inpA 3567) 8 := compactSub (d := c663) (bc c1148 (bc c1149 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1151 : SubRefuteFrom 715653120 (inpA 3575) 4 := c1460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1152 : SubRefuteFrom 6817408 (inpA 3575) 4 := c1461
abbrev c664 : SearchData := ⟨988286592,942147072,46139520,0x7ffffffff,2080,2275,8,[(715653120,5),(6817408,5)],inpA 3575⟩
abbrev c1513 (k : Nat) (s : St) : Bool := !noptF c664.dom c664.target c664.other c664.pairs c664.guard k s.ls s.pz s.ws
abbrev c1537 := plainStarts c664
abbrev c1163 : W := ⟨3712,1023,3325135971,924,3325136796,1,0,1⟩
abbrev c1164 : W := ⟨973078528,0x7fff00000,0x421084210,0x3def00000,0x3def84210,64,0,64⟩
abbrev c1165 : W := ⟨34078848,31744,0x46318c631,14336,0x46318ba31,0,0,0⟩
abbrev c1166 : W := ⟨272630784,1040188384,4433514628,905970528,5205267300,1,0,1⟩
abbrev c1167 : W := ⟨545261568,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,64,0,64⟩
abbrev c1155 : List St := [⟨0,2145,[c1163,c1164,c1165,c1166,c1167]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1156 : c1537 = c1155 := by decide +kernel
abbrev c1157 := c1155.flatMap (kidsL c664.dom c664.pairs c664.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1158 : c1155.all (fun s => !isGoalW c664.target s.ws) = true := by decide +kernel
abbrev c1160 := (c1157.take 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1161 : c1160.all (c1513 7) = true := by decide +kernel
abbrev c1162 := (c1157.drop 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1154 : c1162.all (c1513 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1159 : c1157.all (c1513 7) = true := (all_first c1157 (c1513 7) 12 c1161 c1154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1153 : c1537.all (c1513 8) = true := by rw [c1156]; exact expand_refute c664.dom c664.target c664.other c664.pairs c664.guard 5 c1155 c1158 c1159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1150 : SubRefuteFrom 988286592 (inpA 3575) 8 := plainSub (d := c664) (bc c1151 (bc c1152 ball_nil)) (by decide +kernel) c1153
abbrev c624 : SearchData := ⟨323749056,269222976,54526080,1048575,0,0,6,[],inpA 3069⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1044 : SubRefuteFrom 323749056 (inpA 3069) 6 := compactSub (d := c624) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1129 : SubRefuteFrom 229432 (inpA 3579) 4 := c1462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1130 : SubRefuteFrom 419532825 (inpA 3579) 6 := transportA (M' := 323749056) (A' := inpA 3069) [(0,25),(12,28),(28,18),(4,19),(16,22),(27,6),(3,7),(15,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1131 : SubRefuteFrom 688033800 (inpA 3579) 5 := c1463
abbrev c662 : SearchData := ⟨956534841,939560976,16973865,0xfffffffff,133152,141411,8,[(229432,5),(419532825,7),(688033800,6)],inpA 3579⟩
abbrev c1512 (k : Nat) (s : St) : Bool := !noptF c662.dom c662.target c662.other c662.pairs c662.guard k s.ls s.pz s.ws
abbrev c1536 := plainStarts c662
abbrev c1142 : W := ⟨57,63,7635497415,56,7635497464,0,0,0⟩
abbrev c1143 : W := ⟨956301312,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,1,0,1⟩
abbrev c1144 : W := ⟨16781313,4032,0x861861861,1920,0x8618617a1,1,0,1⟩
abbrev c1145 : W := ⟨268501008,1056964671,8726282760,922746935,9514811959,4096,0,4096⟩
abbrev c1146 : W := ⟨537002016,0xfc0000000,0x514514514,0xac0000000,0xad4514514,64,0,64⟩
abbrev c1134 : List St := [⟨0,137249,[c1142,c1143,c1144,c1145,c1146]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1135 : c1536 = c1134 := by decide +kernel
abbrev c1136 := c1134.flatMap (kidsL c662.dom c662.pairs c662.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1137 : c1134.all (fun s => !isGoalW c662.target s.ws) = true := by decide +kernel
abbrev c1139 := (c1136.take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1140 : c1139.all (c1512 7) = true := by decide +kernel
abbrev c1141 := (c1136.drop 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1133 : c1141.all (c1512 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1138 : c1136.all (c1512 7) = true := (all_first c1136 (c1512 7) 11 c1140 c1133)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1132 : c1536.all (c1512 8) = true := by rw [c1135]; exact expand_refute c662.dom c662.target c662.other c662.pairs c662.guard 5 c1134 c1137 c1138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1128 : SubRefuteFrom 956534841 (inpA 3579) 8 := plainSub (d := c662) (bc c1129 (bc c1130 (bc c1131 ball_nil))) (by decide +kernel) c1132
abbrev c620 : SearchData := ⟨755159085,671125504,84033581,4294967295,0,0,6,[],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1040 : SubRefuteFrom 755159085 (inpA 3835) 6 := compactSub (d := c620) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1220 : SubRefuteFrom 755159085 (inpA 3835) 6 := c1040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1221 : SubRefuteFrom 620910912 (inpA 3835) 5 := transportA (M' := 40349206848) (A' := inpA 3807) [(12,30),(17,35),(14,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1046
abbrev c673 : SearchData := ⟨755161965,671126336,84035629,0x7fffffffffffffff,2080,2209,8,[(755159085,7),(620910912,6)],inpA 3835⟩
abbrev c1516 (k : Nat) (s : St) : Bool := !noptF c673.dom c673.target c673.other c673.pairs c673.guard k s.ls s.pz s.ws
abbrev c1540 := plainStarts c673
abbrev c1232 : W := ⟨45,0,0x3c1e0f0783c1e0f,0,0x3c1e0f0783c1e0f,64,0,64⟩
abbrev c1233 : W := ⟨2880,134217727,0x402010080402010,130015215,0x402010087bfdfef,1,0,1⟩
abbrev c1234 : W := ⟨754974720,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩
abbrev c1235 : W := ⟨16781377,0xff80001ff,0x205028140a050281,0xbf000017e,0x2050281bf205037e,0,0,0⟩
abbrev c1236 : W := ⟨134251016,0x3ffff007fc0000,0x100804020100804,0x3f7fb007ec0000,0x13f7fb027ec0804,64,0,64⟩
abbrev c1237 : W := ⟨537004064,0x7fc0000000000000,0x160b0582c160b058,0x69c0000000000000,0x69cb0582c160b058,0,0,0⟩
abbrev c1224 : List St := [⟨0,2080,[c1232,c1233,c1234,c1235,c1236,c1237]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1225 : c1540 = c1224 := by decide +kernel
abbrev c1226 := c1224.flatMap (kidsL c673.dom c673.pairs c673.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1227 : c1224.all (fun s => !isGoalW c673.target s.ws) = true := by decide +kernel
abbrev c1229 := (c1226.take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1230 : c1229.all (c1516 7) = true := by decide +kernel
abbrev c1231 := (c1226.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1223 : c1231.all (c1516 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1228 : c1226.all (c1516 7) = true := (all_first c1226 (c1516 7) 13 c1230 c1223)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1222 : c1540.all (c1516 8) = true := by rw [c1225]; exact expand_refute c673.dom c673.target c673.other c673.pairs c673.guard 5 c1224 c1227 c1228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1219 : SubRefuteFrom 755161965 (inpA 3835) 8 := plainSub (d := c673) (bc c1220 (bc c1221 ball_nil)) (by decide +kernel) c1222
abbrev c611 : SearchData := ⟨0xe40e40039,1076101136,0xe00c00029,4294967295,0,0,6,[],inpA 2046⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c737 : SubRefuteFrom 61218226233 (inpA 2046) 6 := compactSub (d := c611) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1192 : SubRefuteFrom 7518028231 (inpA 3838) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(18,10),(18,6),(19,9),(20,11),(7,34),(19,30),(31,33),(1,35),(8,4),(20,0),(32,3),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1193 : SubRefuteFrom 5768598 (inpA 3838) 5 := transportA (M' := 40349206848) (A' := inpA 3807) [(10,6),(7,11),(22,24),(19,29),(20,26),(4,30),(1,35),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1194 : SubRefuteFrom 24702091287 (inpA 3838) 6 := transportA (M' := 61218226233) (A' := inpA 2046) [(19,21),(20,23),(31,33),(32,35),(1,3),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c737
abbrev c669 : SearchData := ⟨0x5c05c05d7,1074529616,0x580500087,0x7fffffffffffffff,133152,137377,8,[(7518028231,7),(5768598,6),(24702091287,7)],inpA 3838⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1191 : SubRefuteFrom 24702092759 (inpA 3838) 8 := compactSub (d := c669) (bc c1192 (bc c1193 (bc c1194 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c791 : SubRefuteFrom 755161965 (inpA 3835) 8 := c1219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c792 : SubRefuteFrom 889412981 (inpA 3835) 8 := transportA (M' := 24702092759) (A' := inpA 3838) [(24,22),(16,34),(12,4),(10,6),(28,18),(4,30),(16,0),(11,7),(29,19),(5,31),(17,1),(26,20),(14,32),(14,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c793 : SubRefuteFrom 1006882620 (inpA 3835) 8 := transportA (M' := 1006882620) (A' := inpA 3838) [(10,9),(28,27),(15,4),(16,3),(17,5),(14,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c794 : SubRefuteFrom 486658072 (inpA 3835) 7 := c1464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c795 : SubRefuteFrom 889412928 (inpA 3835) 6 := c1466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c796 : SubRefuteFrom 889409585 (inpA 3835) 6 := c1467
abbrev c614 : SearchData := ⟨1023663997,939562832,84101165,0xfffffffffffffffffffffffff,0x820820820,0x8e38a1861,10,[(755161965,9),(889412981,9),(1006882620,9),(486658072,8),(889412928,7),(889409585,7)],inpA 3835⟩
abbrev c1507 (k : Nat) (s : St) : Bool := !noptF c614.dom c614.target c614.other c614.pairs c614.guard k s.ls s.pz s.ws
abbrev c1531 := plainStarts c614
abbrev c837 : W := ⟨61,1023,0x3c0f03c0f03c0f03c0f03c0f,1008,0x3c0f03c0f03c0f03c0f03ff0,16777216,0,16777216⟩
abbrev c838 : W := ⟨3904,0x3fffffffffc00,0x401004010040100401004010,0x3effbfeffbc00,0x401004010043effbfeffbc10,1074003968,0,1074003968⟩
abbrev c839 : W := ⟨1023410176,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,0,0,0⟩
abbrev c840 : W := ⟨16781377,0xffc0000000ffc00,0x4050140501405014050140501,0xbf80000000bf800,0x4050140501bf90140501bf901,4096,0,4096⟩
abbrev c841 : W := ⟨134251016,0xfffff00000ffc0000000,0x100401004010040100401004,0xfeffb00000fec0000000,0x1004feffb01004fec0401004,1090519104,0,1090519104⟩
abbrev c842 : W := ⟨268502032,0x3ff00000003ff00000003ff,0x1004010040100401004010040,0x3bf00000003bf00000003bf,0x103bf10040103bf10040103bf,1,0,1⟩
abbrev c843 : W := ⟨537004064,0xffc0000000000000000000000,0x2609826098260982609826098,0xd9c0000000000000000000000,0xd9c9826098260982609826098,262144,0,262144⟩
abbrev c808 : List St := [⟨0,0x861820820,[c837,c838,c839,c840,c841,c842,c843]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c819 : c1531 = c808 := by decide +kernel
abbrev c830 := c808.flatMap (kidsL c614.dom c614.pairs c614.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c832 : c808.all (fun s => !isGoalW c614.target s.ws) = true := by decide +kernel
abbrev c834 := (c830.take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c835 : c834.all (c1507 9) = true := by decide +kernel
abbrev c836 := ((c830.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c798 : c836.all (c1507 9) = true := by decide +kernel
abbrev c799 := ((c830.drop 6).take 1)
abbrev c844 : W := ⟨537004093,0xffc00000000000000000003ff,0x27c9f27c9f27c9f27c9f27c9f,0xd800000000000000000000360,0xd809f27c9f27c9f27c9f27f60,0,0,0⟩
abbrev c801 : List St := [⟨537004093,0x861820820,[c844,c838,c839,c840,c841,c842]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c802 : c799 = c801 := by decide +kernel
abbrev c803 := c801.flatMap (kidsL c614.dom c614.pairs c614.guard 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c804 : c801.all (fun s => !isGoalW c614.target s.ws) = true := by decide +kernel
abbrev c806 := (c803.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c807 : c806.all (c1507 8) = true := by decide +kernel
abbrev c809 := ((c803.drop 2).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c810 : c809.all (c1507 8) = true := by decide +kernel
abbrev c811 := (c803.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c812 : c811.all (c1507 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c805 : c803.all (c1507 8) = true := (all_first c803 (c1507 8) 2 c807 (all_next c803 (c1507 8) 2 2 c810 c812))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c800 : c799.all (c1507 9) = true := by rw [c802]; exact expand_refute c614.dom c614.target c614.other c614.pairs c614.guard 6 c801 c804 c805
abbrev c813 := ((c830.drop 7).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c814 : c813.all (c1507 9) = true := by decide +kernel
abbrev c815 := ((c830.drop 9).take 1)
abbrev c845 : W := ⟨16785217,0xffffffffffffc00,0x4451144511445114451144511,0xbbaeebbaeebb800,0x4451144511bbaeebbaeebb911,0,0,0⟩
abbrev c817 : List St := [⟨16785217,0x861820820,[c845,c837,c839,c841,c842,c843]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c818 : c815 = c817 := by decide +kernel
abbrev c820 := c817.flatMap (kidsL c614.dom c614.pairs c614.guard 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c821 : c817.all (fun s => !isGoalW c614.target s.ws) = true := by decide +kernel
abbrev c823 := (c820.take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c824 : c823.all (c1507 8) = true := by decide +kernel
abbrev c825 := (c820.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c826 : c825.all (c1507 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c822 : c820.all (c1507 8) = true := (all_first c820 (c1507 8) 13 c824 c826)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c816 : c815.all (c1507 9) = true := by rw [c818]; exact expand_refute c614.dom c614.target c614.other c614.pairs c614.guard 6 c817 c821 c822
abbrev c827 := ((c830.drop 10).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c828 : c827.all (c1507 9) = true := by decide +kernel
abbrev c829 := (c830.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c831 : c829.all (c1507 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c833 : c830.all (c1507 9) = true := (all_first c830 (c1507 9) 5 c835 (all_next c830 (c1507 9) 5 1 c798 (all_next c830 (c1507 9) 6 1 c800 (all_next c830 (c1507 9) 7 2 c814 (all_next c830 (c1507 9) 9 1 c816 (all_next c830 (c1507 9) 10 3 c828 c831))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c797 : c1531.all (c1507 10) = true := by rw [c819]; exact expand_refute c614.dom c614.target c614.other c614.pairs c614.guard 7 c808 c832 c833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c790 : SubRefuteFrom 1023663997 (inpA 3835) 10 := plainSub (d := c614) (bc c791 (bc c792 (bc c793 (bc c794 (bc c795 (bc c796 ball_nil)))))) (by decide +kernel) c797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1079 : SubRefuteFrom 469878528 (inpA 3837) 4 := c1468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1080 : SubRefuteFrom 201327372 (inpA 3837) 3 := c1469
abbrev c648 : SearchData := ⟨469878556,402687760,67190796,0x7ffffffff,2080,2274,7,[(469878528,5),(201327372,4)],inpA 3837⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1078 : SubRefuteFrom 469878556 (inpA 3837) 7 := compactSub (d := c648) (bc c1079 (bc c1080 ball_nil)) (by decide +kernel)
abbrev c647 : SearchData := ⟨749734700,673186560,76548140,0x7ffffffff,0,0,7,[],inpA 3837⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1077 : SubRefuteFrom 749734700 (inpA 3837) 7 := compactSub (d := c647) ball_nil (by decide +kernel)
abbrev c621 : SearchData := ⟨0x74001d01d,1073778704,0x70001400d,4294967295,0,0,6,[],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1041 : SubRefuteFrom 31138631709 (inpA 3835) 6 := compactSub (d := c621) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1239 : SubRefuteFrom 6922266 (inpA 3963) 5 := transportA (M' := 40349206848) (A' := inpA 3807) [(21,6),(22,11),(19,8),(3,24),(4,29),(1,26),(15,30),(16,35),(13,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1240 : SubRefuteFrom 5058579 (inpA 3963) 5 := transportA (M' := 40349206848) (A' := inpA 3807) [(18,6),(22,11),(19,8),(0,24),(4,29),(1,26),(12,30),(16,35),(13,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1241 : SubRefuteFrom 28991139867 (inpA 3963) 6 := transportA (M' := 31138631709) (A' := inpA 3835) [(1,2),(31,32),(13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1041
abbrev c674 : SearchData := ⟨0x6c06db01b,1076662288,0x68041200b,0x7fffffffffffffff,133152,137378,8,[(6922266,6),(5058579,6),(28991139867,7)],inpA 3963⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1238 : SubRefuteFrom 28998217755 (inpA 3963) 8 := compactSub (d := c674) (bc c1239 (bc c1240 (bc c1241 ball_nil))) (by decide +kernel)
abbrev c670 : SearchData := ⟨0xe79039039,2013302800,0xe01030029,0x7fffffffffffffff,0,0,8,[],inpA 2046⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1195 : SubRefuteFrom 62159818809 (inpA 2046) 8 := compactSub (d := c670) ball_nil (by decide +kernel)
abbrev c641 : SearchData := ⟨486658077,402690064,83968013,0x7ffffffff,0,0,7,[],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1066 : SubRefuteFrom 486658077 (inpA 3835) 7 := compactSub (d := c641) ball_nil (by decide +kernel)
abbrev c643 : SearchData := ⟨7987230,2654224,5333006,4294967295,0,0,7,[],inpA 3966⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1068 : SubRefuteFrom 7987230 (inpA 3966) 7 := compactSub (d := c643) ball_nil (by decide +kernel)
abbrev c658 : SearchData := ⟨8128479,2885456,5243023,0xffffffffffffff,0,0,8,[],inpA 3966⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1101 : SubRefuteFrom 8128479 (inpA 3966) 8 := compactSub (d := c658) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1189 : SubRefuteFrom 61218226233 (inpA 2046) 6 := c737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1190 : SubRefuteFrom 61203287673 (inpA 2046) 6 := c1038
abbrev c668 : SearchData := ⟨0xe40e40e79,1076102736,0xe00c00829,0x7fffffffffffffff,2080,2145,8,[(61218226233,7),(61203287673,7)],inpA 2046⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1188 : SubRefuteFrom 61218229881 (inpA 2046) 8 := compactSub (d := c668) (bc c1189 (bc c1190 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1317 : SubRefuteFrom 851971072 (inpA 3967) 6 := c1470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1318 : SubRefuteFrom 13110400 (inpA 3967) 4 := c1471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1319 : SubRefuteFrom 9961856 (inpA 3967) 4 := c1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1320 : SubRefuteFrom 341312896 (inpA 3967) 6 := c1473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1321 : SubRefuteFrom 580386816 (inpA 3967) 4 := c1474
abbrev c684 : SearchData := ⟨920128896,805831936,114296960,0x7ffffffff,545392672,595998945,8,[(851971072,7),(13110400,5),(9961856,5),(341312896,7),(580386816,5)],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1316 : SubRefuteFrom 920128896 (inpA 3967) 8 := compactSub (d := c684) (bc c1317 (bc c1318 (bc c1319 (bc c1320 (bc c1321 ball_nil))))) (by decide +kernel)
abbrev c629 : SearchData := ⟨6922266,2654224,4268042,1048575,0,0,6,[],inpA 3071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1049 : SubRefuteFrom 6922266 (inpA 3071) 6 := compactSub (d := c629) ball_nil (by decide +kernel)
abbrev c630 : SearchData := ⟨425984025,405012496,20971529,1048575,0,0,6,[],inpA 3071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1050 : SubRefuteFrom 425984025 (inpA 3071) 6 := compactSub (d := c630) ball_nil (by decide +kernel)
abbrev c609 : SearchData := ⟨98328,32784,65544,15,0,0,3,[],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c735 : SubRefuteFrom 98328 (inpA 3583) 3 := compactSub (d := c609) ball_nil (by decide +kernel)
abbrev c656 : SearchData := ⟨443023386,405274640,37748746,1048575,0,0,5,[],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1095 : SubRefuteFrom 443023386 (inpA 3583) 5 := compactSub (d := c656) ball_nil (by decide +kernel)
abbrev c610 : SearchData := ⟨99864,34320,65544,255,0,0,4,[],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c736 : SubRefuteFrom 99864 (inpA 3583) 4 := compactSub (d := c610) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1298 : SubRefuteFrom 6291480 (inpA 3583) 3 := transportA (M' := 98328) (A' := inpA 3583) [(22,16),(21,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1299 : SubRefuteFrom 443023386 (inpA 3583) 5 := c1095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1300 : SubRefuteFrom 98328 (inpA 3583) 3 := c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1301 : SubRefuteFrom 402751512 (inpA 3583) 4 := transportA (M' := 99864) (A' := inpA 3583) [(28,10),(27,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
abbrev c680 : SearchData := ⟨988520506,942178320,46342186,0x7fffffffffffffff,8521760,9324708,8,[(6291480,4),(443023386,6),(98328,4),(402751512,5)],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1297 : SubRefuteFrom 988520506 (inpA 3583) 8 := compactSub (d := c680) (bc c1298 (bc c1299 (bc c1300 (bc c1301 ball_nil)))) (by decide +kernel)
abbrev c634 : SearchData := ⟨511303680,405307392,105996288,0x7ffffffff,0,0,6,[],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1057 : SubRefuteFrom 511303680 (inpA 3583) 6 := compactSub (d := c634) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1085 : SubRefuteFrom 14176748365 (inpA 4093) 6 := transportA (M' := 511303680) (A' := inpA 3583) [(33,22),(30,28),(32,16),(6,19),(24,25),(0,13),(3,20),(0,26),(2,14),(9,21),(6,27),(8,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1086 : SubRefuteFrom 9814672064 (inpA 4093) 4 := c1475
abbrev c651 : SearchData := ⟨0x3cf0003cf,1207960384,0x38700008f,0x7fffffffffffff,2080,2208,7,[(14176748365,7),(9814672064,5)],inpA 4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1084 : SubRefuteFrom 16357786575 (inpA 4093) 7 := compactSub (d := c651) (bc c1085 (bc c1086 ball_nil)) (by decide +kernel)
abbrev c642 : SearchData := ⟨5768598,525584,5243014,1048575,0,0,5,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1067 : SubRefuteFrom 5768598 (inpA 3839) 5 := compactSub (d := c642) ball_nil (by decide +kernel)
abbrev c628 : SearchData := ⟨0x6db01b000,1476431872,0x683012000,0x7ffffffff,0,0,6,[],inpA 4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1048 : SubRefuteFrom 29444124672 (inpA 4091) 6 := compactSub (d := c628) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1288 : SubRefuteFrom 323825664 (inpA 4091) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(18,10),(28,4),(24,7),(28,19),(25,1),(12,8),(16,20),(13,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1289 : SubRefuteFrom 285282304 (inpA 4091) 3 := transportA (M' := 98328) (A' := inpA 3583) [(24,16),(28,4),(12,15),(16,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1290 : SubRefuteFrom 419532800 (inpA 4091) 4 := transportA (M' := 99864) (A' := inpA 3583) [(27,10),(24,16),(28,4),(12,9),(12,15),(16,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1291 : SubRefuteFrom 29444124672 (inpA 4091) 6 := c1048
abbrev c679 : SearchData := ⟨0x6db6db000,1479315456,0x683412000,0xffffffffffffffff,8521760,8796450,8,[(323825664,6),(285282304,4),(419532800,5),(29444124672,7)],inpA 4091⟩
abbrev c1518 (k : Nat) (s : St) : Bool := !noptF c679.dom c679.target c679.other c679.pairs c679.guard k s.ls s.pz s.ws
abbrev c1542 := plainStarts c679
abbrev c1293 := (c1542.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1294 : c1293.all (c1518 8) = true := by decide +kernel
abbrev c1295 := (c1542.drop 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1296 : c1295.all (c1518 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1292 : c1542.all (c1518 8) = true := (all_first c1542 (c1518 8) 2 c1294 c1296)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1287 : SubRefuteFrom 29451202560 (inpA 4091) 8 := plainSub (d := c679) (bc c1288 (bc c1289 (bc c1290 (bc c1291 ball_nil)))) (by decide +kernel) c1292
abbrev c635 : SearchData := ⟨1006882560,939558656,67323904,0x7ffffffff,0,0,6,[],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1058 : SubRefuteFrom 1006882560 (inpA 3583) 6 := compactSub (d := c635) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1323 : SubRefuteFrom 30064887580 (inpA 4093) 6 := transportA (M' := 511303680) (A' := inpA 3583) [(32,22),(8,28),(32,16),(4,19),(3,25),(2,13),(34,20),(33,26),(32,14),(10,21),(9,27),(8,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1324 : SubRefuteFrom 469878556 (inpA 4093) 6 := transportA (M' := 1006882560) (A' := inpA 3583) [(10,28),(3,16),(16,11),(4,29),(2,17),(4,8),(3,26),(2,14),(10,9),(9,27),(8,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1325 : SubRefuteFrom 26239566620 (inpA 4093) 5 := c1477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1326 : SubRefuteFrom 30400430848 (inpA 4093) 5 := c1478
abbrev c685 : SearchData := ⟨0x71c01c71c,402687760,0x70401400c,0xffffffffffffff,8521760,9054305,8,[(30064887580,7),(469878556,7),(26239566620,6),(30400430848,6)],inpA 4093⟩
abbrev c1520 (k : Nat) (s : St) : Bool := !noptF c685.dom c685.target c685.other c685.pairs c685.guard k s.ls s.pz s.ws
abbrev c1544 := plainStarts c685
abbrev c1328 := (c1544.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1329 : c1328.all (c1520 8) = true := by decide +kernel
abbrev c1330 := ((c1544.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1331 : c1330.all (c1520 8) = true := by decide +kernel
abbrev c1332 := (c1544.drop 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1333 : c1332.all (c1520 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1327 : c1544.all (c1520 8) = true := (all_first c1544 (c1520 8) 2 c1329 (all_next c1544 (c1520 8) 2 1 c1331 c1333))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1322 : SubRefuteFrom 30534649628 (inpA 4093) 8 := plainSub (d := c685) (bc c1323 (bc c1324 (bc c1325 (bc c1326 ball_nil)))) (by decide +kernel) c1327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1303 : SubRefuteFrom 99864 (inpA 3583) 4 := c736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1304 : SubRefuteFrom 402751512 (inpA 3583) 4 := transportA (M' := 99864) (A' := inpA 3583) [(28,10),(27,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1305 : SubRefuteFrom 1006882560 (inpA 3583) 6 := c1058
abbrev c681 : SearchData := ⟨1006882620,939558672,67323948,0xffffffffffffffff,133152,137443,8,[(99864,5),(402751512,5),(1006882560,7)],inpA 3583⟩
abbrev c1519 (k : Nat) (s : St) : Bool := !noptF c681.dom c681.target c681.other c681.pairs c681.guard k s.ls s.pz s.ws
abbrev c1543 := plainStarts c681
abbrev c1307 := (c1543.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1308 : c1307.all (c1519 8) = true := by decide +kernel
abbrev c1309 := (c1543.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1310 : c1309.all (c1519 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1306 : c1543.all (c1519 8) = true := (all_first c1543 (c1519 8) 4 c1308 c1310)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1302 : SubRefuteFrom 1006882620 (inpA 3583) 8 := plainSub (d := c681) (bc c1303 (bc c1304 (bc c1305 ball_nil))) (by decide +kernel) c1306
abbrev c636 : SearchData := ⟨460173312,405573632,54599680,0x7ffffffff,0,0,6,[],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1059 : SubRefuteFrom 460173312 (inpA 3583) 6 := compactSub (d := c636) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1312 : SubRefuteFrom 766774080 (inpA 3583) 6 := transportA (M' := 460173312) (A' := inpA 3583) [(6,18),(18,12),(11,22),(29,28),(23,16),(8,19),(26,25),(20,13),(9,21),(21,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1313 : SubRefuteFrom 9817030656 (inpA 3583) 4 := transportA (M' := 99864) (A' := inpA 3583) [(18,10),(24,16),(30,4),(21,9),(27,15),(33,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1314 : SubRefuteFrom 9814671936 (inpA 3583) 4 := transportA (M' := 99864) (A' := inpA 3583) [(6,10),(24,16),(30,4),(27,15),(33,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
abbrev c682 : SearchData := ⟨0xb6db40b40,1747190592,0xb05900800,0xffffffffffffffff,133152,145633,8,[(766774080,7),(9817030656,5),(9814671936,5)],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1311 : SubRefuteFrom 49085156160 (inpA 3583) 8 := compactSub (d := c682) (bc c1312 (bc c1313 (bc c1314 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1052 : SubRefuteFrom 872631552 (inpA 4091) 4 := c1479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1053 : SubRefuteFrom 216372 (inpA 4091) 3 := c1480
abbrev c631 : SearchData := ⟨872631604,805307664,67323940,0x7ffffffff,2080,2209,6,[(872631552,5),(216372,4)],inpA 4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1051 : SubRefuteFrom 872631604 (inpA 4091) 6 := compactSub (d := c631) (bc c1052 (bc c1053 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1245 : SubRefuteFrom 872631604 (inpA 4091) 6 := c1051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1246 : SubRefuteFrom 98328 (inpA 4091) 3 := transportA (M' := 98328) (A' := inpA 3583) [(16,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
abbrev c677 : SearchData := ⟨1006882620,939558672,67323948,0xffffffffffffffff,2080,2337,8,[(872631604,7),(98328,4)],inpA 4091⟩
abbrev c1517 (k : Nat) (s : St) : Bool := !noptF c677.dom c677.target c677.other c677.pairs c677.guard k s.ls s.pz s.ws
abbrev c1541 := plainStarts c677
abbrev c1258 := (c1541.take 1)
abbrev c1274 : W := ⟨60,255,0x707070707070707,248,0x7070707070707f8,0,0,0⟩
abbrev c1275 : W := ⟨3840,4294967040,0x808080808080808,4160222976,0x8080808f7f7f708,64,0,64⟩
abbrev c1276 : W := ⟨1006632960,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,64,0,64⟩
abbrev c1277 : W := ⟨67125508,65280,0x9191919191919191,28160,0x9191919191916e91,64,0,64⟩
abbrev c1278 : W := ⟨134251016,0xffff00ff0000,0x202020202020202,0xfdfd00fd0000,0x202fdfd02fd0202,1,0,1⟩
abbrev c1279 : W := ⟨268502032,0xff0000ff0000ff,0x2020202020202020,0xdf0000df0000df,0x20df2020df2020df,0,0,0⟩
abbrev c1268 : List St := [⟨0,2144,[c1274,c1275,c1276,c1277,c1278,c1279]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1269 : c1258 = c1268 := by decide +kernel
abbrev c1270 := c1268.flatMap (kidsL c677.dom c677.pairs c677.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1271 : c1268.all (fun s => !isGoalW c677.target s.ws) = true := by decide +kernel
abbrev c1273 := (c1270.take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1248 : c1273.all (c1517 7) = true := by decide +kernel
abbrev c1249 := (c1270.drop 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1250 : c1249.all (c1517 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1272 : c1270.all (c1517 7) = true := (all_first c1270 (c1517 7) 7 c1248 c1250)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1267 : c1258.all (c1517 8) = true := by rw [c1269]; exact expand_refute c677.dom c677.target c677.other c677.pairs c677.guard 5 c1268 c1271 c1272
abbrev c1251 := ((c1541.drop 1).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1252 : c1251.all (c1517 8) = true := by decide +kernel
abbrev c1253 := ((c1541.drop 3).take 1)
abbrev c1280 : W := ⟨537004064,0xff00000000000000,0x4c4c4c4c4c4c4c4c,0xb300000000000000,0xb34c4c4c4c4c4c4c,64,0,64⟩
abbrev c1255 : List St := [⟨0,2144,[c1274,c1275,c1276,c1278,c1279,c1280]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1256 : c1253 = c1255 := by decide +kernel
abbrev c1257 := c1255.flatMap (kidsL c677.dom c677.pairs c677.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1259 : c1255.all (fun s => !isGoalW c677.target s.ws) = true := by decide +kernel
abbrev c1261 := (c1257.take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1262 : c1261.all (c1517 7) = true := by decide +kernel
abbrev c1263 := (c1257.drop 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1264 : c1263.all (c1517 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1260 : c1257.all (c1517 7) = true := (all_first c1257 (c1517 7) 11 c1262 c1264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1254 : c1253.all (c1517 8) = true := by rw [c1256]; exact expand_refute c677.dom c677.target c677.other c677.pairs c677.guard 5 c1255 c1259 c1260
abbrev c1265 := (c1541.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1266 : c1265.all (c1517 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1247 : c1541.all (c1517 8) = true := (all_first c1541 (c1517 8) 1 c1267 (all_next c1541 (c1517 8) 1 2 c1252 (all_next c1541 (c1517 8) 3 1 c1254 c1266)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1244 : SubRefuteFrom 1006882620 (inpA 4091) 8 := plainSub (d := c677) (bc c1245 (bc c1246 ball_nil)) (by decide +kernel) c1247
abbrev c625 : SearchData := ⟨647498150,537395456,110102694,134217727,0,0,6,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1045 : SubRefuteFrom 647498150 (inpA 3839) 6 := compactSub (d := c625) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c925 : SubRefuteFrom 620910912 (inpA 3839) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(6,10),(24,22),(12,4),(11,7),(29,19),(17,1),(26,20),(14,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c926 : SubRefuteFrom 374867328 (inpA 3839) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(28,4),(25,1),(26,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c927 : SubRefuteFrom 647498150 (inpA 3839) 6 := c1045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c928 : SubRefuteFrom 630458688 (inpA 3839) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(6,10),(24,22),(18,4),(11,7),(29,19),(23,1),(26,20),(20,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c929 : SubRefuteFrom 5768598 (inpA 3839) 5 := c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c930 : SubRefuteFrom 647653760 (inpA 3839) 6 := transportA (M' := 647498150) (A' := inpA 3839) [(17,5),(13,1),(14,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1045
abbrev c616 : SearchData := ⟨937393655,806098256,131295399,0xffffffffffffffffffffffffffffffffffff,0x820820820,0x8e4923924,10,[(620910912,6),(374867328,6),(647498150,7),(630458688,6),(5768598,6),(647653760,7)],inpA 3839⟩
abbrev c1509 (k : Nat) (s : St) : Bool := !noptF c616.dom c616.target c616.other c616.pairs c616.guard k s.ls s.pz s.ws
abbrev c1533 := plainStarts c616
abbrev c942 := (c1533.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c953 : c942.all (c1509 10) = true := by decide +kernel
abbrev c954 := ((c1533.drop 2).take 1)
abbrev c960 : W := ⟨55,65535,0xf000f000f000f000f000f000f000f000f,65520,0xf000f000f000f000f000f000f000ffff0,1074004033,0,1074004033⟩
abbrev c961 : W := ⟨3520,0xffffffffffff0000,0x3000300030003000300030003000300030,0xffcfffcfffcf0000,0x300030003000300030ffcfffcfffcf0030,0,0,0⟩
abbrev c962 : W := ⟨14417920,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,1,0,1⟩
abbrev c963 : W := ⟨922746880,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,16777216,0,16777216⟩
abbrev c964 : W := ⟨17043521,0xffffffff00000000ffff0000,0x200120012001200120012001200120012001,0xdffedffe00000000dffe0000,0x200120012001dffedffe20012001dffe2001,1090523200,0,1090523200⟩
abbrev c965 : W := ⟨34087042,0xffff000000000000000000000000,0x405240524052405240524052405240524052,0xbfad000000000000000000000000,0x40524052bfad405240524052405240524052,262145,0,262145⟩
abbrev c966 : W := ⟨272696336,0xffff000000000000ffff00000000ffff,0x90009000900090009000900090009000900,0xf6ff000000000000f6ff00000000f6ff,0x900f6ff090009000900f6ff09000900f6ff,1074008065,0,1074008065⟩
abbrev c967 : W := ⟨545392672,0xffff00000000000000000000000000000000,0x122812281228122812281228122812281228,0xedd700000000000000000000000000000000,0xedd712281228122812281228122812281228,16777280,0,16777280⟩
abbrev c956 : List St := [⟨0,0x821861860,[c960,c961,c962,c963,c964,c965,c966,c967]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c957 : c954 = c956 := by decide +kernel
abbrev c958 := c956.flatMap (kidsL c616.dom c616.pairs c616.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c959 : c956.all (fun s => !isGoalW c616.target s.ws) = true := by decide +kernel
abbrev c933 := (c958.take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c934 : c933.all (c1509 9) = true := by decide +kernel
abbrev c935 := (c958.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c936 : c935.all (c1509 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c932 : c958.all (c1509 9) = true := (all_first c958 (c1509 9) 13 c934 c936)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c955 : c954.all (c1509 10) = true := by rw [c957]; exact expand_refute c616.dom c616.target c616.other c616.pairs c616.guard 7 c956 c959 c932
abbrev c937 := ((c1533.drop 3).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c938 : c937.all (c1509 10) = true := by decide +kernel
abbrev c939 := ((c1533.drop 4).take 1)
abbrev c968 : W := ⟨225280,0xffff0000000000000000,0x3c003c003c003c003c003c003c003c003c0,0xfc3f0000000000000000,0x3c003c003c003c0fc3f03c003c003c003c0,17043520,0,17043520⟩
abbrev c941 : List St := [⟨0,0x860860861,[c961,c968,c962,c963,c964,c965,c966,c967]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c943 : c939 = c941 := by decide +kernel
abbrev c944 := c941.flatMap (kidsL c616.dom c616.pairs c616.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c945 : c941.all (fun s => !isGoalW c616.target s.ws) = true := by decide +kernel
abbrev c947 := (c944.take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c948 : c947.all (c1509 9) = true := by decide +kernel
abbrev c949 := (c944.drop 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c950 : c949.all (c1509 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c946 : c944.all (c1509 9) = true := (all_first c944 (c1509 9) 11 c948 c950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c940 : c939.all (c1509 10) = true := by rw [c943]; exact expand_refute c616.dom c616.target c616.other c616.pairs c616.guard 7 c941 c945 c946
abbrev c951 := (c1533.drop 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c952 : c951.all (c1509 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c931 : c1533.all (c1509 10) = true := (all_first c1533 (c1509 10) 2 c953 (all_next c1533 (c1509 10) 2 1 c955 (all_next c1533 (c1509 10) 3 1 c938 (all_next c1533 (c1509 10) 4 1 c940 c952))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c924 : SubRefuteFrom 937393655 (inpA 3839) 10 := plainSub (d := c616) (bc c925 (bc c926 (bc c927 (bc c928 (bc c929 (bc c930 ball_nil)))))) (by decide +kernel) c931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1056 : SubRefuteFrom 14176800768 (inpA 3839) 4 := c1481
abbrev c633 : SearchData := ⟨0x75d01d000,1476431872,0x705014000,0x7ffffffff,32,33,6,[(14176800768,5)],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1055 : SubRefuteFrom 31625170944 (inpA 3839) 6 := compactSub (d := c633) (bc c1056 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1090 : SubRefuteFrom 486658077 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(4,30),(27,15),(3,33),(12,28),(24,16),(0,34),(26,14),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
abbrev c653 : SearchData := ⟨494260253,405049360,89210893,0x7fffffffffffffff,32,32,7,[(486658077,7)],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1089 : SubRefuteFrom 494260253 (inpA 3839) 7 := compactSub (d := c653) (bc c1090 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c847 : SubRefuteFrom 494260253 (inpA 3839) 7 := c1089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c848 : SubRefuteFrom 31625170944 (inpA 3839) 6 := c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c849 : SubRefuteFrom 16361717760 (inpA 3839) 6 := transportA (M' := 872631604) (A' := inpA 4091) [(21,28),(33,26),(27,29),(18,10),(30,8),(24,11),(19,4),(31,2),(25,5),(20,16),(32,14),(26,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c850 : SubRefuteFrom 511180830 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(22,24),(19,12),(4,30),(21,27),(27,15),(3,33),(19,28),(25,16),(1,34),(20,26),(26,14),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c851 : SubRefuteFrom 391999511 (inpA 3839) 6 := c1482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c852 : SubRefuteFrom 31146233885 (inpA 3839) 6 := c1483
abbrev c615 : SearchData := ⟨0x7df7df01f,1479315472,0x78751600f,0xffffffffffffffffffffffffffffffffffff,0x820820820,0x8e38e38e2,10,[(494260253,8),(31625170944,7),(16361717760,7),(511180830,7),(391999511,7),(31146233885,7)],inpA 3839⟩
abbrev c1508 (k : Nat) (s : St) : Bool := !noptF c615.dom c615.target c615.other c615.pairs c615.guard k s.ls s.pz s.ws
abbrev c1532 := plainStarts c615
abbrev c864 := (c1532.take 1)
abbrev c914 : W := ⟨31,65535,0xf000f000f000f000f000f000f000f000f,65520,0xf000f000f000f000f000f000f000ffff0,4160,0,4160⟩
abbrev c915 : W := ⟨126976,0xffffffff0000,0x7000700070007000700070007000700070,0xff8fff8f0000,0x7000700070007000700070ff8fff8f0070,266240,0,266240⟩
abbrev c916 : W := ⟨8126464,0xffffffffffff000000000000,0x18001800180018001800180018001800180,0xfe7ffe7ffe7f000000000000,0x18001800180fe7ffe7ffe7f018001800180,64,0,64⟩
abbrev c917 : W := ⟨520093696,0xffffffff000000000000000000000000,0xe000e000e000e000e000e000e000e000e00,0xf1fff1ff000000000000000000000000,0xe00f1fff1ff0e000e000e000e000e000e00,1073741824,0,1073741824⟩
abbrev c918 : W := ⟨1090785281,0xffff0000000000000000ffff0000ffff0000,0x20102010201020102010201020102010201,0xfdfe0000000000000000fdfe0000fdfe0000,0xfdfe0201020102010201fdfe0201fdfe0201,262144,0,262144⟩
abbrev c919 : W := ⟨2181570562,0xffff0000000000000000,0x141214121412141214121412141214121412,0xebed0000000000000000,0x1412141214121412ebed1412141214121412,1073741889,0,1073741889⟩
abbrev c920 : W := ⟨8726282248,0xffffffff00000000ffff00000000,0x400840084008400840084008400840084008,0xbff7bff700000000bff700000000,0x40084008bff7bff740084008bff740084008,16777216,0,16777216⟩
abbrev c921 : W := ⟨0x410410010,0xffff000000000000000000000000ffff,0x814081408140814081408140814081408140,0x7ebf0000000000000000000000007ebf,0x81407ebf8140814081408140814081407ebf,4096,0,4096⟩
abbrev c886 : List St := [⟨0,0x862860821,[c914,c915,c916,c917,c918,c919,c920,c921]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c897 : c864 = c886 := by decide +kernel
abbrev c908 := c886.flatMap (kidsL c615.dom c615.pairs c615.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c911 : c886.all (fun s => !isGoalW c615.target s.ws) = true := by decide +kernel
abbrev c913 := (c908.take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c854 : c913.all (c1508 9) = true := by decide +kernel
abbrev c855 := (c908.drop 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c856 : c855.all (c1508 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c912 : c908.all (c1508 9) = true := (all_first c908 (c1508 9) 6 c854 c856)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c875 : c864.all (c1508 10) = true := by rw [c897]; exact expand_refute c615.dom c615.target c615.other c615.pairs c615.guard 7 c886 c911 c912
abbrev c857 := ((c1532.drop 1).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c858 : c857.all (c1508 10) = true := by decide +kernel
abbrev c859 := ((c1532.drop 3).take 1)
abbrev c922 : W := ⟨0x7c0000000,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,17039361,0,17039361⟩
abbrev c861 : List St := [⟨0,0x861861820,[c914,c916,c917,c922,c918,c919,c920,c921]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c862 : c859 = c861 := by decide +kernel
abbrev c863 := c861.flatMap (kidsL c615.dom c615.pairs c615.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c865 : c861.all (fun s => !isGoalW c615.target s.ws) = true := by decide +kernel
abbrev c867 := (c863.take 22)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c868 : c867.all (c1508 9) = true := by decide +kernel
abbrev c869 := (c863.drop 22)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c870 : c869.all (c1508 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c866 : c863.all (c1508 9) = true := (all_first c863 (c1508 9) 22 c868 c870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c860 : c859.all (c1508 10) = true := by rw [c862]; exact expand_refute c615.dom c615.target c615.other c615.pairs c615.guard 7 c861 c865 c866
abbrev c871 := ((c1532.drop 4).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c872 : c871.all (c1508 10) = true := by decide +kernel
abbrev c873 := (c1532.drop 5)
abbrev c876 : List St := [⟨0,0x861820820,[c914,c915,c916,c917,c922,c918,c919,c920,c921]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c877 : c873 = c876 := by decide +kernel
abbrev c878 := c876.flatMap (kidsL c615.dom c615.pairs c615.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c879 : c876.all (fun s => !isGoalW c615.target s.ws) = true := by decide +kernel
abbrev c881 := (c878.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c882 : c881.all (c1508 9) = true := by decide +kernel
abbrev c883 := ((c878.drop 1).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c884 : c883.all (c1508 9) = true := by decide +kernel
abbrev c885 := ((c878.drop 2).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c887 : c885.all (c1508 9) = true := by decide +kernel
abbrev c888 := ((c878.drop 4).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c889 : c888.all (c1508 9) = true := by decide +kernel
abbrev c890 := ((c878.drop 10).take 1)
abbrev c923 : W := ⟨1594101761,0xffffffffffff00000000ffff0000ffff0000,0xe010e010e010e010e010e010e010e010e01,0xf1fef1fef1fe00000000f1fe0000f1fe0000,0xf1fef1fef1fe0e010e01f1fe0e01f1fe0e01,0,0,0⟩
abbrev c892 : List St := [⟨1594101761,0x861820820,[c923,c914,c915,c916,c922,c919,c920,c921]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c893 : c890 = c892 := by decide +kernel
abbrev c894 := c892.flatMap (kidsL c615.dom c615.pairs c615.guard 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c895 : c892.all (fun s => !isGoalW c615.target s.ws) = true := by decide +kernel
abbrev c898 := (c894.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c899 : c898.all (c1508 8) = true := by decide +kernel
abbrev c900 := ((c894.drop 3).take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c901 : c900.all (c1508 8) = true := by decide +kernel
abbrev c902 := (c894.drop 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c903 : c902.all (c1508 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c896 : c894.all (c1508 8) = true := (all_first c894 (c1508 8) 3 c899 (all_next c894 (c1508 8) 3 7 c901 c903))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c891 : c890.all (c1508 9) = true := by rw [c893]; exact expand_refute c615.dom c615.target c615.other c615.pairs c615.guard 6 c892 c895 c896
abbrev c904 := ((c878.drop 11).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c905 : c904.all (c1508 9) = true := by decide +kernel
abbrev c906 := ((c878.drop 12).take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c907 : c906.all (c1508 9) = true := by decide +kernel
abbrev c909 := (c878.drop 20)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c910 : c909.all (c1508 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c880 : c878.all (c1508 9) = true := (all_first c878 (c1508 9) 1 c882 (all_next c878 (c1508 9) 1 1 c884 (all_next c878 (c1508 9) 2 2 c887 (all_next c878 (c1508 9) 4 6 c889 (all_next c878 (c1508 9) 10 1 c891 (all_next c878 (c1508 9) 11 1 c905 (all_next c878 (c1508 9) 12 8 c907 c910)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c874 : c873.all (c1508 10) = true := by rw [c877]; exact expand_refute c615.dom c615.target c615.other c615.pairs c615.guard 7 c876 c879 c880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c853 : c1532.all (c1508 10) = true := (all_first c1532 (c1508 10) 1 c875 (all_next c1532 (c1508 10) 1 2 c858 (all_next c1532 (c1508 10) 3 1 c860 (all_next c1532 (c1508 10) 4 1 c872 c874))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c846 : SubRefuteFrom 33814343711 (inpA 3839) 10 := plainSub (d := c615) (bc c847 (bc c848 (bc c849 (bc c850 (bc c851 (bc c852 ball_nil)))))) (by decide +kernel) c853
abbrev c676 : SearchData := ⟨255652815,137139008,118513807,0x7ffffffffffffffffffffffff,0,0,8,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1243 : SubRefuteFrom 255652815 (inpA 3839) 8 := compactSub (d := c676) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1092 : SubRefuteFrom 31632654336 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(18,12),(21,15),(22,16),(20,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
abbrev c654 : SearchData := ⟨0x75d740740,1478756160,0x705500000,0x7fffffffffffffff,32,32,7,[(31632654336,7)],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1091 : SubRefuteFrom 31632656192 (inpA 3839) 7 := compactSub (d := c654) (bc c1092 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c970 : SubRefuteFrom 255652815 (inpA 3839) 8 := c1243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c971 : SubRefuteFrom 511180830 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(22,24),(19,12),(4,30),(21,27),(27,15),(3,33),(19,28),(25,16),(1,34),(20,26),(26,14),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c972 : SubRefuteFrom 486659933 (inpA 3839) 7 := transportA (M' := 31632656192) (A' := inpA 3839) [(16,24),(12,18),(4,30),(15,27),(27,21),(3,33),(6,10),(12,28),(24,22),(0,34),(14,26),(26,20),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c973 : SubRefuteFrom 1573248 (inpA 3839) 3 := transportA (M' := 98328) (A' := inpA 3583) [(7,16),(19,4),(8,15),(20,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c974 : SubRefuteFrom 374867328 (inpA 3839) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(28,4),(25,1),(26,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c975 : SubRefuteFrom 494141469 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(22,24),(18,12),(4,30),(21,27),(27,15),(3,33),(18,28),(24,16),(0,34),(20,26),(26,14),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c976 : SubRefuteFrom 486658077 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(4,30),(27,15),(3,33),(12,28),(24,16),(0,34),(26,14),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c977 : SubRefuteFrom 5768598 (inpA 3839) 5 := c1067
abbrev c617 : SearchData := ⟨528349151,405575504,122773647,0xfffffffffffffffffffffffffffffffffffffff,0x820820820820,0x9238e49a28e1,10,[(255652815,9),(511180830,7),(486659933,8),(1573248,4),(374867328,6),(494141469,7),(486658077,7),(5768598,6)],inpA 3839⟩
abbrev c1510 (k : Nat) (s : St) : Bool := !noptF c617.dom c617.target c617.other c617.pairs c617.guard k s.ls s.pz s.ws
abbrev c1534 := plainStarts c617
abbrev c989 := (c1534.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1000 : c989.all (c1510 10) = true := by decide +kernel
abbrev c1011 := ((c1534.drop 2).take 1)
abbrev c1028 : W := ⟨31,8191,0x7803c01e00f007803c01e00f007803c01e00f,8176,0x7803c01e00f007803c01e00f007803c01fff0,17039360,0,17039360⟩
abbrev c1029 : W := ⟨1984,0x1ffffffffffffe000,0x8004002001000800400200100080040020010,0x1fefff7ffbffde000,0x800400200100080040021fefff7ffbffde010,0x1040000040,0,0x1040000040⟩
abbrev c1030 : W := ⟨8126464,0x3fffffffff80000000000000000000000,0x1800c006003001800c006003001800c00600300,0x39ffcffe7f80000000000000000000000,0x1800c039ffcffe7f8c006003001800c00600300,0x1000001000,0,0x1000001000⟩
abbrev c1031 : W := ⟨520093696,0xffffffc00000000000000000000000000000000,0xe007003801c00e007003801c00e007003801c00,0x1ff8ffc00000000000000000000000000000000,0x1ff8fff801c00e007003801c00e007003801c00,0x40000040000,0,0x40000040000⟩
abbrev c1032 : W := ⟨17043521,0xfff8003ffe0000000003ffe000,0x200900480240120090048024012009004802401,0xdff00037fc00000000037fc000,0x2009004802401dff10077fc40120090077fc401,0x40001040040,0,0x40001040040⟩
abbrev c1033 : W := ⟨34087042,0x1fff00000000000000000000000000,0x41920c906483241920c906483241920c9064832,0x17cd00000000000000000000000000,0x41920c90657cd41920c906483241920c9064832,0x1040001000,0,0x1040001000⟩
abbrev c1034 : W := ⟨136348168,0x7fffffe0000007ffc000000fff8000000000,0x4002001000800400200100080040020010008,0x7fdffee0000007fdc000000ffb8000000000,0x47fdffee0080047fdc010008ffb8020010008,0x40001040000,0,0x40001040000⟩
abbrev c1035 : W := ⟨272696336,0xfff80000000000000000001fff0000000001fff,0x1400a005002801400a005002801400a00500280,0xebf80000000000000000001d7f0000000001d7f,0xebf8a005002801400a00501d7f1400a00501d7f,262145,0,262145⟩
abbrev c1024 : List St := [⟨0,0x860861860860,[c1028,c1029,c1030,c1031,c1032,c1033,c1034,c1035]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1025 : c1011 = c1024 := by decide +kernel
abbrev c1026 := c1024.flatMap (kidsL c617.dom c617.pairs c617.guard 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1027 : c1024.all (fun s => !isGoalW c617.target s.ws) = true := by decide +kernel
abbrev c980 := (c1026.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c981 : c980.all (c1510 9) = true := by decide +kernel
abbrev c982 := ((c1026.drop 4).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c983 : c982.all (c1510 9) = true := by decide +kernel
abbrev c984 := ((c1026.drop 5).take 1)
abbrev c1036 : W := ⟨34087071,0x1fff00000000000000000000001fff,0x41fa0fd07e83f41fa0fd07e83f41fa0fd07e83f,0x17c0000000000000000000000017c0,0x41fa0fd07f7c041fa0fd07e83f41fa0fd07f7c0,0,0,0⟩
abbrev c986 : List St := [⟨34087071,0x860861860860,[c1036,c1029,c1030,c1031,c1032,c1034,c1035]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c987 : c984 = c986 := by decide +kernel
abbrev c988 := c986.flatMap (kidsL c617.dom c617.pairs c617.guard 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c990 : c986.all (fun s => !isGoalW c617.target s.ws) = true := by decide +kernel
abbrev c992 := (c988.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c993 : c992.all (c1510 8) = true := by decide +kernel
abbrev c994 := ((c988.drop 4).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c995 : c994.all (c1510 8) = true := by decide +kernel
abbrev c996 := (c988.drop 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c997 : c996.all (c1510 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c991 : c988.all (c1510 8) = true := (all_first c988 (c1510 8) 4 c993 (all_next c988 (c1510 8) 4 6 c995 c997))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c985 : c984.all (c1510 9) = true := by rw [c987]; exact expand_refute c617.dom c617.target c617.other c617.pairs c617.guard 6 c986 c990 c991
abbrev c998 := ((c1026.drop 6).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c999 : c998.all (c1510 9) = true := by decide +kernel
abbrev c1001 := ((c1026.drop 9).take 1)
abbrev c1037 : W := ⟨17045441,0xfff8003fffffffffffffffe000,0x208904482241120890448224112089044822411,0xdf700037ddbeedf76fbb7dc000,0x2089044822411df710477ddbeedf76fbb7dc411,64,0,64⟩
abbrev c1003 : List St := [⟨17045441,0x860861860860,[c1037,c1028,c1030,c1031,c1033,c1034,c1035]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1004 : c1001 = c1003 := by decide +kernel
abbrev c1005 := c1003.flatMap (kidsL c617.dom c617.pairs c617.guard 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1006 : c1003.all (fun s => !isGoalW c617.target s.ws) = true := by decide +kernel
abbrev c1008 := (c1005.take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1009 : c1008.all (c1510 8) = true := by decide +kernel
abbrev c1010 := (c1005.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1012 : c1010.all (c1510 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1007 : c1005.all (c1510 8) = true := (all_first c1005 (c1510 8) 13 c1009 c1012)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1002 : c1001.all (c1510 9) = true := by rw [c1004]; exact expand_refute c617.dom c617.target c617.other c617.pairs c617.guard 6 c1003 c1006 c1007
abbrev c1013 := ((c1026.drop 10).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1014 : c1013.all (c1510 9) = true := by decide +kernel
abbrev c1015 := ((c1026.drop 16).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1016 : c1015.all (c1510 9) = true := by decide +kernel
abbrev c1017 := ((c1026.drop 17).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1018 : c1017.all (c1510 9) = true := by decide +kernel
abbrev c1019 := (c1026.drop 19)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1020 : c1019.all (c1510 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c979 : c1026.all (c1510 9) = true := (all_first c1026 (c1510 9) 4 c981 (all_next c1026 (c1510 9) 4 1 c983 (all_next c1026 (c1510 9) 5 1 c985 (all_next c1026 (c1510 9) 6 3 c999 (all_next c1026 (c1510 9) 9 1 c1002 (all_next c1026 (c1510 9) 10 6 c1014 (all_next c1026 (c1510 9) 16 1 c1016 (all_next c1026 (c1510 9) 17 2 c1018 c1020))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1022 : c1011.all (c1510 10) = true := by rw [c1025]; exact expand_refute c617.dom c617.target c617.other c617.pairs c617.guard 7 c1024 c1027 c979
abbrev c1021 := (c1534.drop 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1023 : c1021.all (c1510 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c978 : c1534.all (c1510 10) = true := (all_first c1534 (c1510 10) 2 c1000 (all_next c1534 (c1510 10) 2 1 c1022 c1023))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c969 : SubRefuteFrom 528349151 (inpA 3839) 10 := plainSub (d := c617) (bc c970 (bc c971 (bc c972 (bc c973 (bc c974 (bc c975 (bc c976 (bc c977 ball_nil)))))))) (by decide +kernel) c978
abbrev c632 : SearchData := ⟨596379875,537657408,58722467,4294967295,0,0,6,[],inpA 4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1054 : SubRefuteFrom 596379875 (inpA 4093) 6 := compactSub (d := c632) ball_nil (by decide +kernel)
abbrev c650 : SearchData := ⟨755161965,671126336,84035629,0x7fffffffffffffff,0,0,7,[],inpA 3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1083 : SubRefuteFrom 755161965 (inpA 3839) 7 := compactSub (d := c650) ball_nil (by decide +kernel)
abbrev c639 : SearchData := ⟨460173312,405573632,54599680,0x7ffffffff,0,0,6,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1064 : SubRefuteFrom 460173312 (inpA 4095) 6 := compactSub (d := c639) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1088 : SubRefuteFrom 27924211328 (inpA 4063) 6 := transportA (M' := 872631604) (A' := inpA 4091) [(21,28),(22,26),(19,29),(9,10),(10,8),(7,11),(15,4),(33,2),(13,5),(33,16),(34,14),(31,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1051
abbrev c652 : SearchData := ⟨0x6c06db6c0,1076663872,0x680412080,0x7fffffffffffffff,32,32,7,[(27924211328,7)],inpA 4063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1087 : SubRefuteFrom 28998219456 (inpA 4063) 7 := compactSub (d := c652) (bc c1088 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c739 : SubRefuteFrom 27924104858 (inpA 4063) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(22,24),(21,12),(19,30),(10,27),(9,15),(7,33),(4,28),(3,16),(1,34),(34,26),(33,14),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c740 : SubRefuteFrom 18253611025 (inpA 4063) 3 := transportA (M' := 98328) (A' := inpA 3583) [(0,16),(30,15),(34,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c741 : SubRefuteFrom 26843648025 (inpA 4063) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(12,10),(16,22),(15,4),(0,7),(4,19),(3,1),(30,8),(34,20),(33,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c742 : SubRefuteFrom 28998219456 (inpA 4063) 7 := c1087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c743 : SubRefuteFrom 28991141595 (inpA 4063) 7 := transportA (M' := 755161965) (A' := inpA 3839) [(10,27),(9,15),(7,3),(15,6),(16,24),(15,12),(13,0),(0,11),(4,29),(3,17),(1,5),(30,8),(34,26),(33,14),(31,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c744 : SubRefuteFrom 20406075411 (inpA 4063) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(18,10),(0,7),(4,19),(30,8),(34,20),(31,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
abbrev c612 : SearchData := ⟨0x6c06db6db,1076663888,0x68041208b,0xfffffffffffffffffffffffff,0x820820820,0x8e1863962,9,[(27924104858,7),(18253611025,4),(26843648025,6),(28998219456,8),(28991141595,8),(20406075411,6)],inpA 4063⟩
abbrev c1505 (k : Nat) (s : St) : Bool := !noptF c612.dom c612.target c612.other c612.pairs c612.guard k s.ls s.pz s.ws
abbrev c1529 := plainStarts c612
abbrev c746 := (c1529.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c747 : c746.all (c1505 9) = true := by decide +kernel
abbrev c748 := (c1529.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c749 : c748.all (c1505 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c745 : c1529.all (c1505 9) = true := (all_first c1529 (c1505 9) 4 c747 c749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c738 : SubRefuteFrom 28998219483 (inpA 4063) 9 := plainSub (d := c612) (bc c739 (bc c740 (bc c741 (bc c742 (bc c743 (bc c744 ball_nil)))))) (by decide +kernel) c745
abbrev c627 : SearchData := ⟨0x6db01b000,1476431872,0x683012000,0x7ffffffff,0,0,6,[],inpA 4063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1047 : SubRefuteFrom 29444124672 (inpA 4063) 6 := compactSub (d := c627) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1282 : SubRefuteFrom 20724842496 (inpA 4063) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(18,10),(28,4),(24,7),(28,19),(25,1),(30,8),(34,20),(31,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1283 : SubRefuteFrom 28360417280 (inpA 4063) 6 := transportA (M' := 872631604) (A' := inpA 4091) [(27,28),(25,26),(28,29),(21,10),(19,8),(22,11),(15,4),(13,2),(33,5),(33,16),(31,14),(34,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1284 : SubRefuteFrom 9814671360 (inpA 4063) 3 := transportA (M' := 98328) (A' := inpA 3583) [(24,16),(27,4),(30,15),(33,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1285 : SubRefuteFrom 29444124672 (inpA 4063) 6 := c1047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1286 : SubRefuteFrom 18538823680 (inpA 4063) 3 := transportA (M' := 98328) (A' := inpA 3583) [(24,16),(28,4),(30,15),(34,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
abbrev c678 : SearchData := ⟨0x6db6db000,1479315456,0x683412000,0xffffffffffffffff,545392672,612780130,8,[(20724842496,6),(28360417280,7),(9814671360,4),(29444124672,7),(18538823680,4)],inpA 4063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1281 : SubRefuteFrom 29451202560 (inpA 4063) 8 := compactSub (d := c678) (bc c1282 (bc c1283 (bc c1284 (bc c1285 (bc c1286 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1170 : SubRefuteFrom 851971200 (inpA 4087) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(25,3),(28,21),(29,15),(7,1),(10,19),(11,13),(19,4),(23,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1171 : SubRefuteFrom 374867328 (inpA 4087) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(7,3),(10,21),(8,15),(25,1),(28,19),(26,13),(19,4),(20,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1172 : SubRefuteFrom 35127680 (inpA 4087) 4 := c1484
abbrev c666 : SearchData := ⟨920128896,805831936,114296960,0x7ffffffff,133152,145505,8,[(851971200,7),(374867328,7),(35127680,5)],inpA 4087⟩
abbrev c1514 (k : Nat) (s : St) : Bool := !noptF c666.dom c666.target c666.other c666.pairs c666.guard k s.ls s.pz s.ws
abbrev c1538 := plainStarts c666
abbrev c1176 := (c1538.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1177 : c1176.all (c1514 8) = true := by decide +kernel
abbrev c1178 := ((c1538.drop 1).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1179 : c1178.all (c1514 8) = true := by decide +kernel
abbrev c1180 := ((c1538.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1181 : c1180.all (c1514 8) = true := by decide +kernel
abbrev c1182 := ((c1538.drop 3).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1183 : c1182.all (c1514 8) = true := by decide +kernel
abbrev c1174 := (c1538.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1175 : c1174.all (c1514 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1173 : c1538.all (c1514 8) = true := (all_first c1538 (c1514 8) 1 c1177 (all_next c1538 (c1514 8) 1 1 c1179 (all_next c1538 (c1514 8) 2 1 c1181 (all_next c1538 (c1514 8) 3 1 c1183 c1175))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1169 : SubRefuteFrom 920128896 (inpA 4087) 8 := plainSub (d := c666) (bc c1170 (bc c1171 (bc c1172 ball_nil))) (by decide +kernel) c1173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1082 : SubRefuteFrom 419532825 (inpA 4091) 6 := transportA (M' := 425984025) (A' := inpA 3071) [(15,21),(3,24),(12,18),(15,28),(12,4),(16,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1050
abbrev c649 : SearchData := ⟨453095451,402690064,50405387,0x7ffffffff,32,32,7,[(419532825,7)],inpA 4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1081 : SubRefuteFrom 453095451 (inpA 4091) 7 := compactSub (d := c649) (bc c1082 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1094 : SubRefuteFrom 822284337 (inpA 4031) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(0,3),(28,21),(12,15),(17,1),(29,19),(5,13),(12,4),(24,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
abbrev c655 : SearchData := ⟨956534841,939560976,16973865,0xfffffffff,32,32,7,[(822284337,7)],inpA 4031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1093 : SubRefuteFrom 956534841 (inpA 4031) 7 := compactSub (d := c655) (bc c1094 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1335 : SubRefuteFrom 738200364 (inpA 4095) 4 := c1485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1336 : SubRefuteFrom 469876764 (inpA 4095) 4 := c1486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1337 : SubRefuteFrom 233016 (inpA 4095) 4 := c1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1338 : SubRefuteFrom 872631552 (inpA 4095) 4 := c1489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1339 : SubRefuteFrom 738200380 (inpA 4095) 5 := c1490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1340 : SubRefuteFrom 738380588 (inpA 4095) 5 := c1491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1341 : SubRefuteFrom 249660 (inpA 4095) 5 := c1492
abbrev c686 : SearchData := ⟨1006882620,939558672,67323948,0xffffffffffffffff,0x20820820820,0x228a28e38e3,8,[(738200364,5),(469876764,5),(233016,5),(872631552,5),(738200380,6),(738380588,6),(249660,6)],inpA 4095⟩
abbrev c1521 (k : Nat) (s : St) : Bool := !noptF c686.dom c686.target c686.other c686.pairs c686.guard k s.ls s.pz s.ws
abbrev c1545 := plainStarts c686
abbrev c1353 := (c1545.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1364 : c1353.all (c1521 8) = true := by decide +kernel
abbrev c1375 := ((c1545.drop 1).take 1)
abbrev c1426 : W := ⟨60,255,0x707070707070707,248,0x7070707070707f8,262144,0,262144⟩
abbrev c1427 : W := ⟨3840,4294967040,0x808080808080808,4160222976,0x8080808f7f7f708,64,0,64⟩
abbrev c1428 : W := ⟨1006632960,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0x1000001000,0,0x1000001000⟩
abbrev c1429 : W := ⟨67125508,65280,0x9191919191919191,28160,0x9191919191916e91,4096,0,4096⟩
abbrev c1430 : W := ⟨134251016,0xffff00ff0000,0x202020202020202,0xfdfd00fd0000,0x202fdfd02fd0202,262144,0,262144⟩
abbrev c1431 : W := ⟨268502032,0xff0000ff0000ff,0x2020202020202020,0xdf0000df0000df,0x20df2020df2020df,1073741825,0,1073741825⟩
abbrev c1397 : List St := [⟨0,0x218628618a2,[c1426,c1427,c1428,c1429,c1430,c1431]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1408 : c1375 = c1397 := by decide +kernel
abbrev c1419 := c1397.flatMap (kidsL c686.dom c686.pairs c686.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1425 : c1397.all (fun s => !isGoalW c686.target s.ws) = true := by decide +kernel
abbrev c1344 := (c1419.take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1345 : c1344.all (c1521 7) = true := by decide +kernel
abbrev c1346 := (c1419.drop 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1347 : c1346.all (c1521 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1343 : c1419.all (c1521 7) = true := (all_first c1419 (c1521 7) 7 c1345 c1347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1386 : c1375.all (c1521 8) = true := by rw [c1408]; exact expand_refute c686.dom c686.target c686.other c686.pairs c686.guard 5 c1397 c1425 c1343
abbrev c1348 := ((c1545.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1349 : c1348.all (c1521 8) = true := by decide +kernel
abbrev c1350 := ((c1545.drop 3).take 1)
abbrev c1432 : W := ⟨245760,0xff00000000,0x7070707070707070,0x8f00000000,0x7070708f70707070,16777217,0,16777217⟩
abbrev c1352 : List St := [⟨0,0x218618a18a1,[c1427,c1432,c1428,c1429,c1430,c1431]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1354 : c1350 = c1352 := by decide +kernel
abbrev c1355 := c1352.flatMap (kidsL c686.dom c686.pairs c686.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1356 : c1352.all (fun s => !isGoalW c686.target s.ws) = true := by decide +kernel
abbrev c1358 := (c1355.take 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1359 : c1358.all (c1521 7) = true := by decide +kernel
abbrev c1360 := (c1355.drop 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1361 : c1360.all (c1521 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1357 : c1355.all (c1521 7) = true := (all_first c1355 (c1521 7) 10 c1359 c1361)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1351 : c1350.all (c1521 8) = true := by rw [c1354]; exact expand_refute c686.dom c686.target c686.other c686.pairs c686.guard 5 c1352 c1356 c1357
abbrev c1362 := ((c1545.drop 4).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1363 : c1362.all (c1521 8) = true := by decide +kernel
abbrev c1365 := ((c1545.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1366 : c1365.all (c1521 8) = true := by decide +kernel
abbrev c1367 := ((c1545.drop 6).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1368 : c1367.all (c1521 8) = true := by decide +kernel
abbrev c1369 := ((c1545.drop 7).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1370 : c1369.all (c1521 8) = true := by decide +kernel
abbrev c1371 := ((c1545.drop 8).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1372 : c1371.all (c1521 8) = true := by decide +kernel
abbrev c1373 := ((c1545.drop 10).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1374 : c1373.all (c1521 8) = true := by decide +kernel
abbrev c1376 := ((c1545.drop 11).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1377 : c1376.all (c1521 8) = true := by decide +kernel
abbrev c1378 := ((c1545.drop 12).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1379 : c1378.all (c1521 8) = true := by decide +kernel
abbrev c1380 := ((c1545.drop 13).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1381 : c1380.all (c1521 8) = true := by decide +kernel
abbrev c1382 := ((c1545.drop 16).take 1)
abbrev c1433 : W := ⟨537004064,0xff00000000000000,0x4c4c4c4c4c4c4c4c,0xb300000000000000,0xb34c4c4c4c4c4c4c,64,0,64⟩
abbrev c1384 : List St := [⟨0,0x21862862862,[c1426,c1427,c1428,c1430,c1431,c1433]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1385 : c1382 = c1384 := by decide +kernel
abbrev c1387 := c1384.flatMap (kidsL c686.dom c686.pairs c686.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1388 : c1384.all (fun s => !isGoalW c686.target s.ws) = true := by decide +kernel
abbrev c1390 := (c1387.take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1391 : c1390.all (c1521 7) = true := by decide +kernel
abbrev c1392 := (c1387.drop 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1393 : c1392.all (c1521 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1389 : c1387.all (c1521 7) = true := (all_first c1387 (c1521 7) 11 c1391 c1393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1383 : c1382.all (c1521 8) = true := by rw [c1385]; exact expand_refute c686.dom c686.target c686.other c686.pairs c686.guard 5 c1384 c1388 c1389
abbrev c1394 := ((c1545.drop 17).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1395 : c1394.all (c1521 8) = true := by decide +kernel
abbrev c1396 := ((c1545.drop 18).take 1)
abbrev c1399 : List St := [⟨0,0x218618a2861,[c1427,c1432,c1428,c1430,c1431,c1433]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1400 : c1396 = c1399 := by decide +kernel
abbrev c1401 := c1399.flatMap (kidsL c686.dom c686.pairs c686.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1402 : c1399.all (fun s => !isGoalW c686.target s.ws) = true := by decide +kernel
abbrev c1404 := (c1401.take 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1405 : c1404.all (c1521 7) = true := by decide +kernel
abbrev c1406 := (c1401.drop 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1407 : c1406.all (c1521 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1403 : c1401.all (c1521 7) = true := (all_first c1401 (c1521 7) 12 c1405 c1407)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1398 : c1396.all (c1521 8) = true := by rw [c1400]; exact expand_refute c686.dom c686.target c686.other c686.pairs c686.guard 5 c1399 c1402 c1403
abbrev c1409 := ((c1545.drop 19).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1410 : c1409.all (c1521 8) = true := by decide +kernel
abbrev c1411 := ((c1545.drop 22).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1412 : c1411.all (c1521 8) = true := by decide +kernel
abbrev c1413 := (c1545.drop 24)
abbrev c1415 : List St := [⟨0,0x21861861861,[c1426,c1427,c1432,c1428,c1429,c1430,c1431,c1433]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c1416 : c1413 = c1415 := by decide +kernel
abbrev c1417 := c1415.flatMap (kidsL c686.dom c686.pairs c686.guard 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1418 : c1415.all (fun s => !isGoalW c686.target s.ws) = true := by decide +kernel
abbrev c1421 := (c1417.take 45)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1422 : c1421.all (c1521 7) = true := by decide +kernel
abbrev c1423 := (c1417.drop 45)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1424 : c1423.all (c1521 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1420 : c1417.all (c1521 7) = true := (all_first c1417 (c1521 7) 45 c1422 c1424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1414 : c1413.all (c1521 8) = true := by rw [c1416]; exact expand_refute c686.dom c686.target c686.other c686.pairs c686.guard 5 c1415 c1418 c1420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1342 : c1545.all (c1521 8) = true := (all_first c1545 (c1521 8) 1 c1364 (all_next c1545 (c1521 8) 1 1 c1386 (all_next c1545 (c1521 8) 2 1 c1349 (all_next c1545 (c1521 8) 3 1 c1351 (all_next c1545 (c1521 8) 4 1 c1363 (all_next c1545 (c1521 8) 5 1 c1366 (all_next c1545 (c1521 8) 6 1 c1368 (all_next c1545 (c1521 8) 7 1 c1370 (all_next c1545 (c1521 8) 8 2 c1372 (all_next c1545 (c1521 8) 10 1 c1374 (all_next c1545 (c1521 8) 11 1 c1377 (all_next c1545 (c1521 8) 12 1 c1379 (all_next c1545 (c1521 8) 13 3 c1381 (all_next c1545 (c1521 8) 16 1 c1383 (all_next c1545 (c1521 8) 17 1 c1395 (all_next c1545 (c1521 8) 18 1 c1398 (all_next c1545 (c1521 8) 19 3 c1410 (all_next c1545 (c1521 8) 22 2 c1412 c1414))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1334 : SubRefuteFrom 1006882620 (inpA 4095) 8 := plainSub (d := c686) (bc c1335 (bc c1336 (bc c1337 (bc c1338 (bc c1339 (bc c1340 (bc c1341 ball_nil))))))) (by decide +kernel) c1342
abbrev c675 : SearchData := ⟨4981971,787536,4194435,1048575,0,0,5,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1242 : SubRefuteFrom 4981971 (inpA 4095) 5 := compactSub (d := c675) ball_nil (by decide +kernel)
abbrev c665 : SearchData := ⟨5058579,790544,4268035,1048575,0,0,5,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1168 : SubRefuteFrom 5058579 (inpA 4095) 5 := compactSub (d := c665) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1097 : SubRefuteFrom 27263078400 (inpA 4095) 5 := transportA (M' := 4981971) (A' := inpA 4095) [(24,22),(27,18),(28,19),(12,10),(15,6),(16,7),(30,4),(33,0),(34,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1098 : SubRefuteFrom 27262976025 (inpA 4095) 5 := transportA (M' := 5058579) (A' := inpA 4095) [(28,18),(24,22),(27,19),(34,0),(30,4),(33,1),(4,12),(0,16),(3,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1099 : SubRefuteFrom 26843648025 (inpA 4095) 5 := transportA (M' := 5058579) (A' := inpA 4095) [(30,18),(34,22),(15,19),(3,1),(30,12),(34,16),(33,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1100 : SubRefuteFrom 419532825 (inpA 4095) 5 := transportA (M' := 4981971) (A' := inpA 4095) [(16,22),(15,18),(12,19),(28,10),(27,6),(24,7),(3,0),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1242
abbrev c657 : SearchData := ⟨0x659019019,1476431888,0x601010009,0xfffffffff,8521760,8788065,7,[(27263078400,6),(27262976025,6),(26843648025,6),(419532825,6)],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1096 : SubRefuteFrom 27263078425 (inpA 4095) 7 := compactSub (d := c657) (bc c1097 (bc c1098 (bc c1099 (bc c1100 ball_nil)))) (by decide +kernel)
abbrev c637 : SearchData := ⟨0xa69a40029,1747189760,0xa01800029,0x7ffffffff,0,0,6,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1060 : SubRefuteFrom 44722028585 (inpA 4095) 6 := compactSub (d := c637) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1062 : SubRefuteFrom 323825664 (inpA 4095) 5 := transportA (M' := 5058579) (A' := inpA 4095) [(24,0),(28,4),(25,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1063 : SubRefuteFrom 289669136 (inpA 4095) 3 := c1493
abbrev c638 : SearchData := ⟨323825683,269226000,54599683,0x7ffffffff,2080,2208,6,[(323825664,6),(289669136,4)],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1061 : SubRefuteFrom 323825683 (inpA 4095) 6 := compactSub (d := c638) (bc c1062 (bc c1063 ball_nil)) (by decide +kernel)
abbrev c640 : SearchData := ⟨426086425,405049360,21037065,0x7ffffffff,0,0,6,[],inpA 4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1065 : SubRefuteFrom 426086425 (inpA 4095) 6 := compactSub (d := c640) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1435 : SubRefuteFrom 443023386 (inpA 4095) 5 := transportA (M' := 4981971) (A' := inpA 4095) [(21,18),(28,10),(27,6),(25,7),(3,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1436 : SubRefuteFrom 453095451 (inpA 4095) 6 := transportA (M' := 44722028585) (A' := inpA 4095) [(16,24),(15,18),(12,30),(13,0),(28,27),(27,21),(24,33),(25,3),(4,29),(3,23),(0,35),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1437 : SubRefuteFrom 425984025 (inpA 4095) 5 := transportA (M' := 4981971) (A' := inpA 4095) [(21,18),(18,19),(28,10),(27,6),(24,7),(3,0),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1438 : SubRefuteFrom 460173312 (inpA 4095) 6 := c1064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1439 : SubRefuteFrom 323825683 (inpA 4095) 6 := c1061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1440 : SubRefuteFrom 323825664 (inpA 4095) 5 := transportA (M' := 5058579) (A' := inpA 4095) [(24,0),(28,4),(25,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1441 : SubRefuteFrom 5058579 (inpA 4095) 5 := c1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1442 : SubRefuteFrom 426086425 (inpA 4095) 6 := c1065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1443 : SubRefuteFrom 6922266 (inpA 4095) 5 := transportA (M' := 5058579) (A' := inpA 4095) [(21,18),(3,0),(15,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1168
abbrev c687 : SearchData := ⟨460173339,405573648,54599691,0xffffffffffffffff,0x20820820820820,0x228628a1862862,8,[(443023386,6),(453095451,7),(425984025,6),(460173312,7),(323825683,7),(323825664,6),(5058579,6),(426086425,7),(6922266,6)],inpA 4095⟩
abbrev c1522 (k : Nat) (s : St) : Bool := !noptF c687.dom c687.target c687.other c687.pairs c687.guard k s.ls s.pz s.ws
abbrev c1546 := plainStarts c687
abbrev c1445 := (c1546.take 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1446 : c1445.all (c1522 8) = true := by decide +kernel
abbrev c1447 := (c1546.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1448 : c1447.all (c1522 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1444 : c1546.all (c1522 8) = true := (all_first c1546 (c1522 8) 17 c1446 c1448)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1434 : SubRefuteFrom 460173339 (inpA 4095) 8 := plainSub (d := c687) (bc c1435 (bc c1436 (bc c1437 (bc c1438 (bc c1439 (bc c1440 (bc c1441 (bc c1442 (bc c1443 ball_nil))))))))) (by decide +kernel) c1444

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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

abbrev allMasks : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
abbrev allRootW := mkInpwA 68719476735 2016188240 [] INP_ALL
abbrev validRoots := allRootW.sublists.filter
  (fun l => reqIn 68719476735 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered :
    validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper :
  INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 2016188240 0 zs (inpA m).toFinset := by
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
  have chk : checkNodeS 68719476735 2016188240 66703288495 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1 : SubRefuteFrom 57797512565 (inpA 2015) 9 := transportA (M' := 889412981) (A' := inpA 2043) [(30,12),(34,16),(32,14),(35,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1449
abbrev c560 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,35,13,[(57797512565,10)],inpA 2015⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := restrictRoot (D := 57797512565) (q := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3 : SubRefuteFrom 40349206848 (inpA 2031) 7 := c1074
abbrev c561 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(40349206848,8)],inpA 2031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := restrictRoot (D := 40349206848) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5 : SubRefuteFrom 647498112 (inpA 2039) 7 := transportA (M' := 647498112) (A' := inpA 3823) [(7,23),(8,19),(11,20),(19,29),(20,25),(23,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1069
abbrev c562 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(647498112,8)],inpA 2039⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := restrictRoot (D := 647498112) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7 : SubRefuteFrom 889412981 (inpA 2043) 9 := c1449
abbrev c563 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,35,13,[(889412981,10)],inpA 2043⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := restrictRoot (D := 889412981) (q := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9 : SubRefuteFrom 647498112 (inpA 2045) 7 := transportA (M' := 647498112) (A' := inpA 3823) [(23,20),(8,29),(7,25),(11,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1069
abbrev c564 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(647498112,8)],inpA 2045⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := restrictRoot (D := 647498112) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11 : SubRefuteFrom 1056444350 (inpA 2046) 10 := transportA (M' := 51266718656) (A' := inpA 3807) [(28,6),(10,18),(9,21),(7,23),(8,19),(11,20),(22,24),(21,27),(19,29),(20,25),(23,26),(4,30),(3,33),(1,35),(2,31),(5,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c750
abbrev c565 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,34,13,[(1056444350,11)],inpA 2046⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := restrictRoot (D := 1056444350) (q := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15 : SubRefuteFrom 53435436145 (inpA 3039) 8 := c1105
abbrev c567 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(53435436145,9)],inpA 3039⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := restrictRoot (D := 53435436145) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17 : SubRefuteFrom 20724842496 (inpA 3055) 7 := transportA (M' := 40349206848) (A' := inpA 2031) [(18,6),(19,8),(22,11),(31,32),(34,35),(25,26),(28,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1074
abbrev c568 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(20724842496,8)],inpA 3055⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := restrictRoot (D := 20724842496) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19 : SubRefuteFrom 443023386 (inpA 3063) 7 := c1071
abbrev c569 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(443023386,8)],inpA 3063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := restrictRoot (D := 443023386) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21 : SubRefuteFrom 419532825 (inpA 3067) 7 := transportA (M' := 443023386) (A' := inpA 3063) [(24,25),(0,1),(15,21),(12,19),(16,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1071
abbrev c570 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(419532825,8)],inpA 3067⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := restrictRoot (D := 419532825) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23 : SubRefuteFrom 869010624 (inpA 3069) 8 := c1124
abbrev c571 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(869010624,9)],inpA 3069⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := restrictRoot (D := 869010624) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25 : SubRefuteFrom 6922266 (inpA 3070) 7 := transportA (M' := 40349206848) (A' := inpA 2031) [(21,6),(19,8),(22,11),(15,30),(13,32),(16,35),(3,24),(1,26),(4,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1074
abbrev c572 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(6922266,8)],inpA 3070⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := restrictRoot (D := 6922266) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33 : SubRefuteFrom 27269529625 (inpA 3551) 8 := c1102
abbrev c574 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(27269529625,9)],inpA 3551⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := restrictRoot (D := 27269529625) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35 : SubRefuteFrom 783813504 (inpA 3567) 8 := c1147
abbrev c575 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(783813504,9)],inpA 3567⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := restrictRoot (D := 783813504) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c37 : SubRefuteFrom 988286592 (inpA 3575) 8 := c1150
abbrev c576 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(988286592,9)],inpA 3575⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c36 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := restrictRoot (D := 988286592) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c39 : SubRefuteFrom 956534841 (inpA 3579) 8 := c1128
abbrev c577 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(956534841,9)],inpA 3579⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c38 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := restrictRoot (D := 956534841) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c41 : SubRefuteFrom 783813504 (inpA 3581) 8 := transportA (M' := 783813504) (A' := inpA 3567) [(20,11),(19,8),(23,7),(21,9),(8,29),(7,26),(11,25),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1147
abbrev c578 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(783813504,9)],inpA 3581⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c40 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := restrictRoot (D := 783813504) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c43 : SubRefuteFrom 443129882 (inpA 3582) 8 := transportA (M' := 53435436145) (A' := inpA 3039) [(22,24),(21,6),(16,0),(15,30),(19,29),(25,11),(13,5),(1,35),(21,28),(27,10),(15,4),(3,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1105
abbrev c579 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(443129882,9)],inpA 3582⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c42 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := restrictRoot (D := 443129882) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c57 : SubRefuteFrom 51266718656 (inpA 3807) 10 := c750
abbrev c581 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,34,13,[(51266718656,11)],inpA 3807⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c56 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := restrictRoot (D := 51266718656) (q := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : SubRefuteFrom 647498112 (inpA 3823) 7 := c1069
abbrev c582 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(647498112,8)],inpA 3823⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c58 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := restrictRoot (D := 647498112) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c61 : SubRefuteFrom 647498112 (inpA 3831) 7 := transportA (M' := 647498112) (A' := inpA 3823) [(11,7),(19,29),(23,25),(20,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1069
abbrev c583 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(647498112,8)],inpA 3831⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c60 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := restrictRoot (D := 647498112) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c63 : SubRefuteFrom 1023663997 (inpA 3835) 10 := c790
abbrev c584 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,34,13,[(1023663997,11)],inpA 3835⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c62 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := restrictRoot (D := 1023663997) (q := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c65 : SubRefuteFrom 14180156224 (inpA 3837) 7 := transportA (M' := 469878556) (A' := inpA 3837) [(21,28),(33,16),(18,4),(6,10),(18,27),(30,15),(24,3),(6,9),(20,26),(32,14),(26,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c66 : SubRefuteFrom 469878556 (inpA 3837) 7 := c1078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c67 : SubRefuteFrom 1864135 (inpA 3837) 7 := transportA (M' := 749734700) (A' := inpA 3837) [(18,27),(12,21),(0,3),(6,9),(19,29),(13,23),(1,5),(7,11),(14,26),(14,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1077
abbrev c585 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,133152,153957,13,[(14180156224,8),(469878556,8),(1864135,8)],inpA 3837⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c64 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := singleCompact (d := c585) (bc c65 (bc c66 (bc c67 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69 : SubRefuteFrom 1056444350 (inpA 3838) 10 := transportA (M' := 51266718656) (A' := inpA 3807) [(10,6),(11,7),(28,18),(22,24),(21,27),(19,29),(23,25),(20,26),(4,30),(3,33),(1,35),(5,31),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c750
abbrev c586 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,34,13,[(1056444350,11)],inpA 3838⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c68 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := restrictRoot (D := 1056444350) (q := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c149 : SubRefuteFrom 51266718656 (inpA 3935) 10 := transportA (M' := 51266718656) (A' := inpA 3807) [(6,18),(9,21),(11,23),(8,19),(7,20),(25,26),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c750
abbrev c588 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,34,13,[(51266718656,11)],inpA 3935⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c148 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := restrictRoot (D := 51266718656) (q := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c151 : SubRefuteFrom 647498112 (inpA 3951) 7 := transportA (M' := 647498112) (A' := inpA 3823) [(11,23),(8,19),(7,20),(25,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1069
abbrev c589 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(647498112,8)],inpA 3951⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c150 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := restrictRoot (D := 647498112) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c153 : SubRefuteFrom 851971200 (inpA 3959) 7 := transportA (M' := 40349206848) (A' := inpA 2031) [(28,6),(19,8),(25,11),(10,30),(11,32),(7,35),(22,24),(23,26),(19,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1074
abbrev c590 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(851971200,8)],inpA 3959⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c152 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := restrictRoot (D := 851971200) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c155 : SubRefuteFrom 392000960 (inpA 3963) 8 := transportA (M' := 24702092759) (A' := inpA 3838) [(16,34),(28,4),(10,18),(12,30),(24,0),(24,7),(28,19),(26,31),(25,1),(12,8),(16,20),(14,32),(13,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c156 : SubRefuteFrom 28998217755 (inpA 3963) 8 := c1238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c157 : SubRefuteFrom 869219520 (inpA 3963) 8 := transportA (M' := 62159818809) (A' := inpA 2046) [(18,28),(22,16),(23,34),(19,4),(28,12),(12,30),(25,0),(6,27),(10,15),(11,33),(7,3),(12,29),(16,17),(17,35),(13,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c158 : SubRefuteFrom 732868651 (inpA 3963) 8 := transportA (M' := 755161965) (A' := inpA 3835) [(21,9),(18,6),(23,11),(19,8),(25,26),(1,2),(13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c159 : SubRefuteFrom 453095451 (inpA 3963) 7 := transportA (M' := 486658077) (A' := inpA 3835) [(25,26),(1,2),(13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c160 : SubRefuteFrom 7989150 (inpA 3963) 8 := transportA (M' := 24702092759) (A' := inpA 3838) [(21,10),(16,34),(9,6),(10,18),(15,30),(3,0),(3,7),(4,19),(13,31),(15,8),(16,20),(14,32),(13,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c161 : SubRefuteFrom 973316154 (inpA 3963) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(27,10),(28,6),(29,9),(25,11),(17,34),(15,30),(13,33),(1,35),(15,4),(16,0),(17,3),(13,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c162 : SubRefuteFrom 855846963 (inpA 3963) 6 := transportA (M' := 61218226233) (A' := inpA 2046) [(24,22),(28,18),(29,21),(25,23),(16,34),(12,30),(13,33),(1,35),(12,4),(16,0),(17,3),(13,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c163 : SubRefuteFrom 95703 (inpA 3963) 6 := transportA (M' := 61203287673) (A' := inpA 2046) [(10,6),(8,9),(7,11),(16,34),(12,30),(2,33),(1,35),(12,4),(16,0),(14,3),(13,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1038
abbrev c591 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820,0x269a6925924924,13,[(392000960,9),(28998217755,9),(869219520,9),(732868651,9),(453095451,8),(7989150,9),(973316154,7),(855846963,7),(95703,7)],inpA 3963⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c154 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := singleCompact (d := c591) (bc c155 (bc c156 (bc c157 (bc c158 (bc c159 (bc c160 (bc c161 (bc c162 (bc c163 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c165 : SubRefuteFrom 647498112 (inpA 3965) 7 := transportA (M' := 647498112) (A' := inpA 3823) [(7,23),(8,19),(11,20),(8,29),(11,25),(7,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1069
abbrev c592 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(647498112,8)],inpA 3965⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c164 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := restrictRoot (D := 647498112) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c167 : SubRefuteFrom 7987230 (inpA 3966) 7 := c1068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c168 : SubRefuteFrom 851968050 (inpA 3966) 6 := transportA (M' := 620910912) (A' := inpA 2043) [(22,24),(23,26),(19,29),(28,6),(29,8),(25,11),(4,12),(5,14),(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c169 : SubRefuteFrom 8128479 (inpA 3966) 8 := c1101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c170 : SubRefuteFrom 28991141595 (inpA 3966) 8 := transportA (M' := 61218229881) (A' := inpA 2046) [(7,11),(16,22),(12,18),(15,21),(13,23),(31,35),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c171 : SubRefuteFrom 783813550 (inpA 3966) 8 := c1184
abbrev c593 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,545392672,613566885,13,[(7987230,8),(851968050,7),(8128479,9),(28991141595,9),(783813550,9)],inpA 3966⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c166 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := singleCompact (d := c593) (bc c167 (bc c168 (bc c169 (bc c170 (bc c171 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c175 : SubRefuteFrom 53435433009 (inpA 3999) 7 := transportA (M' := 40349206848) (A' := inpA 2031) [(28,6),(4,8),(34,11),(4,30),(5,32),(0,35),(34,24),(35,26),(30,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1074
abbrev c595 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(53435433009,8)],inpA 3999⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c174 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := restrictRoot (D := 53435433009) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c177 : SubRefuteFrom 53435436096 (inpA 4015) 7 := transportA (M' := 443023386) (A' := inpA 3063) [(10,27),(11,25),(6,28),(34,3),(35,1),(30,4),(28,21),(29,19),(24,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1071
abbrev c596 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(53435436096,8)],inpA 4015⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c176 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := restrictRoot (D := 53435436096) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c179 : SubRefuteFrom 834928689 (inpA 4023) 7 := transportA (M' := 40349206848) (A' := inpA 2031) [(28,6),(18,8),(22,11),(4,30),(5,32),(0,35),(22,24),(23,26),(18,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1074
abbrev c597 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(834928689,8)],inpA 4023⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c178 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := restrictRoot (D := 834928689) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c181 : SubRefuteFrom 822284337 (inpA 4027) 7 := transportA (M' := 40349206848) (A' := inpA 2031) [(28,6),(12,8),(16,11),(4,30),(5,32),(0,35),(16,24),(17,26),(12,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1074
abbrev c598 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,37,13,[(822284337,8)],inpA 4027⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c180 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := restrictRoot (D := 822284337) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c183 : SubRefuteFrom 869010624 (inpA 4029) 8 := transportA (M' := 869010624) (A' := inpA 3069) [(28,18),(29,19),(25,23),(24,22),(7,11),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1124
abbrev c599 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(869010624,9)],inpA 4029⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c182 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := restrictRoot (D := 869010624) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c185 : SubRefuteFrom 20406076627 (inpA 4030) 8 := transportA (M' := 53435436145) (A' := inpA 3039) [(22,24),(19,29),(7,11),(31,5),(1,35),(18,28),(6,10),(30,4),(0,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1105
abbrev c600 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(20406076627,9)],inpA 4030⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c184 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := restrictRoot (D := 20406076627) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : SubRefuteFrom 664537536 (inpA 2047) 8 := transportA (M' := 920128896) (A' := inpA 3967) [(24,22),(18,10),(6,28),(11,20),(29,8),(23,26),(29,19),(23,7),(11,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1316
abbrev c566 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(664537536,9)],inpA 2047⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := restrictRoot (D := 664537536) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27 : SubRefuteFrom 323825664 (inpA 3071) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(24,3),(18,21),(12,15),(25,1),(28,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28 : SubRefuteFrom 425984025 (inpA 3071) 6 := c1050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29 : SubRefuteFrom 20406075411 (inpA 3071) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(0,3),(18,21),(30,15),(31,13),(34,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30 : SubRefuteFrom 6922266 (inpA 3071) 6 := c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31 : SubRefuteFrom 26843648025 (inpA 3071) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(0,3),(12,21),(30,15),(3,1),(15,19),(33,13),(34,22),(34,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
abbrev c573 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,545392672,647653798,13,[(323825664,7),(425984025,7),(20406075411,7),(6922266,7),(26843648025,7)],inpA 3071⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := singleCompact (d := c573) (bc c27 (bc c28 (bc c29 (bc c30 (bc c31 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c45 : SubRefuteFrom 988520506 (inpA 3583) 8 := c1297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c46 : SubRefuteFrom 12250030 (inpA 3583) 7 := transportA (M' := 16357786575) (A' := inpA 4093) [(20,33),(15,30),(14,32),(17,31),(19,27),(23,24),(13,26),(5,25),(23,3),(11,0),(17,2),(5,1),(21,9),(9,6),(15,8),(3,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c48 : SubRefuteFrom 62159588985 (inpA 3583) 8 := transportA (M' := 29451202560) (A' := inpA 4091) [(29,18),(10,21),(35,22),(4,19),(6,27),(29,28),(0,25),(29,30),(11,33),(35,34),(5,31),(27,12),(9,15),(33,16),(3,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c49 : SubRefuteFrom 1040445312 (inpA 3583) 8 := transportA (M' := 30534649628) (A' := inpA 4093) [(28,27),(11,26),(11,16),(29,15),(17,14),(15,4),(26,3),(14,2),(7,34),(25,33),(13,32),(27,10),(27,9),(15,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c50 : SubRefuteFrom 1022365500 (inpA 3583) 8 := transportA (M' := 1006882620) (A' := inpA 3583) [(22,16),(23,17),(20,14),(21,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c51 : SubRefuteFrom 16361718720 (inpA 3583) 8 := transportA (M' := 1006882620) (A' := inpA 3583) [(18,10),(6,28),(24,16),(30,4),(20,11),(19,29),(7,17),(32,5),(19,8),(7,26),(25,14),(31,2),(21,9),(9,27),(27,15),(33,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c52 : SubRefuteFrom 28998108891 (inpA 3583) 8 := transportA (M' := 29451202560) (A' := inpA 4091) [(6,21),(0,22),(22,24),(10,27),(4,28),(1,25),(19,30),(7,33),(1,34),(21,12),(9,15),(3,16),(33,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c53 : SubRefuteFrom 49085156160 (inpA 3583) 8 := c1311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c54 : SubRefuteFrom 46903767040 (inpA 3583) 8 := transportA (M' := 49085156160) (A' := inpA 3583) [(12,6),(12,18),(17,11),(17,23),(19,8),(25,26),(13,20),(31,32),(15,9),(15,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c55 : SubRefuteFrom 511182750 (inpA 3583) 8 := transportA (M' := 49085156160) (A' := inpA 3583) [(10,6),(22,24),(28,18),(4,30),(7,11),(19,29),(25,23),(1,35),(26,20),(2,32),(27,21),(3,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c47 : SubRefuteFrom 783999022 (inpA 3583) 7 := transportA (M' := 16357786575) (A' := inpA 4093) [(23,33),(29,30),(17,32),(5,31),(19,27),(14,24),(13,26),(14,25),(20,3),(26,0),(14,2),(2,1),(21,9),(27,6),(15,8),(3,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1084
abbrev c580 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820820,0x25924924924924964,13,[(988520506,9),(12250030,8),(62159588985,9),(1040445312,9),(1022365500,9),(16361718720,9),(28998108891,9),(49085156160,9),(46903767040,9),(511182750,9),(783999022,8)],inpA 3583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c44 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := singleCompact (d := c580) (bc c45 (bc c46 (bc c48 (bc c49 (bc c50 (bc c51 (bc c52 (bc c53 (bc c54 (bc c55 (bc c47 ball_nil))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c71 : SubRefuteFrom 16361718720 (inpA 3839) 8 := transportA (M' := 1006882620) (A' := inpA 4091) [(6,27),(21,28),(33,26),(27,29),(6,9),(18,10),(30,8),(24,11),(7,3),(19,4),(31,2),(25,5),(8,15),(20,16),(32,14),(26,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c72 : SubRefuteFrom 1006882620 (inpA 3839) 8 := transportA (M' := 1006882620) (A' := inpA 4091) [(27,10),(11,3),(29,4),(8,15),(26,16),(2,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c77 : SubRefuteFrom 937393655 (inpA 3839) 10 := c924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c78 : SubRefuteFrom 33814343711 (inpA 3839) 10 := c846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c79 : SubRefuteFrom 528349151 (inpA 3839) 10 := c969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c80 : SubRefuteFrom 1022365500 (inpA 3839) 8 := transportA (M' := 1006882620) (A' := inpA 4091) [(22,26),(27,10),(21,8),(11,3),(29,4),(23,2),(8,15),(26,16),(20,14),(2,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c81 : SubRefuteFrom 49073541120 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(29,28),(17,16),(35,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c82 : SubRefuteFrom 14159286 (inpA 3839) 6 := transportA (M' := 596379875) (A' := inpA 4093) [(10,18),(22,23),(4,19),(2,24),(19,29),(23,25),(20,0),(23,5),(5,1),(8,6),(20,11),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c83 : SubRefuteFrom 40349206848 (inpA 3839) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(6,10),(24,22),(30,4),(11,7),(29,19),(35,1),(26,20),(32,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c84 : SubRefuteFrom 255652815 (inpA 3839) 8 := c1243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c73 : SubRefuteFrom 511180830 (inpA 3839) 6 := transportA (M' := 31625170944) (A' := inpA 3839) [(22,24),(19,12),(4,30),(21,27),(27,15),(3,33),(19,28),(25,16),(1,34),(20,26),(26,14),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c74 : SubRefuteFrom 486659933 (inpA 3839) 7 := transportA (M' := 31632656192) (A' := inpA 3839) [(16,24),(12,18),(4,30),(15,27),(27,21),(3,33),(6,10),(12,28),(24,22),(0,34),(14,26),(26,20),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c75 : SubRefuteFrom 32723437440 (inpA 3839) 7 := transportA (M' := 755161965) (A' := inpA 3839) [(21,27),(27,15),(33,3),(10,6),(22,24),(28,12),(34,0),(7,11),(19,29),(25,17),(31,5),(20,26),(26,14),(32,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c76 : SubRefuteFrom 26843649625 (inpA 3839) 6 := transportA (M' := 460173312) (A' := inpA 4095) [(6,21),(9,18),(0,22),(30,19),(10,27),(3,24),(4,28),(34,25),(9,15),(15,12),(3,16),(33,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1064
abbrev c587 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820820820820820,0x9a59669279a69228a2924,13,[(16361718720,9),(1006882620,9),(937393655,11),(33814343711,11),(528349151,11),(1022365500,9),(49073541120,7),(14159286,7),(40349206848,6),(255652815,9),(511180830,7),(486659933,8),(32723437440,8),(26843649625,7)],inpA 3839⟩
abbrev c1499 (k : Nat) (s : St) : Bool := !noptF c587.dom c587.target c587.other c587.pairs c587.guard k s.ls s.pz s.ws
abbrev c1523 := singleStarts c587
abbrev c135 : W := ⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x1000001001000000001,0,0x1000001001000000001⟩
abbrev c136 : W := ⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,0x1000001000040000,0,0x1000001000040000⟩
abbrev c140 : W := ⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,0x1001001040040000001,0,0x1001001040040000001⟩
abbrev c141 : W := ⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x40040001001000000040,0,0x40040001001000000040⟩
abbrev c142 : W := ⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x40000000040000000000,0,0x40000000040000000000⟩
abbrev c143 : W := ⟨0xfc0000000,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x41040040041001040,0,0x41040040041001040⟩
abbrev c144 : W := ⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x1001000040040000040,0,0x1001000040040000040⟩
abbrev c145 : W := ⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x40040001001040000040,0,0x40040001001040000040⟩
abbrev c146 : W := ⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,0x1040000001000,0,0x1040000001000⟩
abbrev c147 : W := ⟨0x410410410,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x41001000000001,0,0x41001000000001⟩
abbrev c137 : W := ⟨0x820820820,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x41041040000001040001,0,0x41041040000001040001⟩
abbrev c96 : List St := [⟨0,0x8a1861861861820820820,[c135,c136,c140,c141,c142,c143,c144,c145,c146,c147,c137]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c107 : c1523 = c96 := by decide +kernel
abbrev c118 := c96.flatMap (kidsL c587.dom c587.pairs c587.guard 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c129 : c96.all (fun s => !isGoalW c587.target s.ws) = true := by decide +kernel
abbrev c132 := (c118.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c133 : c132.all (c1499 12) = true := by decide +kernel
abbrev c134 := ((c118.drop 1).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c86 : c134.all (c1499 12) = true := by decide +kernel
abbrev c87 := ((c118.drop 2).take 1)
abbrev c138 : W := ⟨2181570751,0x3fffff000000000000000000000000000000000000003fffff,0xa02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf,0x3d7f40000000000000000000000000000000000000003d7f40,0xa02fc280bf0a02fc280bf0a02ffd7f400a02fc280bf0a02fc280bf0a02fc280bf0a02ffd7f40,0x1001000000000,0,0x1001000000000⟩
abbrev c89 : List St := [⟨2181570751,0x8a1861861861820820820,[c138,c136,c140,c141,c142,c143,c144,c146,c147,c137]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c90 : c87 = c89 := by decide +kernel
abbrev c91 := c89.flatMap (kidsL c587.dom c587.pairs c587.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c92 : c89.all (fun s => !isGoalW c587.target s.ws) = true := by decide +kernel
abbrev c94 := (c91.take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c95 : c94.all (c1499 11) = true := by decide +kernel
abbrev c97 := (c91.drop 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c98 : c97.all (c1499 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c93 : c91.all (c1499 11) = true := (all_first c91 (c1499 11) 8 c95 c98)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c88 : c87.all (c1499 12) = true := by rw [c90]; exact expand_refute c587.dom c587.target c587.other c587.pairs c587.guard 9 c89 c92 c93
abbrev c99 := ((c118.drop 3).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c100 : c99.all (c1499 12) = true := by decide +kernel
abbrev c101 := ((c118.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c102 : c101.all (c1499 12) = true := by decide +kernel
abbrev c103 := ((c118.drop 6).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c104 : c103.all (c1499 12) = true := by decide +kernel
abbrev c105 := ((c118.drop 7).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c106 : c105.all (c1499 12) = true := by decide +kernel
abbrev c108 := ((c118.drop 8).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c109 : c108.all (c1499 12) = true := by decide +kernel
abbrev c110 := ((c118.drop 10).take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c111 : c110.all (c1499 12) = true := by decide +kernel
abbrev c112 := ((c118.drop 17).take 1)
abbrev c139 : W := ⟨2130972737,0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000fffffc00000,0x700041c0010700041c0010700041c0010700041c0010700041c0010700041c0010700041c001,0xf8fffbe3ffef8fffbe3ffe00000000000f8fff800000f8fff80000000000000000f8fff800000,0xf8fffbe3ffef8fffbe3ffe0700041c001f8fff81c001f8fff81c0010700041c001f8fff81c001,0x40000000000,0,0x40000000000⟩
abbrev c114 : List St := [⟨2130972737,0x8a1861861861820820820,[c139,c135,c136,c140,c141,c143,c145,c146,c147,c137]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c115 : c112 = c114 := by decide +kernel
abbrev c116 := c114.flatMap (kidsL c587.dom c587.pairs c587.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c117 : c114.all (fun s => !isGoalW c587.target s.ws) = true := by decide +kernel
abbrev c120 := (c116.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c121 : c120.all (c1499 11) = true := by decide +kernel
abbrev c122 := ((c116.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c123 : c122.all (c1499 11) = true := by decide +kernel
abbrev c124 := (c116.drop 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c125 : c124.all (c1499 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c119 : c116.all (c1499 11) = true := (all_first c116 (c1499 11) 2 c121 (all_next c116 (c1499 11) 2 1 c123 c125))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c113 : c112.all (c1499 12) = true := by rw [c115]; exact expand_refute c587.dom c587.target c587.other c587.pairs c587.guard 9 c114 c117 c119
abbrev c126 := ((c118.drop 18).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c127 : c126.all (c1499 12) = true := by decide +kernel
abbrev c128 := (c118.drop 21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : c128.all (c1499 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c131 : c118.all (c1499 12) = true := (all_first c118 (c1499 12) 1 c133 (all_next c118 (c1499 12) 1 1 c86 (all_next c118 (c1499 12) 2 1 c88 (all_next c118 (c1499 12) 3 2 c100 (all_next c118 (c1499 12) 5 1 c102 (all_next c118 (c1499 12) 6 1 c104 (all_next c118 (c1499 12) 7 1 c106 (all_next c118 (c1499 12) 8 2 c109 (all_next c118 (c1499 12) 10 7 c111 (all_next c118 (c1499 12) 17 1 c113 (all_next c118 (c1499 12) 18 3 c127 c130)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c85 : c1523.all (c1499 13) = true := by rw [c107]; exact expand_refute c587.dom c587.target c587.other c587.pairs c587.guard 10 c96 c129 c131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c70 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := singleRoot (d := c587) (bc c71 (bc c72 (bc c77 (bc c78 (bc c79 (bc c80 (bc c81 (bc c82 (bc c83 (bc c84 (bc c73 (bc c74 (bc c75 (bc c76 ball_nil)))))))))))))) (by decide +kernel) c85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c173 : SubRefuteFrom 920128896 (inpA 3967) 8 := c1316
abbrev c594 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(920128896,9)],inpA 3967⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := restrictRoot (D := 920128896) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c187 : SubRefuteFrom 44722028544 (inpA 4031) 6 := transportA (M' := 425984025) (A' := inpA 3071) [(33,3),(27,21),(23,24),(35,0),(29,18),(18,28),(30,4),(24,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c188 : SubRefuteFrom 392000960 (inpA 4031) 8 := transportA (M' := 988520506) (A' := inpA 3583) [(10,28),(28,4),(7,25),(25,1),(8,29),(20,23),(14,17),(26,5),(6,27),(18,21),(12,15),(24,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c189 : SubRefuteFrom 53435433009 (inpA 4031) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(34,3),(28,21),(30,15),(35,1),(29,19),(5,13),(30,4),(24,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c190 : SubRefuteFrom 63366237888 (inpA 4031) 8 := transportA (M' := 30534649628) (A' := inpA 4093) [(21,28),(6,27),(11,26),(22,16),(18,15),(23,14),(19,4),(7,3),(31,2),(23,34),(11,33),(35,32),(18,10),(6,9),(30,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1322
abbrev c601 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,8521760,9595174,13,[(44722028544,7),(392000960,9),(53435433009,7),(63366237888,9)],inpA 4031⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c186 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := singleCompact (d := c601) (bc c187 (bc c188 (bc c189 (bc c190 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c192 : SubRefuteFrom 28998219483 (inpA 4063) 9 := c738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c193 : SubRefuteFrom 49073544000 (inpA 4063) 8 := transportA (M' := 29451202560) (A' := inpA 4063) [(6,18),(9,21),(11,22),(8,19),(29,28),(26,25),(17,16),(14,13),(35,34),(32,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c194 : SubRefuteFrom 49085156160 (inpA 4063) 8 := transportA (M' := 29451202560) (A' := inpA 4063) [(6,18),(9,21),(11,22),(8,19),(29,28),(26,25),(18,12),(21,15),(23,16),(20,13),(35,34),(32,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c195 : SubRefuteFrom 29451202560 (inpA 4063) 8 := c1281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c196 : SubRefuteFrom 53435433009 (inpA 4063) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(24,3),(28,21),(29,15),(0,1),(30,19),(5,13),(30,4),(34,22),(35,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c197 : SubRefuteFrom 27262976025 (inpA 4063) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(24,3),(28,21),(27,15),(0,1),(30,19),(3,13),(30,4),(34,22),(33,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c198 : SubRefuteFrom 26843648025 (inpA 4063) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(12,10),(16,22),(15,4),(0,7),(4,19),(3,1),(30,8),(34,20),(33,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c199 : SubRefuteFrom 45812812416 (inpA 4063) 6 := transportA (M' := 872631604) (A' := inpA 4091) [(27,28),(25,26),(21,10),(19,8),(23,11),(9,4),(7,2),(11,5),(33,16),(31,14),(35,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1051
abbrev c602 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820820,0x9a79a6924923,13,[(28998219483,10),(49073544000,9),(49085156160,9),(29451202560,9),(53435433009,7),(27262976025,7),(26843648025,6),(45812812416,7)],inpA 4063⟩
abbrev c1500 (k : Nat) (s : St) : Bool := !noptF c602.dom c602.target c602.other c602.pairs c602.guard k s.ls s.pz s.ws
abbrev c1524 := singleStarts c602
abbrev c231 : W := ⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x40000041040,0,0x40000041040⟩
abbrev c232 : W := ⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,0x1041040000,0,0x1041040000⟩
abbrev c235 : W := ⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,0x40041001000,0,0x40041001000⟩
abbrev c236 : W := ⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x1041000040,0,0x1041000040⟩
abbrev c237 : W := ⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1000000001,0,0x1000000001⟩
abbrev c238 : W := ⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x40000000000,0,0x40000000000⟩
abbrev c239 : W := ⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x1041001040,0,0x1041001040⟩
abbrev c240 : W := ⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x41041040001,0,0x41041040001⟩
abbrev c241 : W := ⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,16777216,0,16777216⟩
abbrev c242 : W := ⟨0x410410410,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x40000001040,0,0x40000001040⟩
abbrev c233 : W := ⟨0x820820820,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1040040001,0,0x1040040001⟩
abbrev c211 : List St := [⟨0,0x861820820820,[c231,c232,c235,c236,c237,c238,c239,c240,c241,c242,c233]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c222 : c1524 = c211 := by decide +kernel
abbrev c225 := c211.flatMap (kidsL c602.dom c602.pairs c602.guard 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c226 : c211.all (fun s => !isGoalW c602.target s.ws) = true := by decide +kernel
abbrev c228 := (c225.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c229 : c228.all (c1500 12) = true := by decide +kernel
abbrev c230 := ((c225.drop 4).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c201 : c230.all (c1500 12) = true := by decide +kernel
abbrev c202 := ((c225.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c203 : c202.all (c1500 12) = true := by decide +kernel
abbrev c204 := ((c225.drop 6).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c205 : c204.all (c1500 12) = true := by decide +kernel
abbrev c206 := ((c225.drop 10).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c207 : c206.all (c1500 12) = true := by decide +kernel
abbrev c208 := ((c225.drop 15).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c209 : c208.all (c1500 12) = true := by decide +kernel
abbrev c210 := ((c225.drop 19).take 1)
abbrev c234 : W := ⟨3204980866,0x3ffffffffffffffff000003fffff00000000000000000000000000000000000000000000,0xf02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a2,0x3c3f5df0fd77c3f5d000003c3f5d00000000000000000000000000000000000000000000,0xf028bc3f5df0fd77c3f5d0f028bc3f5d0f02883c0a20f02883c0a20f02883c0a20f02883c0a2,0x1000000000,0,0x1000000000⟩
abbrev c213 : List St := [⟨3204980866,0x861820820820,[c234,c231,c232,c235,c236,c238,c240,c241,c242,c233]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c214 : c210 = c213 := by decide +kernel
abbrev c215 := c213.flatMap (kidsL c602.dom c602.pairs c602.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c216 : c213.all (fun s => !isGoalW c602.target s.ws) = true := by decide +kernel
abbrev c218 := (c215.take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c219 : c218.all (c1500 11) = true := by decide +kernel
abbrev c220 := (c215.drop 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c221 : c220.all (c1500 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c217 : c215.all (c1500 11) = true := (all_first c215 (c1500 11) 5 c219 c221)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c212 : c210.all (c1500 12) = true := by rw [c214]; exact expand_refute c602.dom c602.target c602.other c602.pairs c602.guard 9 c213 c216 c217
abbrev c223 := (c225.drop 20)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c224 : c223.all (c1500 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c227 : c225.all (c1500 12) = true := (all_first c225 (c1500 12) 4 c229 (all_next c225 (c1500 12) 4 1 c201 (all_next c225 (c1500 12) 5 1 c203 (all_next c225 (c1500 12) 6 4 c205 (all_next c225 (c1500 12) 10 5 c207 (all_next c225 (c1500 12) 15 4 c209 (all_next c225 (c1500 12) 19 1 c212 c224)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c200 : c1524.all (c1500 13) = true := by rw [c222]; exact expand_refute c602.dom c602.target c602.other c602.pairs c602.guard 10 c211 c226 c227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c191 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := singleRoot (d := c602) (bc c192 (bc c193 (bc c194 (bc c195 (bc c196 (bc c197 (bc c198 (bc c199 ball_nil)))))))) (by decide +kernel) c200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c244 : SubRefuteFrom 664537536 (inpA 4079) 8 := transportA (M' := 920128896) (A' := inpA 4087) [(18,28),(6,10),(7,11),(29,19),(24,22),(26,20),(25,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1169
abbrev c603 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(664537536,9)],inpA 4079⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c243 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := restrictRoot (D := 664537536) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c246 : SubRefuteFrom 920128896 (inpA 4087) 8 := c1169
abbrev c604 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,32,36,13,[(920128896,9)],inpA 4087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c245 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := restrictRoot (D := 920128896) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) c246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c248 : SubRefuteFrom 29451202560 (inpA 4091) 8 := c1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c249 : SubRefuteFrom 453095451 (inpA 4091) 7 := c1081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c250 : SubRefuteFrom 1006882620 (inpA 4091) 8 := c1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c251 : SubRefuteFrom 49073544000 (inpA 4091) 8 := transportA (M' := 29451202560) (A' := inpA 4091) [(6,18),(9,21),(11,22),(8,19),(29,28),(26,25),(35,34),(32,31),(17,16),(14,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c252 : SubRefuteFrom 822284337 (inpA 4091) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(24,3),(28,21),(29,15),(0,1),(12,19),(5,13),(12,4),(17,22),(17,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c253 : SubRefuteFrom 98328 (inpA 4091) 3 := transportA (M' := 98328) (A' := inpA 3583) [(16,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c254 : SubRefuteFrom 5058579 (inpA 4091) 5 := transportA (M' := 5768598) (A' := inpA 3839) [(18,10),(0,7),(4,19),(12,8),(16,20),(13,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c255 : SubRefuteFrom 553783296 (inpA 4091) 3 := transportA (M' := 98328) (A' := inpA 3583) [(24,16),(29,4),(12,15),(17,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c256 : SubRefuteFrom 27924209690 (inpA 4091) 6 := transportA (M' := 596379875) (A' := inpA 4093) [(21,18),(22,23),(3,24),(4,29),(31,25),(33,0),(34,5),(31,1),(15,6),(16,11),(13,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1054
abbrev c605 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820,0x26a67a66924964,13,[(29451202560,9),(453095451,8),(1006882620,9),(49073544000,9),(822284337,7),(98328,4),(5058579,6),(553783296,4),(27924209690,7)],inpA 4091⟩
abbrev c1501 (k : Nat) (s : St) : Bool := !noptF c605.dom c605.target c605.other c605.pairs c605.guard k s.ls s.pz s.ws
abbrev c1525 := singleStarts c605
abbrev c322 : W := ⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x40000040001,0,0x40000040001⟩
abbrev c323 : W := ⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,0x1041041000041,0,0x1041041000041⟩
abbrev c328 : W := ⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x40041041040,0,0x40041041040⟩
abbrev c329 : W := ⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1001040000000,0,0x1001040000000⟩
abbrev c330 : W := ⟨0xfc0000000,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x41041001040,0,0x41041001040⟩
abbrev c331 : W := ⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x1000040001000,0,0x1000040001000⟩
abbrev c332 : W := ⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x40041041000,0,0x40041041000⟩
abbrev c333 : W := ⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x1041041000041,0,0x1041041000041⟩
abbrev c334 : W := ⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,0x41001000000,0,0x41001000000⟩
abbrev c335 : W := ⟨0x410410410,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x40000040000,0,0x40000040000⟩
abbrev c324 : W := ⟨0x820820820,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1001040000041,0,0x1001040000041⟩
abbrev c268 : List St := [⟨0,0x21861860820820,[c322,c323,c328,c329,c330,c331,c332,c333,c334,c335,c324]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c279 : c1525 = c268 := by decide +kernel
abbrev c290 := c268.flatMap (kidsL c605.dom c605.pairs c605.guard 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c301 : c268.all (fun s => !isGoalW c605.target s.ws) = true := by decide +kernel
abbrev c319 := (c290.take 1)
abbrev c325 : W := ⟨1056964671,0x3ffffffffffffffff00000000000000000000000000000000000000000000000003fffff,0x7007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f,0x3e3fe0f8ff83e3fe000000000000000000000000000000000000000000000000003e3fe0,0x7007fe3fe0f8ff83e3fe007007c1c01f07007c1c01f07007c1c01f07007c1c01f07007fe3fe0,0,0,0⟩
abbrev c321 : List St := [⟨1056964671,0x20860820820820,[c325,c329,c323,c328,c330,c331,c332,c333,c334,c335,c324]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c258 : c319 = c321 := by decide +kernel
abbrev c259 := c321.flatMap (kidsL c605.dom c605.pairs c605.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c260 : c321.all (fun s => !isGoalW c605.target s.ws) = true := by decide +kernel
abbrev c262 := (c259.take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c263 : c262.all (c1501 11) = true := by decide +kernel
abbrev c264 := ((c259.drop 11).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c265 : c264.all (c1501 11) = true := by decide +kernel
abbrev c266 := (c259.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c267 : c266.all (c1501 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c261 : c259.all (c1501 11) = true := (all_first c259 (c1501 11) 11 c263 (all_next c259 (c1501 11) 11 6 c265 c267))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c320 : c319.all (c1501 12) = true := by rw [c258]; exact expand_refute c605.dom c605.target c605.other c605.pairs c605.guard 9 c321 c260 c261
abbrev c269 := ((c290.drop 1).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c270 : c269.all (c1501 12) = true := by decide +kernel
abbrev c271 := ((c290.drop 2).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c272 : c271.all (c1501 12) = true := by decide +kernel
abbrev c273 := ((c290.drop 4).take 1)
abbrev c326 : W := ⟨1056968640,0x3ffffffffffffffff0000000000000000000000000003fffffffffffffffffffffc00000,0x701801c0600701801c0600701801c0600701801c0600701801c0600701801c0600701801c060,0x3e3f9ff8fe7fe3f9f0000000000000000000000000003e3f9ff8fe7fe3f9ff8fe7c00000,0x70183e3f9ff8fe7fe3f9f0701801c0600701801c060070183e3f9ff8fe7fe3f9ff8fe7c1c060,0x1001040000000,0,0x1001040000000⟩
abbrev c275 : List St := [⟨1056968640,0x20860820820820,[c326,c329,c322,c328,c330,c331,c332,c333,c334,c335,c324]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c276 : c273 = c275 := by decide +kernel
abbrev c277 := c275.flatMap (kidsL c605.dom c605.pairs c605.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c278 : c275.all (fun s => !isGoalW c605.target s.ws) = true := by decide +kernel
abbrev c281 := (c277.take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c282 : c281.all (c1501 11) = true := by decide +kernel
abbrev c283 := (c277.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c284 : c283.all (c1501 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c280 : c277.all (c1501 11) = true := (all_first c277 (c1501 11) 13 c282 c284)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c274 : c273.all (c1501 12) = true := by rw [c276]; exact expand_refute c605.dom c605.target c605.other c605.pairs c605.guard 9 c275 c278 c280
abbrev c285 := ((c290.drop 5).take 1)
abbrev c327 : W := ⟨1090789313,0xfffffc000000000000000000000000000fffffc00000fffffffffffffffffffffffffffc00000,0x1018404061010184040610101840406101018404061010184040610101840406101018404061,0xfefe78000000000000000000000000000fefe7800000fefe7bfbf9efefe7bfbf9efefe7800000,0xfefe78040610101840406101018404061fefe7804061fefe7bfbf9efefe7bfbf9efefe7804061,0x1000040000000,0,0x1000040000000⟩
abbrev c287 : List St := [⟨1090789313,0x21861860820820,[c327,c322,c328,c329,c330,c332,c333,c334,c335,c324]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c288 : c285 = c287 := by decide +kernel
abbrev c289 := c287.flatMap (kidsL c605.dom c605.pairs c605.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c291 : c287.all (fun s => !isGoalW c605.target s.ws) = true := by decide +kernel
abbrev c293 := (c289.take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c294 : c293.all (c1501 11) = true := by decide +kernel
abbrev c295 := ((c289.drop 9).take 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c296 : c295.all (c1501 11) = true := by decide +kernel
abbrev c297 := (c289.drop 19)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c298 : c297.all (c1501 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c292 : c289.all (c1501 11) = true := (all_first c289 (c1501 11) 9 c294 (all_next c289 (c1501 11) 9 10 c296 c298))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c286 : c285.all (c1501 12) = true := by rw [c288]; exact expand_refute c605.dom c605.target c605.other c605.pairs c605.guard 9 c287 c291 c292
abbrev c299 := ((c290.drop 6).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c300 : c299.all (c1501 12) = true := by decide +kernel
abbrev c302 := ((c290.drop 9).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c303 : c302.all (c1501 12) = true := by decide +kernel
abbrev c304 := ((c290.drop 10).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c305 : c304.all (c1501 12) = true := by decide +kernel
abbrev c306 := ((c290.drop 12).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c307 : c306.all (c1501 12) = true := by decide +kernel
abbrev c308 := ((c290.drop 16).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c309 : c308.all (c1501 12) = true := by decide +kernel
abbrev c310 := ((c290.drop 17).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c311 : c310.all (c1501 12) = true := by decide +kernel
abbrev c313 := ((c290.drop 18).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c314 : c313.all (c1501 12) = true := by decide +kernel
abbrev c315 := ((c290.drop 20).take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c316 : c315.all (c1501 12) = true := by decide +kernel
abbrev c317 := (c290.drop 28)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c318 : c317.all (c1501 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c312 : c290.all (c1501 12) = true := (all_first c290 (c1501 12) 1 c320 (all_next c290 (c1501 12) 1 1 c270 (all_next c290 (c1501 12) 2 2 c272 (all_next c290 (c1501 12) 4 1 c274 (all_next c290 (c1501 12) 5 1 c286 (all_next c290 (c1501 12) 6 3 c300 (all_next c290 (c1501 12) 9 1 c303 (all_next c290 (c1501 12) 10 2 c305 (all_next c290 (c1501 12) 12 4 c307 (all_next c290 (c1501 12) 16 1 c309 (all_next c290 (c1501 12) 17 1 c311 (all_next c290 (c1501 12) 18 2 c314 (all_next c290 (c1501 12) 20 8 c316 c318)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c257 : c1525.all (c1501 13) = true := by rw [c279]; exact expand_refute c605.dom c605.target c605.other c605.pairs c605.guard 10 c268 c301 c312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c247 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := singleRoot (d := c605) (bc c248 (bc c249 (bc c250 (bc c251 (bc c252 (bc c253 (bc c254 (bc c255 (bc c256 ball_nil))))))))) (by decide +kernel) c257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c337 : SubRefuteFrom 30534649628 (inpA 4093) 8 := c1322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c338 : SubRefuteFrom 57797512565 (inpA 4093) 8 := transportA (M' := 988520506) (A' := inpA 3583) [(24,22),(26,16),(34,25),(30,19),(32,13),(35,1),(4,29),(0,23),(2,17),(10,27),(6,21),(8,15),(11,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c339 : SubRefuteFrom 46903593664 (inpA 4093) 8 := transportA (M' := 29451202560) (A' := inpA 4091) [(23,22),(29,28),(35,34),(6,12),(9,15),(11,16),(7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c340 : SubRefuteFrom 1022365500 (inpA 4093) 8 := transportA (M' := 1006882620) (A' := inpA 3583) [(10,28),(22,16),(21,4),(22,11),(21,29),(20,17),(23,5),(4,8),(11,26),(5,14),(5,2),(10,9),(9,27),(8,15),(11,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c341 : SubRefuteFrom 25087968704 (inpA 4093) 8 := transportA (M' := 988520506) (A' := inpA 3583) [(18,28),(20,16),(28,4),(24,25),(28,19),(26,13),(25,1),(30,29),(34,23),(32,17),(31,5),(6,27),(10,21),(8,15),(7,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c342 : SubRefuteFrom 3670912 (inpA 4093) 4 := transportA (M' := 99864) (A' := inpA 3583) [(21,10),(20,16),(19,4),(8,15),(7,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c343 : SubRefuteFrom 6125015 (inpA 4093) 8 := transportA (M' := 988520506) (A' := inpA 3583) [(18,28),(20,16),(0,25),(4,19),(2,13),(12,29),(16,23),(14,17),(13,5),(6,27),(10,21),(8,15),(7,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c344 : SubRefuteFrom 822086720 (inpA 4093) 4 := transportA (M' := 99864) (A' := inpA 3583) [(28,10),(24,16),(29,4),(10,9),(6,15),(11,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c345 : SubRefuteFrom 26843649625 (inpA 4093) 6 := transportA (M' := 460173312) (A' := inpA 3583) [(9,18),(3,24),(9,12),(0,22),(4,28),(3,16),(30,19),(34,25),(33,13),(6,21),(10,27),(9,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1059
abbrev c606 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820,0x26a24a24924924,13,[(30534649628,9),(57797512565,9),(46903593664,9),(1022365500,9),(25087968704,9),(3670912,5),(6125015,9),(822086720,5),(26843649625,7)],inpA 4093⟩
abbrev c1502 (k : Nat) (s : St) : Bool := !noptF c606.dom c606.target c606.other c606.pairs c606.guard k s.ls s.pz s.ws
abbrev c1526 := singleStarts c606
abbrev c356 : W := ⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x40041001000,0,0x40041001000⟩
abbrev c357 : W := ⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,0x40041041040,0,0x40041041040⟩
abbrev c359 : W := ⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x1040000000041,0,0x1040000000041⟩
abbrev c360 : W := ⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1001040000000,0,0x1001040000000⟩
abbrev c361 : W := ⟨0xfc0000000,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x41040040000,0,0x41040040000⟩
abbrev c362 : W := ⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,1074003969,0,1074003969⟩
abbrev c363 : W := ⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x1040000040041,0,0x1040000040041⟩
abbrev c364 : W := ⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x1040000001000,0,0x1040000001000⟩
abbrev c365 : W := ⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,0x41001000040,0,0x41001000040⟩
abbrev c366 : W := ⟨0x410410410,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,1073745920,0,1073745920⟩
abbrev c358 : W := ⟨0x820820820,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1001041000001,0,0x1001041000001⟩
abbrev c348 : List St := [⟨0,0x21860860820820,[c356,c357,c359,c360,c361,c362,c363,c364,c365,c366,c358]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c349 : c1526 = c348 := by decide +kernel
abbrev c350 := c348.flatMap (kidsL c606.dom c606.pairs c606.guard 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c351 : c348.all (fun s => !isGoalW c606.target s.ws) = true := by decide +kernel
abbrev c353 := (c350.take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c354 : c353.all (c1502 12) = true := by decide +kernel
abbrev c355 := (c350.drop 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c347 : c355.all (c1502 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c352 : c350.all (c1502 12) = true := (all_first c350 (c1502 12) 5 c354 c347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c346 : c1526.all (c1502 13) = true := by rw [c349]; exact expand_refute c606.dom c606.target c606.other c606.pairs c606.guard 10 c348 c351 c352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c336 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := singleRoot (d := c606) (bc c337 (bc c338 (bc c339 (bc c340 (bc c341 (bc c342 (bc c343 (bc c344 (bc c345 ball_nil))))))))) (by decide +kernel) c346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c368 : SubRefuteFrom 26843648025 (inpA 4094) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(12,21),(34,1),(30,19),(33,13),(0,22),(3,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c369 : SubRefuteFrom 1022365500 (inpA 4094) 8 := transportA (M' := 1006882620) (A' := inpA 4091) [(27,28),(9,10),(22,3),(21,4),(20,2),(23,5),(4,15),(3,16),(2,14),(5,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c370 : SubRefuteFrom 6922266 (inpA 4094) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(15,19),(3,22),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c371 : SubRefuteFrom 20406075411 (inpA 4094) 6 := transportA (M' := 6922266) (A' := inpA 3071) [(0,3),(18,21),(30,15),(34,1),(30,19),(31,13),(0,22),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c372 : SubRefuteFrom 5059795 (inpA 4094) 7 := transportA (M' := 956534841) (A' := inpA 4031) [(22,16),(18,28),(19,4),(10,15),(6,27),(7,3),(16,17),(4,29),(13,5),(4,12),(1,24),(1,0)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c373 : SubRefuteFrom 715825194 (inpA 4094) 6 := transportA (M' := 872631604) (A' := inpA 4091) [(27,28),(25,26),(21,10),(19,8),(23,11),(15,4),(13,2),(3,16),(1,14),(5,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c374 : SubRefuteFrom 1864135 (inpA 4094) 6 := transportA (M' := 872631604) (A' := inpA 4091) [(18,28),(20,26),(19,29),(6,10),(7,11),(12,4),(13,5),(0,16),(2,14),(1,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1051
abbrev c607 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820,0x269a59a6926,13,[(26843648025,7),(1022365500,9),(6922266,7),(20406075411,7),(5059795,8),(715825194,7),(1864135,7)],inpA 4094⟩
abbrev c1503 (k : Nat) (s : St) : Bool := !noptF c607.dom c607.target c607.other c607.pairs c607.guard k s.ls s.pz s.ws
abbrev c1527 := singleStarts c607
abbrev c389 : W := ⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,1074008065,0,1074008065⟩
abbrev c390 : W := ⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,262208,0,262208⟩
abbrev c392 : W := ⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,1,0,1⟩
abbrev c393 : W := ⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1001041001,0,0x1001041001⟩
abbrev c394 : W := ⟨0xfc0000000,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x1041001040,0,0x1041001040⟩
abbrev c395 : W := ⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,1073745984,0,1073745984⟩
abbrev c396 : W := ⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,65,0,65⟩
abbrev c397 : W := ⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,1090785281,0,1090785281⟩
abbrev c398 : W := ⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,0x1001040000,0,0x1001040000⟩
abbrev c399 : W := ⟨0x410410410,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x1040000000,0,0x1040000000⟩
abbrev c391 : W := ⟨0x820820820,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x1001041001,0,0x1001041001⟩
abbrev c381 : List St := [⟨0,0x21860820820,[c389,c390,c392,c393,c394,c395,c396,c397,c398,c399,c391]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c382 : c1527 = c381 := by decide +kernel
abbrev c383 := c381.flatMap (kidsL c607.dom c607.pairs c607.guard 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c384 : c381.all (fun s => !isGoalW c607.target s.ws) = true := by decide +kernel
abbrev c386 := (c383.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c387 : c386.all (c1503 12) = true := by decide +kernel
abbrev c388 := ((c383.drop 4).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c376 : c388.all (c1503 12) = true := by decide +kernel
abbrev c377 := ((c383.drop 9).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c378 : c377.all (c1503 12) = true := by decide +kernel
abbrev c379 := (c383.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c380 : c379.all (c1503 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c385 : c383.all (c1503 12) = true := (all_first c383 (c1503 12) 4 c387 (all_next c383 (c1503 12) 4 5 c376 (all_next c383 (c1503 12) 9 4 c378 c380)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c375 : c1527.all (c1503 13) = true := by rw [c382]; exact expand_refute c607.dom c607.target c607.other c607.pairs c607.guard 10 c381 c384 c385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c367 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := singleRoot (d := c607) (bc c368 (bc c369 (bc c370 (bc c371 (bc c372 (bc c373 (bc c374 ball_nil))))))) (by decide +kernel) c375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c401 : SubRefuteFrom 16361718720 (inpA 4095) 8 := transportA (M' := 1006882620) (A' := inpA 4095) [(21,28),(18,27),(20,26),(19,29),(6,10),(6,9),(7,11),(33,16),(30,15),(32,14),(31,17),(27,4),(24,3),(26,2),(25,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c402 : SubRefuteFrom 27263078425 (inpA 4095) 7 := c1096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c404 : SubRefuteFrom 869010624 (inpA 4095) 7 := transportA (M' := 27263078425) (A' := inpA 4095) [(22,16),(25,34),(29,4),(18,12),(22,24),(19,30),(23,0),(6,15),(10,27),(7,33),(11,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c405 : SubRefuteFrom 460173339 (inpA 4095) 8 := c1434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c406 : SubRefuteFrom 1022365500 (inpA 4095) 8 := transportA (M' := 1006882620) (A' := inpA 4095) [(22,16),(21,15),(20,14),(23,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c407 : SubRefuteFrom 1006882620 (inpA 4095) 8 := c1334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c408 : SubRefuteFrom 755161920 (inpA 4095) 6 := transportA (M' := 460173312) (A' := inpA 4095) [(9,21),(6,18),(11,22),(8,19),(29,28),(26,25),(17,16),(14,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c409 : SubRefuteFrom 44711283305 (inpA 4095) 6 := transportA (M' := 44722028585) (A' := inpA 4095) [(6,18),(9,21),(11,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c410 : SubRefuteFrom 26850100825 (inpA 4095) 6 := transportA (M' := 460173312) (A' := inpA 4095) [(6,21),(0,22),(30,19),(10,27),(22,24),(4,28),(34,25),(9,15),(21,12),(3,16),(33,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c411 : SubRefuteFrom 511182720 (inpA 4095) 6 := transportA (M' := 460173312) (A' := inpA 4095) [(9,21),(10,18),(7,22),(8,19),(21,27),(22,24),(19,28),(20,25),(27,15),(28,12),(25,16),(26,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c403 : SubRefuteFrom 15208122 (inpA 4095) 6 := transportA (M' := 44722028585) (A' := inpA 4095) [(22,24),(9,18),(19,30),(11,0),(10,27),(9,21),(7,33),(11,3),(4,29),(3,23),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) c1060
abbrev c608 : SearchData := ⟨0xfffffffff,2016188240,0xf87d368af,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820820,0x269a69a6924925964,13,[(16361718720,9),(27263078425,8),(869010624,8),(460173339,9),(1022365500,9),(1006882620,9),(755161920,7),(44711283305,7),(26850100825,7),(511182720,7),(15208122,7)],inpA 4095⟩
abbrev c1504 (k : Nat) (s : St) : Bool := !noptF c608.dom c608.target c608.other c608.pairs c608.guard k s.ls s.pz s.ws
abbrev c1528 := singleStarts c608
abbrev c541 : W := ⟨63,4194303,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f,4194272,0x7c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007ffffe0,0x40001000001001,0,0x40001000001001⟩
abbrev c542 : W := ⟨4032,0x3fffffffffffffffffffffc00000,0x18000060000180000600001800006000018000060000180000600001800006000018000060,0x3fff9ffffe7ffff9ffffe7c00000,0x18000060000180000600001800006000018000060000183fff9ffffe7ffff9ffffe7c00060,262208,0,262208⟩
abbrev c552 : W := ⟨258048,0x3ffffffffffc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e0000780001e0000780001e0000780001e0000780,0x3ff87fffe1fc000000000000000000000000000,0x1e0000780001e0000780001e0000780001e03ff87fffe1fc00780001e0000780001e0000780,0x1041040001001001,0,0x1041040001001001⟩
abbrev c553 : W := ⟨16515072,0xffffffffffffffffc00000000000000000000000000000000000000,0xe0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e00003800,0xff1ffffc7ffff1ffc00000000000000000000000000000000000000,0xe0000380000e00003800ff1ffffc7ffff1ffc0380000e0000380000e0000380000e00003800,0x41040000040,0,0x41040000040⟩
abbrev c554 : W := ⟨1056964608,0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000,0x700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c000,0x3e3ffff8ffffe3fff0000000000000000000000000000000000000000000000000000000,0x70003e3ffff8ffffe3fff0700001c0000700001c0000700001c0000700001c0000700001c000,0x1001000000000000,0,0x1001000000000000⟩
abbrev c555 : W := ⟨0xfc0000000,0xfffffc00000000000000000000000000000000000000000000000000000000000000000000000,0xf80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x7fffc00000000000000000000000000000000000000000000000000000000000000000000000,0x7ffffe0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000,0x1040001041041000,0,0x1040001041041000⟩
abbrev c556 : W := ⟨1090785345,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffc00000,0x1000404001010004040010100040400101000404001010004040010100040400101000404001,0xfefff8000000000000000000000000000fefff800000fefff80000000000000000fefff800000,0xfefff8040010100040400101000404001fefff804001fefff80400101000404001fefff804001,0x1040000041000000,0,0x1040000041000000⟩
abbrev c557 : W := ⟨2181570690,0x3fffff00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a20a0288280a2,0x3d7f5d00000000000000000000000000000000000000000000,0xa0288280a20a0288280a20a028bd7f5d0a0288280a20a0288280a20a0288280a20a0288280a2,0x1041041000040,0,0x1041041000040⟩
abbrev c558 : W := ⟨4363141380,0x3fffff00000000000,0x14241050904142410509041424105090414241050904142410509041424105090414241050904,0x3af6fb00000000000,0x1424105090414241050904142410509041424105090414241050904142413af6fb14241050904,0x1001040000041040,0,0x1001040000041040⟩
abbrev c559 : W := ⟨8726282760,0x3ffffffffffc00000000003fffff00000000000fffffc0000000000000000,0x20002080008200020800082000208000820002080008200020800082000208000820002080008,0x37fff7dfffdc000000000037fff700000000000dfffdc0000000000000000,0x200020800082000237fff7dfffdc800082000237fff720002080008dfffdc8000820002080008,4096,0,4096⟩
abbrev c543 : W := ⟨0x410410410,0xfffffc000000000000000000000000000000003fffff00000000000000003fffff,0x40480101200404801012004048010120040480101200404801012004048010120040480101200,0xbfb7fc000000000000000000000000000000002fedff00000000000000002fedff,0x40480101200bfb7fd012004048010120040480101200404802fedff40480101200404802fedff,0x41000000001,0,0x41000000001⟩
abbrev c544 : W := ⟨0x820820820,0x3fffff000000000000000000000000000000000000000000000000000000000000000000,0x80914202450809142024508091420245080914202450809142024508091420245080914202450,0x1fdbaf000000000000000000000000000000000000000000000000000000000000000000,0x809141fdbaf809142024508091420245080914202450809142024508091420245080914202450,0x41000000040041,0,0x41000000040041⟩
abbrev c453 : List St := [⟨0,0x21861861820820820,[c541,c542,c552,c553,c554,c555,c556,c557,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c464 : c1528 = c453 := by decide +kernel
abbrev c475 := c453.flatMap (kidsL c608.dom c608.pairs c608.guard 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c486 : c453.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c508 := (c475.take 1)
abbrev c545 : W := ⟨1056964671,0x3ffffffffffffffff00000000000000000000000000000000000000000000000003fffff,0x7007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f,0x3e3fe0f8ff83e3fe000000000000000000000000000000000000000000000000003e3fe0,0x7007fe3fe0f8ff83e3fe007007c1c01f07007c1c01f07007c1c01f07007c1c01f07007fe3fe0,0,0,0⟩
abbrev c530 : List St := [⟨1056964671,0x20860861820820820,[c545,c554,c542,c552,c553,c555,c556,c557,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c413 : c508 = c530 := by decide +kernel
abbrev c424 := c530.flatMap (kidsL c608.dom c608.pairs c608.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c435 : c530.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c447 := (c424.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c448 : c447.all (c1504 11) = true := by decide +kernel
abbrev c449 := ((c424.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c450 : c449.all (c1504 11) = true := by decide +kernel
abbrev c451 := ((c424.drop 3).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c452 : c451.all (c1504 11) = true := by decide +kernel
abbrev c454 := ((c424.drop 8).take 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c455 : c454.all (c1504 11) = true := by decide +kernel
abbrev c456 := (c424.drop 18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c457 : c456.all (c1504 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c446 : c424.all (c1504 11) = true := (all_first c424 (c1504 11) 2 c448 (all_next c424 (c1504 11) 2 1 c450 (all_next c424 (c1504 11) 3 5 c452 (all_next c424 (c1504 11) 8 10 c455 c457))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c519 : c508.all (c1504 12) = true := by rw [c413]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 9 c530 c435 c446
abbrev c458 := ((c475.drop 1).take 1)
abbrev c546 : W := ⟨1090785407,0xfffffc000000000000000000000000000fffffc00000fffffc0000000000000000fffffffffff,0x1007c0401f01007c0401f01007c0401f01007c0401f01007c0401f01007c0401f01007c0401f,0xfeff80000000000000000000000000000feff8000000feff800000000000000000feff83fbfe0,0xfeff800401f01007c0401f01007c0401ffeff800401ffeff800401f01007c0401ffeff83fbfe0,0x40000000000000,0,0x40000000000000⟩
abbrev c460 : List St := [⟨1090785407,0x21861861820820820,[c546,c542,c552,c553,c554,c555,c557,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c461 : c458 = c460 := by decide +kernel
abbrev c462 := c460.flatMap (kidsL c608.dom c608.pairs c608.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c463 : c460.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c466 := (c462.take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c467 : c466.all (c1504 11) = true := by decide +kernel
abbrev c468 := (c462.drop 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c469 : c468.all (c1504 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c465 : c462.all (c1504 11) = true := (all_first c462 (c1504 11) 9 c467 c469)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c459 : c458.all (c1504 12) = true := by rw [c461]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 9 c460 c463 c465
abbrev c470 := ((c475.drop 2).take 1)
abbrev c547 : W := ⟨2181570751,0x3fffff000000000000000000000000000000000000003fffff,0xa02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf0a02fc280bf,0x3d7f40000000000000000000000000000000000000003d7f40,0xa02fc280bf0a02fc280bf0a02ffd7f400a02fc280bf0a02fc280bf0a02fc280bf0a02ffd7f40,0x1000000000,0,0x1000000000⟩
abbrev c472 : List St := [⟨2181570751,0x21861861820820820,[c547,c542,c552,c553,c554,c555,c556,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c473 : c470 = c472 := by decide +kernel
abbrev c474 := c472.flatMap (kidsL c608.dom c608.pairs c608.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c476 : c472.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c478 := (c474.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c479 : c478.all (c1504 11) = true := by decide +kernel
abbrev c480 := ((c474.drop 3).take 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c481 : c480.all (c1504 11) = true := by decide +kernel
abbrev c482 := (c474.drop 15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c483 : c482.all (c1504 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c477 : c474.all (c1504 11) = true := (all_first c474 (c1504 11) 3 c479 (all_next c474 (c1504 11) 3 12 c481 c483))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c471 : c470.all (c1504 12) = true := by rw [c473]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 9 c472 c476 c477
abbrev c484 := ((c475.drop 3).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c485 : c484.all (c1504 12) = true := by decide +kernel
abbrev c487 := ((c475.drop 8).take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c488 : c487.all (c1504 12) = true := by decide +kernel
abbrev c489 := ((c475.drop 15).take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c490 : c489.all (c1504 12) = true := by decide +kernel
abbrev c491 := ((c475.drop 22).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c492 : c491.all (c1504 12) = true := by decide +kernel
abbrev c493 := ((c475.drop 25).take 1)
abbrev c548 : W := ⟨2130972737,0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000fffffc00000,0x700041c0010700041c0010700041c0010700041c0010700041c0010700041c0010700041c001,0xf8fffbe3ffef8fffbe3ffe00000000000f8fff800000f8fff80000000000000000f8fff800000,0xf8fffbe3ffef8fffbe3ffe0700041c001f8fff81c001f8fff81c0010700041c001f8fff81c001,0x1000000000000000,0,0x1000000000000000⟩
abbrev c495 : List St := [⟨2130972737,0x21861861820820820,[c548,c541,c542,c552,c553,c555,c557,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c496 : c493 = c495 := by decide +kernel
abbrev c498 := c495.flatMap (kidsL c608.dom c608.pairs c608.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c499 : c495.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c501 := (c498.take 1)
abbrev c549 : W := ⟨2130972799,0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000fffffffffff,0x7007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f07007c1c01f,0xf8ff83e3fe0f8ff83e3fe000000000000f8ff8000000f8ff800000000000000000f8ff83e3fe0,0xf8ff83e3fe0f8ff83e3fe007007c1c01ff8ff801c01ff8ff801c01f07007c1c01ff8ff83e3fe0,0,0,0⟩
abbrev c503 : List St := [⟨2130972799,0x20861861820820820,[c549,c548,c542,c552,c553,c555,c557,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c504 : c501 = c503 := by decide +kernel
abbrev c505 := c503.flatMap (kidsL c608.dom c608.pairs c608.guard 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c506 : c503.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c509 := (c505.take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c510 : c509.all (c1504 10) = true := by decide +kernel
abbrev c511 := (c505.drop 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c512 : c511.all (c1504 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c507 : c505.all (c1504 10) = true := (all_first c505 (c1504 10) 5 c510 c512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c502 : c501.all (c1504 11) = true := by rw [c504]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 8 c503 c506 c507
abbrev c513 := ((c498.drop 1).take 1)
abbrev c550 : W := ⟨4278988995,0xffffffffffffffffffffff000003ffffffffffc00000fffffc0000000000000000fffffc00000,0xf028c3c0a30f028c3c0a30f028c3c0a30f028c3c0a30f028c3c0a30f028c3c0a30f028c3c0a3,0xf0fd73c3f5cf0fd73c3f5c000003c3f5cf0fd7000000f0fd700000000000000000f0fd7000000,0xf0fd73c3f5cf0fd73c3f5c0f028fc3f5cf0fd703c0a3f0fd703c0a30f028c3c0a3f0fd703c0a3,0,0,0⟩
abbrev c515 : List St := [⟨4278988995,0x20861861820820820,[c550,c548,c541,c542,c552,c553,c555,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c516 : c513 = c515 := by decide +kernel
abbrev c517 := c515.flatMap (kidsL c608.dom c608.pairs c608.guard 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c518 : c515.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c521 := (c517.take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c522 : c521.all (c1504 10) = true := by decide +kernel
abbrev c523 := (c517.drop 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c524 : c523.all (c1504 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c520 : c517.all (c1504 10) = true := (all_first c517 (c1504 10) 7 c522 c524)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c514 : c513.all (c1504 11) = true := by rw [c516]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 8 c515 c518 c520
abbrev c525 := ((c498.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c526 : c525.all (c1504 11) = true := by decide +kernel
abbrev c527 := ((c498.drop 3).take 1)
abbrev c529 : List St := [⟨2181570751,0x21861861820820820,[c547,c548,c542,c552,c553,c555,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c531 : c527 = c529 := by decide +kernel
abbrev c532 := c529.flatMap (kidsL c608.dom c608.pairs c608.guard 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c533 : c529.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c535 := (c532.take 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c536 : c535.all (c1504 10) = true := by decide +kernel
abbrev c537 := (c532.drop 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c538 : c537.all (c1504 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c534 : c532.all (c1504 10) = true := (all_first c532 (c1504 10) 10 c536 c538)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c528 : c527.all (c1504 11) = true := by rw [c531]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 8 c529 c533 c534
abbrev c539 := (c498.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c540 : c539.all (c1504 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c500 : c498.all (c1504 11) = true := (all_first c498 (c1504 11) 1 c502 (all_next c498 (c1504 11) 1 1 c514 (all_next c498 (c1504 11) 2 1 c526 (all_next c498 (c1504 11) 3 1 c528 c540))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c494 : c493.all (c1504 12) = true := by rw [c496]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 9 c495 c499 c500
abbrev c414 := ((c475.drop 26).take 1)
abbrev c416 : List St := [⟨2130972737,0x20860861820820820,[c548,c554,c541,c542,c552,c553,c555,c557,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c417 : c414 = c416 := by decide +kernel
abbrev c418 := c416.flatMap (kidsL c608.dom c608.pairs c608.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c419 : c416.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c421 := (c418.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c422 : c421.all (c1504 11) = true := by decide +kernel
abbrev c423 := ((c418.drop 3).take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c425 : c423.all (c1504 11) = true := by decide +kernel
abbrev c426 := (c418.drop 14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c427 : c426.all (c1504 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c420 : c418.all (c1504 11) = true := (all_first c418 (c1504 11) 3 c422 (all_next c418 (c1504 11) 3 11 c425 c427))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c415 : c414.all (c1504 12) = true := by rw [c417]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 9 c416 c419 c420
abbrev c428 := ((c475.drop 27).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c429 : c428.all (c1504 12) = true := by decide +kernel
abbrev c430 := ((c475.drop 28).take 1)
abbrev c551 : W := ⟨3204980866,0x3ffffffffffffffff000003fffff00000000000000000000000000000000000000000000,0xf02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a20f02883c0a2,0x3c3f5df0fd77c3f5d000003c3f5d00000000000000000000000000000000000000000000,0xf028bc3f5df0fd77c3f5d0f028bc3f5d0f02883c0a20f02883c0a20f02883c0a20f02883c0a2,0x1000000000000,0,0x1000000000000⟩
abbrev c432 : List St := [⟨3204980866,0x20860861820820820,[c551,c554,c541,c542,c552,c553,c555,c556,c558,c559,c543,c544]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma c433 : c430 = c432 := by decide +kernel
abbrev c434 := c432.flatMap (kidsL c608.dom c608.pairs c608.guard 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c436 : c432.all (fun s => !isGoalW c608.target s.ws) = true := by decide +kernel
abbrev c438 := (c434.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c439 : c438.all (c1504 11) = true := by decide +kernel
abbrev c440 := ((c434.drop 1).take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c441 : c440.all (c1504 11) = true := by decide +kernel
abbrev c442 := (c434.drop 14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c443 : c442.all (c1504 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c437 : c434.all (c1504 11) = true := (all_first c434 (c1504 11) 1 c439 (all_next c434 (c1504 11) 1 13 c441 c443))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c431 : c430.all (c1504 12) = true := by rw [c433]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 9 c432 c436 c437
abbrev c444 := (c475.drop 29)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c445 : c444.all (c1504 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c497 : c475.all (c1504 12) = true := (all_first c475 (c1504 12) 1 c519 (all_next c475 (c1504 12) 1 1 c459 (all_next c475 (c1504 12) 2 1 c471 (all_next c475 (c1504 12) 3 5 c485 (all_next c475 (c1504 12) 8 7 c488 (all_next c475 (c1504 12) 15 7 c490 (all_next c475 (c1504 12) 22 3 c492 (all_next c475 (c1504 12) 25 1 c494 (all_next c475 (c1504 12) 26 1 c415 (all_next c475 (c1504 12) 27 1 c429 (all_next c475 (c1504 12) 28 1 c431 c445)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c412 : c1528.all (c1504 13) = true := by rw [c464]; exact expand_refute c608.dom c608.target c608.other c608.pairs c608.guard 10 c453 c486 c497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c400 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := singleRoot (d := c608) (bc c401 (bc c402 (bc c404 (bc c405 (bc c406 (bc c407 (bc c408 (bc c409 (bc c410 (bc c411 (bc c403 ball_nil))))))))))) (by decide +kernel) c412

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma caseCons {a : ℕ} {l : List ℕ} (h : RootFree 68719476735 (inpA a) 13 (inpA a)) (t : ∀ m ∈ l, RootFree 68719476735 (inpA m) 13 (inpA m)) : ∀ m ∈ a :: l, RootFree 68719476735 (inpA m) 13 (inpA m) := bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) h t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := by
  apply fullRefute
  apply caseCons c0
  apply caseCons c2
  apply caseCons c4
  apply caseCons c6
  apply caseCons c8
  apply caseCons c10
  apply caseCons c12
  apply caseCons c14
  apply caseCons c16
  apply caseCons c18
  apply caseCons c20
  apply caseCons c22
  apply caseCons c24
  apply caseCons c26
  apply caseCons c32
  apply caseCons c34
  apply caseCons c36
  apply caseCons c38
  apply caseCons c40
  apply caseCons c42
  apply caseCons c44
  apply caseCons c56
  apply caseCons c58
  apply caseCons c60
  apply caseCons c62
  apply caseCons c64
  apply caseCons c68
  apply caseCons c70
  apply caseCons c148
  apply caseCons c150
  apply caseCons c152
  apply caseCons c154
  apply caseCons c164
  apply caseCons c166
  apply caseCons c172
  apply caseCons c174
  apply caseCons c176
  apply caseCons c178
  apply caseCons c180
  apply caseCons c182
  apply caseCons c184
  apply caseCons c186
  apply caseCons c191
  apply caseCons c243
  apply caseCons c245
  apply caseCons c247
  apply caseCons c336
  apply caseCons c367
  apply caseCons c400
  exact ball_nil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2016188240 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (2016188240 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124693__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
    ⟨.or, [9, 1]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [19, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.and, [14, 18]⟩,
    ⟨.or, [17, 22]⟩,
    ⟨.or, [23, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2016188240 (6*i.val+j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩
  simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_124693__k14_aux
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124693__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124693__k14_aux.upper, fun C hf hr _ hrep => PEqualNP.Outside.V_meta_124693__k14_aux.lower C hf hr hrep⟩
