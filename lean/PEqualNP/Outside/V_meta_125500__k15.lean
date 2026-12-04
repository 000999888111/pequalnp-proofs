import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125500__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbe : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbe k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbe k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbe k (insert z av))
def vad : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vad u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vad u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vad u (insert z av0) av)
def vfq (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def va8 (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vfq bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vk : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', va8 bop uop s z s' ∧ vk zs s'
variable {bop uop goal}
theorem vb1 {k n : ℕ} {av : Finset α} (h : vbe bop uop goal k av) (hle : k ≤ n) :
    vbe bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbw {k : ℕ} {av1 av2 : Finset α} (h : vbe bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbe bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va2 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vad bop uop u av0 av1) (hsub : av2 ⊆ av1) : vad bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vdc {u m : ℕ} {av0 av : Finset α}
    (hr : vad bop uop u av0 av) (hb : vbe bop uop goal m av) :
    vbe bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbw hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vb3 {u : ℕ} {av0 av : Finset α} (h : vad bop uop u av0 av) :
    vad bop uop (u + 1) av0 av := Or.inl h
theorem vch {u : ℕ} {av0 av : Finset α} (h : vad bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vad bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vci {u : ℕ} {av0 av : Finset α} (h : vad bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vad bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vad bop uop u av0 s) (hs : va8 bop uop s z s') :
    vad bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va2 (vch hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va2 (vci hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vcx {k : ℕ} {av : Finset α} (h : vbe bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vk bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) :
    vbe bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbw hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbw hb hsub⟩)
theorem v5 {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem vbt (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v5 htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vc3 (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vfq bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def va9 : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vc3 bop uop ls s z s' ∧ va9 z zs s'
variable {bop uop goal}
theorem vm {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : va9 bop uop goal ls zs s) :
    vk bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : va8 bop uop s0 z1 s1) (h2 : va8 bop uop s1 z2 s2)
    (hnot : ¬ vc3 bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, va8 bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, va8 bop uop s0 z2 sm ∧ va8 bop uop sm z1 s2) := by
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
def vdi : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vdi xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vdi xs ys) :
    vdi (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vdi ys xs := by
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
def vz (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, va8 bop uop s0 z sm ∧ vz bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : vz bop uop p s0 s1) (h2 : vz bop uop q s1 s2) :
    vz bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : vz bop uop p s0 s1) (h2 : va8 bop uop s1 z s2) :
    vz bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : vz bop uop p s0 s1) (h2 : vk bop uop goal q s1) :
    vk bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : vz bop uop p s0 s) :
    vad bop uop p.length av0 s := by
  have h0 : vad bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vad bop uop u av0 s1 → vz bop uop p s1 s2 → vad bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vk bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vk bop uop goal ys s') → ¬ vdi ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      vz bop uop pfx s0 s →
      vk bop uop goal sfx s →
      va9 bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vc3 bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, vz bop uop prev_rev.reverse s0 s_prev ∧ va8 bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, vz bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, vz bop uop L s_cur s_prev ∧ va8 bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold vz at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold vz at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, va8 bop uop s_cur u sm ∧ vz bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vad bop uop prev_rev.reverse.length av0 s' :=
            va2 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vk bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbe bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbe bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vdc hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vcx hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vk bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdi ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : vz bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vcz {k : ℕ} {av0 : Finset ℕ} (h : vbe bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, va9 bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vcx h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vk bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vk bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vk bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vk bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vaf {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vfo {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vw (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma v7 (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vdr (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vcs (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vv (x : ℕ) : ve x 0 = x % 64 := by rw [vcs]; simp
lemma vu (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vcs, vcs, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vao (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbs (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbx : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, ve x l + ve y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, ve (x + y) l = ve x l + ve y l := by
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [vv] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vu] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vv, vv, vv, hmod]
      | succ l => rw [vu, vu, vu, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vh : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, ve y l ≤ ve x l) →
    x - y < 64 ^ L ∧ ∀ l < L, ve (x - y) l = ve x l - ve y l := by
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
    have h0 : y % 64 ≤ x % 64 := by simpa [vv] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vu] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, ve b l ≤ ve a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [vv] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vu] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vv, vv, vv, hmod]
    | succ l => rw [vu, vu, vu, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vi : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vi L
def vy (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * vy K rest
lemma vaa : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vi L = vi L ↔ ∀ l < L, 32 ≤ ve x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vi]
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
    unfold vi
    have hm : (32 + 64 * vi L) % 64 = 32 := by omega
    have hd : (32 + 64 * vi L) / 64 = vi L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vv]; exact h0
      | succ l => rw [vu]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vv] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vu] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbg (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    vy K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (vy K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [vy], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold vy
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vv]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vu]
        have hdiv : ((32 + K - p.2) + 64 * vy K rest) / 64 = vy K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vac {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma ve7 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma veb {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma var {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vn (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vfk (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vp (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v0 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbb {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vap {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vb4 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vn M' av (a &&& M')) (hb : vn M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vn M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vp] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vp]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v0] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vap (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vap (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vb5 {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vn M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vn M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbb hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vf (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vr (M' w : ℕ) : vf M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vf; simp
theorem vae {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vk (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vn M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vf M' w = true)).card ≤ zs.length ∧
        vbe (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vf M' target = false := by
      cases h : vf M' target
      · rfl
      · rcases (vr M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vf M' w = true) = ∅ := by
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
    have hinv_rest : ∀ w ∈ rest, vn M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vf M' w = true)).card ≤
          (rest.filter (fun w => vf M' w = true)).card +
          (if vf M' a = true then 1 else 0) + (if vf M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vf M' w = true))
          (rest.filter (fun w => vf M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vf M' w = true)).card ≤
            (if vf M' a = true then 1 else 0) + (if vf M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vf M' w = true)).card =
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vf M' a = true → vf M' b = true → vf M' z = true := by
        intro hfa hfb
        rw [vr] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vp]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v0]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vf M' a = true ∨ vf M' b = true ∨ vf M' z = true
      · have hz_in : vn M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vr M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h0]; left; simp
              · rw [v0, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v0, h1, Nat.or_comm, vap (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vr M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h0]; left; simp
              · rw [v0, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v0, h1, vap (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vr M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vf M' a <;> cases hfb : vf M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vf M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vf M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vf M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vb4 av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' (insert (z &&& M') av) (w &&& M') := by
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
      have hflat_eq : vf M' z = vf M' a := by
        rw [hzeq, Bool.eq_iff_iff, vr, vr, vbb hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vf M' w = true)).card ≤
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vf M' a = true then {a} else ∅)
          (rest.filter (fun w => vf M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vf M' w = true)).card =
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vf M' a = true
      · have hz_in : vn M' av (z &&& M') := by
          rcases (vr M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vb5 hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vc5 (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vc9 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v3 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vc5, vc9]
lemma v2 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vc5, vc9]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v3, v3, v3]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v3, v3, v3]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v2, v2, v2]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v2, v2, v2]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v3, v3]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v2, v2]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vas (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcc (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vas M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vas, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk
abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem vei (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbv (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vfn (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def ved (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vfn ls a b s = true := by
  unfold vfn; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : ved ls a s = true := by
  unfold ved; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def vx (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbi (d : Bool) : vx d [] = 0 := rfl
theorem vaj (d : Bool) (w : W) (ws : List W) : vx d (w :: ws) = (wsep d w) ||| vx d ws := rfl
theorem vdn (d : Bool) (l1 l2 : List W) : vx d (l1 ++ l2) = vx d l1 ||| vx d l2 := by
  induction l1 with
  | nil => simp [vbi]
  | cons x xs ih => simp [vaj, ih, Nat.or_assoc]
theorem vcb (d : Bool) (ws : List W) (r : ℕ) :
    (vx d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbi]
  | cons w ws ih => simp [vaj, ih]
def vbp (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (vx true tl) (fun suf =>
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
def vcq (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbp m60 ws 0 0) true (Nat.beq (vx false ws) m60)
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
def vaz (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vda {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    vaz cell z ws = true := by
  unfold vaz; simp only [brec, memW_eq]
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
theorem vg7 (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vb8 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vcr (target : ℕ) (ws : List W) : vb8 target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vb8]; rfl
    | cons _ _ => simp [vb8]
def vbm (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vcn (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vg6 (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcl (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vcq m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vx false c) m60))
    chkT
def vih (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (vx d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcl m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcl m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcl m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vcl m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vii (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vih m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (vaz cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vii cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vfn ls a.tt b.tt tt)
def vgc (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vgd (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vgc cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vij (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vx d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcl m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vcl m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vik (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vij m60 guard d maxNext sz next a preCut pre post tt pz0)
        (vaz cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vik cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (ved ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vfp (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vb8 target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vgd cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vgd cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vx false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vep (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vb8 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbm target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcn cell target ngoal ws)
            (fun k2 _ => vfp cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vbz (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vx false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vcq m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem ve3 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcl m60 chkT chkS next ls pz c = (vbz m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcl vbz; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vx false c) m60 <;> cases vcq m60 c <;> simp
def va7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vfn ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !vaz cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (vx d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vbz m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vbz m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vbz m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vbz m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vba (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    va7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    va7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vba cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vai (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vba cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vai cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vb9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !ved ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !vaz cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vx d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vbz m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vbz m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def ve9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vb9 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    ve9 cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def ve8 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vx false st0.ws) m60 then vai cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vai cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    ve9 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vc2 {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vg2 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (va7 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vii vih va7 rOfW
  simp only [vei, brec, vg7, vbv, ve3]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vfn ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases vaz cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vc2, hd, Bool.and_assoc]
  · cases vfn ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases vaz cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vc2, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vgc cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vba cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vgc cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vei, brec, brec, ih, vg2, vg2]
    simp only [vba, List.any_append]
    cases (va7 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (va7 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vgd cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vai cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vgd cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vgc cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vei, brec, ih, bInner_eq]
    simp only [vai, List.any_append]
    cases (vba cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vb9 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vik vij vb9
  simp only [vei, brec, vg7, vbv, ve3]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases ved ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases vaz cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vc2, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (ve9 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [ve9, List.any_append]
    cases (vb9 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vfa (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vfp cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vb8 target st0.ws || (ve8 cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vfp ve8
  simp only [vei, vbv, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vx false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va4 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vx (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vcq m60 l else true)
end FastEval
section Soundness
def vc1 (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vc1 w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vc1 w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vc1 w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vc1 w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma v8 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vc1 w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ var hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbs]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := ve7 ha1 hb1
  refine ⟨h1, fun he => (vr _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vav {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v3, v2]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbh {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v3, v2]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va3 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v3, v2]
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
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [vp, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨var ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbs]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve7 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vp]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vac ha.hb.1, fun l hl => ?_⟩
    rw [vao]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := veb u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vp, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [v0, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vac ha.ha.1, fun l hl => ?_⟩
    rw [vao]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := veb u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v0, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨var ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbs]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve7 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v0]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vap (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vap (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v3, v2]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbb (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbb (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      ve (a.c &&& b.c) l ≤ ve zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vao, vbs]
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
lemma vc8 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma v6 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vx true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcb, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va3 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va3 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vag {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vx false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v5 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcb, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbt (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vc8 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vav (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vav (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vk (bopM M) (uopM M) target zs s → s.card = zs.length →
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
    have htcard := v5 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vbt (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vc8 M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vc8 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vc8 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vbt (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vc8 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vcu {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vx true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, v7, v7]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcb, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va3 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va3 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va3 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbp (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, v7]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (vx true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbp (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbp (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbp (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbp (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vei, brec]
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
        rw [v7, Nat.testBit_lor, vav hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v7, Nat.testBit_lor, vw, vbh hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [v7, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [v7, Nat.testBit_lor, vav hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [v7, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [v7, Nat.testBit_lor, vw, vbh hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [v7, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, v7, Nat.testBit_lor, vav hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [v7, Nat.testBit_lor, vw, vbh hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vcu rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [v7, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [v7, Nat.testBit_lor, vav hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, v7, Nat.testBit_lor, vw, vbh hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vcu rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbv, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vcu rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vcu rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma va6 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vcq (2 ^ pairs.length - 1) ws = true := by
  unfold vcq; rw [brec]
  by_cases h0 : Nat.beq (vx false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v5 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vag hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbn {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbm target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vaf hnd h
    simp [vbm, vbv, ha]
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
        · rcases hz.1 with he | he <;> simp [vbm, vbv, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbm, vbv, Bool.or_eq_true, Nat.beq_eq, vw]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbm, vbv, Bool.or_eq_true, Nat.beq_eq, v7]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vaf hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbm, vbv, hx, hae]
lemma vcg {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vcn M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbn hnd h h1
    cases ws with
    | nil => simp [vbm] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vcn, vbm] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbm, vbv, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vcn, vei, vbv, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbm] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v5 h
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
            simp [vcn, vbv, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vcn, vei, vbv, Bool.or_eq_true, Nat.beq_eq, vw, v7, vdr]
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
            simp only [vcn, vei, vbv, Bool.or_eq_true, Nat.beq_eq, vw, v7]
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
def vj (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vj ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vj]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (v8 hwf_w).2 l hl
    simp only [vj, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vj at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbc (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vad (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vn M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vj ws l = 32 + u + k
lemma va0 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbc avM_fn lanes k pz ws)
    (htr : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vi lanes.length = vi lanes.length := by
  rw [vaa lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vn (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vae hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vdc hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb1 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ va7 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vx d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ va7 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vx d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vba cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vba, List.mem_append, List.reverse_nil, vbi, v7, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vba, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaj, v7, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ va7 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vx d l0)) (vx d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ va7 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vx d l0)) (vx d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vai cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vai, List.mem_append, List.reverse_nil, vbi, v7, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vai, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vaj, v7, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vb9 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vx d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ ve9 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, ve9, List.mem_append, List.reverse_nil, vbi, v7, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, ve9, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaj, v7, Nat.or_assoc] using hc
lemma vdd {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vj l1 l = vj l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbc avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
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
    vbc avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := v8 hwf_a
  have hbc_bl := v8 hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vac hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact var (var hwf_a.ha.1 hwf_b.ha.1) (vac hwf_a.hb.1)
    · exact var (vac hwf_a.ha.1) (var hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vao, vbs]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vao]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (veb h1 h2).1
  have hadd := vbx lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vh lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, ve ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ ve ((pz + (a.c &&& b.c)) - nw.c) l ∧
      ve ((pz + (a.c &&& b.c)) - nw.c) l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : ve (a.c &&& b.c) l ≤ ve nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vad (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vn M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vj (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vj ws l = ve a.c l + ve b.c l + vj r l := by
      rw [vdd hperm l]; simp only [vj, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vj (nw :: r) l = ve nw.c l + vj r l := by
      simp only [vj, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vb4 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vb3 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vao, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vch hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vao, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vn (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vr _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h0]; left; simp
            · rw [v0, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v0, h1, Nat.or_comm, vap (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vr _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h0]; left; simp
            · rw [v0, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v0, h1, vap (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vao] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vj (nw :: b :: r) l = ve b.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vj (nw :: a :: r) l = ve a.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vh lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vj (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbc avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbc avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := v8 hwf_a
  have hsub0 := vh lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vad (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vn M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vj (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vj ws l = ve a.c l + vj r l := by
      rw [vdd hperm l]; simp only [vj, List.map_cons, List.sum_cons]
    have hsum_nwr : vj (nw :: r) l = ve a.c l + vj r l := by
      simp only [vj, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vb5 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vb3 hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vci hr_av ha' hz', ?_, by omega⟩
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
    · have hca1' : ve a.c l = 1 := by omega
      have hz_in : vn (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbb (hL_sub _ hmem)]
        rcases (vr _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := vh lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vj (nw :: a :: r) l = ve a.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma ve5 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbc avM_fn lanes (k + 3) pz ws)
    (hpor : va9 (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ ve8 M (2 ^ pairs.length - 1) (vi lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbc avM_fn lanes (k + 2) c.pz c.ws ∧
        va9 (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vm hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vaf hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vm htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v5 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vaa lanes.length pz hinv.1).mp (va0 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vi lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vbz m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vbz; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := va6 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vag hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → vx d cws = m60) →
          ∃ c ∈ vai M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbc avM_fn lanes (k + 2) c.pz c.ws ∧
              va9 (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : vaz M z ws = true :=
          vda hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vfn ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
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
        have hstep_inv' : vbc avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va0 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vaa lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vaa lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := v8 hwf_a; have hbc_bl := v8 hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (v8 hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vh lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vh lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vh lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vh lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : vx d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) (vx d post) = vx d r := by
          simp [r, vdn, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ va7 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) r post isOr := by
          unfold va7
          have hpor' : vfn ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vw, v7, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vw, v7, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : vaz M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vw, v7, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) (vx d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vx d r := by
            rw [hbase_cut, v7, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) (vx d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| vx d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vw, v7, vdr] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| vx d r) m60 = true := by simpa [Nat.beq_eq, vaj] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vx d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, v7, ← hcut, vaj, vaj]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vx d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vx d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, v7, ← hcut, vaj, vaj]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vx d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vai M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vai M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold ve8; simp only [vg6]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vx false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vag hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vfo hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vfk M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vag hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vfo hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v6 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vfk M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v6 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : vaz M z ws = true :=
        vda hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : ved ls a.tt z = true := porOk1_of ls a.tt z (by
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
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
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
      have hcpz_gd : cpz &&& gd = gd := va0 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vaa lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vaa lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := v8 hwf_a
          have hsa := vh lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : vx true cws = m60 := v6 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vx true l0)) (vx true post) = vx true r := by
        simp [r, vdn]
      have hun : ⟨z, cpz, cws⟩ ∈ vb9 M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vx true l0)) r post := by
        unfold vb9
        have hpor' : ved ls a.tt (Nat.xor M a.tt) = true := by simpa [vdr, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : vaz M (Nat.xor M a.tt) ws = true := by simpa [vdr, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vx true l0)) (vx true post)) a.s1 = wsep true nw ||| vx true r := by
          rw [hbase_cut, v7, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| vx true r) m60 = true := by simpa [Nat.beq_eq, vaj] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ ve9 M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ ve9 M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold ve8; simp only [vg6]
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
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbc avM_fn lanes k pz ws →
      va9 (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vep M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vaf hnd hpor
    simp [vep, vcr, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbn hnd (vm hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcg hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vm hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vfp M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vep M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws = true
        have hst := vfa M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vep M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vcr, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := ve5 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vak (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vak tt rest
def vam (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vam tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vc1 (vak tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vak], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vak
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vv]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vak tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vw] using he
      | succ l =>
        rw [vu]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vak tt rest) / 64 =
            vak tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vc1 (vam tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vam], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vam
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vv]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vam tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vw] using he
      | succ l =>
        rw [vu]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vam tt rest) / 64 =
            vam tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vdj {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vj ws l ∧ vj ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vj, vcs], by simp [vj]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := v8 hwf_w
    have hadd := vbx lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vj rest l ∧
      ve w.c l + vj rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vg : ℕ := 19526889332
lemma vfl : vd = 2 ^ NM - 1 := by decide +kernel
lemma v9 (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vfl, Nat.testBit_two_pow_sub_one]
def vgb : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vc7 : List (List Bool) := vgb.map oneRow
def vbq : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbq.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vck (M k : ℕ) : Prop := ¬ vbe (bopM M) (uopM M) (vg &&& M) k (avM M)
def vdm (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vak w.tt lanes) && Nat.beq w.b (vam w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vak w lanes
  let b := vam w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va5 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va5 xs acc else va5 xs (x :: acc)
lemma vdh {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vdm M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vdm at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vw, v7, vdr] at h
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
theorem vab (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vc5, getD_map_row]
theorem vef {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vee {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem vec (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vf5 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, vab, vec]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vef h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vee (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vef h)]; exact hi)
  · rw [vee (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vab, vee (by omega)]; rfl
lemma vfm {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, v9]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vgf {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, v9]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vf6 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vb7 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, vec]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vef h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vn vd av (beh W i))
    (g : Gate) (hg : vf6 g) :
    ∃ z, (vn vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [v9]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [v9]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vb7 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vb7 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vb7 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vb7 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vb7 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vb7 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vab, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vb7 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vfm (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vfm (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vb7 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vgf (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vgf (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vb7 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vab, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vej (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vej gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vej]
  | cons g gs ih => intro W; show vej gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vf6 g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vn vd av (beh W i)) → ∀ o, beh (vej gs W) o = vg →
      vbe (bopM vd) (uopM vd) vg gs.length av := by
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
    · have hinv' : ∀ i, vn vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vf5 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vn vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vf5 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vn vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vf5 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vc7.length = NM := by decide +kernel
lemma vg5 : ∀ w ∈ vc7, w.length = 12 := by decide +kernel
lemma vby : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vc7 i
    Nat.beq x 0 || Nat.beq x vd || (vbq.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vgb.map (fun p => (19526889332 : ℕ).testBit (6 * p.1.val + p.2.val))) = vg := by decide +kernel
def vaq (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vaq i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vaq]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vaq, if_pos h] using h
    · simp only [vaq, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vaq, if_pos h] using h.symm
    · simp only [vaq, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vaq
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vl : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vaq i j (vl xs w)
def vca : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vca xs)
theorem vat (xs : List (Nat × Nat)) (w k : Nat) :
    (vl xs w).testBit k = w.testBit (vca xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vl xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vca xs).surjective k
  simpa only [vat] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a &&& b) = vl xs a &&& vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vat, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a ||| b) = vl xs a ||| vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vat, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a ^^^ b) = vl xs a ^^^ vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vat, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vl xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vat]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbe (bopM m) (uopM m) g k s →
    vbe (bopM (vl xs m)) (uopM (vl xs m))
      (vl xs g) k (s.image (vl xs)) := by
  let f := vl xs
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
def vbd (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbe (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def vdb : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vdb xs (am / 2) else vdb xs (am / 2)
def inpA (am : ℕ) : List ℕ := vdb vbq am
theorem subRefute_of_all {M k : ℕ} (h : vbd M vbq k) : vck M k := h
def vc6 (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ va9 (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vc6 M A K []) :
    vbd M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vcz hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vc4 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbf (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vas M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va5 raw []).map (mkW pairs lanes)
def vcp (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vdm M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vdg (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vcp M target ngoal m60 guard binit K lanes inpw A =
      (vdg M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdm M (vas M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcm : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va5 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va5]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va5, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va5, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vcy : ∀ (xs acc : List ℕ), acc.Nodup → (va5 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va5]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va5, if_pos hc]; exact ih acc h
    · rw [va5, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vct (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbf M target lanes A).map W.tt =
      va5 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem ve4 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vdm M pairs lanes (mkW pairs lanes y) = true := by
  have e : vdm M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vak y lanes) (vak y lanes) && Nat.beq (vam y lanes) (vam y lanes) &&
      Nat.beq (Nat.lor (vak y lanes) (vam y lanes))
        (Nat.lor (vak y lanes) (vam y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbu {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbf M target lanes A) :
    ∃ x ∈ A, w = mkW (vas M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbf, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vcm _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vdg M target ngoal m60 guard binit K lanes = true) :
    vcp M target ngoal m60 guard binit K lanes (vbf M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vct]; exact vcy _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbu hw
    exact ve4 (by rw [vw, vw, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbf M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vct]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcm _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbu hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vfr : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vfr n (Nat.div h 4096)
abbrev vgg (h : ℕ) : List (ℕ × ℕ) := vfr 96 h

theorem vbk : ∀ (L : List ℕ) (am : ℕ), (vdb L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vdb]
    split_ifs
    · exact (vbk xs (am / 2)).cons₂ x
    · exact (vbk xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbq.map (· &&& vd)).Nodup := by decide +kernel
def vg3 (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vaw {Ms Ks K m : ℕ} (h : vg3 Ms Ks K (inpA m) = true) (hL : vbd Ms (inpA m) Ks) :
    vc6 vd (inpA m) K (inpA m) := by
  unfold vg3 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vg &&& Ms ≠ 0 := fun he => by simp [vw, he] at ht0b
  have ht1 : vg &&& Ms ≠ Ms := fun he => by simp [vw, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vm hpor
  have hinv : ∀ w ∈ S, vn Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := vae (M := vd) (M' := Ms)
    (target := vg &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vf Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbq.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbk vbq m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vr _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vb1 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vcp M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbd p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vc4 M req l && va4 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ va9 (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    vc6 M A K req := by
  unfold vcp at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdr,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcc M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vg &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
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
    vdh (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : va9 (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vm hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v5 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbg K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdj hwf_l (by omega)
  have hsub_bi := vh lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbc (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va0 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v6 hpairs hwf_l htr'
      rw [hl, vbi] at h1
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
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va4 m60 guard binit K l = true := by
    unfold va4
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v6 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vag hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va6 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc4 M req l = true := by
    simp only [vc4, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc4 M req l && va4 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vas vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vdg vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbf vd vg [] vbq).sublists.filter (va4 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vc6 vd (inpA m) K (inpA m)) : vbd vd vbq K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbq) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va4 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbf vd vg [] vbq).sublists.filter (va4 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbu (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vw, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vw, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vc6 vd (inpA a) 14 (inpA a)
def vge : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vge,root a):vck vd 14 :=
 subRefute_of_all (coverTop (masks:=vge) (by decide +kernel) ha)
theorem refute_core (main_refute:vck vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vf6 g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (19526889332 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vn vd (avM vd) (beh vc7 i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vc7 i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vc7 i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vg5 (Nat.le_of_not_lt h))
  have hfin : beh (vej C.gates vc7) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vc7; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb1 (to_buildM C.gates hF vby.1 vby.2.1 12 vc7 (avM vd) vg5 hX_len hinv C.output hfin) hs
  rw [← vby.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vck vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (19526889332 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125500__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125500__k15_aux
namespace PEqualNP.Outside.V_meta_125500__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vfq (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vfq (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E := by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y := by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ vfq (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vp,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v0,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbb sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vk (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vk (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vk]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=19526889332+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vfl,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=19526889332 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=19526889332+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vq (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbe (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vea (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ va9 (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va1 {M K : ℕ} {A : List ℕ} (h : vea Q M A K []) :
    vq Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vcz hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vax (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vdm M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc4 M req l && va4 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vep M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vea Q M A K req := by
  unfold vax at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdr,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcc M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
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
    vdh (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : va9 (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vm hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v5 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbg K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdj hwf_l (by omega)
  have hsub_bi := vh lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbc (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va0 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v6 hpairs hwf_l htr'
      rw [hl, vbi] at h1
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
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va4 m60 guard binit K l = true := by
    unfold va4
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v6 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vag hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va6 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc4 M req l = true := by
    simp only [vc4, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc4 M req l && va4 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vep M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vb2 (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vc4 M [] l && p l) = L.filter p := by
  have h : (fun l => vc4 M [] l && p l) = p := by
    funext l; simp [vc4]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va4 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vep M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K := by
  refine va1 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vb2]; exact hRoots
def vbr (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vax Q M target ngoal m60 guard binit K lanes inpw A =
      (vbr Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdm M (vas M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcw {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbr Q M target ngoal m60 guard binit K lanes = true) :
    vax Q M target ngoal m60 guard binit K lanes (vbf M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vct]; exact vcy _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbu hw
    exact ve4 (by rw [vw, vw, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbf M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vct]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcm _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbu hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbr Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : (((vbf M target lanes A).sublists.filter (va4 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vep M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K :=
  prove_submatAV (vcw hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125500__k15_aux
namespace PEqualNP.Outside.V_meta_125500__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbe (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vl (vgg code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vgg code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vk (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vig (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vig d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vig,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vn m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vae sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb1 hb (by omega))
lemma vah (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:vd &&& Ext d=vd)
    (ok:(inpA a).all (fun w=> f (w &&& vd) &&& vd == w &&& vd)=true)
    (eq: (avMA vd (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA vd (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& vd=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vm tr) hok
 have et:vg &&& vd=vg:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125500__k15_aux
namespace PEqualNP.Outside.V_meta_125500__k15_aux
abbrev vd9:=Nat × Nat × List Nat
def vg8 (M T:Nat) (b:vd9):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vq T b.1 b.2.2 b.2.1
def vf7 (M T:Nat) (b:vd9):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vas m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbr T m t (m ^^^ t) q 0 0 k [] &&
 (((vbf m t [] b.2.2).sublists.filter (va4 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vep m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vd9} (h:vf7 M T b=true):vg8 M T b:=by
 simp only [vf7,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vd9) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vk (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vd9} (h:vg8 M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vn b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vr _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vf b.1)).toFinset=xs.toFinset.filter (fun w=>vf b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vf b.1))
  change (xs.filter (vf b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vae hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb1 hv (by omega))
inductive vc0 where
| leaf : vd9 → vc0
| branch : Nat → vc0 → vc0 → vc0
def vdo (M T:Nat):vc0 → Bool
| .leaf b => vf7 M T b
| .branch _ l r => vdo M T l && vdo M T r
def vgo (x:Nat):vc0 → vd9
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vgo x l else vgo x r
lemma goodPick {M T} (t:vc0) (x:Nat) (h:vdo M T t=true):vg8 M T (vgo x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vdo,Bool.and_eq_true] at h
  simp only [vgo];split
  · exact il h.1
  · exact ir h.2
def vic : vc0 → List vd9
 | .leaf x => [x]
 | .branch _ a b => vic a ++ vic b
def vde (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vb8 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbm target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcn cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vfp cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbc avM_fn lanes k pz ws →
      va9 (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vde f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vaf hnd hpor
    simp [vde, vcr, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbn hnd (vm hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcg hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vm hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vfp M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vde f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vm hpor) hle]
        dsimp only
        have hst := vfa M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vde f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vcr, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := ve5 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc4 M req l && va4 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vde f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vea Q M A K req := by
  unfold vax at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdr,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcc M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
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
    vdh (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : va9 (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vm hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v5 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbg K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdj hwf_l (by omega)
  have hsub_bi := vh lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbc (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va0 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v6 hpairs hwf_l htr'
      rw [hl, vbi] at h1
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
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va4 m60 guard binit K l = true := by
    unfold va4
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v6 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vag hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va6 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc4 M req l = true := by
    simp only [vc4, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc4 M req l && va4 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vde f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va4 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vde f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K := by
  refine va1 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vb2]; exact hRoots
theorem vbl {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbr Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : (((vbf M target lanes A).sublists.filter (va4 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vde f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K :=
  prove_submatAVX safe (vcw hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125500__k15_aux
namespace PEqualNP.Outside.V_meta_125500__k15_aux
section
variable {Q:Nat}
end
def vd7 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vd7 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vd7 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vd7 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vd7 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vei,vw] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vf m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbv,vf]
   rw [hh,allowedBeq] at h
   cases hf:vf m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def veg (t:vc0) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vgo x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma veh {M T} {t:vc0} (key:Nat → List W → Nat) (h:vdo M T t=true):
 Safe M T (veg t key):=by
 intro k ws zs nd tr hl
 unfold veg
 rw [vei]
 cases Nat.beq (key k ws) 0
 · let b:=vgo (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
end PEqualNP.Outside.V_meta_125500__k15_aux

namespace PEqualNP.Outside.V_meta_125500__k15_aux
abbrev vgA0 : List Nat := [15,240,546,1092,2184]
abbrev vgA1 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA2 : List Nat := [65551,131312,265984,585728,1052945,2105890,4211780,8423560]
abbrev vgA3 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA4 : List Nat := [992,31744,33825,67650,135300,270600,1015808]
abbrev vgN5 : Nat := 34359738367
abbrev vgN6 : Nat := 1090523137
abbrev vgN7 : Nat := 2181046274
abbrev vgN8 : Nat := 8724185096
abbrev vgN9 : Nat := 1048575
abbrev vgNa : Nat := 8521760
abbrev vgNb : Nat := 68719476735
abbrev vgNc : Nat := 721420288
abbrev vgNd : Nat := 3670016
abbrev vgNe : Nat := 34905131040
abbrev vgNf : Nat := 1073741823
abbrev vds : Nat := 2233928386592
abbrev vdt : Nat := 16515072
abbrev vdu : Nat := 1056964608
abbrev vdv : Nat := 67645734912
abbrev vdw : Nat := 1090785345
abbrev vdx : Nat := 2181570690
abbrev vdy : Nat := 4363141380
abbrev vdz : Nat := 8726282760
abbrev vd0 : Nat := 17452565520
abbrev vd1 : Nat := 68719476799
abbrev vd2 : Nat := 137438957504
abbrev vd3 : Nat := 274878164992
abbrev vd4 : Nat := 549772328960
abbrev vd5 : Nat := 1100568592384
abbrev vd6 : Nat := 2266668990464
abbrev vel : Nat := 9223372036854775807
abbrev veq : Nat := 2148016130
abbrev ver : Nat := 4294967295
abbrev ves : Nat := 46170898432
abbrev vet : Nat := 2181570560
abbrev veu : Nat := 1090785280
abbrev vev : Nat := 2148007938
abbrev vew : Nat := 28991029248
abbrev vex : Nat := 9150170671482912
abbrev vey : Nat := 69810262081
abbrev vez : Nat := 139620524162
abbrev ve0 : Nat := 279241048324
abbrev ve1 : Nat := 558482096648
abbrev ve2 : Nat := 1116964193296
abbrev vfd : Nat := 1090519041
abbrev vfe : Nat := 46892494891
abbrev vff : Nat := 2332074016
abbrev vfg : Nat := 545392672
abbrev vfh : Nat := 15032385536
abbrev vfi : Nat := 29444124699
abbrev vfj : Nat := 19511943184
abbrev vfu : Nat := 2181046400
abbrev vfv : Nat := 8726282240
abbrev vfw : Nat := 2181562368
abbrev vfx : Nat := 17452498944
abbrev vfy : Nat := 16106127360
abbrev vf8 : Nat := 20401094656
abbrev vf9 : Nat := 18446744073709551615
abbrev vgp : Nat := 17196646448
abbrev vgq : Nat := 17448370192
abbrev vgr : Nat := 17179902000
abbrev vgs : Nat := 1152921504606846975
abbrev vgt : Nat := 15036055566
abbrev vgu : Nat := 19501416448
abbrev vgv : Nat := 17452498960
abbrev vgw : Nat := 15036112910
abbrev vgx : Nat := 32212254720
abbrev vgy : Nat := 16110120975
abbrev vgz : Nat := 4398046511103
abbrev vg9 : Nat := 72057594037927935
abbrev vgFullK : Nat := 14
abbrev vdk := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vdk) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vcj (d K : Nat) (A : List Nat) (L : List vdk) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v4 {d : Nat} {A : List Nat} {L : List vdk}
    (checked : vcj d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcj,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vig
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vcf {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vgFreeRoots (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vas M T (List.range NM)).length-1
  let guard := vi L.length
  let init := vy K L
  (((vbf M T L A).sublists.filter (va4 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev ve6 (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (ve8 M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vep M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vg4 (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vb8 target s.ws) = true)
    (h2 : (L.flatMap (ve8 cell m60 guard (k + 2))).all
      (fun (s : St) => !vde f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vde f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vfp cell target m60 guard (k + 2) (vde f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vfp cell target m60 guard (k+2) (vde f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vfa]
  have hng : vb8 target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (ve8 cell m60 guard (k + 2) s).any (fun c => vde f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (ve8 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vdl (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vde f M T (M^^^T) bits guard K s.ls s.pz s.ws
def vd8 (f : vd9 → Nat) (entries : List vd9) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def vgPacked31 (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (sumgrade (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vgMark31 (tree : vc0) : Nat → List W → Nat :=
  let a := vic tree
  let col := fun i => vd8 (fun b => b.2.2.getD i 0) a
  stT (vd8 (fun _ => 1) a) fun rep =>
  stT (vd8 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (vd8 (fun e => e.2.1) a) (vgPacked31 rep mask p q r s t)

def vgEarlyLoop (top rep mask p q r s t hi : Nat) : List W → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat)
    (fun hits score => Nat.land (Nat.shiftRight hits (top - 10)) score)
    (fun w _ next hits score =>
      stT (Nat.land mask (Nat.mul w.tt rep)) fun v =>
      stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
      stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
      stT (Nat.land hits (Nat.lor (Nat.lor flat good) (Nat.sub hi (Nat.xor v t)))) fun live =>
        Bool.rec (motive := fun _ => Nat)
          (next live (Nat.add score (Nat.shiftRight (Nat.land hi flat) top))) 0
          (Nat.beq live 0))

def vce (top rep mask p q r s t lb kj : Nat) (ws : List W) : Nat :=
  stT (Nat.shiftLeft rep top) fun hi =>
    vgEarlyLoop top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 kj)))

abbrev vay := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vcd {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vay) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vft (pitch i : Nat) (d : vay) : vd9 :=
  vcd (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vb0 (pitch : Nat) (d : vay) : Nat → Nat → Nat → vc0
  | 0, l, _ => .leaf (vft pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vft pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vb0 pitch d k l mid) (vb0 pitch d k mid r)

abbrev vco (pitch count height : Nat) (d : vay) :=
  vb0 pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbw trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vo {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 45108338730 2158010400 [172032,11010048,45097156608,veq,34368258080] 8 := va (Q:=2158010400) (M:=45108338730) (A:=[172032,11010048,45097156608,veq,34368258080]) (K:=8) (target:=2158010400) (ngoal:=42950328330) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU4 : V 45801971754 2315296800 [42,172032,704643072,vgN7,vgN8] 7 := va (Q:=2315296800) (M:=45801971754) (A:=[42,172032,704643072,vgN7,vgN8]) (K:=7) (target:=2315296800) (ngoal:=43486674954) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU5 : V 46892318763 2332033056 [43,vgNc,vfd,2181038082,8724152328] 7 := va (Q:=2332033056) (M:=46892318763) (A:=[43,vgNc,vfd,2181038082,8724152328]) (K:=7) (target:=2332033056) (ngoal:=44560285707) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU6 : V 53435633713 vgp [49,200704,52613349376,vgN6,vgq] 7 := va (Q:=vgp) (M:=53435633713) (A:=[49,200704,52613349376,vgN6,vgq]) (K:=7) (target:=vgp) (ngoal:=36238987265) (m60:=ver) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU8 : V vfe vff [43,176128,vgNc,vgN6,vgN7,vgN8] 9 := va (Q:=vff) (M:=vfe) (A:=[43,176128,vgNc,vgN6,vgN7,vgN8]) (K:=9) (target:=vff) (ngoal:=44560420875) (m60:=vel) (guard:=133152) (binit:=137313) (lanes:=[(45801971754,8),(46892318763,8),(46171074603,8)]) (by decide +kernel) (bc (vo rfl vgU4) (bc (vo rfl vgU5) (bc (vb 0xd0410df10e1590513e345d160444762764 vgU6 rfl) vc))) (by decide +kernel)
lemma vgU9 : V 511 85 [7,56,73,292,448] 6 := va (Q:=85) (M:=511) (A:=[7,56,73,292,448]) (K:=6) (target:=85) (ngoal:=426) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU10 : V 61203517497 vgr [57,233472,1073745921,8589967368,17179934736] 6 := va (Q:=vgr) (M:=61203517497) (A:=[57,233472,1073745921,8589967368,17179934736]) (K:=6) (target:=vgr) (ngoal:=44023615497) (m60:=ver) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vil : V 62159585337 17330864176 [57,956301312,vfd,8724152328,17448304656] 6 := va (Q:=17330864176) (M:=62159585337) (A:=[57,956301312,vfd,8724152328,17448304656]) (K:=6) (target:=17330864176) (ngoal:=44828721161) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU13 : V 60129771576 vgr [56,229376,8589967368,17179934736] 5 := va (Q:=vgr) (M:=60129771576) (A:=[56,229376,8589967368,17179934736]) (K:=5) (target:=vgr) (ngoal:=42949869576) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU17 : V 62159818809 17330896944 [57,233472,956301312,vgN6,vgN8,vgq] 9 := va (Q:=17330896944) (M:=62159818809) (A:=[57,233472,956301312,vgN6,vgN8,vgq]) (K:=9) (target:=17330896944) (ngoal:=44828921865) (m60:=vgs) (guard:=vgNe) (binit:=37086963874) (lanes:=[(61203517497,7),(62159585337,7),(61069295672,7),(53435433009,6),(688033833,7),(27263078400,7)]) (by decide +kernel) (bc (vo rfl vgU10) (bc (vo rfl vil) (bc (vb 19661895960113837922 vil rfl) (bc (vb 1193606262417314 vgU13 rfl) (bc (vb 0x605e09911a00518e1d220d19001c vgU9 rfl) (bc (vb 0x1105d0990de11a16318e1d220d1901830061df11c101044062 vgU9 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU18 : V 64340865083 19511943216 [59,241664,989855744,vgN6,vgN7,vgN8,vgq] 11 := va (Q:=19511943216) (M:=64340865083) (A:=[59,241664,989855744,vgN6,vgN7,vgN8,vgq]) (K:=11) (target:=19511943216) (ngoal:=44828921867) (m60:=0x7ffffffffffffffffffffffff) (guard:=vfg) (binit:=562440354) (lanes:=[(62277263418,9),(55616471091,9),(63250104378,9),(vfe,10),(62159818809,10)]) (by decide +kernel) (bc (vb 94603758930552243555 vgU0 rfl) (bc (vb 0x240520c111835a3d941d05e4d15633e07a2 vgU0 rfl) (bc (vb 0x520e411835a3dc41d05e4d15633e0 vgU0 rfl) (bc (vo rfl vgU8) (bc (vo rfl vgU17) vc))))) (by decide +kernel)
lemma vgU19 : V 46892497600 2332076608 [2752,176128,ves,1090523200,vfu,8724185600] 8 := va (Q:=2332076608) (M:=46892497600) (A:=[2752,176128,ves,1090523200,vfu,8724185600]) (K:=8) (target:=2332076608) (ngoal:=44560420992) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU20 : V 688036457 151030368 [41,2624,167936,16781377,134251016] 7 := va (Q:=151030368) (M:=688036457) (A:=[41,2624,167936,16781377,134251016]) (K:=7) (target:=151030368) (ngoal:=537006089) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vbo : V 511 94 [56,146,292,448] 7 := va (Q:=94) (M:=511) (A:=[56,146,292,448]) (K:=7) (target:=94) (ngoal:=417) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU24 : V 721596459 184590368 [43,176128,16781313,33562626,134250504] 7 := va (Q:=184590368) (M:=721596459) (A:=[43,176128,16781313,33562626,134250504]) (K:=7) (target:=184590368) (ngoal:=537006091) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU25 : V 38168309795 2197823520 [35,143360,37580963840,vgN6,vgN7] 7 := va (Q:=2197823520) (M:=38168309795) (A:=[35,143360,37580963840,vgN6,vgN7]) (K:=7) (target:=2197823520) (ngoal:=35970486275) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU26 : V vfe vff [43,176128,ves,vgN6,vgN7,vgN8] 9 := va (Q:=vff) (M:=vfe) (A:=[43,176128,ves,vgN6,vgN7,vgN8]) (K:=9) (target:=vff) (ngoal:=44560420875) (m60:=vel) (guard:=2080) (binit:=2145) (lanes:=[(721596459,8),(38168309795,8)]) (by decide +kernel) (bc (vo rfl vgU24) (bc (vo rfl vgU25) vc)) (by decide +kernel)
def vgi : vay := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x181181180000ac0ac0140540548c3000023560000015aa280000a9410050050a000280280000114400a28000a0151405405400002302354001501500000a40a4010050050a8000002a001011011230000008d49205205200002a02a004814814a200000088000044044000028028,0x1180000000ac00000005400000002300000001580000000a80000000500000000280000004400000000a0000000005400000002300000001500000000a400000005000000002a000000011000000008c00000005200000002a0000000148000000088000000044000000028,0x800800800000400400400400404100000102000000082080000084100100102000080080000010400208000200104004004000001001040001001000000400401001001008000000200100100101000000040000520520000020020000148148200000008000004004000008008,0x100100100000080080100100100820000020400000010820000021400000000a000000000000000000a00000000410010010000002002100004004000002002000000000020000000800000000002000000080820020020000080080008008008000000000000000000000000000,0x101181180000200200000000008c00000231000000042a000000000000000000000000000000000000000000001500000000000000000540000000000000000000000000000000000000000000000000000004100100100000000000040040040000000000000000000000000000,0x14800000000000000000000000000000000000000000000000000000,0x300000000140000000080000000060000000028000000014000000008000000004000000001800000001000000000c0000000040000000030000000010000000006000000004000000001800000001000000000e000000004000000003000000000c000000006000000003)
def vgKey27 : Nat → List W → Nat := vcd (vce 36) vgi
def vgTree27 : vc0 := vco 37 24 5 vgi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK27 : vdo 46892497643 2332076640 vgTree27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU27 : V 46892497643 2332076640 [43,2752,176128,ves,1090523201,2181046402,8724185608] 11 := vbl (Q:=2332076640) (M:=46892497643) (A:=[43,2752,176128,ves,1090523201,2181046402,8724185608]) (K:=11) (target:=2332076640) (ngoal:=44560421003) (m60:=0xfffffffffffffffffffffffff) (guard:=vfg) (binit:=562968802) (lanes:=[(46892497600,9),(688036457,8),(587204835,8),(704645802,8),(vfe,10)]) (veh vgKey27 vgTreeOK27) (by decide +kernel) (bc (vo rfl vgU19) (bc (vo rfl vgU20) (bc (vb 0x604909e0d911a00318504c vbo rfl) (bc (vb 0x1904909e0c611a0c318a04c18501c004 vbo rfl) (bc (vo rfl vgU26) vc))))) (by decide +kernel)
lemma vim : V 732868608 195338240 [176128,vgNc,17043456,34086912,136347648] 7 := va (Q:=195338240) (M:=732868608) (A:=[176128,vgNc,17043456,34086912,136347648]) (K:=7) (target:=195338240) (ngoal:=537530368) (m60:=ver) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vin : V 45812981760 2325782528 [172032,704643072,45097156608,vet,vfv] 7 := va (Q:=2325782528) (M:=45812981760) (A:=[172032,704643072,45097156608,vet,vfv]) (K:=7) (target:=2325782528) (ngoal:=43487199232) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU30 : V 7633662400 2197823808 [28672,117440512,7516192768,1090523200,vfu] 7 := va (Q:=2197823808) (M:=7633662400) (A:=[28672,117440512,7516192768,1090523200,vfu]) (K:=7) (target:=2197823808) (ngoal:=5435838592) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vio : V 46903767040 2342821888 [176128,vgNc,ves,veu,vet,vfv] 9 := va (Q:=2342821888) (M:=46903767040) (A:=[176128,vgNc,ves,veu,vet,vfv]) (K:=9) (target:=2342821888) (ngoal:=44560945152) (m60:=vel) (guard:=133152) (binit:=137313) (lanes:=[(732868608,8),(45812981760,8),(38177484800,8)]) (by decide +kernel) (bc (vo rfl vim) (bc (vo rfl vin) (bc (vb 0x1931d421839269e824 vgU30 rfl) vc))) (by decide +kernel)
lemma vhh : V 596520960 58990592 [143360,587202560,17043456,34086912] 6 := va (Q:=58990592) (M:=596520960) (A:=[143360,587202560,17043456,34086912]) (K:=6) (target:=58990592) (ngoal:=537530368) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhd : V 55629840384 19390529536 [855638016,54760833024,1090781184,vfw,vfx] 8 := va (Q:=19390529536) (M:=55629840384) (A:=[855638016,54760833024,1090781184,vfw,vfx]) (K:=8) (target:=19390529536) (ngoal:=36239310848) (m60:=vgN5) (guard:=2080) (binit:=2145) (lanes:=[(38177341440,7),(54539059200,7)]) (by decide +kernel) (bc (vb 13408535652 vhh rfl) (bc (vb 0x31d36046449762364e752 vhh rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vip : V 64356331520 19526885376 [241664,989855744,63350767616,veu,vet,vfv,17452564480] 11 := va (Q:=19526885376) (M:=64356331520) (A:=[241664,989855744,63350767616,veu,vet,vfv,17452564480]) (K:=11) (target:=19526885376) (ngoal:=44829446144) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgNa) (binit:=9054307) (lanes:=[(732868608,8),(46903767040,10),(55629840384,9),(62292467712,9)]) (by decide +kernel) (bc (vo rfl vim) (bc (vo rfl vio) (bc (vo rfl vhd) (bc (vb 0x35a3d941d45e4967a2 vhd rfl) vc)))) (by decide +kernel)
lemma vga : V 53435433009 vgp [49,52613349376,vfd,17448304656] 6 := va (Q:=vgp) (M:=53435433009) (A:=[49,52613349376,vfd,17448304656]) (K:=6) (target:=vgp) (ngoal:=36238786561) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhi : V 587345955 50339872 [35,143360,16781313,33562626] 6 := va (Q:=50339872) (M:=587345955) (A:=[35,143360,16781313,33562626]) (K:=6) (target:=50339872) (ngoal:=537006083) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhj : V 10383399 8658980 [39,10223616,266241,532482,1064964] 8 := va (Q:=8658980) (M:=10383399) (A:=[39,10223616,266241,532482,1064964]) (K:=8) (target:=8658980) (ngoal:=1724419) (m60:=vgN5) (guard:=2080) (binit:=2145) (lanes:=[(9318435,7),(10117158,7)]) (by decide +kernel) (bc (vb 0xd04115905234605e48e4c25da vhi rfl) (bc (vb 0x1408e15a31508639239e5d9 vhi rfl) vc)) (by decide +kernel)
def vgj : vay := (0x80000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x5450152300302356016056a40240a53ce380021001021061860008c00008d1000011238c300000186000026180994800014a8000028420000428e30c00005a001680b0002c53492052965140951c618000094002552012052a40240a52ca281280b4d02d0000c04cac0000ac18618002900902955500054980000992800012a800802844004044b00000b11800011a69800000a00000a300000300003003030c300045100000180000194800014aa00002a4400004484000084006180028000028,0x1500000023000000560400400404e00000100100100082000040000041000001008410000008200000000098080000088000008020000020230000000000168000002c000000520000009404600000000002500000052000000a400000128000002d0000004c000000ac006000000000029000000540000009800000128000002800000044000000b00000011809800000000000a000000300000003000c0000011000000000001800000148000002a0000004400000084004100000000028,0x410010200200200012052200200200ce08002100002100180000080000091000000008c000000180000002080084000004280000004200000006304000002000080100004014800000250000008208000004000102002002000240a404a001280041001000040040400000418410000100100101500000080000080800000880080080400400420000020080000082080000020000022000002000010010208200004100000080000080800000820000020400000404000004006000008000008,0x5440042200202206006006a40000a4104100021001000000000008c0000000000000010410000000000000618099480000000000000000000000820800000800020020000801492052041040041041000001000041001001004004004082080080104004000000000800000800000000800800804100004000000000000000000000000000000000000000100000104100000000000000000000000000000300000000000000000000004000004080000080000000000000000000000000000000,0x2300000010010010a402400020820000000000000000000000000000000000020820000000000002600000000000000000000000000008c00000001000040000000002082002104100111841000000000005200000020020020208200200208008000000002000002000000002900000010400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010410010940000000000000000000005201200000000001280000000b4002d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000060000000c000000140000003000000040000000600000010000000180000005000000060000001800000020000000300000006000000140000002800000040000000e000000180000002800000040000000c0000001800000038000000700000006000000140000001800000060000000e0000000c000000180000003000000060000000c000000200000004000000060000000c000000180000004000000060000000c000000200000004000000060000000c000000180000003)
def vgKey47 : Nat → List W → Nat := vcd (vce 30) vgj
def vgTree47 : vc0 := vco 31 50 6 vgj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK47 : vdo 801042479 195338276 vgTree47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU47 : V 801042479 195338276 [47,12320768,788529152,17043457,34086914,68173828,136347656] 11 := vbl (Q:=195338276) (M:=801042479) (A:=[47,12320768,788529152,17043457,34086914,68173828,136347656]) (K:=11) (target:=195338276) (ngoal:=605704203) (m60:=0xfffffffffffffffffffffffff) (guard:=vgNa) (binit:=9062691) (lanes:=[(11182122,8),(587345955,7),(688033833,7),(10383399,9)]) (veh vgKey47 vgTreeOK47) (by decide +kernel) (bc (vb 0x1904909e0c611a0c31961d404c0583473c4441345450 vbo rfl) (bc (vb 0x1f04111a15932434645e363712 vga rfl) (bc (vb 0x1f0c111c1593243c645e3e3712 vga rfl) (bc (vo rfl vhj) vc)))) (by decide +kernel)
lemma vbj : V 511 85 [7,73,292,448] 7 := va (Q:=85) (M:=511) (A:=[7,73,292,448]) (K:=7) (target:=85) (ngoal:=426) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhk : V 587345955 50339872 [143360,587202560,16781313,33562626] 7 := vb 0x604409905e11a00518e1d220d vbj rfl
set_option maxRecDepth 10000 in
lemma vid : V 688033833 151027744 [167936,16781313,134250504,687865856] 7 := vb 0x605e09911a00518e1d220d19001c vbj rfl
set_option maxRecDepth 10000 in
lemma vie : V 721596459 184590368 [176128,vgNc,16781313,33562626,134250504] 8 := va (Q:=184590368) (M:=721596459) (A:=[176128,vgNc,16781313,33562626,134250504]) (K:=8) (target:=184590368) (ngoal:=537006091) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(587345955,8)]) (by decide +kernel) (bc (vo rfl vhk) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU54 : V 44711448617 151027744 [167936,687865856,44023414784,vgN6,vgN8] 8 := va (Q:=151027744) (M:=44711448617) (A:=[167936,687865856,44023414784,vgN6,vgN8]) (K:=8) (target:=151027744) (ngoal:=44560420873) (m60:=ver) (guard:=32) (binit:=32) (lanes:=[(688033833,8)]) (by decide +kernel) (bc (vo rfl vid) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU56 : V 38168309795 2197823520 [143360,587202560,37580963840,vgN6,vgN7] 8 := va (Q:=2197823520) (M:=38168309795) (A:=[143360,587202560,37580963840,vgN6,vgN7]) (K:=8) (target:=2197823520) (ngoal:=35970486275) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(587345955,8)]) (by decide +kernel) (bc (vo rfl vhk) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU58 : V vfe vff [176128,vgNc,ves,vgN6,vgN7,vgN8] 10 := va (Q:=vff) (M:=vfe) (A:=[176128,vgNc,ves,vgN6,vgN7,vgN8]) (K:=10) (target:=vff) (ngoal:=44560420875) (m60:=vel) (guard:=vfg) (binit:=562436258) (lanes:=[(587345955,8),(688033833,8),(45801971754,9),(46171074603,9),(46892318763,9)]) (by decide +kernel) (bc (vo rfl vhk) (bc (vo rfl vid) (bc (vb 0x2405e0d232235a3ce0c26203dc vie rfl) (bc (vb 41531647258206258720 vgU54 rfl) (bc (vb 0x1205e0e432235c00460e62078d vgU56 rfl) vc))))) (by decide +kernel)
lemma vgU59 : V 63 10 [7,9,18] 3 := va (Q:=10) (M:=63) (A:=[7,9,18]) (K:=3) (target:=10) (ngoal:=53) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg0 : V 511 94 [7,56,146,292,448] 6 := va (Q:=94) (M:=511) (A:=[7,56,146,292,448]) (K:=6) (target:=94) (ngoal:=417) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhl : V 4095 293 [240,273,546,1092,3840] 6 := va (Q:=293) (M:=4095) (A:=[240,273,546,1092,3840]) (K:=6) (target:=293) (ngoal:=3802) (m60:=ver) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhm : V 4095 310 [15,240,273,546,1092] 6 := va (Q:=310) (M:=4095) (A:=[15,240,273,546,1092]) (K:=6) (target:=310) (ngoal:=3785) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma viq : V vgN9 103658 vgA4 10 := va (Q:=103658) (M:=vgN9) (A:=vgA4) (K:=10) (target:=103658) (ngoal:=944917) (m60:=0x7ffffffffffffffffffffffff) (guard:=vds) (binit:=2443359172835) (lanes:=[(439309,7),(426413,7),(14798,7),(371723,7),(11627,7),(1013790,7),(777239,7)]) (by decide +kernel) (bc (vb 0x200c0880c50ea15c18a09021e1a82812923073443a640e2894864e564b48d653651 vgU9 rfl) (bc (vb 0x200c0880c50ea14118a0872040a829a15230e31e3a63c34101494864e56cd6d3 vgU9 rfl) (bc (vb 0x1e04408104712a15c0451c220826829a2c63033493a63d940c44d4924e53ce410251 vg0 rfl) (bc (vb 0x4409204712a15c04a1d020c06828320630e3093a61c240528d4884e561a60b753751 vg0 rfl) (bc (vb 0x4409204712a1421451d02082682832c630e3093a631940c28d49e4e529a251 vg0 rfl) (bc (vb 0x1e0410820c310415c18d1d022a26829a2c518634738839940944a48b4cc38e4a53924d394f951 vhl rfl) (bc (vb 0xa04908b0d910c15c19e1d006602808210130335a3841c64054474a54c838e3924ea39339430f vhm rfl) vc))))))) (by decide +kernel)
lemma van : V vgt 2149580804 [vgNd,vfh,vev,4296015876] 7 := va (Q:=2149580804) (M:=vgt) (A:=[vgNd,vfh,vev,4296015876]) (K:=7) (target:=2149580804) (ngoal:=12886474762) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vau : V 28360310784 vgu [436207616,27917287424,vfw,vfx] 7 := va (Q:=vgu) (M:=28360310784) (A:=[436207616,27917287424,vfw,vfx]) (K:=7) (target:=vgu) (ngoal:=8858894336) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg1 : V 63 29 [7,18,36] 4 := va (Q:=29) (M:=63) (A:=[7,18,36]) (K:=4) (target:=29) (ngoal:=34) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhg : V 4095 859 [15,546,1092,2184,3840] 8 := va (Q:=859) (M:=4095) (A:=[15,546,1092,2184,3840]) (K:=8) (target:=859) (ngoal:=3236) (m60:=vgN5) (guard:=2080) (binit:=2275) (lanes:=[(1904,5),(221,5)]) (by decide +kernel) (bc (vb 0x2605a0a50ce1041851d22012432822cd1aa60a299747289 vg1 rfl) (bc (vb 0x5a0820c310415e1851c62252592a62cd36a44818e447 vg1 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vif : V 28360310810 19501416464 [26,436207616,27917287424,2181562370,vgv] 8 := va (Q:=19501416464) (M:=28360310810) (A:=[26,436207616,27917287424,2181562370,vgv]) (K:=8) (target:=19501416464) (ngoal:=8858894346) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(28360310784,8)]) (by decide +kernel) (bc (vo rfl vau) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU95 : V 28353603200 19495167488 [1664,106496,436207616,vfu,8724185600] 8 := va (Q:=19495167488) (M:=28353603200) (A:=[1664,106496,436207616,vfu,8724185600]) (K:=8) (target:=19495167488) (ngoal:=8858435712) (m60:=ver) (guard:=32) (binit:=32) (lanes:=[(27917395584,8)]) (by decide +kernel) (bc (vb 0x18a1dd1a329735a3e04144085476106d9 vau rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU96 : V 29444126400 19511944768 [1728,110592,452984832,1090523200,vfu,8724185600] 10 := va (Q:=19511944768) (M:=29444126400) (A:=[1728,110592,452984832,1090523200,vfu,8724185600]) (K:=10) (target:=19511944768) (ngoal:=9932181632) (m60:=vgs) (guard:=vgNa) (binit:=8788130) (lanes:=[(20719862976,8),(27263078400,8),(28991141568,9),(28353603200,9)]) (by decide +kernel) (bc (vb 0x1a31dd2974c85476206d97a2 vau rfl) (bc (vb 0x1f0620990de11a16318e1d220d19040811c1017020dd106 vbj rfl) (bc (vb 0x4d0d110e1851dd26329719a3e00d40df54729929054a6cb vif rfl) (bc (vo rfl vgU95) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vir : V 20719861779 19377684496 [19,vfd,2181038082,vf8] 7 := vb 0x904609a0d910305d1a01df00b0230c7104041 vbo rfl
set_option maxRecDepth 10000 in
lemma vhn : V vfi vfj [27,110592,vew,vgN6,vgN7,vgN8] 10 := va (Q:=vfj) (M:=vfi) (A:=[27,110592,vew,vgN6,vgN7,vgN8]) (K:=10) (target:=vfj) (ngoal:=9932181515) (m60:=vf9) (guard:=vgNa) (binit:=9320610) (lanes:=[(20719861779,8),(28353495066,8),(419532825,7),(27263078400,7)]) (by decide +kernel) (bc (vo rfl vir) (bc (vb 0x1904609a0c910305d1a01e20cb0e301c104007041045 vbo rfl) (bc (vb 0x540c21061203533ce41241f5dc65871e724 vhi rfl) (bc (vb 0x140511603533ce05205f0225dc65871e724041163 vhi rfl) vc)))) (by decide +kernel)
lemma vho : V 20724920320 19382149120 [77824,318767104,vf8,veu,vet] 8 := va (Q:=19382149120) (M:=20724920320) (A:=[77824,318767104,vf8,veu,vet]) (K:=8) (target:=19382149120) (ngoal:=1342771200) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhp : V 29451202560 19518496768 [110592,452984832,vew,veu,vet,vfv] 10 := va (Q:=19518496768) (M:=29451202560) (A:=[110592,452984832,vew,veu,vet,vfv]) (K:=10) (target:=19518496768) (ngoal:=9932705792) (m60:=vgs) (guard:=vgNa) (binit:=8792225) (lanes:=[(20724920320,9),(20724842496,8),(27924209664,8),(27269632000,9)]) (by decide +kernel) (bc (vo rfl vho) (bc (vb 0x19319c4e254759661a62059971479d5a3 vau rfl) (bc (vb 0x1df3603da41442255c59660e5997115a3 vau rfl) (bc (vb 0xd0510940d31101591a01df2232642982d700c1040481090a254154529c14a282706196 vhg rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU111 : V vfi vfj [27,452984832,vew,vgN6,vgN7,vgN8] 10 := va (Q:=vfj) (M:=vfi) (A:=[27,452984832,vew,vgN6,vgN7,vgN8]) (K:=10) (target:=vfj) (ngoal:=9932181515) (m60:=vf9) (guard:=vgNa) (binit:=9320674) (lanes:=[(27917393946,8),(318844947,7),(419532825,7),(27263078400,7)]) (by decide +kernel) (bc (vb 0x1904609a0c910305d1a01e20cb0e33443c740140e110051 vbo rfl) (bc (vb 0x1f0410c211914e3243e041e1236454223da40d vga rfl) (bc (vb 0x1f0c111914e32415c3c641e1233c542240d vga rfl) (bc (vb 0x200d10e15002411c41e623422401 vga rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU117 : V vfi vfj [110592,452984832,vew,vgN6,vgN7,vgN8] 10 := va (Q:=vfj) (M:=vfi) (A:=[110592,452984832,vew,vgN6,vgN7,vgN8]) (K:=10) (target:=vfj) (ngoal:=9932181515) (m60:=vf9) (guard:=vgNa) (binit:=9320610) (lanes:=[(318844947,8),(419532825,8),(27917393946,7),(28353495066,7)]) (by decide +kernel) (bc (vb 0x604409905d01a18e1d120d vbj rfl) (bc (vb 0x605d09901a18e1d120d19001c vbj rfl) (bc (vb 0x5e0d211832235a3ce4144a3620 vhh rfl) (bc (vb 0x5e0d211832235c4a34dd620 vhh rfl) vc)))) (by decide +kernel)
lemma vhq : V 4095 295 [240,273,546,1092,3840] 6 := va (Q:=295) (M:=4095) (A:=[240,273,546,1092,3840]) (K:=6) (target:=295) (ngoal:=3800) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU120 : V 32767 3246 [992,1057,2114,4228,8456,31744] 9 := va (Q:=3246) (M:=32767) (A:=[992,1057,2114,4228,8456,31744]) (K:=9) (target:=3246) (ngoal:=29521) (m60:=vg9) (guard:=32) (binit:=34) (lanes:=[(31710,7)]) (by decide +kernel) (bc (vb 0x1d0410820c310415a1851c62072482992c930a34b38c36332038e78d7a53a678f vhq rfl) vc) (by decide +kernel)
lemma vem : V 3728270 2138884 [896,57344,vgNd,532610,1065220] 8 := va (Q:=2138884) (M:=3728270) (A:=[896,57344,vgNd,532610,1065220]) (K:=8) (target:=2138884) (ngoal:=1589386) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhr : V vgw 2149621764 [57344,vgNd,vfh,veq,4296032260] 8 := va (Q:=2149621764) (M:=vgw) (A:=[57344,vgNd,vfh,veq,4296032260]) (K:=8) (target:=2149621764) (ngoal:=12886491146) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU134 : V 49404182574 2157969444 [12058624,49392123904,vev,4296015876,34368127008] 8 := va (Q:=2157969444) (M:=49404182574) (A:=[12058624,49392123904,vev,4296015876,34368127008]) (K:=8) (target:=2157969444) (ngoal:=47246213130) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(vgt,8)]) (by decide +kernel) (bc (vo rfl van) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vfz : V 15036113806 2149622532 [896,57344,vgNd,vfh,2148016258,4296032516] 10 := va (Q:=2149622532) (M:=15036113806) (A:=[896,57344,vgNd,vfh,2148016258,4296032516]) (K:=10) (target:=2149622532) (ngoal:=12886491274) (m60:=vg9) (guard:=vgNa) (binit:=8788065) (lanes:=[(3728270,9),(vgw,9),(15032443790,9),(15036056462,9)]) (by decide +kernel) (bc (vo rfl vem) (bc (vo rfl vhr) (bc (vb 0x861d4218256392824 vgU0 rfl) (bc (vb 0x6209614a1e42184e1 vgU134 rfl) vc)))) (by decide +kernel)
lemma vgU140 : V 20401173696 19327362112 [1216,77824,1073745984,2147491968] 6 := va (Q:=19327362112) (M:=20401173696) (A:=[1216,77824,1073745984,2147491968]) (K:=6) (target:=19327362112) (ngoal:=1073811584) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma ven : V 391905303 54788116 [23,385875968,17039361,34078722,68157444] 8 := va (Q:=54788116) (M:=391905303) (A:=[23,385875968,17039361,34078722,68157444]) (K:=8) (target:=54788116) (ngoal:=337117187) (m60:=vgNb) (guard:=32) (binit:=33) (lanes:=[(357826581,7)]) (by decide +kernel) (bc (vb 0x808710b31b35941d4a051f5a3 vgU140 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhb : V 32715573150 19495126804 [30,1920,vgx,2181038210,4362076420,17448305680] 10 := va (Q:=19495126804) (M:=32715573150) (A:=[30,1920,vgx,2181038210,4362076420,17448305680]) (K:=10) (target:=19495126804) (ngoal:=13220446346) (m60:=vel) (guard:=133152) (binit:=137378) (lanes:=[(28353496704,8),(30534533148,8),(15267267470,9)]) (by decide +kernel) (bc (vb 0x18a1dd1972a34c854754b65c6564e27da vau rfl) (bc (vb 0x1b05d0c210115c18e1d220d2211a31e2106 vbj rfl) (bc (vb 0x809a0d412021925352259c08569d6a1 ven rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU145 : V 63265308672 19509805056 [973078528,62277025792,vfw,vfx,34904997888] 8 := va (Q:=19509805056) (M:=63265308672) (A:=[973078528,62277025792,vfw,vfx,34904997888]) (K:=8) (target:=19509805056) (ngoal:=43755503616) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(28360310784,8)]) (by decide +kernel) (bc (vo rfl vau) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhs : V 63265308730 19509805104 [58,973078528,62277025792,2181562370,vgv,34904997920] 10 := va (Q:=19509805104) (M:=63265308730) (A:=[58,973078528,62277025792,2181562370,vgv,34904997920]) (K:=10) (target:=19509805104) (ngoal:=43755503626) (m60:=vel) (guard:=vgNa) (binit:=8788065) (lanes:=[(28360310810,9),(63265308672,9),(45812809770,9),(61083746360,9)]) (by decide +kernel) (bc (vo rfl vif) (bc (vo rfl vgU145) (bc (vb 0x405b09c0151061033603a43ce4624964dd01e49749848561065904f4d2 ven rfl) (bc (vb 0x1d05c0900c61020ca19e1d22130d92962cd2e40a31e22172852015c90d82870c3 vhg rfl) vc)))) (by decide +kernel)
lemma vgk : V 4095 310 [15,273,546,1092,3840] 6 := va (Q:=310) (M:=4095) (A:=[15,273,546,1092,3840]) (K:=6) (target:=310) (ngoal:=3785) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhc : V 4095 53 [15,273,546,1092,3840] 6 := va (Q:=53) (M:=4095) (A:=[15,273,546,1092,3840]) (K:=6) (target:=53) (ngoal:=4042) (m60:=ver) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU162 : V 4095 53 vgA0 6 := va (Q:=53) (M:=4095) (A:=vgA0) (K:=6) (target:=53) (ngoal:=4042) (m60:=ver) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU164 : V vgN9 39278 [31,31744,33825,67650,135300,270600,1015808] 10 := va (Q:=39278) (M:=vgN9) (A:=[31,31744,33825,67650,135300,270600,1015808]) (K:=10) (target:=39278) (ngoal:=1009297) (m60:=0x7ffffffffffffffffffffffff) (guard:=142971416741920) (binit:=156374987061475) (lanes:=[(13741,7),(777952,7),(980896,7),(754423,7),(951229,7),(1014720,7),(913248,7),(845625,7)]) (by decide +kernel) (bc (vb 0x804c0820c50ea14714a20416828908f3033463273ce4124154944a640d5d15cb vg0 rfl) (bc (vb 0x120660a80d812a1451861c72162482812c23033553843c940a49448c34d3cf3d198e vgk rfl) (bc (vb 0x120660960d812a1411a81c22032442852ce3062c73883c942730a48b4cc50d511393514 vhl rfl) (bc (vb 0xd81041451861c721624828f2ce3282d52a73c940a44b49448c48d3d29533e63ea vgk rfl) (bc (vb 0x660c21041451941c720624828f2ce3162d52a73c942844b48a48c48d4925d13d33d83ea vgk rfl) (bc (vb 0x120660960d812a1501851c720624828f2c130334228420e4092cb48a4cc50d5284d14d3995 vhc rfl) (bc (vb 0x1206708e0d812a1421811e820324428a2c93162cb38c3c64051904874c850d50f511953955 vhq rfl) (bc (vb 0x20270980c610a0c11aa1cf2052842e830e30830c3c34154874cb40d5505519534e6554 vgU162 rfl) vc)))))))) (by decide +kernel)
lemma vdq : V 4095 857 vgA0 8 := va (Q:=857) (M:=4095) (A:=vgA0) (K:=8) (target:=857) (ngoal:=3238) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vht : V 7518027783 2147745796 [7,1835008,1074003969,vev] 7 := vb 0x140550960c14a00e1062093782 van rfl
set_option maxRecDepth 10000 in
lemma vhu : V vgt 2149580804 [14,vgNd,vev,8592031752] 7 := vb 98040563710392934560 van rfl
set_option maxRecDepth 10000 in
lemma vgU182 : V vgy 2149883908 [15,61440,3932160,1074008065,veq,8592064520] 10 := va (Q:=2149883908) (M:=vgy) (A:=[15,61440,3932160,1074008065,veq,8592064520]) (K:=10) (target:=2149883908) (ngoal:=13960237067) (m60:=vgs) (guard:=vgNa) (binit:=9316514) (lanes:=[(7518027783,8),(vgt,8),(16106188815,8),(3461133,7)]) (by decide +kernel) (bc (vo rfl vht) (bc (vo rfl vhu) (bc (vb 0xd0410990df10e16005139d3e3444761864 vgU6 rfl) (bc (vb 0x604e0850920101a01e4222309056388007095483482481 vgU9 rfl) vc)))) (by decide +kernel)
lemma vgU183 : V 32723435520 vgu [7864320,vgx,vfw,8726249472,vfx] 7 := va (Q:=vgu) (M:=32723435520) (A:=[7864320,vgx,vfw,8726249472,vfx]) (K:=7) (target:=vgu) (ngoal:=13222019072) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhv : V 32723435550 19501416468 [30,7864320,vgx,2181562370,8726249480,vgv] 10 := va (Q:=19501416468) (M:=32723435550) (A:=[30,7864320,vgx,2181562370,8726249480,vgv]) (K:=10) (target:=19501416468) (ngoal:=13222019082) (m60:=vf9) (guard:=vgNa) (binit:=8796386) (lanes:=[(32723435520,8),(374865942,7),(30534533148,7),(15270936590,9)]) (by decide +kernel) (bc (vo rfl vgU183) (bc (vb 0x20860d409a3d70df5243e362009969e6a2695 vga rfl) (bc (vb 0x20210860c109c62069e0996a27847a469f vga rfl) (bc (vb 0x408e01415a31f0a03a146449650d5dc692522 vhj rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU190 : V 16110059535 2149842948 [15,vfy,1074003969,vev,8592031752] 8 := va (Q:=2149842948) (M:=16110059535) (A:=[15,vfy,1074003969,vev,8592031752]) (K:=8) (target:=2149842948) (ngoal:=13960216587) (m60:=ver) (guard:=32) (binit:=32) (lanes:=[(7518027783,8)]) (by decide +kernel) (bc (vb 0x150540960c14837a17a2 van rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU191 : V 16110059535 2149842948 [15,3932160,1074003969,vev,8592031752] 8 := va (Q:=2149842948) (M:=16110059535) (A:=[15,3932160,1074003969,vev,8592031752]) (K:=8) (target:=2149842948) (ngoal:=13960216587) (m60:=ver) (guard:=32) (binit:=32) (lanes:=[(7518027783,8)]) (by decide +kernel) (bc (vo rfl vht) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU193 : V vgw 2149621764 [14,57344,vgNd,veq,8592064520] 8 := va (Q:=2149621764) (M:=vgw) (A:=[14,57344,vgNd,veq,8592064520]) (K:=8) (target:=2149621764) (ngoal:=12886491146) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(vgt,8)]) (by decide +kernel) (bc (vo rfl vhu) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU195 : V vgy 2149883908 [15,61440,vfy,1074008065,veq,8592064520] 10 := va (Q:=2149883908) (M:=vgy) (A:=[15,61440,vfy,1074008065,veq,8592064520]) (K:=10) (target:=2149883908) (ngoal:=13960237067) (m60:=vgs) (guard:=vgNa) (binit:=8788065) (lanes:=[(3993615,9),(16110059535,9),(7518056455,9),(vgw,9)]) (by decide +kernel) (bc (vb 0x150610cf3143600c23ce496322004490 vhr rfl) (bc (vo rfl vgU190) (bc (vb 0x20140a00cf3013530df34331532154e322 vgU191 rfl) (bc (vb 19198593509496160 vgU193 rfl) vc)))) (by decide +kernel)
lemma vdf : V 4095 363 vgA0 8 := va (Q:=363) (M:=4095) (A:=vgA0) (K:=8) (target:=363) (ngoal:=3732) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhw : V 15036113792 2149622528 [57344,vgNd,2148016256,8592065024,vfh] 8 := vb 0x150610940cf11215018e1c52412962d83221860ca1821cd4a00880cc284293287 vdf rfl
set_option maxRecDepth 10000 in
lemma vgU201 : V 15270994816 2317394688 [57344,vgNd,234881024,vfh,2181570688,8726282752] 9 := va (Q:=2317394688) (M:=15270994816) (A:=[57344,vgNd,234881024,vfh,2181570688,8726282752]) (K:=9) (target:=2317394688) (ngoal:=12953600128) (m60:=vg9) (guard:=32) (binit:=32) (lanes:=[(15036113792,9)]) (by decide +kernel) (bc (vo rfl vhw) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU202 : V 16110121920 2149884736 [61440,3932160,vfy,1074008128,2148016256,8592065024] 9 := va (Q:=2149884736) (M:=16110121920) (A:=[61440,3932160,vfy,1074008128,2148016256,8592065024]) (K:=9) (target:=2149884736) (ngoal:=13960237184) (m60:=vf9) (guard:=32) (binit:=32) (lanes:=[(15036113792,9)]) (by decide +kernel) (bc (vo rfl vhw) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU204 : V 16361780160 2334434112 [61440,3932160,251658240,vfy,1090785344,2181570688,8726282752] 11 := va (Q:=2334434112) (M:=16361780160) (A:=[61440,3932160,251658240,vfy,1090785344,2181570688,8726282752]) (K:=11) (target:=2334434112) (ngoal:=14027346048) (m60:=0x7ffffffffffffffffffffffff) (guard:=vfg) (binit:=562436258) (lanes:=[(119304640,9),(7635468736,9),(15270994816,10),(16110121920,10),(16357848000,10)]) (by decide +kernel) (bc (vb 0x1504f0940db1121501811c52532962d830334704b15a1cd24434c059 vdf rfl) (bc (vb 0x150610940db1121501811c52532962d831f36015a1cd24408818c29918e282 vdf rfl) (bc (vo rfl vgU201) (bc (vo rfl vgU202) (bc (vb 0x1931d421825639269e824 vio rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU210 : V 3993615 2400260 [61440,3932160,266241,532482,2129928] 8 := va (Q:=2400260) (M:=3993615) (A:=[61440,3932160,266241,532482,2129928]) (K:=8) (target:=2400260) (ngoal:=1593355) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(3461133,8)]) (by decide +kernel) (bc (vb 0x605d08509901a18e1d120d190388483502541 vbj rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhx : V 6125015 4466004 [23,1472,6029312,266305,1065220,4260880] 10 := va (Q:=4466004) (M:=6125015) (A:=[23,1472,6029312,266305,1065220,4260880]) (K:=10) (target:=4466004) (ngoal:=1659011) (m60:=vf9) (guard:=vfg) (binit:=562436258) (lanes:=[(29127,8),(79059,8),(5858710,9),(6124992,9),(6123543,9)]) (by decide +kernel) (bc (vb 0x90480870de11a15930634538444f30e vbj rfl) (bc (vb 0x90480990de10715a10300d281286345404451 vbj rfl) (bc (vb 0x1408e0c811a14321029c31539241e599 vie rfl) (bc (vb 0xf0550d115319a1de21929c3023463d7454 vie rfl) (bc (vb 0xd04f08e0c81101850d12174d5549 vgU210 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU228 : V 32220241920 19333685248 [122880,7864320,4296032256,8592064512,17184129024] 8 := va (Q:=19333685248) (M:=32220241920) (A:=[122880,7864320,4296032256,8592064512,17184129024]) (K:=8) (target:=19333685248) (ngoal:=12886556672) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(27924209664,8)]) (by decide +kernel) (bc (vb 0x35c3da41d4e25605a3 vau rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU229 : V 32220243840 19333687040 [1920,122880,7864320,4296032512,8592065024,17184130048] 10 := va (Q:=19333687040) (M:=32220243840) (A:=[1920,122880,7864320,4296032512,8592065024,17184130048]) (K:=10) (target:=19333687040) (ngoal:=12886556800) (m60:=vel) (guard:=133152) (binit:=137378) (lanes:=[(15036056448,8),(27917395584,8),(32220241920,9)]) (by decide +kernel) (bc (vb 0x210620990dd12015a18e1c220324131519641440830914a0d1 vbj rfl) (bc (vb 0x1e22602a335c3da41d4c854a58b vau rfl) (bc (vo rfl vgU228) vc))) (by decide +kernel)
lemma vgU230 : V 715825194 178298912 [172032,11010048,704643072,34086914,136347656] 7 := va (Q:=178298912) (M:=715825194) (A:=[172032,11010048,704643072,34086914,136347656]) (K:=7) (target:=178298912) (ngoal:=537526282) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU233 : V 732868651 195338272 [176128,11272192,vgNc,17043457,34086914,136347656] 10 := va (Q:=195338272) (M:=732868651) (A:=[176128,11272192,vgNc,17043457,34086914,136347656]) (K:=10) (target:=195338272) (ngoal:=537530379) (m60:=vel) (guard:=vfg) (binit:=579479650) (lanes:=[(715825194,8),(11448363,9),(587345955,8),(732692523,8),(688033833,8)]) (by decide +kernel) (bc (vo rfl vgU230) (bc (vb 0xc04b0940ca11214918e1cd1500d3056018 vdf rfl) (bc (vo rfl vhk) (bc (vb 0x120640de1583593d34e255c15666015a0d4 vin rfl) (bc (vo rfl vid) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU239 : V 20719862995 19377685584 [19,1216,vf8,1090519105,2181038210] 8 := va (Q:=19377685584) (M:=20719862995) (A:=[19,1216,vf8,1090519105,2181038210]) (K:=8) (target:=19377685584) (ngoal:=1342177411) (m60:=vgN5) (guard:=32) (binit:=32) (lanes:=[(318768339,8)]) (by decide +kernel) (bc (vb 0x604909a0d910301d18504b vbo rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhy : V 29444014107 19511902224 [27,vew,vfd,2181038082,8724152328] 8 := va (Q:=19511902224) (M:=29444014107) (A:=[27,vew,vfd,2181038082,8724152328]) (K:=8) (target:=19511902224) (ngoal:=9932111883) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(20719861779,8)]) (by decide +kernel) (bc (vo rfl vir) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU244 : V 55630049280 19390537728 [208896,855638016,54760833024,veu,17452564480,34905128960] 10 := va (Q:=19390537728) (M:=55630049280) (A:=[208896,855638016,54760833024,veu,17452564480,34905128960]) (K:=10) (target:=19390537728) (ngoal:=36239511552) (m60:=vf9) (guard:=vfg) (binit:=562436258) (lanes:=[(323825664,8),(596520960,8),(55629840384,9),(54539264000,9),(54774411264,9)]) (by decide +kernel) (bc (vb 0xd05109a0d910e15d1931d420b2170061030491841c1047045 vbo rfl) (bc (vb 0xd05209a0d910e15d1931de20b2180061030491844c1047045 vbo rfl) (bc (vb 0x1e0641181971d42931dd1a36076591df7da vgU239 rfl) (bc (vb 0x120640de11835941f4dd5a365c6574e27da vhy rfl) (bc (vb 0xd0510d210e4994dd59a5dc7e3864 vhy rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU249 : V 24702185495 19331817492 [94208,6029312,24696061952,1074008065,4296032260,17184129040] 10 := va (Q:=19331817492) (M:=24702185495) (A:=[94208,6029312,24696061952,1074008065,4296032260,17184129040]) (K:=10) (target:=19331817492) (ngoal:=5370368003) (m60:=vel) (guard:=133152) (binit:=141474) (lanes:=[(1863687,8),(7518027783,8),(23622410262,8)]) (by decide +kernel) (bc (vb 0x20043143563954a03223a1 van rfl) (bc (vb 0x20044a04e2521553794 van rfl) (bc (vb 0x110410870d910414e0a31e120c22014338904611a11e10f102 vbo rfl) vc))) (by decide +kernel)
lemma vf0 : V 65535 862 [15,240,3840,8738,17476,34952] 9 := va (Q:=862) (M:=65535) (A:=[15,240,3840,8738,17476,34952]) (K:=9) (target:=862) (ngoal:=64673) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhz : V 20724920339 19382149136 [19,77824,318767104,vf8,2181570562,17452564496] 10 := va (Q:=19382149136) (M:=20724920339) (A:=[19,77824,318767104,vf8,2181570562,17452564496]) (K:=10) (target:=19382149136) (ngoal:=1342771203) (m60:=vg9) (guard:=vgNa) (binit:=8788065) (lanes:=[(20406153235,9),(20724920320,9),(20724842515,9),(323825683,9)]) (by decide +kernel) (bc (vb 0xc0480940df10415218e04d21025329601804b22040315124914506358114a vdf rfl) (bc (vb 221038628466722591 vho rfl) (bc (vb 0x40111931df29919629c1e2 vif rfl) (bc (vb 0x1505b08e10331411a40249731d00d485613 ven rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU274 : V 65535 854 [15,240,3840,4369,8738,34952] 9 := va (Q:=854) (M:=65535) (A:=[15,240,3840,4369,8738,34952]) (K:=9) (target:=854) (ngoal:=64681) (m60:=vgs) (guard:=2080) (binit:=2210) (lanes:=[(56797,7),(61166,7)]) (by decide +kernel) (bc (vb 0x20170860ca10109d1851c91c30e32872cb3043693883cc4a04da5263d461f3d96a53933e139b3e7315 vhc rfl) (bc (vb 0x260410850c90981421861ca0d61c32872cb32a3443883cc4d54e8367394 vhc rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU290 : V 32767 3246 [31,992,1057,2114,4228,8456] 9 := va (Q:=3246) (M:=32767) (A:=[31,992,1057,2114,4228,8456]) (K:=9) (target:=3246) (ngoal:=29521) (m60:=vg9) (guard:=133152) (binit:=141477) (lanes:=[(23232,4),(28539,7),(30653,7)]) (by decide +kernel) (bc (vb 0x140570960d312814e1811c220d2432a02c420515f3863c84072e32673aa849 vgU59 rfl) (bc (vb 0x960c310414918a1d014b18c1451863223473883aa41f4a83534237cd7ce427 vgk rfl) (bc (vb 0x570820c31041451911c62072482892e330a34b38c3e734d4a85533567907df8603aa vhm rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU355 : V 65535 13807 [240,3840,8738,17476,34952,61440] 9 := va (Q:=13807) (M:=65535) (A:=[240,3840,8738,17476,34952,61440]) (K:=9) (target:=13807) (ngoal:=51728) (m60:=36028797018963967) (guard:=vgNa) (binit:=9586980) (lanes:=[(37017,5),(2457,5),(819,5),(20565,5)]) (by decide +kernel) (bc (vb 0x40690aa10611a1a01c320b25d2232d130535939f3c234730835096734d vg1 rfl) (bc (vb 0x40690aa10611a1a01c320525d2a32c230735939f3cd40c34b208349967 vg1 rfl) (bc (vb 0x40410aa0671061031a01ce2052422a32d13071d939f3cd1cb64870a649969726 vg1 rfl) (bc (vb 0x40690810a710611a1831ce20b25d2232d13051d93823cd1c73c878f7d096a7e6 vg1 rfl) vc)))) (by decide +kernel)
lemma vgU361 : V 4095 292 [15,240,273,546,1092] 6 := va (Q:=292) (M:=4095) (A:=[15,240,273,546,1092]) (K:=6) (target:=292) (ngoal:=3803) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU367 : V vgN9 103625 vgA4 10 := va (Q:=103625) (M:=vgN9) (A:=vgA4) (K:=10) (target:=103625) (ngoal:=944950) (m60:=0xffffffffffffffffffffffff) (guard:=vex) (binit:=10007999171934435) (lanes:=[(14798,7),(459214,7),(13741,7),(360811,7),(1013790,7),(28539,7),(951229,7),(24311,7),(754423,7)]) (by decide +kernel) (bc (vb 0x160480820c50e51510812042672972c93033463a83e33604624a14ea50e3cf2d02d4 vgU9 rfl) (bc (vb 0x200880c50e51511810872042672972d43163553a83e31434494862ea3504a185234f84e vgU9 rfl) (bc (vb 0x405608108712508e1c32672852d43023a83e34204624a12ea51058b vg0 rfl) (bc (vb 0x40410a30471250431d02672972d43163553a81c54024624882ea7d18137e1 vg0 rfl) (bc (vb 0x2104a08b0c910c15118e1d00cf0670971023031811e34474854c852254d5684535124ea915914 vgU361 rfl) (bc (vb 0xa50c31041451861d02072482892ca31634b38c3a34204624a14ea50f59540e5a75949d7 vhl rfl) (bc (vb 0x650820c310414518e1c62072482972d43162153a83c942044a48b3cf4a14108528a78518a2 vhl rfl) (bc (vb 0x904b08a0ce10c1411831c214f1841c51c73061d53083e34204624a14ea31454d5904165a8911 vhm rfl) (bc (vb 0x904a08b0d010c1411821c314f1841d71143163551681854064474a14483624673528aa911923 vhm rfl) vc))))))))) (by decide +kernel)
lemma vf1 : V 1023 244 [7,56,73,146,292,960] 6 := va (Q:=244) (M:=1023) (A:=[7,56,73,146,292,960]) (K:=6) (target:=244) (ngoal:=779) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU380 : V 8191 2804 [7,56,585,1170,2340,3584,4544] 7 := va (Q:=2804) (M:=8191) (A:=[7,56,585,1170,2340,3584,4544]) (K:=7) (target:=2804) (ngoal:=5387) (m60:=vgz) (guard:=32) (binit:=32) (lanes:=[(4607,7)]) (by decide +kernel) (bc (vb 171183115168949031 vf1 rfl) vc) (by decide +kernel)
lemma vf2 : V 127 45 [3,21,42,48,76] 4 := va (Q:=45) (M:=127) (A:=[3,21,42,48,76]) (K:=4) (target:=45) (ngoal:=82) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgl : V 511 85 [7,56,73,146,292,448] 5 := va (Q:=85) (M:=511) (A:=[7,56,73,146,292,448]) (K:=5) (target:=85) (ngoal:=426) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma veo : V 1023 302 [7,56,73,146,448,804] 6 := va (Q:=302) (M:=1023) (A:=[7,56,73,146,448,804]) (K:=6) (target:=302) (ngoal:=721) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh0 : V 8191 2510 [15,240,273,546,1092,3840,6280] 7 := va (Q:=2510) (M:=8191) (A:=[15,240,273,546,1092,3840,6280]) (K:=7) (target:=2510) (ngoal:=5681) (m60:=vgz) (guard:=32) (binit:=32) (lanes:=[(7099,7)]) (by decide +kernel) (bc (vb 0x940c31071481161491442452a22c630a2d52d73202e13232ef30c veo rfl) vc) (by decide +kernel)
lemma vh1 : V 511 94 [7,56,73,146,292,448] 5 := va (Q:=94) (M:=511) (A:=[7,56,73,146,292,448]) (K:=5) (target:=94) (ngoal:=417) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhe : V 8191 2453 [7,56,448,585,1170,3584,6436] 7 := va (Q:=2453) (M:=8191) (A:=[7,56,448,585,1170,3584,6436]) (K:=7) (target:=2453) (ngoal:=5738) (m60:=vgz) (guard:=32) (binit:=32) (lanes:=[(8135,7)]) (by decide +kernel) (bc (vb 0x404508602306f08b1811c22032472082c930a52156259559630c veo rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU395 : V 4095 858 [15,240,273,546,1092,2184,3840] 7 := va (Q:=858) (M:=4095) (A:=[15,240,273,546,1092,2184,3840]) (K:=7) (target:=858) (ngoal:=3237) (m60:=vgNb) (guard:=vgNa) (binit:=8788065) (lanes:=[(3549,6),(3822,6),(1911,6),(3003,6)]) (by decide +kernel) (bc (vb 0x20160880c50c11510842032572892c62d54cb vgl rfl) (bc (vb 0x110410820c31101441851c62162472882c935739424e28f50c vgl rfl) (bc (vb 0x80470890ce10214110314f2442862d52562973d13d43cb250 vh1 rfl) (bc (vb 0x970c310714810e1491442452942c625039125639538c24f vh1 rfl) vc)))) (by decide +kernel)
lemma vh2 : V 255 13 [19,44,69,138] 3 := va (Q:=13) (M:=255) (A:=[19,44,69,138]) (K:=3) (target:=13) (ngoal:=242) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh3 : V 524287 3261 vgA1 8 := va (Q:=3261) (M:=524287) (A:=vgA1) (K:=8) (target:=3261) (ngoal:=521026) (m60:=0xffffffffffffffffffffff) (guard:=vgNa) (binit:=8800483) (lanes:=[(8411,5),(8630,5),(371240,4),(8135,7)]) (by decide +kernel) (bc (vb 0x8f0c310414b1851c62112551d62d73253473673e822d46e4af2491d094e vf2 rfl) (bc (vb 0xa0810c910414318f1c61d52962d73253473673e842d46e4af1cb1d194e3c8 vf2 rfl) (bc (vb 0x150570a610a14318f1d02111022962c13253461a71c520846e4872c92a84ad2af48b vh2 rfl) (bc (vb 0x70490880d712514b2442c530a3663a73e842d46e4af51055130c395396 vf1 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU404 : V 8388607 19645 [32775,65592,131520,265728,552960,1053257,2106514,4213028] 9 := va (Q:=19645) (M:=8388607) (A:=[32775,65592,131520,265728,552960,1053257,2106514,4213028]) (K:=9) (target:=19645) (ngoal:=8368962) (m60:=0x3fffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(7835647,9)]) (by decide +kernel) (bc (vb 0x3213623a33cd40e44f4904ea5115525935a55265675a852d56e5af vh3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU407 : V 16777215 50666 vgA2 9 := va (Q:=50666) (M:=16777215) (A:=vgA2) (K:=9) (target:=50666) (ngoal:=16726549) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(15724270,9)]) (by decide +kernel) (bc (vb 0x2d0410820c31281441851c62262472882c931434a38b3cc40d44e48f41052c5515925d391756e9af5165e7 vh3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU410 : V 8191 1514 [15,240,273,1092,2184,3840,4642] 7 := va (Q:=1514) (M:=8191) (A:=[15,240,273,1092,2184,3840,4642]) (K:=7) (target:=1514) (ngoal:=6677) (m60:=vgz) (guard:=32) (binit:=32) (lanes:=[(6007,7)]) (by decide +kernel) (bc (vb 0x4708409010214814b2032492d130a36d38e30f vf1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh4 : V 314560 35904 [192,17472,34944,49152,265216] 4 := vb 0x110560970e210e14f1811c22142552832c43201211453c61a546748722a26c1ed2ae5ef2e32e84882d32cb vf2 rfl
set_option maxRecDepth 10000 in
lemma vh5 : V 3003 2074 [11,176,273,546,2184,2816] 5 := vb 0x20030110c11901c42082492962c73203613a22e32654674a84ea52c2ad5ae5ef2d7254255 vgl rfl
lemma vgU415 : V 32767 350 vgA3 6 := va (Q:=350) (M:=32767) (A:=vgA3) (K:=6) (target:=350) (ngoal:=32417) (m60:=18014398509481983) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh6 : V 14605776 40016 [131280,265472,577536,1052944,4211776,8423552] 6 := vb 0x100510940d610216f1831c12082552892c730536138628432544a48c48b44e4ad58f5cd7ec46e8578a05e29929d3a63a67 vgU415 rfl
set_option maxRecDepth 10000 in
lemma vh7 : V 8436667 38938 [11,176,2816,4369,8738,45056,8423560] 7 := vb 0x208e0c31441901c620b2163083073a23094254674a84ea52c32d5ae5cd7ef80f8118948158978205e1 vhe rfl
set_option maxRecDepth 10000 in
lemma vgU422 : V 16777215 40026 vgA2 9 := va (Q:=40026) (M:=16777215) (A:=vgA2) (K:=9) (target:=40026) (ngoal:=16737189) (m60:=0xffffffffffffffffffffffffffffffff) (guard:=vex) (binit:=9436183315233060) (lanes:=[(152912,5),(314560,5),(3003,6),(14605776,7),(134621,7),(184541,7),(8445197,7),(8449774,8),(8436667,8)]) (by decide +kernel) (bc (vb 0x100540960e010414f1831d12022552812d73063613052a31e54474a822a26c46d2ee5ef2a7292 vf2 rfl) (bc (vo rfl vh4) (bc (vo rfl vh5) (bc (vo rfl vh6) (bc (vb 0x500820c310714f1081091042552852c63203612e22a342544a4a84ea46c56d5ae5ef2d12942d69922972cb vf1 rfl) (bc (vb 0x20100810c310814f1091142552962d730536114442544a4a832a46c2ad2ee5ef7cd8518a0992 vf1 rfl) (bc (vb 0x70560880c910e14f0100910c12552822c33041211453062e54674a84ea26c2ad5ae5ca7cd7d48578a02e25ef veo rfl) (bc (vb 0xf0410820c310e1441851c62142472882c93203cc4254674a83ea52c56d5ae5cd5ef8108518958568178a1 vhe rfl) (bc (vo rfl vh7) vc))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU427 : V 16777215 40030 vgA2 9 := va (Q:=40030) (M:=16777215) (A:=vgA2) (K:=9) (target:=40030) (ngoal:=16737185) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=vds) (binit:=2303738915044) (lanes:=[(314560,5),(3003,6),(14605776,7),(123118,7),(8453903,8),(4224887,8),(8436667,8)]) (by decide +kernel) (bc (vo rfl vh4) (bc (vo rfl vh5) (bc (vo rfl vh6) (bc (vb 0x220490860c310e0c71c10542552962d73201083853c240a4674a83ea42c2ad2ee5ef8103918a196338b veo rfl) (bc (vb 0x10e14f1901d12052462872c830930a30b30c3264674a84ea52c56d5ae5cd7ef8148558965d78208618a25e3 vh0 rfl) (bc (vb 0x20e110814714911114b14c1573053443863e33264674a84ea52c56d38d5ef7ee34f85085435585636084e vhe rfl) (bc (vo rfl vh7) vc))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU434 : V 131071 40170 [15,240,3840,4369,8738,17476,61440,100488] 9 := va (Q:=40170) (M:=131071) (A:=[15,240,3840,4369,8738,17476,61440,100488]) (K:=9) (target:=40170) (ngoal:=90901) (m60:=0xffffffffffffffffff) (guard:=vfg) (binit:=579479780) (lanes:=[(69134,5),(28791,6),(126478,7),(113584,7),(119005,7)]) (by decide +kernel) (bc (vb 0x1504608210808918a10b0941851812c33203613a23e34072d742f vf2 rfl) (bc (vb 0x80470890e010214110314b1142551562d73053443863e342f3223a134d38e vgl rfl) (bc (vb 0x150440850460a20631af1cb2142411c22c33203473883c940a3d74213cc40e3cf veo rfl) (bc (vb 0x2304b0940d51011421af1c32072481562c93043453a23c640a4173203e140c3ce veo rfl) (bc (vb 0x706f0880c91011631020d42552962d73043613853c640a30b42032240d40f veo rfl) vc))))) (by decide +kernel)
def vfs : vay := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x26b21212056424249ac848493a990901c00eee04e6640249dcc84c93999009271320004ce40264b05d85813190009039332004f266400b05d8058169099026d213204d2424000b484c8136909902692120068340374d06e8069a0d00dd31a19818034330300e66600134909003399980054a80280e48700713190009275321202d141400e007007159aa00a3181980052828280a8d00050a6005501940c0c02b015400c606600138990002652012062430030a485005198cc000,0x20001200040404008000480200090000000e00040002401000480080900002120000008002400000058010900000002220002024000000000580010110004001200424000000080880020009002120000000003400006800000000d000200018000110100022200004009000080180000800280008000700100009010120000100140000000070010000a0101800000800280008000500400500004000c001001400020060000809000021200000040003000800050080c000,0x21200000020202008480000109000000000e000424000004048000109000005032000042400000058000021100090011100004240000005800000080880021200000804040001000480109000004020200003400000068000000d000000801800000220200044400010900000101800004280000040700001090000021200000414000000070000080a00010008800020280000850000022001500100c0000201400004060000109000004420120020300000405000010c0000,0x4020202004000241008080828190100400e2200a0640040848000021110092011000008440064100d808100800080091120008044400100d80080200090040202204020200002404c002010110209012000804004410088068201001d0101800000400030020060002010100021800001008008020010010201000104422120080404002001001010a0000208118001000808020100010800044008004040080044004002200020110002010010020010010200100108044000,0x20901210012024208040404100880800800444040220020108880c900880080000000040200220201101000000000010120004022200020110010048098020101100412024000848000104809800000000020100134402200208040044100088080100300004060001008080010088800402002004002002100800082011010020101000400200204022002000000004002020080400040000000010008080200110008004400100880000000000040020020800400410088000,0x424000082404840000000010008880000000008044044000000000000000000000000804404000000000021200004122240080440040109000020901300000000000000000000000000000000040200220804400410080088200110100203000008600000000000020111000000000008004004000000000000000000000000800400410088008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000100000002000000040000000c0000001000000028000000400000006000000100000003000000030000000800000010000000300000004000000080000000c00000020000000400000006000000180000003000000060000000800000010000000200000003000000080000000c000000200000003000000080000000c000000200000004000000060000000c000000180000003000000060000000c000000180000003000000060000000c000000180000003)
def vcv : Nat → List W → Nat := vcd (vce 30) vfs
def vb6 : vc0 := vco 31 48 6 vfs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK436 : vdo vgNf 640490 vb6 = true := by decide +kernel
abbrev vgP436 : List (Nat × Nat) := [(5049821,8),(3018478,8),(460663,8),(503246574,10),(519110655,10),(1772475,8),(534773519,10),(535822320,10),(269480191,10)]
abbrev vha := vgFreeRoots vgNf 640490 11 [1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696] vgP436
abbrev vdp := ve6 vgNf 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 11 vha
abbrev vek := vdl (veg vb6 vcv) vgNf 640490 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck436_0 : ((vdp.drop 0).take 5).all vek = true := by decide +kernel
abbrev vgh := ((vdp.drop 5).take 1)
abbrev vfb := ve6 vgNf 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 10 vgh
abbrev vfc := vdl (veg vb6 vcv) vgNf 640490 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested436_1_0 : ((vfb.drop 0).take 21).all vfc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested436_1_1 : (vfb.drop 21).all vfc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck436_1 : ((vdp.drop 5).take 1).all vek = true := vg4 (veg vb6 vcv) vgNf 640490 1073101333 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 7 vgh (by decide +kernel) (vcf (xs:=vfb) (p:=vfc) (d:=0) vgNested436_1_0 vgNested436_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck436_2 : ((vdp.drop 6).take 28).all vek = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck436_3 : (vdp.drop 34).all vek = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved436 : vha.all (vdl (veg vb6 vcv) vgNf 640490 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 11) = true := vg4 (veg vb6 vcv) vgNf 640490 1073101333 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vex 8 vha (by decide +kernel) (vcf (xs:=vdp) (p:=vek) (d:=0) vgCheck436_0 (vcf (xs:=vdp) (p:=vek) (d:=5) vgCheck436_1 (vcf (xs:=vdp) (p:=vek) (d:=6) vgCheck436_2 vgCheck436_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU436 : V vgNf 640490 [1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696] 11 := vbl (Q:=640490) (M:=vgNf) (A:=[1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696]) (K:=11) (target:=640490) (ngoal:=1073101333) (m60:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=vex) (binit:=9436115652458723) (lanes:=[(5049821,8),(3018478,8),(460663,8),(503246574,10),(519110655,10),(1772475,8),(534773519,10),(535822320,10),(269480191,10)]) (veh vcv vgTreeOK436) (by decide +kernel) (bc (vb 0x600820c31041511851c620724f2882c93143552563d728a46148b30c3654a63cd5e862a66c6ad6ee72f7713e38533e7362 vgU380 rfl) (bc (vb 0x1104708b0c311014804c14420e24514904131415539625706044648a30246538d4a75e862a66c6ad6ee72f7713a38128533a6822 vh0 rfl) (bc (vb 0x304700b0d01011450491e02462d13143553960d72c444848c3233653a64a75e862a66c6ad6ee72f77146281281334f vgU395 rfl) (bc (vb 0x260410820c31251441851c62222472882c932a34a38b3cc42044d48e4cf5105515925d361466c6956d67177716ef8276a88a15ee62362d69871971b71c vgU404 rfl) (bc (vb 0x4204614a24e35115525935d462a6556966d77187716656a66e772866c6ad6ee72f vgU407 rfl) (bc (vb 0xa08f0c610c1a029031435509629740b4434a230734d4664275e862a66c6ad6ee72f771363812365361 vgU410 rfl) (bc (vb 0x12516a1ac1ed2052462872c830934a38b3cc40d44e48f4d05115665925d36146556966d77187717ee8278688a06626a366f6d971a6db vgU422 rfl) (bc (vb 0x2a06c0ad0e11011421831c42052462872c830934a38b3cc40d44e48f4d05255515925d36146556966d77187717ee6278688a066296362666f6996da71b71c vgU427 rfl) (bc (vb 0x2212622a32ef30934a38b3cc40d44e48f4d05255665a75e862a66c6ad6ee7117717d7712713720514555716 vgU434 rfl) vc))))))))) vgSolved436
lemma vgU438 : V 2047 936 [56,73,146,292,448,519] 8 := va (Q:=936) (M:=2047) (A:=[56,73,146,292,448,519]) (K:=8) (target:=936) (ngoal:=1111) (m60:=vgNf) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhf : V 2047 94 [67,140,304,533,1066] 6 := va (Q:=94) (M:=2047) (A:=[67,140,304,533,1066]) (K:=6) (target:=94) (ngoal:=1953) (m60:=vgNf) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU445 : V 524287 5621 vgA1 9 := va (Q:=5621) (M:=524287) (A:=vgA1) (K:=9) (target:=5621) (ngoal:=518666) (m60:=0x3ffffffffffffffffffffff) (guard:=vgNa) (binit:=9054373) (lanes:=[(352616,4),(441398,7),(449926,7),(225499,7)]) (by decide +kernel) (bc (vb 0x2b06e08a0c210e1411841da20321f2a02e23263863ea40846c48760d4106c96d9a0f429 vh2 rfl) (bc (vb 0x260410820cd1031441991da21c25f2852c62c73483a93c942b44a48b2e736c3ea44e7ee84c4908604a2 vhf rfl) (bc (vb 0x260410820cd10e1501991c320425f2852c62072a73882c942b44a48b2e966c6ea45a7ee84c39c4a084f vhf rfl) (bc (vb 0x20ab0c60d01841c321c25f2a02e230734938832a40b44a4ae62666736944d42c60e65964f45a451 vhf rfl) vc)))) (by decide +kernel)
lemma vgU447 : V 4095 1350 [146,292,448,519,1080,2121] 8 := va (Q:=1350) (M:=4095) (A:=[146,292,448,519,1080,2121]) (K:=8) (target:=1350) (ngoal:=2745) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU449 : V 8191 1382 [73,146,519,1080,2496,4388] 8 := va (Q:=1382) (M:=8191) (A:=[73,146,519,1080,2496,4388]) (K:=8) (target:=1382) (ngoal:=6809) (m60:=vgz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh8 : V 1023 811 [56,71,137,274,548] 7 := va (Q:=811) (M:=1023) (A:=[56,71,137,274,548]) (K:=7) (target:=811) (ngoal:=212) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf3 : V 4095 2263 [56,73,448,519,1170,2340] 8 := va (Q:=2263) (M:=4095) (A:=[56,73,448,519,1170,2340]) (K:=8) (target:=2263) (ngoal:=1832) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU456 : V 4095 1798 [7,292,448,568,1097,2194] 8 := va (Q:=1798) (M:=4095) (A:=[7,292,448,568,1097,2194]) (K:=8) (target:=1798) (ngoal:=2297) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU458 : V 4095 1132 [7,73,448,568,1170,2340] 8 := va (Q:=1132) (M:=4095) (A:=[7,73,448,568,1170,2340]) (K:=8) (target:=1132) (ngoal:=2963) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh9 : V 255 99 [19,44,69,138] 6 := va (Q:=99) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=99) (ngoal:=156) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU462 : V 1023 774 [42,67,140,304,533] 7 := va (Q:=774) (M:=1023) (A:=[42,67,140,304,533]) (K:=7) (target:=774) (ngoal:=249) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU466 : V 16383 4982 [73,519,1080,2496,4242,8484] 8 := va (Q:=4982) (M:=16383) (A:=[73,519,1080,2496,4242,8484]) (K:=8) (target:=4982) (ngoal:=11401) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma via : V 127 52 [5,12,19,42] 6 := va (Q:=52) (M:=127) (A:=[5,12,19,42]) (K:=6) (target:=52) (ngoal:=75) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU471 : V 8191 2773 [56,73,146,519,1472,2340] 8 := va (Q:=2773) (M:=8191) (A:=[56,73,146,519,1472,2340]) (K:=8) (target:=2773) (ngoal:=5418) (m60:=vgz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU474 : V 4095 1580 [7,56,73,960,1170,2340] 8 := va (Q:=1580) (M:=4095) (A:=[7,56,73,960,1170,2340]) (K:=8) (target:=1580) (ngoal:=2515) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU476 : V 4095 2913 [56,73,292,519,1472,2194] 8 := va (Q:=2913) (M:=4095) (A:=[56,73,292,519,1472,2194]) (K:=8) (target:=2913) (ngoal:=1182) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU479 : V 4095 1620 [7,56,73,448,658,1316] 8 := va (Q:=1620) (M:=4095) (A:=[7,56,73,448,658,1316]) (K:=8) (target:=1620) (ngoal:=2475) (m60:=vgN5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgm : V 127 71 [10,12,19,37] 6 := va (Q:=71) (M:=127) (A:=[10,12,19,37]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU487 : V 1023 733 [18,36,71,184,265] 7 := va (Q:=733) (M:=1023) (A:=[18,36,71,184,265]) (K:=7) (target:=733) (ngoal:=290) (m60:=2097151) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU489 : V 1023 566 [21,42,67,140,304] 7 := va (Q:=566) (M:=1023) (A:=[21,42,67,140,304]) (K:=7) (target:=566) (ngoal:=457) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vib : V 1023 910 [3,42,76,176,277] 7 := va (Q:=910) (M:=1023) (A:=[3,42,76,176,277]) (K:=7) (target:=910) (ngoal:=113) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgn : V 255 242 [19,44,69,138] 4 := va (Q:=242) (M:=255) (A:=[19,44,69,138]) (K:=4) (target:=242) (ngoal:=13) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU498 : V 32767 32300 vgA3 7 := va (Q:=32300) (M:=32767) (A:=vgA3) (K:=7) (target:=32300) (ngoal:=467) (m60:=18014398509481983) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU501 : V 32767 32610 vgA3 7 := va (Q:=32610) (M:=32767) (A:=vgA3) (K:=7) (target:=32610) (ngoal:=157) (m60:=1125899906842623) (guard:=32) (binit:=34) (lanes:=[(13851,5)]) (by decide +kernel) (bc (vb 0x8f0c31041501931d52162452862e830734826e2a732b36d90a vgn rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU503 : V 524287 520546 vgA1 9 := va (Q:=520546) (M:=524287) (A:=vgA1) (K:=9) (target:=520546) (ngoal:=3741) (m60:=0xffffffffffffffffffffff) (guard:=vfg) (binit:=562448676) (lanes:=[(235011,5),(371240,5),(433158,5),(520184,8),(487935,8)]) (by decide +kernel) (bc (vb 0xa10cd10f1501931d52162432842e22853672a840744842e46d78a78b91fa91 vgn rfl) (bc (vb 0xd05f0a20c110f1421931d52162432a12c42e53453683c640746d40842e3ca3cc98ea91 vgn rfl) (bc (vb 0x210810cd10f1501931d521625f2842c32853672a842b44846e2cb84c922b12 vgn rfl) (bc (vb 0x2b0500930c11021431841c52062472882c932534a38b38c40d44e5215627a752856a42e7ad451792 vgU498 rfl) (bc (vb 0x25f2a12e230a34b38c3ea40d44e48f4254674a842b46d4ae vgU501 rfl) vc))))) (by decide +kernel)
lemma vgU505 : V 1023 930 [42,67,140,304,533] 7 := va (Q:=930) (M:=1023) (A:=[42,67,140,304,533]) (K:=7) (target:=930) (ngoal:=93) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := vaw (Ms:=64340865083) (Ks:=11) (by decide +kernel) (vo rfl vgU18)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := vaw (Ms:=46892497643) (Ks:=11) (by decide +kernel) (vo rfl vgU27)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := vaw (Ms:=64356331520) (Ks:=11) (by decide +kernel) (vo rfl vip)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := vaw (Ms:=801042479) (Ks:=11) (by decide +kernel) (vo rfl vgU47)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := vaw (Ms:=64340868800) (Ks:=11) (by decide +kernel) (vb 113466586364998360 vip rfl)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := vaw (Ms:=vfe) (Ks:=10) (by decide +kernel) (vo rfl vgU58)
abbrev vgExt2047 : List Nat := [63,4032,258048,vdt,vdu,vdv,vey,vez,ve0,ve1,ve2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vah 2047 6 vgExt2047 (fun w : Nat => if w = vdw then vey else if w = vdx then vez else if w = vdy then ve0 else if w = vdz then ve1 else if w = vd0 then ve2 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2955659098859,184592992,10),(2405181829155,68719484960,7),(2680069816359,137447604260,8),(2405181688035,206158432352,7),(2611350233088,274886303744,7),(2611350077478,412325249060,7),(2931315179562,551903297568,7),(2405769031680,2199073595392,7),(2931315351552,2201170780160,7),(2405768890560,2336512542784,7),(2405769031715,2405232025632,8),(3489661132800,2218350616576,7),(3560309784576,3386632044544,8)]) (by decide +kernel) (bc (vb 0x1304e0990c912a1441911cc15c24729a1c23121cd3a63c82683c301e4e5 viq rfl) (bc (vb 0x150610920cd10e1431a51e622a0d41201420c9547848 van rfl) (bc (vb 0x22626a2a52e730b34938c44a vhj rfl) (bc (vb 0x60490aa0e512600318504c vbo rfl) (bc (vb 0x4f0a70c910e1661981d20ea1200611e2547046 van rfl) (bc (vb 0x2a0480850e70981421a6155214 vbo rfl) (bc (vb 0x80610a40d51431a802622a4c90c15470468540e2 van rfl) (bc (vb 0x1a05e0990e612a16518e1d220d vbj rfl) (bc (vb 0xe0520900e612a1681a01e4222 vbj rfl) (bc (vb 0x2a04c0a611e1591a31dd2250574c55481606c75418496c3 vau rfl) (bc (vb 0xb04305a0ce12a14715e1d22252590262cd vhg rfl) (bc (vb 0x200640a30e612a16918e1d2211 vbj rfl) (bc (vb 0x260650a90ea10914b18a1cc4834c15825c462366071f764 vhd rfl) vc))))))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := vaw (Ms:=29444126400) (Ks:=10) (by decide +kernel) (vo rfl vgU96)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := vaw (Ms:=vfi) (Ks:=10) (by decide +kernel) (vo rfl vhn)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := vaw (Ms:=29451202560) (Ks:=10) (by decide +kernel) (vo rfl vhp)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := vaw (Ms:=vfi) (Ks:=10) (by decide +kernel) (vo rfl vgU111)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := vaw (Ms:=29444126400) (Ks:=10) (by decide +kernel) (vb 27701803311767 vhp rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := vaw (Ms:=vfi) (Ks:=10) (by decide +kernel) (vo rfl vgU117)
abbrev vgExt3071 : List Nat := [63,4032,258048,vdt,vdu,vdv,vey,vez,ve0,ve1,vds]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vah 3071 6 vgExt3071 (fun w : Nat => if w = vdw then vey else if w = vdx then vez else if w = vdy then ve0 else if w = vdz then ve1 else if w = vgNe then vds else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(1326389920979,19377685584,9),(1305670135827,68719484944,7),(1326071153875,156766307408,8),(1305670059219,206158431312,7),(1466009911296,292074553344,7),(1305988902912,1099561967616,7),(1326389919744,1187608788992,7),(1305988826304,1237000913984,7),(1305988902931,1305720397840,8),(3420689793024,2216219901952,7)]) (by decide +kernel) (bc (vb 0xe0490a30e910415a18c1c70592662821e031f01d3a5 vgU120 rfl) (bc (vb 0x1506108e0cd1031511a51e62290d41201420c9547848 van rfl) (bc (vb 0x140550a90e311616018e1cf22625f2902e51861c528128c04b1c72482490ca0c3 vem rfl) (bc (vb 0x60490a60e510302918504b vbo rfl) (bc (vb 0x605b0a70df1190251a31dd2294c95015471200611e20d4055 van rfl) (bc (vb 0x1a05d0990e612916518e1d120d vbj rfl) (bc (vb 0x1f0430460d91010441a51e92264c554858259a5a06c77145a3849 vau rfl) (bc (vb 0x2904b0a61011591a31dd2250574c55481606c75548496c3 vau rfl) (bc (vb 0xb04305a0ce10715d1291d12252590262cd vhg rfl) (bc (vb 0x2405e0aa0df1191651a31dd2294c95015471201e20610d4046 van rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := vaw (Ms:=15270937486) (Ks:=10) (by decide +kernel) (vb 0x610a00e21cf20e25021a1db25c4d5 vfz rfl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := vaw (Ms:=32715573150) (Ks:=10) (by decide +kernel) (vo rfl vhb)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := vaw (Ms:=63265308730) (Ks:=10) (by decide +kernel) (vo rfl vhs)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := vaw (Ms:=32212379550) (Ks:=10) (by decide +kernel) (vb 58976800457757 vhb rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := vaw (Ms:=32212379550) (Ks:=10) (by decide +kernel) (vb 0x861d421825629735a39e3dc41d824 vhs rfl)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := vaw (Ms:=494260253) (Ks:=10) (by decide +kernel) (vb 0x110550850dd0a33533813d939f55a5a06846a2 vhn rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,vdt,vdu,vdv,vey,vez,ve0,ve2,vds]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vah 3583 6 vgExt3583 (fun w : Nat => if w = vdw then vey else if w = vdx then vez else if w = vdy then ve0 else if w = vd0 then ve2 else if w = vgNe then vds else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3161108179886,10529572,10),(893353250829,68719509508,7),(962076344334,137441050628,7),(977108729856,277027487744,7),(893356658688,343599775744,7),(962076345216,412318958336,7),(1814623682586,569083166736,7),(1814623684224,706522121728,7),(1814623789056,1668594835456,7),(977105060750,689342251780,8),(977108729870,964222255108,8),(2931315354240,2201170782720,8)]) (by decide +kernel) (bc (vb 0x1605208d0c812a1431a80d120c2472a720215535038b3460d82014a64d3 vgU164 rfl) (bc (vb 0x2104d0a00e21251671901cf2280551d41961c90410850460c8 van rfl) (bc (vb 0x90610a00e21261671c11e84d50850460c8 van rfl) (bc (vb 0x490870c60c80a70e60684e15438420e2 van rfl) (bc (vb 0x280560900e511314d1a71d520f vbo rfl) (bc (vb 0x2804a0960e71141551a6205 vbo rfl) (bc (vb 0x230490a00c81071661280e9062 vbj rfl) (bc (vb 0x2804a08b0c61090c31a61dd1290570e34c55486446c75417da854 vau rfl) (bc (vb 0x1105008e0c31091a91e81260e305701d4c55486446c7854 vau rfl) (bc (vb 0x2109a0d41281671a61c12192532a02e22490cb50c58a584087688706583585 ven rfl) (bc (vb 0x260430470cb1271550541e12282560e02e2 vdq rfl) (bc (vb 0x680ea1661d42562d81cc142144 vgU0 rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := vaw (Ms:=vgy) (Ks:=10) (by decide +kernel) (vo rfl vgU182)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := vaw (Ms:=32723435550) (Ks:=10) (by decide +kernel) (vo rfl vhv)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := vaw (Ms:=vgy) (Ks:=10) (by decide +kernel) (vo rfl vgU195)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := vaw (Ms:=32220241950) (Ks:=10) (by decide +kernel) (vb 58976800457757 vhv rfl)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := vaw (Ms:=16361780160) (Ks:=11) (by decide +kernel) (vo rfl vgU204)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := vaw (Ms:=255651855) (Ks:=10) (by decide +kernel) (vb 0x201408e0c811919021629c30109338d41b39559a vhx rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,vdt,vdu,vdv,vey,vez,ve1,ve2,vds]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vah 3839 6 vgExt3839 (fun w : Nat => if w = vdw then vey else if w = vdx then vez else if w = vdz then ve1 else if w = vd0 then ve2 else if w = vgNe then vds else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(1031043871695,184591172,10),(481036365831,68719484932,7),(481038172167,137439215620,7),(481036337607,206158430532,7),(481153806336,274928246784,7),(1443114516501,343601840148,7),(481153778112,412367192384,7),(977105059854,551903297540,7),(2542630338597,343606034468,7),(481155641344,343647985664,8),(481038200839,481036607492,8)]) (by decide +kernel) (bc (vb 0x1304e08408912715c1911cc08224729a1d931208d3833c82683a601b4e5 viq rfl) (bc (vb 0x150610cd10e14f1a51e62270d41201420c9547848 van rfl) (bc (vb 0x210550c91131411a61e50e7120547848 van rfl) (bc (vb 6938092442633793925 vbo rfl) (bc (vb 0x1a05b0990e612716518e1cf20d vbj rfl) (bc (vb 0x1d0550970d31231421a51e72290da4c51545480a06c7086849 vau rfl) (bc (vb 0x270650a611b1591a31dd2174c55482021606c75418496c3 vau rfl) (bc (vb 0x80610d51a80262274c90c15478540e2 van rfl) (bc (vb 0x1d0580970d31151631a51e722a0da4c55480820a06c7086849 vau rfl) (bc (vb 0x2505908d0d312615a18e1d422725b28f2d5 vdf rfl) (bc (vb 0x200608a0d312602518e1d422708d28f2d5 vdq rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := vaw (Ms:=32220243840) (Ks:=10) (by decide +kernel) (vo rfl vgU229)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := vaw (Ms:=391906775) (Ks:=10) (by decide +kernel) (vb 0x1408e0c811a14519621029c31545b5995d771e vgU233 rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := vaw (Ms:=8253471) (Ks:=10) (by decide +kernel) (vb 0x140a00c810e0d12052573152033a13c90cf49600432248a49065c681653 vfz rfl)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := vaw (Ms:=6125015) (Ks:=10) (by decide +kernel) (vo rfl vhx)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := vaw (Ms:=25082033600) (Ks:=10) (by decide +kernel) (vb 0x1931d421829739269e824 vgU244 rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := vaw (Ms:=24702185495) (Ks:=10) (by decide +kernel) (vo rfl vgU249)
abbrev vgExt3967 : List Nat := [63,4032,258048,vdt,vdu,vdv,vey,ve0,ve1,ve2,vds]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vah 3967 6 vgExt3967 (fun w : Nat => if w = vdw then vey else if w = vdy then ve0 else if w = vdz then ve1 else if w = vd0 then ve2 else if w = vgNe then vds else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(1605629904320,19377685824,9),(481036365831,68719484932,7),(481036337607,137438953796,7),(755914289856,206158471744,7),(481038200832,274878177280,7),(481153806336,343647723520,7),(481153778112,412367192384,7),(977105059854,551903297540,7),(1326071153856,225485784128,7),(1326389997568,1118889320448,8),(481038172615,206158692676,8),(481038200839,481036607492,8)]) (by decide +kernel) (bc (vb 0x2106309d0da12015f1821c12042592832db3263653a93e7 vf0 rfl) (bc (vb 0x210620a00cf12516718e1cd2261d51960d40c91c10851c6048 van rfl) (bc (vb 10396569020790890853 vbj rfl) (bc (vb 0xd04e0900e512614a19a1d422816001d0570a31c55481846c7849 vau rfl) (bc (vb 0xf04d08e0c11131491a71e51660610d51204c20d45470c6848 van rfl) (bc (vb 0x2605a08e0e511914d1a71db20f vbo rfl) (bc (vb 0x1b0440990651261671a01d421a1c55485820a321701d6c76c6849 vau rfl) (bc (vb 0x80620a00e11281671850062264c95015470960d4055 van rfl) (bc (vb 0x1f0460e512604b19a1d42290601c55485821846c7701849 vau rfl) (bc (vb 0x1a0600a60c611d0e31a91d121925f2a52cd2d43563853c11d51cb34720e24804a0c9084 vem rfl) (bc (vb 0x304b0070d31271660021ca2061d50252d4 vdf rfl) (bc (vb 0x304b0070d312714f0251d522624e04d2d4 vdq rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := vaw (Ms:=7635468743) (Ks:=10) (by decide +kernel) (vb 0x220610a00df1901cf20e25921a1db4964d5 vfz rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := vaw (Ms:=55616474355) (Ks:=10) (by decide +kernel) (vb 0x408618a20c61c69e7a2824 vhb rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := vaw (Ms:=20724920339) (Ks:=10) (by decide +kernel) (vo rfl vhz)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := vaw (Ms:=119304647) (Ks:=10) (by decide +kernel) (vb 0x220610a00c11901cf20e2473042031c225c4964d560a649688 vfz rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := vaw (Ms:=20719940819) (Ks:=10) (by decide +kernel) (vb 6763135639 vhz rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := vaw (Ms:=119304647) (Ks:=10) (by decide +kernel) (vb 0x400d18a1990223603a13dc49619064e68f vfz rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vdt,vdu,vdv,vez,ve0,ve1,ve2,vds]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vah 4031 6 vgExt4031 (fun w : Nat => if w = vdx then vez else if w = vdy then ve0 else if w = vdz then ve1 else if w = vd0 then ve2 else if w = vgNe then vds else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(1605635932160,19382140928,9),(767725449216,70867001344,7),(481038172167,137439215620,7),(755914289856,206158471744,7),(481038200832,274878177280,7),(481038172608,412317122880,7),(1326071152659,88046829584,7),(1326071153856,225485784128,7),(1305988904128,1099561968704,8),(1326389919744,1187608788992,7),(481036366279,206158438724,8),(481038200839,481036607492,8)]) (by decide +kernel) (bc (vb 0x140570930d511a15d1991db22026329f2e13263693a53e7 vgU274 rfl) (bc (vb 0xe04d0900e61251681a01df222 vbj rfl) (bc (vb 0x220610a00c11261671931c91e51964d50850460c8 van rfl) (bc (vb 0x2506608a0ce10d1501971dd2280a31140da1605481826c7541849 vau rfl) (bc (vb 0x4f0a70c910e1661931cd0e51e2120061196046 van rfl) (bc (vb 0x250660930e7114155182205 vbo rfl) (bc (vb 0x80490a00e910716612502305f vbj rfl) (bc (vb 0x2506608b0c611f0c31971dd2290e34c55481826446c75417da849 vau rfl) (bc (vb 0x1d04d0910e911a1661961d42192452982e50623603c90a44411cc18a28818e04b044142 vgU0 rfl) (bc (vb 0x5908411f1a91e52264c55485826636c7849 vau rfl) (bc (vb 0x1409a0ce1261671931c121926528f2cd2d50c329b1891cb58a184706 ven rfl) (bc (vb 0xb0430470ce1271550541cf2252530262cd vdq rfl) vc)))))))))))))
abbrev vgExt4063 : List Nat := [vd1,vd2,vd3,vd4,vd5,vdw,vdx,vdy,vdz,vd0,vgNe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vah 4063 6 vgExt4063 (fun w : Nat => if w = 63 then vd1 else if w = 4032 then vd2 else if w = 258048 then vd3 else if w = vdt then vd4 else if w = vdu then vd5 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3052655194112,19333947392,9),(2408402911427,70866960448,7),(3591951683584,292074553344,7),(2823942569990,551903297540,7),(2570538033178,88046870544,8),(2566243049494,294205267988,8),(2683280830659,483183829056,8),(2410550395205,2199023255876,7),(2621003829824,2199023288896,7),(2622077575808,2338609734144,7),(3049433169920,2491087355904,7),(2825016573959,2819646291972,8),(2572685525020,2491081064468,8)]) (by decide +kernel) (bc (vb 0x140570960d312815f1911d02222672a02e33093463aa vgU290 rfl) (bc (vb 0x210550a50df1661a01d422a1c90415470e20460c8 van rfl) (bc (vb 0x1104d0a70dd1191691a31df22a0610154c95471200d41e2046 van rfl) (bc (vb 0x90610a00c11a81e50ea4d5547848 van rfl) (bc (vb 0x50520a50e40181511891e72632ea3e015404114c54a0480c30c6 vgU0 rfl) (bc (vb 0x110540a00e710e14518f1e52232472a12ea1582643c901204c54a1480962a21420c6 vgU0 rfl) (bc (vb 0x140550aa0e512718e1cf22024d29f2e62481892453c13cc04b5475430d6 vem rfl) (bc (vb 10403612424683278815 vbj rfl) (bc (vb 0xa0620900e612a1671df20d vbj rfl) (bc (vb 0x2a04608e0ca1090501a61dd1270da0a30604c55485826c7541854 vau rfl) (bc (vb 0x110430d01091481a716a1280da01d4c55605a36c7546854 vau rfl) (bc (vb 0x30040251281541931d522a26029f2e1 vdq rfl) (bc (vb 0x1106709a0db11916518f1d022326a2a12e21821c34894cb50c58a1041c7108706 ven rfl) vc))))))))))))))
abbrev vgExt4079 : List Nat := [vd1,vd2,vd3,vd4,vd6,vdw,vdx,vdy,vdz,vd0,vgNe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vah 4079 6 vgExt4079 (fun w : Nat => if w = 63 then vd1 else if w = 4032 then vd2 else if w = 258048 then vd3 else if w = vdt then vd4 else if w = vdv then vd6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3937735016467,19382140944,9),(1580598309059,68769816640,8),(1305720389827,206208761920,7),(1443192918021,274894684164,7),(1443159355395,343647723520,7),(1718089154566,549789368324,7),(1718327705620,1099515822100,7),(1305753944389,1168247882052,7),(1718276587537,1168252338192,7),(3389064740884,1116691496980,7),(1787081262464,1786744145152,8),(3372706955269,2199040032772,7),(3454512661568,3315731530816,7)]) (by decide +kernel) (bc (vb 0xc0480a30da1041541a005721925329f01d3293683aa3e5 vf0 rfl) (bc (vb 0x201408b0c911915a1831d50e52691a72e630135338c44a3473055c430631830e vhj rfl) (bc (vb 0x804909a0e6125169185006059 vbo rfl) (bc (vb 0x2104d0a00cf11915b1a71e52290550d40c9041547103142848 van rfl) (bc (vb 0x90480990e710e14d1a505a029 vbo rfl) (bc (vb 0x90610a00c111a15b1a81e50e94d5547103142848 van rfl) (bc (vb 0x2905d0870e51011680971db215 vbj rfl) (bc (vb 0x1d05909a0e511b1661a31e92204c55485820846c72068496c3 vau rfl) (bc (vb 0x1d0590930c111a1421a51e92280a34c55485a01574c46c7849 vau rfl) (bc (vb 0x2905d0870e510116a0a31db221 vbj rfl) (bc (vb 0x2605409b0e812915d19a1c32042572822d5 vhg rfl) (bc (vb 0x2105f0a00c61190db1aa1e52294c95015471030c20d50d4848 van rfl) (bc (vb 0x1f0590aa0c310114b1a31e92261604c55485826446c77148496da vau rfl) vc))))))))))))))
abbrev vgExt4087 : List Nat := [vd1,vd2,vd3,vd5,vd6,vdw,vdx,vdy,vdz,vd0,vgNe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vah 4087 6 vgExt4087 (fun w : Nat => if w = 63 then vd1 else if w = 4032 then vd2 else if w = 258048 then vd3 else if w = vdu then vd5 else if w = vdv then vd6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(4143893524480,19382149120,9),(893353996291,68719747072,7),(893354528773,274878169092,7),(893355593737,343599775744,7),(3051581186048,569089499136,8),(755915555141,618475553092,7),(893359054870,824637923348,8),(893355061255,893353467908,8),(1718344744981,1099532861460,8),(2822868566021,2199023517700,7),(3034397057024,2750928691200,7)]) (by decide +kernel) (bc (vb 0x1405a0a00e911715d1a31d121325929f2e830c3443aa3e7 vf0 rfl) (bc (vb 0x150610a50cd10e1671931c91e80d41201960e20460c8 van rfl) (bc (vb 0x2104d0a00cf1131411a71e52280550d41030c9547848 van rfl) (bc (vb 0x90560930c811014d1a50e7028 vbo rfl) (bc (vb 0x560820e810916218a1ea10e1902912e71201a329f4834975c46076457067488cc vhd rfl) (bc (vb 0x1d05309a0e51151661a31e82200574c55480846c72068496c3 vau rfl) (bc (vb 0x1105b09a0ce11916518f1e720a22828c0c31824894d5593104107108706 ven rfl) (bc (vb 0x200300402512714d18e1cf2282532942d5 vdq rfl) (bc (vb 0x140590a00e910e15d19b1e52172532952e83c944125644c2a25c80581a4152087144 vgU0 rfl) (bc (vb 0x2105f0a00c61130c11aa1e52281034c95025470d4848 van rfl) (bc (vb 0x90480900c60ce1aa0680270e00a35575426446c770185d vau rfl) vc))))))))))))
abbrev vgExt4091 : List Nat := [vd1,vd2,vd4,vd5,vd6,vdw,vdx,vdy,vdz,vd0,vgNe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vah 4091 6 vgExt4091 (fun w : Nat => if w = 63 then vd1 else if w = 4032 then vd2 else if w = vdt then vd4 else if w = vdu then vd5 else if w = vdv then vd6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3120300662810,19333685264,9),(481036349635,68719484992,7),(481036378762,206158471680,7),(481036357957,274877907268,7),(481036387084,343597417220,7),(1511878832320,412367200320,7),(893354795014,549755822084,7),(893357723665,274882363408,7),(893359587352,343603707920,7),(893358788629,824638177300,8),(893355061255,893353467908,8),(2555505590284,2199023288324,7)]) (by decide +kernel) (bc (vb 0x110480a30cc1041541a00572252562a21283273453aa3c9 vf0 rfl) (bc (vb 0x210550a50cd10e1661a01d42270e21161c90411070460c8 van rfl) (bc (vb 0x2704908e0c810a1661a50c6050 vbo rfl) (bc (vb 10398545875052155341 vbj rfl) (bc (vb 0xa05009a0dd10f1661a51e72200231140575480846c7081206849 vau rfl) (bc (vb 0x2704e0840a610d15919a1dd2291140575481601a36c75418496c3 vau rfl) (bc (vb 0x90610a00c110e14f1a81e50e71031424d5547848 van rfl) (bc (vb 0x90510a70e81031651931cd017 vbj rfl) (bc (vb 0x110500880dd11a1421a50a72281570140055631600046c7849543 vau rfl) (bc (vb 0x80570870d310612509502822725128f2cd vdf rfl) (bc (vb 0x30040251281541931d522724e28d2cf vdq rfl) (bc (vb 0x80460a00e111004f1aa0252271034c95015470d4855 van rfl) vc)))))))))))))
abbrev vgExt4093 : List Nat := [vd1,vd3,vd4,vd5,vd6,vdw,vdx,vdy,vdz,vd0,vgNe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vah 4093 6 vgExt4093 (fun w : Nat => if w = 63 then vd1 else if w = 258048 then vd3 else if w = vdt then vd4 else if w = vdu then vd5 else if w = vdv then vd6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3731571684544,19377693760,9),(481036349635,68719484992,7),(2639257511552,156766348800,8),(481036391245,274877940548,8),(481036357957,343597384004,7),(1511878832320,412367200320,7),(962074272128,549755822336,7),(3458874737984,1116708275520,8),(3455603180672,1256311489536,7),(2638183765568,2216203159104,8),(2622077575808,2338609734144,7),(3731571684544,3730229437504,9)]) (by decide +kernel) (bc (vb 0x1105a0a00e911f15d1891c11a32592852e630c3443aa3e7 vf0 rfl) (bc (vb 0x150610a50cd10e1671961e22260d41200c9046 van rfl) (bc (vb 0x2a0500910e610916218a1d410e1972932e712006309f2831c11825c46076457067488cc vhd rfl) (bc (vb 0x1406708e0c81411960cd2102a52e60d508608c0cb0c2084 vem rfl) (bc (vb 0x604d0850e50a70261831cf202 vbo rfl) (bc (vb 0xd0670990ce1261441971d422901d15a1c55481820a31606c7849 vau rfl) (bc (vb 0x4f0a60c910e1671a81c20c31201e15471c6848 van rfl) (bc (vb 0x2a0690a60e311d15918a1db21619f2902e13463852814cc50b2073491d53480ce084043 vem rfl) (bc (vb 0x4b1261a91d422a0571c55486c7849 vau rfl) (bc (vb 0x110670a60ea1221631961df20125028a2cd2d434638528e20850b215084 vem rfl) (bc (vb 0x904a0900c61260ce1aa1d40270570e00a31c55486446c770185d vau rfl) (bc (vb 0x260690aa0e711915a18d1c522325d2892d119034839f1a0 vgU355 rfl) vc)))))))))))))
abbrev vgExt4094 : List Nat := [vd2,vd3,vd4,vd5,vd6,vdw,vdx,vdy,vdz,vd0,vgNe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vah 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then vd2 else if w = 258048 then vd3 else if w = vdt then vd4 else if w = vdu then vd5 else if w = vdv then vd6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3124596695070,19333685268,10),(481036374601,68719510080,7),(481036382923,206158471744,8),(893354528773,274878169092,7),(481036387084,343597417220,7),(893359587352,343603707920,7),(893354795014,549755822084,7),(893358522388,824637915156,7),(893355061255,893353467908,8),(2555505590284,2199023288324,7)]) (by decide +kernel) (bc (vb 0x250841011601951e32282672972ea3163473893c84064624a14cc vgU367 rfl) (bc (vb 0x80660900c212516700a20d vbj rfl) (bc (vb 0xc04b08d0ca1271501841c322518218e026 vdf rfl) (bc (vb 0x2204d0960c11131681a71cf2250611d51204c91d40870460c8 van rfl) (bc (vb 0xf0660970d411014a1a71e522316001d11a0c55480826c7849843 vau rfl) (bc (vb 0x110500820d41171481a716522809a01d0c55600e30846c7546849 vau rfl) (bc (vb 0xc910e14f1a81e70e5120161547848 van rfl) (bc (vb 0x250570e81021551a71d120f vbo rfl) (bc (vb 0xb04c08a0ce1281551931d422508d02704f vdq rfl) (bc (vb 0x604f0c21100081aa0272250e11204c95015470d5854844 van rfl) vc)))))))))))
abbrev vgExt4095 : List Nat := [vd1,vd2,vd3,vd4,vd5,vd6,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vah 4095 13 vgExt4095 (fun w : Nat => if w = 63 then vd1 else if w = 4032 then vd2 else if w = 258048 then vd3 else if w = vdt then vd4 else if w = vdu then vd5 else if w = vdv then vd6 else if w = vdw then 4399137296449 else if w = vdx then 8798274592898 else if w = vdy then 17596549185796 else if w = vdz then 35193098371592 else if w = vd0 then 70386196743184 else if w = vgNe then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(416678407694238,19333687060,11),(281543696233163,68719518272,8),(52101359121088,139771028032,9),(4741649485845,274882363412,8),(73209870811158,569087361044,8),(12251696202880,1256311489536,7),(72692335116340,2216215707700,8),(14305646915584,4400378585088,8),(22287659126805,4690104287252,8),(26525719855559,8796093284676,8),(26594437497222,8933531975940,6),(9689447817222,9345848844292,7),(88085497905204,17609378496564,8),(105720619992860,35201551959828,8),(108467258394240,35341144688128,8),(318871256956940,37383395344388,6),(105690974754368,70368895206976,8),(353080990315712,70506233472064,8),(212275268943920,71468255805488,6),(54989543493632,19791211692032,8),(20089715384320,17886395506688,8),(114652004589568,105572443660288,7),(307863257640967,26388279336964,8),(423364321607680,141854179852288,6),(286010463486272,281474976973120,6),(290556685099008,281477124235264,6),(286423068704768,281474997944320,6),(286972585181376,281475027042368,6),(287110091243968,282711977623872,7),(282368336298008,281474983034896,7),(290614667158154,290339789251072,7),(319451088027688,318858382540832,7),(60280943202317,60266983489540,9),(6958920830993,6889127542800,7)]) (by decide +kernel) (bc (vb 0x270410820c31041651a61c52062472882e032334938a3cb40c4614a24cd50e54f5905e862a66c6ad6ee72f771 vgU436 rfl) (bc (vb 0x8d0c310e1651841c52102462b1 vgU438 rfl) (bc (vb 0x1905a09f0e612716a1811c221c2432a02e23043453a93c642b46c4ae vgU445 rfl) (bc (vb 0x4f0820cd1031511931d52172652a72eb vgU447 rfl) (bc (vb 0x150410820d41031571a01e12232652a82ea32f vgU449 rfl) (bc (vb 0x2904b09a0dd1201631a61c322a26c0461c20c50c11c418a1c9 vh8 rfl) (bc (vb 0x180570850d50821481a11632242652aa2ef08108708624b24c vf3 rfl) (bc (vb 0xd04e0900d911a15c19f1e02222692ab2ec0090480870c31021410c628c vf3 rfl) (bc (vb 0x4f0820cd10315119f1e12232672ab2ed vgU456 rfl) (bc (vb 0xd31141551841c52062662ac2ed vgU458 rfl) (bc (vb 0x2d0440820891251661ac1c31c1108147 vh9 rfl) (bc (vb 0xe0410820cf1141551a51e722826c vgU462 rfl) (bc (vb 0x180570d51021411a11e32242652ad2ef0c910814728c vf3 rfl) (bc (vb 0x260630870c910816e0a11220c12432822ef24410628528c vf3 rfl) (bc (vb 0x220660a80d41161571a01c12232422832ea32e36f vgU466 rfl) (bc (vb 0x210620c112a16e1b1106 via rfl) (bc (vb 0x190660ae0cd1101511811dc21d2422832ef vf3 rfl) (bc (vb 0x1905a0a90f110e1511811c221d2662832ef304 vgU471 rfl) (bc (vb 0x2506909d0de1011421af1f0 vh9 rfl) (bc (vb 0xd04f0900d311515619f1e122226a2ad2ee vgU474 rfl) (bc (vb 0xe04f0910d41151571a01e12232672aa2ed vgU476 rfl) (bc (vb 0xe0500910e01221631a71ec22e26f vh8 rfl) (bc (vb 0xcd10e14f1931d421526c2ad2f1 vgU479 rfl) (bc (vb 0x1d05e0a30e41291701b1 via rfl) (bc (vb 0x310490930d512616b181 vgm rfl) (bc (vb 0xe0500a00e212716c1b1 vgm rfl) (bc (vb 0x130570990dd12816b1b1 vgm rfl) (bc (vb 0x310480990da12916b183044181 vgm rfl) (bc (vb 0x260690ab0d911a15b1811c2203271 vgU487 rfl) (bc (vb 0x110560900c11021571a51e7228271 vgU489 rfl) (bc (vb 0x310450a70c604e0d01a51c122c242243188247 vib rfl) (bc (vb 0x180640960c11221421a81ea22e271 vib rfl) (bc (vb 0x650820c312816a1ae1d521625f2a12e23043673853c642b46d487 vgU503 rfl) (bc (vb 0x5f08d0d11021631a51e722a26b vgU505 rfl) vc)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vck vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vf4 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[3,6]⟩,⟨.or,[5,7]⟩,⟨.or,[9,12]⟩,⟨.or,[2,8]⟩,⟨.or,[1,14]⟩,⟨.or,[10,16]⟩,⟨.and,[12,15]⟩,⟨.and,[13,17]⟩,⟨.or,[0,18]⟩,⟨.or,[7,16]⟩,⟨.or,[19,20]⟩,⟨.and,[21,22]⟩,⟨.not,[23]⟩,⟨.or,[21,22]⟩,⟨.and,[24,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125500__k15_aux
theorem PEqualNP.Outside.V_meta_125500__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19526889332 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19526889332 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125500__k15_aux.vf4, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125500__k15_aux.vf4], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125500__k15_aux.lower PEqualNP.Outside.V_meta_125500__k15_aux.vgAll C hf rb hr
