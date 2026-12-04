import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125251__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbh : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbh k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbh k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbh k (insert z av))
def vag : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vag u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vag u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vag u (insert z av0) av)
def vgi (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbb (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgi bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vm : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbb bop uop s z s' ∧ vm zs s'
variable {bop uop goal}
theorem vb5 {k n : ℕ} {av : Finset α} (h : vbh bop uop goal k av) (hle : k ≤ n) :
    vbh bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbz {k : ℕ} {av1 av2 : Finset α} (h : vbh bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbh bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va3 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vag bop uop u av0 av1) (hsub : av2 ⊆ av1) : vag bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vdt {u m : ℕ} {av0 av : Finset α}
    (hr : vag bop uop u av0 av) (hb : vbh bop uop goal m av) :
    vbh bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbz hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vb7 {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av) :
    vag bop uop (u + 1) av0 av := Or.inl h
theorem vcn {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vag bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vco {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vag bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vag bop uop u av0 s) (hs : vbb bop uop s z s') :
    vag bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va3 (vcn hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va3 (vco hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vc6 {k : ℕ} {av : Finset α} (h : vbh bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vm bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
    vbh bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbz hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbz hb hsub⟩)
theorem v7 {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem vbu (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v7 htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vdb (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgi bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbc : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdb bop uop ls s z s' ∧ vbc z zs s'
variable {bop uop goal}
theorem vo {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbc bop uop goal ls zs s) :
    vm bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbb bop uop s0 z1 s1) (h2 : vbb bop uop s1 z2 s2)
    (hnot : ¬ vdb bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbb bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbb bop uop s0 z2 sm ∧ vbb bop uop sm z1 s2) := by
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
def vd4 : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vd4 xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vd4 xs ys) :
    vd4 (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vd4 ys xs := by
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
def v3 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbb bop uop s0 z sm ∧ v3 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : v3 bop uop q s1 s2) :
    v3 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vbb bop uop s1 z s2) :
    v3 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vm bop uop goal q s1) :
    vm bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v3 bop uop p s0 s) :
    vag bop uop p.length av0 s := by
  have h0 : vag bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vag bop uop u av0 s1 → v3 bop uop p s1 s2 → vag bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vm bop uop goal ys s') → ¬ vd4 ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v3 bop uop pfx s0 s →
      vm bop uop goal sfx s →
      vbc bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdb bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v3 bop uop prev_rev.reverse s0 s_prev ∧ vbb bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v3 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v3 bop uop L s_cur s_prev ∧ vbb bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v3 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v3 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbb bop uop s_cur u sm ∧ v3 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vag bop uop prev_rev.reverse.length av0 s' :=
            va3 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vm bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbh bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbh bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vdt hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vc6 hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vm bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vd4 ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v3 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vc8 {k : ℕ} {av0 : Finset ℕ} (h : vbh bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbc bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vc6 h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vm bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vm bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vm bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vb {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vai {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vgg {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vy (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma v9 (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma veh (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vcz (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vx (x : ℕ) : ve x 0 = x % 64 := by rw [vcz]; simp
lemma vw (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vcz, vcz, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vap (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbt (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb0 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [vx] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vw] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vx, vx, vx, hmod]
      | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vi : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : y % 64 ≤ x % 64 := by simpa [vx] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vw] using hle (l + 1) (Nat.succ_lt_succ hl)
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
          have hhd : b % 64 ≤ a % 64 := by simpa [vx] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vx, vx, vx, hmod]
    | succ l => rw [vw, vw, vw, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vj : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vj L
def v0 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v0 K rest
lemma vac : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vj L = vj L ↔ ∀ l < L, 32 ≤ ve x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vj]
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
    unfold vj
    have hm : (32 + 64 * vj L) % 64 = 32 := by omega
    have hd : (32 + 64 * vj L) / 64 = vj L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vx]; exact h0
      | succ l => rw [vw]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vx] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vw] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbj (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    v0 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (v0 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v0], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v0
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vx]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vw]
        have hdiv : ((32 + K - p.2) + 64 * v0 K rest) / 64 = v0 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vae {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vfw {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma ve1 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma vas {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vp (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vgc (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vq (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v4 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbe {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vaq {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vb8 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vp M' av (a &&& M')) (hb : vp M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vp M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vq] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vq]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v4] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vaq (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vb9 {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vp M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vp M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbe hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vf (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vv (M' w : ℕ) : vf M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vf; simp
theorem vah {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vm (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vp M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vf M' w = true)).card ≤ zs.length ∧
        vbh (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vf M' target = false := by
      cases h : vf M' target
      · rfl
      · rcases (vv M' target).mp h with h0 | h1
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
    have hinv_rest : ∀ w ∈ rest, vp M' av (w &&& M') := fun w hw =>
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
        rw [vv] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vq]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v4]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vf M' a = true ∨ vf M' b = true ∨ vf M' z = true
      · have hz_in : vp M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vv M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h0]; left; simp
              · rw [v4, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v4, h1, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h0]; left; simp
              · rw [v4, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vq, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v4, h1, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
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
        rcases vb8 av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' (insert (z &&& M') av) (w &&& M') := by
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
        rw [hzeq, Bool.eq_iff_iff, vv, vv, vbe hsub]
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
      · have hz_in : vp M' av (z &&& M') := by
          rcases (vv M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vb9 hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vp M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vdd (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vdq {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v6 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdd, vdq]
lemma v5 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdd, vdq]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v6, v6, v6]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v6, v6, v6]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v5, v5, v5]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v5, v5, v5]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v6]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v5, v5]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vat (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcj (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vat M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vat, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem ve8 (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbw (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgf (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def ve5 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgf ls a b s = true := by
  unfold vgf; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : ve5 ls a s = true := by
  unfold ve5; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def vz (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbl (d : Bool) : vz d [] = 0 := rfl
theorem vam (d : Bool) (w : W) (ws : List W) : vz d (w :: ws) = (wsep d w) ||| vz d ws := rfl
theorem veg (d : Bool) (l1 l2 : List W) : vz d (l1 ++ l2) = vz d l1 ||| vz d l2 := by
  induction l1 with
  | nil => simp [vbl]
  | cons x xs ih => simp [vam, ih, Nat.or_assoc]
theorem vci (d : Bool) (ws : List W) (r : ℕ) :
    (vz d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbl]
  | cons w ws ih => simp [vam, ih]
def vbq (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (vz true tl) (fun suf =>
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
def vcx (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbq m60 ws 0 0) true (Nat.beq (vz false ws) m60)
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
def vay (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vdr {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    vay cell z ws = true := by
  unfold vay; simp only [brec, memW_eq]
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
theorem vid (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vcf (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vcy (target : ℕ) (ws : List W) : vcf target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vcf]; rfl
    | cons _ _ => simp [vcf]
def vbn (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vcu (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vic (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcs (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vcx m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vz false c) m60))
    chkT
def vjs (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (vz d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcs m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcs m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcs m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vcs m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vjt (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vjs m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (vay cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vjt cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgf ls a.tt b.tt tt)
def vhj (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vhk (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vhj cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vju (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vz d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcs m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vcs m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vjv (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vju m60 guard d maxNext sz next a preCut pre post tt pz0)
        (vay cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vjv cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (ve5 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgh (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vcf target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhk cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhk cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vz false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vfi (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcf target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbn target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcu cell target ngoal ws)
            (fun k2 _ => vgh cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb3 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vz false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vcx m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vfs (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcs m60 chkT chkS next ls pz c = (vb3 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcs vb3; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vz false c) m60 <;> cases vcx m60 c <;> simp
def vba (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgf ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !vay cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (vz d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb3 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb3 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb3 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb3 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbd (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vba cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vba cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbd cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vak (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbd cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vak cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcg (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !ve5 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !vay cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vz d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb3 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb3 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vfy (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vfy cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vfx (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vz false st0.ws) m60 then vak cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vak cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vfy cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vda {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vh9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vba cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vjt vjs vba rOfW
  simp only [ve8, brec, vid, vbw, vfs]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgf ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases vay cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vda, hd, Bool.and_assoc]
  · cases vgf ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases vay cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vda, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vhj cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbd cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vhj cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [ve8, brec, brec, ih, vh9, vh9]
    simp only [vbd, List.any_append]
    cases (vba cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vba cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhk cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vak cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhk cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vhj cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [ve8, brec, ih, bInner_eq]
    simp only [vak, List.any_append]
    cases (vbd cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vjv vju vcg
  simp only [ve8, brec, vid, vbw, vfs]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases ve5 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases vay cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vda, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vfy cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vfy, List.any_append]
    cases (vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vfz (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgh cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vcf target st0.ws || (vfx cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgh vfx
  simp only [ve8, vbw, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vz false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va6 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vz (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vcx m60 l else true)
end FastEval
section Soundness
def vc9 (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vc9 w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vc9 w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vc9 w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vc9 w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vaa {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vc9 w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vas hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbt]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vfw ha1 hb1
  refine ⟨h1, fun he => (vv _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vaw {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbk {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va5 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v6, v5]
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
  · rw [vq, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨vas ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbt]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vfw u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vq]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vae ha.hb.1, fun l hl => ?_⟩
    rw [vap]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve1 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vq, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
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
  · rw [v4, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vae ha.ha.1, fun l hl => ?_⟩
    rw [vap]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve1 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vas ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbt]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vfw u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vaq (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v5]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbe (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbe (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vap, vbt]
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
lemma vdp (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma v8 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vz true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va5 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va5 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vaj {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vz false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v7 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbu (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdp M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vaw (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vaw (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vm (bopM M) (uopM M) target zs s → s.card = zs.length →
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
    have htcard := v7 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vbu (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdp M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdp M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vdp M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vbu (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdp M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vc1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vz true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, v9, v9]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va5 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va5 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va5 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbq (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, v9]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (vz true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbq (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbq (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbq (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbq (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, ve8, brec]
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
        rw [v9, Nat.testBit_lor, vaw hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v9, Nat.testBit_lor, vy, vbk hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [v9, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [v9, Nat.testBit_lor, vaw hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [v9, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [v9, Nat.testBit_lor, vy, vbk hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [v9, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, v9, Nat.testBit_lor, vaw hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [v9, Nat.testBit_lor, vy, vbk hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vc1 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [v9, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [v9, Nat.testBit_lor, vaw hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, v9, Nat.testBit_lor, vy, vbk hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vc1 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbw, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vc1 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vc1 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma va9 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vcx (2 ^ pairs.length - 1) ws = true := by
  unfold vcx; rw [brec]
  by_cases h0 : Nat.beq (vz false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v7 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vaj hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbo {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbn target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vai hnd h
    simp [vbn, vbw, ha]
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
        · rcases hz.1 with he | he <;> simp [vbn, vbw, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbn, vbw, Bool.or_eq_true, Nat.beq_eq, vy]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbn, vbw, Bool.or_eq_true, Nat.beq_eq, v9]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vai hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbn, vbw, hx, hae]
lemma vcm {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vcu M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbo hnd h h1
    cases ws with
    | nil => simp [vbn] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vcu, vbn] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbn, vbw, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vcu, ve8, vbw, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbn] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v7 h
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
            simp [vcu, vbw, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vcu, ve8, vbw, Bool.or_eq_true, Nat.beq_eq, vy, v9, veh]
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
            simp only [vcu, ve8, vbw, Bool.or_eq_true, Nat.beq_eq, vy, v9]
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
def vl (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vl ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vl]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vaa hwf_w).2 l hl
    simp only [vl, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vl at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbf (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vag (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vp M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vl ws l = 32 + u + k
lemma vaz {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbf avM_fn lanes k pz ws)
    (htr : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vj lanes.length = vj lanes.length := by
  rw [vac lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vp (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vah hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vdt hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb5 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vba cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vz d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vba cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vz d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbd cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbd, List.mem_append, List.reverse_nil, vbl, v9, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbd, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vam, v9, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vba cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vz d l0)) (vz d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vba cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vz d l0)) (vz d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vak cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vak, List.mem_append, List.reverse_nil, vbl, v9, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vak, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vam, v9, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcg cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vz d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vfy cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vfy, List.mem_append, List.reverse_nil, vbl, v9, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vfy, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vam, v9, Nat.or_assoc] using hc
lemma vdu {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vl l1 l = vl l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbf avM_fn lanes (k + 1) pz ws)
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
    vbf avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := vaa hwf_a
  have hbc_bl := vaa hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vae hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vas (vas hwf_a.ha.1 hwf_b.ha.1) (vae hwf_a.hb.1)
    · exact vas (vae hwf_a.ha.1) (vas hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vap, vbt]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vap]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve1 h1 h2).1
  have hadd := vb0 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vi lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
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
        vag (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vp M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = ve a.c l + ve b.c l + vl r l := by
      rw [vdu hperm l]; simp only [vl, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vl (nw :: r) l = ve nw.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vb8 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vb7 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vap, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcn hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vap, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vp (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h0]; left; simp
            · rw [v4, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v4, h1, Nat.or_comm, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vv _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h0]; left; simp
            · rw [v4, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vq, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v4, h1, vaq (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vap] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: b :: r) l = ve b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: a :: r) l = ve a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vi lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbf avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbf avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vaa hwf_a
  have hsub0 := vi lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vag (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vp M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = ve a.c l + vl r l := by
      rw [vdu hperm l]; simp only [vl, List.map_cons, List.sum_cons]
    have hsum_nwr : vl (nw :: r) l = ve a.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vb9 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vb7 hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vco hr_av ha' hz', ?_, by omega⟩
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
      have hz_in : vp (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbe (hL_sub _ hmem)]
        rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := vi lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vl (nw :: a :: r) l = ve a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vfu {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbf avM_fn lanes (k + 3) pz ws)
    (hpor : vbc (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vfx M (2 ^ pairs.length - 1) (vj lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbf avM_fn lanes (k + 2) c.pz c.ws ∧
        vbc (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vo hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vo htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v7 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vac lanes.length pz hinv.1).mp (vaz hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vj lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb3 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb3; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := va9 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vaj hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → vz d cws = m60) →
          ∃ c ∈ vak M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbf avM_fn lanes (k + 2) c.pz c.ws ∧
              vbc (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : vay M z ws = true :=
          vdr hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgf ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbf avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := vaz hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vac lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vac lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vaa hwf_a; have hbc_bl := vaa hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vaa hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vi lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vi lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vi lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : vz d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) (vz d post) = vz d r := by
          simp [r, veg, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vba M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) r post isOr := by
          unfold vba
          have hpor' : vgf ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, v9, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vy, v9, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : vay M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, v9, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) (vz d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vz d r := by
            rw [hbase_cut, v9, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vz d l0)) (vz d l1)) (vz d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| vz d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vy, v9, veh] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| vz d r) m60 = true := by simpa [Nat.beq_eq, vam] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vz d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, v9, ← hcut, vam, vam]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vz d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vz d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, v9, ← hcut, vam, vam]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vz d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vak M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vak M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vfx; simp only [vic]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vz false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vaj hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgg hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgc M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vaj hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgg hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v8 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgc M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v8 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : vay M z ws = true :=
        vdr hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : ve5 ls a.tt z = true := porOk1_of ls a.tt z (by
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
      have hcpz_gd : cpz &&& gd = gd := vaz hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vac lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vac lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vaa hwf_a
          have hsa := vi lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : vz true cws = m60 := v8 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vz true l0)) (vz true post) = vz true r := by
        simp [r, veg]
      have hun : ⟨z, cpz, cws⟩ ∈ vcg M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vz true l0)) r post := by
        unfold vcg
        have hpor' : ve5 ls a.tt (Nat.xor M a.tt) = true := by simpa [veh, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : vay M (Nat.xor M a.tt) ws = true := by simpa [veh, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vz true l0)) (vz true post)) a.s1 = wsep true nw ||| vz true r := by
          rw [hbase_cut, v9, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| vz true r) m60 = true := by simpa [Nat.beq_eq, vam] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vfy M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vfy M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vfx; simp only [vic]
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
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbf avM_fn lanes k pz ws →
      vbc (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vfi M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vfi, vcy, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbo hnd (vo hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcm hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vo hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgh M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vfi M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws = true
        have hst := vfz M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vfi M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vcy, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vfu hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def van (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * van tt rest
def vao (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vao tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vc9 (van tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [van], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold van
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * van tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * van tt rest) / 64 =
            van tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vc9 (vao tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vao], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vao
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vao tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vao tt rest) / 64 =
            vao tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vd6 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vl ws l ∧ vl ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vl, vcz], by simp [vl]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vaa hwf_w
    have hadd := vb0 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vl rest l ∧
      ve w.c l + vl rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vg : ℕ := 1232380697
lemma vgd : vd = 2 ^ NM - 1 := by decide +kernel
lemma vab (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vgd, Nat.testBit_two_pow_sub_one]
def vhi : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdo : List (List Bool) := vhi.map oneRow
def vbr : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbr.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vcr (M k : ℕ) : Prop := ¬ vbh (bopM M) (uopM M) (vg &&& M) k (avM M)
def vef (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (van w.tt lanes) && Nat.beq w.b (vao w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := van w lanes
  let b := vao w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va8 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va8 xs acc else va8 xs (x :: acc)
lemma vd3 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vef M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vef at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vy, v9, veh] at h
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
theorem vad (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vdd, getD_map_row]
theorem ve7 {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem ve6 {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem ve4 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vg3 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vad, vad, ve4]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (ve7 h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [ve6 (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vad, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (ve7 h)]; exact hi)
  · rw [ve6 (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vad, ve6 (by omega)]; rfl
lemma vge {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vab]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vhm {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vab]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vg5 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vce {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vad, ve4]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (ve7 h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vp vd av (beh W i))
    (g : Gate) (hg : vg5 g) :
    ∃ z, (vp vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [vab]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [vab]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vad, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vad, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vce hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vad, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vce hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vge (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vge (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vad, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vce hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vhm (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vhm (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vad, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vce hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vad, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def ve9 (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, ve9 gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [ve9]
  | cons g gs ih => intro W; show ve9 gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vg5 g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vp vd av (beh W i)) → ∀ o, beh (ve9 gs W) o = vg →
      vbh (bopM vd) (uopM vd) vg gs.length av := by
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
    · have hinv' : ∀ i, vp vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vg3 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vp vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vg3 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vp vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vg3 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdo.length = NM := by decide +kernel
lemma vib : ∀ w ∈ vdo, w.length = 12 := by decide +kernel
lemma vb2 : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdo i
    Nat.beq x 0 || Nat.beq x vd || (vbr.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhi.map (fun p => (1232380697 : ℕ).testBit (6 * p.1.val + p.2.val))) = vg := by decide +kernel
def var (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (var i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [var]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [var, if_pos h] using h
    · simp only [var, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [var, if_pos h] using h.symm
    · simp only [var, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold var
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vn : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => var i j (vn xs w)
def vch : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vch xs)
theorem vau (xs : List (Nat × Nat)) (w k : Nat) :
    (vn xs w).testBit k = w.testBit (vch xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vn xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vch xs).surjective k
  simpa only [vau] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a &&& b) = vn xs a &&& vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vau, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ||| b) = vn xs a ||| vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vau, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ^^^ b) = vn xs a ^^^ vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vau, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vn xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vau]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbh (bopM m) (uopM m) g k s →
    vbh (bopM (vn xs m)) (uopM (vn xs m))
      (vn xs g) k (s.image (vn xs)) := by
  let f := vn xs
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
def vbg (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbh (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def vds : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vds xs (am / 2) else vds xs (am / 2)
def inpA (am : ℕ) : List ℕ := vds vbr am
theorem subRefute_of_all {M k : ℕ} (h : vbg M vbr k) : vcr M k := h
def vdn (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbc (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdn M A K []) :
    vbg M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vc8 hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vdc (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbi (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vat M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va8 raw []).map (mkW pairs lanes)
def vcw (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vef M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vd2 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vcw M target ngoal m60 guard binit K lanes inpw A =
      (vd2 M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vef M (vat M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vct : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va8 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va8]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va8, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va8, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vc7 : ∀ (xs acc : List ℕ), acc.Nodup → (va8 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va8]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va8, if_pos hc]; exact ih acc h
    · rw [va8, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vc0 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbi M target lanes A).map W.tt =
      va8 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vft {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vef M pairs lanes (mkW pairs lanes y) = true := by
  have e : vef M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (van y lanes) (van y lanes) && Nat.beq (vao y lanes) (vao y lanes) &&
      Nat.beq (Nat.lor (van y lanes) (vao y lanes))
        (Nat.lor (van y lanes) (vao y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbv {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbi M target lanes A) :
    ∃ x ∈ A, w = mkW (vat M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbi, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vct _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vd2 M target ngoal m60 guard binit K lanes = true) :
    vcw M target ngoal m60 guard binit K lanes (vbi M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vc0]; exact vc7 _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbv hw
    exact vft (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbi M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vc0]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vct _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbv hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgj : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgj n (Nat.div h 4096)
abbrev vho (h : ℕ) : List (ℕ × ℕ) := vgj 96 h

theorem vbm : ∀ (L : List ℕ) (am : ℕ), (vds L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vds]
    split_ifs
    · exact (vbm xs (am / 2)).cons₂ x
    · exact (vbm xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbr.map (· &&& vd)).Nodup := by decide +kernel
def via (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vaf {Ms Ks K m : ℕ} (h : via Ms Ks K (inpA m) = true) (hL : vbg Ms (inpA m) Ks) :
    vdn vd (inpA m) K (inpA m) := by
  unfold via at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vg &&& Ms ≠ 0 := fun he => by simp [vy, he] at ht0b
  have ht1 : vg &&& Ms ≠ Ms := fun he => by simp [vy, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vo hpor
  have hinv : ∀ w ∈ S, vp Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := vah (M := vd) (M' := Ms)
    (target := vg &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vf Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbr.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbm vbr m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vv _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vb5 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vcw M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbg p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdc M req l && va6 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbc (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    vdn M A K req := by
  unfold vcw at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, veh,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vat M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vd3 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbc (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vo hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vd6 hwf_l (by omega)
  have hsub_bi := vi lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbf (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact vaz (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vbl] at h1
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
              rw [Nat.testBit_land, vab] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vab] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vat, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va6 m60 guard binit K l = true := by
    unfold va6
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va9 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdc M req l = true := by
    simp only [vdc, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdc M req l && va6 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vat vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vd2 vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbi vd vg [] vbr).sublists.filter (va6 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vdn vd (inpA m) K (inpA m)) : vbg vd vbr K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbr) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va6 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbi vd vg [] vbr).sublists.filter (va6 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbv (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vy, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vy, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdn vd (inpA a) 13 (inpA a)
def vhl : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhl,root a):vcr vd 13 :=
 subRefute_of_all (coverTop (masks:=vhl) (by decide +kernel) ha)
theorem refute_core (main_refute:vcr vd 13) (C : Circuit) (hF : ∀ g ∈ C.gates, vg5 g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (1232380697 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vp vd (avM vd) (beh vdo i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdo i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdo i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vib (Nat.le_of_not_lt h))
  have hfin : beh (ve9 C.gates vdo) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdo; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb5 (to_buildM C.gates hF vb2.1 vb2.2.1 12 vdo (avM vd) vib hX_len hinv C.output hfin) hs
  rw [← vb2.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vcr vd 13) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (1232380697 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125251__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125251__k14_aux
namespace PEqualNP.Outside.V_meta_125251__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgi (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgi (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vgi (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vq,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v4,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbe sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vm (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vm (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vm]⟩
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
def Y (j:Nat):Nat:=1232380697+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgd,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=1232380697 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=1232380697+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vu (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbh (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve0 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbc (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va1 {M K : ℕ} {A : List ℕ} (h : ve0 Q M A K []) :
    vu Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vc8 hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vax (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vef M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdc M req l && va6 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve0 Q M A K req := by
  unfold vax at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, veh,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vat M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vd3 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbc (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vo hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vd6 hwf_l (by omega)
  have hsub_bi := vi lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbf (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact vaz (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vbl] at h1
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
              rw [Nat.testBit_land, vab] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vab] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vat, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va6 m60 guard binit K l = true := by
    unfold va6
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va9 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdc M req l = true := by
    simp only [vdc, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdc M req l && va6 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vfi M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vb6 (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdc M [] l && p l) = L.filter p := by
  have h : (fun l => vdc M [] l && p l) = p := by
    funext l; simp [vdc]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va1 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vb6]; exact hRoots
def vbs (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vat M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vax Q M target ngoal m60 guard binit K lanes inpw A =
      (vbs Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vef M (vat M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc5 {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbs Q M target ngoal m60 guard binit K lanes = true) :
    vax Q M target ngoal m60 guard binit K lanes (vbi M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vc0]; exact vc7 _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbv hw
    exact vft (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbi M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vc0]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vct _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbv hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbs Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbi M target lanes A).sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAV (vc5 hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125251__k14_aux
namespace PEqualNP.Outside.V_meta_125251__k14_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbh (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vn (vho code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vho code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤13 →
 ¬vm (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vjr (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (13≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vjr d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vjr,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vp m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vah sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb5 hb (by omega))
lemma ve3 (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vo tr) hok
 have et:vg &&& vd=vg:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125251__k14_aux
namespace PEqualNP.Outside.V_meta_125251__k14_aux
abbrev vei:=Nat × Nat × List Nat
def vie (M T:Nat) (b:vei):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vu T b.1 b.2.2 b.2.1
def vg6 (M T:Nat) (b:vei):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vat m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbs T m t (m ^^^ t) q 0 0 k [] &&
 (((vbi m t [] b.2.2).sublists.filter (va6 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vfi m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vei} (h:vg6 M T b=true):vie M T b:=by
 simp only [vg6,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vb hv⟩
def evB (b:vei) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vm (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vei} (h:vie M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vp b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vv _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vf b.1)).toFinset=xs.toFinset.filter (fun w=>vf b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vf b.1))
  change (xs.filter (vf b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vah hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb5 hv (by omega))
inductive va4 where
| leaf : vei → va4
| branch : Nat → va4 → va4 → va4
def vav (M T:Nat):va4 → Bool
| .leaf b => vg6 M T b
| .branch _ l r => vav M T l && vav M T r
def vh0 (x:Nat):va4 → vei
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vh0 x l else vh0 x r
lemma goodPick {M T} (t:va4) (x:Nat) (h:vav M T t=true):vie M T (vh0 x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vav,Bool.and_eq_true] at h
  simp only [vh0];split
  · exact il h.1
  · exact ir h.2
def vio : va4 → List vei
 | .leaf x => [x]
 | .branch _ a b => vio a ++ vio b
def vip (f: vei → Nat) (l:List vei):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vdv (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcf target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbn target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcu cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgh cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbf avM_fn lanes k pz ws →
      vbc (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdv f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vdv, vcy, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbo hnd (vo hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcm hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vo hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgh M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdv f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vo hpor) hle]
        dsimp only
        have hst := vfz M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdv f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vcy, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vfu hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdc M req l && va6 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdv f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve0 Q M A K req := by
  unfold vax at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, veh,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vat M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vd3 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbc (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vo hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vd6 hwf_l (by omega)
  have hsub_bi := vi lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbf (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact vaz (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vbl] at h1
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
              rw [Nat.testBit_land, vab] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vab] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vat, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va6 m60 guard binit K l = true := by
    unfold va6
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va9 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdc M req l = true := by
    simp only [vdc, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdc M req l && va6 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdv f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vax Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdv f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va1 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vb6]; exact hRoots
theorem vh {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbs Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbi M target lanes A).sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdv f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAVX safe (vc5 hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125251__k14_aux
namespace PEqualNP.Outside.V_meta_125251__k14_aux
section
variable {Q:Nat}
end
def vev (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vev x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vev x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vev x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vev x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [ve8,vy] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vf m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbw,vf]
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
def vbp (t:va4) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vh0 x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma v2 {M T} {t:va4} (key:Nat → List W → Nat) (h:vav M T t=true):
 Safe M T (vbp t key):=by
 intro k ws zs nd tr hl
 unfold vbp
 rw [ve8]
 cases Nat.beq (key k ws) 0
 · let b:=vh0 (key k ws) t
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
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def vhn (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vd5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vhn (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vg4 (t:va4):Nat → List W → Nat:=
 let a:=vio t
 let col:=fun (i:Nat)=>vip (fun b=>b.2.2.getD i 0) a
 stT (vip (fun _=>1) a) fun rep=>
 stT (vip Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vip (fun b=>b.2.1) a) fun k=>vd5 rep m p q r s t k
end PEqualNP.Outside.V_meta_125251__k14_aux

namespace PEqualNP.Outside.V_meta_125251__k14_aux
abbrev vgA0 : List Nat := [19,44,69,138]
abbrev vgA1 : List Nat := [67,140,304,533,1066]
abbrev vgA2 : List Nat := [71,184,265,530,1060]
abbrev vgA3 : List Nat := [31,992,31744,33825,67650,135300,270600]
abbrev vgA4 : List Nat := [31,992,33825,67650,135300,270600,1015808]
abbrev vgN5 : Nat := 8592064512
abbrev vgN6 : Nat := 1090523136
abbrev vgN7 : Nat := 8724185088
abbrev vgN8 : Nat := 17039424
abbrev vgN9 : Nat := 1065216
abbrev vgNa : Nat := 1048575
abbrev vgNb : Nat := 1074008064
abbrev vgNc : Nat := 34086912
abbrev vgNd : Nat := 4198404
abbrev vgNe : Nat := 1064964
abbrev vgNf : Nat := 13958643712
abbrev vbx : Nat := 9663676416
abbrev vby : Nat := 26843545600
abbrev vb4 : Nat := 17043520
abbrev vcb : Nat := 17043456
abbrev vcl : Nat := 34087040
abbrev vcv : Nat := 50343936
abbrev vc3 : Nat := 9663713280
abbrev vc4 : Nat := 34086914
abbrev vdf : Nat := 8592065024
abbrev vdg : Nat := 136315392
abbrev vdh : Nat := 34078848
abbrev vdi : Nat := 68173828
abbrev vdj : Nat := 1073741823
abbrev vdk : Nat := 2148016128
abbrev vdl : Nat := 31138512896
abbrev vdm : Nat := 26994642944
abbrev vdw : Nat := 34359738367
abbrev vdx : Nat := 4296032256
abbrev vdy : Nat := 50331648
abbrev vdz : Nat := 33562626
abbrev vd0 : Nat := 16781312
abbrev vd8 : Nat := 1073745984
abbrev vd9 : Nat := 4294983936
abbrev vea : Nat := 68173824
abbrev veb : Nat := 33562624
abbrev vec : Nat := 9814708224
abbrev ved : Nat := 28991029248
abbrev vee : Nat := 1090785280
abbrev vej : Nat := 83886400
abbrev vek : Nat := 14942208
abbrev vel : Nat := 8592032256
abbrev vem : Nat := 724306624
abbrev ven : Nat := 721420288
abbrev veo : Nat := 17039425
abbrev vep : Nat := 1073745921
abbrev veq : Nat := 1073783552
abbrev ver : Nat := 2181046272
abbrev ves : Nat := 2181570560
abbrev vet : Nat := 33814343711
abbrev veu : Nat := 117440512
abbrev vfa : Nat := 1073745920
abbrev vfb : Nat := 1073741888
abbrev vfc : Nat := 26858721280
abbrev vfd : Nat := 4296016128
abbrev vfe : Nat := 16781376
abbrev vff : Nat := 29175689216
abbrev vfg : Nat := 8726282240
abbrev vfh : Nat := 352321536
abbrev vfj : Nat := 9663676992
abbrev vfk : Nat := 5368709440
abbrev vfl : Nat := 8589967872
abbrev vfm : Nat := 4296032512
abbrev vfn : Nat := 654311424
abbrev vfo : Nat := 2233928386592
abbrev vfp : Nat := 2147491842
abbrev vfq : Nat := 8724185096
abbrev vfr : Nat := 1232379929
abbrev vf5 : Nat := 34905131040
abbrev vf6 : Nat := 1074008065
abbrev vf7 : Nat := 4296032260
abbrev vf8 : Nat := 3221237760
abbrev vf9 : Nat := 2147491968
abbrev vga : Nat := 119304192
abbrev vgb : Nat := 29451202560
abbrev vgk : Nat := 17184129024
abbrev vgl : Nat := 1090523137
abbrev vgm : Nat := 8592031752
abbrev vgn : Nat := 9666072576
abbrev vgo : Nat := 50478379055
abbrev vgp : Nat := 1077190665
abbrev vgq : Nat := 8589967880
abbrev vgr : Nat := 11811160064
abbrev vgs : Nat := 16106189760
abbrev vg9 : Nat := 13958697792
abbrev vha : Nat := 3221225472
abbrev vhb : Nat := 2181046274
abbrev vhc : Nat := 1090519104
abbrev vhd : Nat := 4296015876
abbrev vhe : Nat := 2148016130
abbrev vhf : Nat := 4294983940
abbrev vhg : Nat := 1073741889
abbrev vhh : Nat := 1231331328
abbrev vh1 : Nat := 17184296960
abbrev vh2 : Nat := 13970624512
abbrev vh3 : Nat := 17184064512
abbrev vh4 : Nat := 48318382080
abbrev vh5 : Nat := 46170898432
abbrev vh6 : Nat := 50465865728
abbrev vh7 : Nat := 16106127360
abbrev vh8 : Nat := 33285996544
abbrev vih : Nat := 9223372036854775807
abbrev viq : Nat := 140772393486368
abbrev vjf : Nat := 18446744073709551615
abbrev vgFullK : Nat := 13
abbrev vd7 := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vd7) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vcp (d K : Nat) (A : List Nat) (L : List vd7) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vde {d : Nat} {A : List Nat} {L : List vd7}
    (checked : vcp d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcp,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vjr
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vr {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vck (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vat M T (List.range NM)).length-1
  let guard := vj L.length
  let init := v0 K L
  (((vbi M T L A).sublists.filter (va6 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vca (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vfx M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vfi M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem ve2 (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vcf target s.ws) = true)
    (h2 : (L.flatMap (vfx cell m60 guard (k + 2))).all
      (fun (s : St) => !vdv f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdv f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgh cell target m60 guard (k + 2) (vdv f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgh cell target m60 guard (k+2) (vdv f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vfz]
  have hng : vcf target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vfx cell m60 guard (k + 2) s).any (fun c => vdv f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vfx cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev va0 (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdv f M T (M^^^T) bits guard K s.ls s.pz s.ws
def vew (f : vei → Nat) (entries : List vei) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def vcc (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vhn (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vb1 (tree : va4) : Nat → List W → Nat :=
  let a := vio tree
  let col := fun i => vew (fun b => b.2.2.getD i 0) a
  stT (vew (fun _ => 1) a) fun rep =>
  stT (vew Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (vew (fun e => e.2.1) a) (vcc rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbz trace sub)
lemma vc (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vk {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V vej 16777472 [320,16777280,67109120] 3 := va (Q:=16777472) (M:=vej) (A:=[320,16777280,67109120]) (K:=3) (target:=16777472) (ngoal:=67108928) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU1 : V 903089472 22282496 [3392,13893632,vgN8,68157696,272630784] 6 := va (Q:=22282496) (M:=903089472) (A:=[3392,13893632,vgN8,68157696,272630784]) (K:=6) (target:=22282496) (ngoal:=880806976) (m60:=vdw) (guard:=32) (binit:=34) (lanes:=[(vej,4)]) (by decide +kernel) (bc (vk rfl vgU0) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU4 : V vc3 1073774592 [36864,vfa,8589967360] 3 := vc 27290497054370 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vgU5 : V vfj 1073742336 [576,vfb,8589935104] 3 := vc 8764126882 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vgU6 : V vfk 1073742080 [320,vfb,4294967552] 3 := vc 6420129 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vgU7 : V vg9 1073775360 [832,53248,vd8,vd9,vfl] 6 := va (Q:=1073775360) (M:=vg9) (A:=[832,53248,vd8,vd9,vfl]) (K:=6) (target:=1073775360) (ngoal:=12884922432) (m60:=vgNa) (guard:=133152) (binit:=141474) (lanes:=[(vc3,4),(vfj,4),(vfk,4)]) (by decide +kernel) (bc (vk rfl vgU4) (bc (vk rfl vgU5) (bc (vk rfl vgU6) vb))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU8 : V 48330365760 1077183232 [2880,184320,11796480,1074008128,vfm,vdf] 8 := va (Q:=1077183232) (M:=48330365760) (A:=[2880,184320,11796480,1074008128,vfm,vdf]) (K:=8) (target:=1077183232) (ngoal:=47253182528) (m60:=vih) (guard:=133152) (binit:=137508) (lanes:=[(vc3,4),(vfk,4),(vg9,7)]) (by decide +kernel) (bc (vk rfl vgU4) (bc (vk rfl vgU6) (bc (vk rfl vgU7) vb))) (by decide +kernel)
def vgKey9 : Nat → List W → Nat := vd5 0x10000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xd34d000640e40e400000d75d400000b6db40014096594001400051400640e790000700f3cf000240a690000000b6db400640e7900000009659400000b6db400500d34d000640e790000000f3cf0000009659400740f7d0000000f3cf000000b6db400640e790000000d34d000340b40b400240a40a4001409409400000d34d000000d75d400000d34d0000009659400540d40d40014000014000009659400000f3cf000340b6d0000240a690000500d34d000640e40e400000d34d000340b6d0000640e790000240000a400640e790000340b6d0000340b6d000024000900001400001400340b6d00002400090000640e4000002400002400700f00f000600e380000700f00f000700f00f000300b2cb000600e00e000500d00d000500d00d00030002cb000640e790000600e00e000500d00d000600e00e000540d40d400300b2cb000640e790000240a690000540d40d400700f3c0000700f3c0000640e40e400640e40e400640e790000600e380000600e380000340b6d0000300b2c0000740f7d0000640e790000640e79000 0xd000000000e4000000410400000041b40000000094000000001400000039000000003cf0000000290000000000b4000000390000000041940000002db400000034d00000003900000001041000000025940000003d0000000000f000000000b4000000390000000034d000000000b400000000a40000000094000001041000000000d400000000d0000000009400000d40000000000014000000009400000000f00000002d00000000290000000000d000000e400000000000d000000b400000000e400000000000a400000e40000000002d0000000b40000000000900000000001400000b4000000000090000000e4000000000002400000000f000000e000000000f000000000000f000000000b000000000e000000000d000000000d000000000b000000e400000000000e000000d000000000e000000000000d400000000b000000e4000000000290000000d400000000f00000000003c0000000e400000000000e4000000390000000e000000000038000000002d000000002c0000000f4000000000390000000e40000 0x340000000e40000000010410000001041000000025940000000500000400410000000f00f000000a40000000002db40004007900000001041000000041b400000d34d000000e79000000020820000000419400040f41000000010410000000410400040e4100000001041000040040b400040040a4000400409400000410d000000035d40000010410000000410400000d40d4001000001000000025940000003cf00004006d00000400690000000034d000000e40e400000034d000000b6d0000000e79000004000004000400400000000b4000000400410000200008000004000004000400410000040001000020020000000400000400000f00000020020800001001001000000f00000000002c0000000e000000000d000000000d00000000002c00002002080000000e00000010010010002002002000000d40000000002cb0000400410000000a40000004004004001001040000000f0000000400400400000e400000000e4000002002080000000e000000000b400000000b0000000400410000000e400000040041000 0x10410002002002000000410d400000208200000096594001000041000040e410000100104100004004100000000410400040e4100000009400000000104100010010410000400410000000410f00000010410001001040000000208200000010410002002080000000410d000040b400400040a4004000409400400000d0000000000410400000410400000010410000400400400000000000000004104000001041000040b410000040a410000000d34d00004004004000001041000040041000004004100002400002400200208000004006d000010012d00000000000000000000000010010400000000000000400400000000000000001001001000200a00000020020020001001001000000b000000200200200010010010001001001000100004100040043900002002002000400400d000400400e0000400400400000b00000020020800000400690000100100100020020800001001040000200200200004004004000400410000400438000020020800000400410000100104000010010400000400410000200208000 0x41040004004004000000d400000000b400000040041040000000000002002080000200208200020020800000001041000200208000000000000000002082000400410d0002002080000000f00000000000000002002080000000410400000020820004404790000000000000010010010002002002000100100100000000000000001041000000d00000000094000001001001000000000000000010410000002082000100104000020020800001001041000200200200000041040001001040000200208000000000000004004390000100104000020020800000000000000000000000010012d000000000000004404400000000000000020020020004004380000400400f00020020020001001041000400400e000400400d00040040040002000082000440479000040040040000000000000000000000010010010001001041000240a4000002002080000400400d40040043c00002002080000400400e40020020020002002080000000000000040041000001001040000200208000020020800002002080000400439000 0x600e00e00000000000000000000000100104100000000000004004390000400410400024000000000002082000400410000000000000000000000000000000000040041000000000000000000000000044047d0000000f000000000b400000000000000000000000002002002000000000000000000000000000000000000410400000000000000000000000400400400000000000000000000000000410400020020800000000000000400410400040040040000000000000200208000040041000000000000000000000000020020800000000000000000000000000000000002002080000000000000000000000000000000000400400f000000000000000000000004004004000200208200000000000000000000000000000000000000000000000000000000000000000000000000000000000400400d4002002082000400439000000000000000000000000000000000040041000000000000000400400e4004004390000000000000000000000002002080000000000000040043d00004004100000000000000 0x40000000006000000000400000000040000000005000000000400000000050000000006000000000400000000050000000005000000000300000000050000000005000000000500000000040000000004000000000500000000040000000004000000000400000000040000000005000000000400000000040000000003000000000500000000030000000003000000000600000000030000000004000000000500000000050000000004000000000500000000060000000004000000000600000000060000000004000000000400000000050000000006000000000300000000030000000006000000000300000000040000000003000000000400000000030000000004000000000400000000040000000003000000000300000000030000000003000000000500000000030000000003000000000300000000060000000004000000000500000000040000000006000000000400000000040000000006000000000600000000060000000003000000000300000000060000000003000000000700000000060000000006
def vgTree9 : va4 := (.branch 1600 (.branch 800 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (vfc,6,[vek,vgNb,vgN5,vh1])) (.leaf (vfc,6,[233472,vek,vgNb,vgN5,vgk]))) (.branch 120 (.leaf (31154753536,7,[15990784,vgNb,vdx,vgN5,17184313344])) (.branch 160 (.leaf (12896616448,3,[180224,11534336,vdx,vgN5])) (.leaf (vh2,6,[184320,11796480,vgNb,vdx,vgN5]))))) (.branch 280 (.branch 240 (.leaf (25784713216,3,[229376,14680064,vgN5,vgk])) (.leaf (25784713216,3,[14680064,vgN5,17184292864]))) (.branch 320 (.leaf (vfc,6,[233472,vek,vgNb,vgN5,vh1])) (.branch 360 (.leaf (26858491456,6,[3648,vek,1074004032,vel,17184067136])) (.leaf (26858491456,6,[vek,1074004032,vel,17184067136])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (30080745472,4,[245760,15728640,vdx,vgN5,vgk])) (.leaf (30080745472,4,[15728640,vdx,vgN5,17184309248]))) (.branch 520 (.leaf (22562475328,6,[13893632,1074004032,vfd,17184066880])) (.branch 560 (.leaf (9674592256,4,[167936,10747904,1074171904,vgN5])) (.leaf (vfc,5,[vek,vgNb,vgN5,9674424320,vh1]))))) (.branch 680 (.branch 640 (.leaf (12896619264,4,[2816,183040,11534336,vfm,vdf])) (.leaf (22562475328,6,[3392,13893632,1074004032,vfd,17184066880]))) (.branch 720 (.leaf (25784487424,3,[14680064,vel,17184067072])) (.branch 760 (.leaf (21488471296,3,[13631488,vfd,17184066816])) (.leaf (25784487424,3,[3584,14680064,vel,vh3]))))))) (.branch 1200 (.branch 1000 (.branch 880 (.branch 840 (.leaf (vfc,5,[vek,vgN5,vh1,18258300928])) (.leaf (12885084928,3,[2816,180224,vd9,vfl]))) (.branch 920 (.leaf (21488471296,3,[3328,13631488,vfd,vh3])) (.branch 960 (.leaf (21488471296,3,[3328,13631488,vfd,17184066816])) (.leaf (25784487424,3,[3584,14680064,vel,17184067072]))))) (.branch 1080 (.branch 1040 (.leaf (12896619264,4,[2816,180224,11534336,vfm,vdf])) (.leaf (30080503552,4,[3840,15728640,vfd,vel,vh3]))) (.branch 1120 (.leaf (30080503552,4,[15728640,vfd,vel,17184067328])) (.branch 1160 (.leaf (25784713216,3,[14680064,vgN5,8600420352,17184292864])) (.leaf (30080503552,4,[3840,15728640,vfd,vel,17184067328])))))) (.branch 1400 (.branch 1280 (.branch 1240 (.leaf (vfj,3,[576,vfb])) (.leaf (26858487808,4,[vek,8592031744,17184063488,18258067456]))) (.branch 1320 (.leaf (vc3,3,[36864,vfa])) (.branch 1360 (.leaf (vh2,6,[11796480,vgNb,vdx,4296200192,vgN5])) (.leaf (vfk,3,[320,vfb]))))) (.branch 1480 (.branch 1440 (.leaf (vc3,3,[36864,8589967360])) (.leaf (vh2,6,[11796480,vgNb,4296200192,vgN5]))) (.branch 1520 (.leaf (vh2,5,[184320,11796480,1074188288,vdx,vgN5])) (.branch 1560 (.leaf (vfc,4,[vek,1074003968,vgN5,vh1])) (.leaf (9663679040,4,[2624,vfb,vfj])))))))) (.branch 2400 (.branch 2000 (.branch 1800 (.branch 1680 (.branch 1640 (.leaf (vfc,6,[vek,15175680,vgNb,vgN5,vgk])) (.leaf (vh2,6,[11796480,11980800,vgNb,vdx,vgN5]))) (.branch 1720 (.leaf (13847808,4,[3328,216320,vgN9,4260864])) (.branch 1760 (.leaf (26858491456,6,[vek,14945856,1074004032,vel,vh3])) (.leaf (21488684288,5,[3328,216320,13847808,vfm,17184130048]))))) (.branch 1880 (.branch 1840 (.leaf (9674592256,4,[167936,1074171904,1084493824,vgN5])) (.leaf (vh2,5,[184320,1074188288,1085542400,vdx,vgN5]))) (.branch 1920 (.leaf (15978240,5,[3840,249600,vgN9,2130432,4260864])) (.branch 1960 (.leaf (9853248,4,[2368,153920,266304,vgN9])) (.leaf (vfk,3,[320,4294967552])))))) (.branch 2200 (.branch 2080 (.branch 2040 (.leaf (22562475328,6,[13893632,13897024,1074004032,vfd,vh3])) (.leaf (9853248,3,[2368,266304,vgN9,9699328]))) (.branch 2120 (.leaf (13847808,3,[3328,vgN9,4260864,13631488])) (.branch 2160 (.leaf (14114112,5,[3392,220480,266304,vgN9,4260864])) (.leaf (13847808,3,[vgN9,4263168,13631488]))))) (.branch 2280 (.branch 2240 (.leaf (5378410816,4,[2368,1074006336,1083441216,vfd])) (.leaf (9674426944,4,[2624,1074006592,1084489792,vel]))) (.branch 2320 (.leaf (13970443072,5,[2880,1074006848,1085538368,vfd,vel])) (.branch 2360 (.leaf (13847808,4,[216320,vgN9,4263168])) (.leaf (vfc,4,[233472,1088688128,vgN5,18258300928]))))))) (.branch 2800 (.branch 2600 (.branch 2480 (.branch 2440 (.leaf (11983680,4,[2880,266304,vgN9,2130432,11796480])) (.leaf (15978240,4,[3840,vgN9,2130432,4260864,15728640]))) (.branch 2520 (.leaf (31154753536,5,[249856,1089736704,vdx,vgN5,18258317312])) (.branch 2560 (.leaf (9853248,4,[153920,268608,vgN9])) (.leaf (15978240,4,[vgN9,2130432,4263680,15728640]))))) (.branch 2680 (.branch 2640 (.leaf (vfc,5,[233472,15175680,vgNb,vgN5,vgk])) (.leaf (21488684288,5,[216320,13847808,vfm,17184132352]))) (.branch 2720 (.leaf (11983680,5,[187200,269120,vgN9,2130432])) (.branch 2760 (.leaf (9853248,3,[268608,vgN9,9699328])) (.leaf (vfc,5,[233472,1074237440,1088688128,vgN5,vgk])))))) (.branch 3000 (.branch 2880 (.branch 2840 (.leaf (11983680,5,[2880,187200,266304,vgN9,2130432])) (.leaf (9674592256,4,[167936,10747904,vgNb,vgN5,vbx]))) (.branch 2920 (.leaf (30080749312,6,[249600,15732480,vfm,vdf,17184130048])) (.branch 2960 (.leaf (vfc,5,[233472,vgNb,1088688128,vgN5,vh1])) (.leaf (5368729920,4,[320,20480,vd9]))))) (.branch 3080 (.branch 3040 (.leaf (5378562368,5,[2368,153920,9853248,1074008128,vfm])) (.leaf (11983680,4,[269120,vgN9,2130432,11796480]))) (.branch 3120 (.leaf (14114112,4,[266304,vgN9,4263232,13893632])) (.branch 3160 (.leaf (26858491456,6,[3648,vek,vel,vh3,25784487424])) (.leaf (13847808,4,[3328,212992,vgN9,4260864])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK9 : vav 65514495808 1081377536 vgTree9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU9 : V 65514495808 1081377536 [3904,249856,15990784,1074008128,vfm,vdf,17184130048] 10 := vh (Q:=1081377536) (M:=65514495808) (A:=[3904,249856,15990784,1074008128,vfm,vdf,17184130048]) (K:=10) (target:=1081377536) (ngoal:=64433118272) (m60:=0xffffffffffffffffffffffff) (guard:=8521760) (binit:=8796387) (lanes:=[(56922213696,7),(61218229824,7),(vg9,7),(48330365760,9)]) (v2 vgKey9 vgTreeOK9) (by decide +kernel) (bc (vc 107711898466148 vgU1 rfl) (bc (vc 0x20a51661f6a2723764 vgU1 rfl) (bc (vk rfl vgU7) (bc (vk rfl vgU8) vb)))) (by decide +kernel)
lemma vjw : V 15 6 [3,5,10] 3 := va (Q:=6) (M:=15) (A:=[3,5,10]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjx : V 816 288 [48,272,544] 3 := vc 0x70480890cc10114210f15224429b25e30534664a vjw rfl
lemma vgU12 : V 15 1 [3,10] 1 := va (Q:=1) (M:=15) (A:=[3,10]) (K:=1) (target:=1) (ngoal:=14) (m60:=7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjy : V 2448 256 [144,272] 1 := vc 0x70480890cc10214e00f10408125a29b10330531944d45e vgU12 rfl
set_option maxRecDepth 10000 in
lemma vjj : V 4095 292 [15,240,273,546,1092] 6 := va (Q:=292) (M:=4095) (A:=[15,240,273,546,1092]) (K:=6) (target:=292) (ngoal:=3803) (m60:=134217727) (guard:=2080) (binit:=2338) (lanes:=[(816,4),(2448,2)]) (by decide +kernel) (bc (vk rfl vjx) (bc (vk rfl vjy) vb)) (by decide +kernel)
lemma vgU16 : V 511 11 [7,56,73,146] 3 := va (Q:=11) (M:=511) (A:=[7,56,73,146]) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjk : V 4095 295 [15,240,273,546,1092] 6 := va (Q:=295) (M:=4095) (A:=[15,240,273,546,1092]) (K:=6) (target:=295) (ngoal:=3800) (m60:=vdw) (guard:=2080) (binit:=2338) (lanes:=[(816,4),(2448,2)]) (by decide +kernel) (bc (vk rfl vjx) (bc (vk rfl vjy) vb)) (by decide +kernel)
lemma vgU19 : V 63 29 [7,9,18,36] 4 := va (Q:=29) (M:=63) (A:=[7,9,18,36]) (K:=4) (target:=29) (ngoal:=34) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU20 : V 511 29 [7,56,146,292] 4 := va (Q:=29) (M:=511) (A:=[7,56,146,292]) (K:=4) (target:=29) (ngoal:=482) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vir : V 4095 310 [15,273,546,1092,3840] 6 := va (Q:=310) (M:=4095) (A:=[15,273,546,1092,3840]) (K:=6) (target:=310) (ngoal:=3785) (m60:=vdw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU24 : V 511 11 [7,56,73,292] 3 := va (Q:=11) (M:=511) (A:=[7,56,73,292]) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU27 : V vgNa 34955 vgA3 9 := va (Q:=34955) (M:=vgNa) (A:=vgA3) (K:=9) (target:=34955) (ngoal:=1013620) (m60:=0xfffffffffffffffffffff) (guard:=2080) (binit:=2210) (lanes:=[(777952,7),(912411,7)]) (by decide +kernel) (bc (vc 0x130550940d71181451c62112482812c330235b3843c93cb44a3dd31239e61060f vjj rfl) (bc (vc 0x940c310414d18f1ce2112522852c62de1c73c93ca3da48b48c59859d61061b593 vjk rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjz : V 7392 3264 [224,1056,2112,4224] 4 := vc 0x130560950d71181421811c320b24c20524430635d39e3df4224611a34e41c930725c1d968d25b vgU19 rfl
set_option maxRecDepth 10000 in
lemma vj0 : V 878618 2058 [26,67586,270344,851968] 3 := vc 0x1604109510714a1181d220b14c21c14231b3453884034864c940d35d6114de vgU24 rfl
set_option maxRecDepth 10000 in
lemma vj1 : V 642656 35904 [608,33824,67648,622592] 4 := vc 0x130560950d71181421851e420b2482012c431b35d3873c34064612234c93df41e2dc38a60c62240f6114d9 vgU20 rfl
set_option maxRecDepth 10000 in
lemma vj2 : V 777952 36032 [736,33824,67648,135296,753664] 6 := vc 0x130560950d71181411821c32212442852c630735d3883c940a44b2e34cc39f32242445945e68d44f4506914db vir rfl
set_option maxRecDepth 10000 in
lemma vgU35 : V vgNa 36042 vgA4 9 := va (Q:=36042) (M:=vgNa) (A:=vgA4) (K:=9) (target:=36042) (ngoal:=1012533) (m60:=0x7ffffffffffffffffffffff) (guard:=vf5) (binit:=37086710116) (lanes:=[(7392,5),(878618,4),(642656,5),(30653,7),(777952,7),(912411,7)]) (by decide +kernel) (bc (vk rfl vjz) (bc (vk rfl vj0) (bc (vk rfl vj1) (bc (vc 0x5a0820c31041451901c62072482892dc30a34b38c35f4224604a14e461b30e38d vjj rfl) (bc (vk rfl vj2) (bc (vc 0x9e0c310414d1901ce20f2522852c62da1c720840a42048b4cc6214dc69f4d94a44224d3 vir rfl) vb)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU38 : V vgNa 36047 vgA4 9 := va (Q:=36047) (M:=vgNa) (A:=vgA4) (K:=9) (target:=36047) (ngoal:=1012528) (m60:=0x7ffffffffffffffffffffffff) (guard:=545392672) (binit:=579488100) (lanes:=[(7392,5),(878618,4),(642656,5),(30653,7),(777952,7)]) (by decide +kernel) (bc (vk rfl vjz) (bc (vk rfl vj0) (bc (vk rfl vj1) (bc (vc 0x560820c310414519b1c62072482892dc30a34b38c3df4224614a34e451731531831d61e34d399 vjk rfl) (bc (vk rfl vj2) vb))))) (by decide +kernel)
def vf2 : Nat → List W → Nat := vcc 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x56057580015035d401b6db680000965002812ca00f02f0171d75c0271e70004e04f380acbaeb019259019271e7000660019e69c79c00138f3ce0271e79c0565815d6acb02b019a60679b34c0cf34e3813ce00001b6c01b6da00034d34000d80db601b03bec000077d804c0cf3000019e600001964000073c8064065900c81cf2011031c4000063880575d75565d75809c79e7005960165b65b60364e3cf380acbaeb0000b2cb280340b6d4e3cf380b4d02db538f3ce02b2c0ac0669819e6015d75d59a60679ab2c0ac0003ce04e9c00279c01201200057503556581580acb02b0179e05e00b2c02c04e3cf380acb02b015975d60001e702764964064005940944920120271c09c0524814808c38c00002ba81aa71e7000461811809c70279d5960560230c08c04e0013ceacb02b015960560271c09e7002cb2ca0009659400a28a2ab2c0aeb006816da00db6d000175d6000240a69000014d20051400000a2802ab2ebac000480492000009251871c6000269a400028a2809c79c00002ba81a8064065900c81cf28c38c00000a2800271e7000565815802cb00b00186186000575035006db68000b02b015960560030c3000461811800092490001205200036db40061801800090090138f38002b2c0ac0 0x15800010010400005a00000004100080082001001000017000000270000004d30000002b0000190000002700002000082041040000013800000270000000158004100100082002080000cc0000013800000010400168000000d000000800820010010400000208004004100000082000001040000020800400410008008200100104000002080000035000015800009c0000000160000000360004e000000aeb0000000128000002d0004e000000000b4001380000000ac000000066000d4000000001980000ac00000004e0000009c0000120000000350000158000002b000820020010400400004e000041001000000560000000270006400000000094082002001040040020800800008c000000001a80027000020800800000009c0820020000008c00000004e00002b000000560000000270004a00000004104000000280000ac00000005a00002d00000056000000a400000008200014000000000280000ac00000048000000104000046000000a40000002800009c000000001a80000019000000720008c0000002800000270000000158000000b000000060000000350000168000002b000000560000030000000118000000900000052000000b400000018000000900001380000000ac0 0x55500001001d4002082080000065000800ca0040040000175c0020820000004e00000aaaa00001901901041000020000e6082080000820820001a69800208008208200200082003981040041020800820000016c0016da00000d340000800b6001001ec000003d80040073000000e600000164000003c80040059000800f2001001c4000003880035000020820800410410008200208003600002082080041ac100001280000000b40020ce0800410010408208200208008000001980000d40d40000660010400400004e000040001040100100000350000208008004100100104004002080080020820800820020000158000002700000064064000940004100100020800801040040004104000001a8000104100004100100041001041040040010400400200008204100100104004001040041000820820000419400000a00104006b00001680000b4000001580000040041000004d20041000000028000104104000080082000009000011800000290000000a00008208000001a8000000064000001c800410400000208000104100002080080041001000001800000350000005a00000100100082002001041000020800800002400000200200002d0000208008000100100082080001040040 0x2002080004035100020836800009440020128800600600104104004104000020020800410410010410010208200004000104104100001041040010410400410010408202b00104004101040073020800ce000002080036da00004d34000100104002002080000041000800820000010400000820000010400200208004004100100314000006280004104104104100082082001040041001a602604104100082082000020820800400410410410020800820104104008200200001811c6001041040820020820800800008200208000208000000000041001104004000820020020805e008200200041041002080080008208200004100104104004001040044800000041009c0520000000820800000208008208200046000000082002084100100020800800400010408200200410010002080082000820ca000125100002800020800820008008200104100002082000240269000014800000000000208008208208000000000000000000820820000410400008208010410000008200200040041000800820c30c000000000002082000041001000c3003000820820000410010008208000200200104004003000000061801800010410001201200004104006000000000000001861800030c00c0 0x4004100010010400082082000000000000000000602f002082080261a60000400410008208201920800804104000200019a09c00000020824e002082080104004562080080082006680208008204100104000008200082080001041000040041000800820000010400400cd0000019a00000194000007280040065000801ca000000000000000000104d441045640010412700410010582082002461c60002082080000308108020020808209380b440041020824e00924024002080082004104101040041230c08c00020800810002710000000000410010560000002080080041001000b00000008209380ac00000010410400008200220820020001840844800120271009c0520014808c00000000820020410400046001180104027115800000230008c008001388208008015140540041009c400209288000940000020820882002080020020800410400004104000000000000000000000000000000000822b2000000000000000000186186000249240000000001451400000a280280240249004804928c0000000000000041040001248048020800800180000000145005002082000090090041001000000000046000000000000000000000001451400000000000000000208200008200200 0x1005640000000000011690400000000000000000080080171041002700000008009380208ac800000000027041000660000009c09c0013882080041049c056400456ac0000019800000334004104e20020800001b4001041000020820000800da001003b4000007680000000000000000000000000000000000000000000000000000000000000000451451560820809c1041005900105841040044e000000ac000000000000000240a694e000000b4402d1138000002b00000004100104010435419a002082b0000000030c00c9c00271000000000047103156100100ac00000178805e00b0002c04e209380acb000015904100000e302364000000000000000000000000000000000000000000000020800827000000000000009c4027115800560000000004e000000ac002b01580000027000000000000000000000000000002b0400410060061800c30c00012492000000000000000000000000000000002b0000000000000000000001180000000000000000000009c0000000208008004004100080082000000000000000027027000560000002c00000000000000041001000492480000000015820020000000000000000000000000000000000208200000000000000000138000002b000000 0xc0000001400000038000000400000008000000180000003800000060000000c000000180000002800000060000000c0000001c0000003800000060000000e000000180000003000000060000000c000000180000003000000060000000c000000180000003000000050000000a000000140000002800000050000000a000000100000002000000070000000e0000001c0000003000000060000000e0000001c0000003000000060000000e0000001c0000003800000070000000c0000001c0000003000000060000000c000000180000001800000070000000c000000180000003800000060000000e000000180000003800000060000000a000000140000002800000050000000a000000100000003000000060000000a0000001c0000003800000050000000c0000001c0000003000000060000000c000000180000002800000070000000e0000001c000000300000004000000080000000c000000200000007000000060000000c000000300000005000000080000001c0000003800000060000000c000000140000001800000070000000c000000180000002800000070000000e000000140000003000000040000000a00000010000000200000007000000080000000c000000380000007
def vex : va4 := (.branch 1860 (.branch 930 (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (vem,7,[2752,vgN8,51118272,vdg,ven])) (.branch 62 (.leaf (656306176,7,[159744,vcb,51130368,vea,vfn])) (.leaf (2359872,3,[576,262208])))) (.branch 155 (.branch 124 (.leaf (51118272,4,[192,vgN8,vdy])) (.leaf (3595072,7,[2880,184320,266304,1331520,2130432]))) (.branch 186 (.leaf (2361920,4,[2624,262208,2359872])) (.leaf (2396736,4,[576,36864,266304]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (587991232,5,[2240,vgN8,51118272,587202560])) (.leaf (51130368,4,[12288,vcb,vdy]))) (.branch 310 (.leaf (vem,6,[2752,vgN8,vdh,vdg,721682496])) (.leaf (2886336,5,[2752,262208,524416,2359872])))) (.branch 403 (.branch 372 (.leaf (3595072,7,[2880,184320,266304,vgN9,2396736])) (.leaf (5722165,7,[53,217088,266241,1331205,4259856]))) (.branch 434 (.leaf (51130560,5,[192,12288,vb4,vdy])) (.leaf (187433664,6,[704,vgN8,51118272,vdg,184549376])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (vem,6,[2752,vgN8,vdh,153354816,ven])) (.branch 527 (.leaf (656306176,7,[159744,vcb,vgNc,vea,654471168])) (.leaf (1331200,3,[20480,266240])))) (.branch 620 (.branch 589 (.leaf (588132352,5,[143360,vcb,51130368,587202560])) (.leaf (6557305,6,[57,3648,262209,2359881,4195344]))) (.branch 651 (.leaf (6555225,6,[25,1600,262209,2359881,4195344])) (.leaf (5722165,7,[53,217088,vgNe,1331205,4259856]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (656306176,7,[159744,vgNc,vea,85217280,vfn])) (.leaf (1331520,4,[320,20480,266304]))) (.branch 775 (.leaf (2529856,5,[2624,167936,266304,2396736])) (.leaf (588134592,6,[2240,143360,vb4,51130560,587202560])))) (.branch 868 (.branch 837 (.leaf (585,3,[65,576])) (.leaf (2359881,3,[576,262209]))) (.branch 899 (.leaf (724482752,7,[2752,vb4,vcl,136491520,ven])) (.leaf (1331205,4,[5,20480,266241]))))))) (.branch 1395 (.branch 1147 (.branch 1023 (.branch 961 (.leaf (1331200,3,[20480,1064960])) (.branch 992 (.leaf (2665,4,[65,617,2624])) (.leaf (2361961,4,[2624,262209,2359913])))) (.branch 1085 (.branch 1054 (.leaf (3062464,6,[2752,176128,266304,532608,2396736])) (.leaf (3595072,7,[2880,184320,266304,vgN9,3195648]))) (.branch 1116 (.leaf (3410797,7,[45,2880,262209,1048836,3146508])) (.leaf (724306667,7,[2752,17039467,34078850,136315400,721682497]))))) (.branch 1271 (.branch 1209 (.branch 1178 (.leaf (1331525,5,[5,320,20480,266305])) (.leaf (153957,6,[4161,4197,18756,151552]))) (.branch 1240 (.leaf (1464677,6,[151552,266305,266341,1067332])) (.leaf (656148967,6,[39,veo,34078850,68159940,vfn])))) (.branch 1333 (.branch 1302 (.leaf (vem,6,[2752,vdh,vdg,707267200,ven])) (.leaf (vem,7,[2752,vgN8,vdh,vdg,721423040]))) (.branch 1364 (.leaf (654313959,6,[39,16777281,33554562,67111364,vfn])) (.leaf (587991232,5,[2240,vgN8,vdh,587204800])))))) (.branch 1612 (.branch 1488 (.branch 1426 (.leaf (vem,7,[vgN8,vdh,vdg,ven,721423040])) (.branch 1457 (.leaf (656148967,7,[39,veo,34078850,68159940,655362500])) (.leaf (587991232,5,[vgN8,vdh,587202560,587204800])))) (.branch 1550 (.branch 1519 (.leaf (656306176,6,[159744,vcb,vgNc,vea,vfn])) (.leaf (5722165,6,[53,217088,266241,vgNe,4259856]))) (.branch 1581 (.leaf (588132352,4,[143360,vcb,vgNc,587202560])) (.leaf (690227776,5,[vgN8,vdg,687865856,687868480]))))) (.branch 1736 (.branch 1674 (.branch 1643 (.leaf (656148928,5,[vgN8,vdh,68159936,655362496])) (.leaf (153354816,5,[vgN8,vdg,150994944,150995520]))) (.branch 1705 (.leaf (1462309,5,[37,151552,266241,397345])) (.leaf (843784242,5,[204800,204850,vc4,272695312,838860800])))) (.branch 1798 (.branch 1767 (.leaf (1994791,6,[39,159744,266241,532482,929827])) (.leaf (724482752,7,[2752,176128,vb4,vcl,723550720]))) (.branch 1829 (.leaf (vem,6,[vgN8,vdh,vdg,ven,724303872])) (.leaf (656308672,7,[159744,vb4,vcl,68176320,655378880])))))))) (.branch 2790 (.branch 2325 (.branch 2077 (.branch 1953 (.branch 1891 (.leaf (187433664,6,[vgN8,vdh,vdg,184549376,184550080])) (.branch 1922 (.leaf (792464320,7,[vgN8,vdh,68160448,vdg,789580736])) (.leaf (vem,6,[2752,vgN8,vdh,vdg,ven])))) (.branch 2015 (.branch 1984 (.leaf (vem,6,[2752,vgN8,vdg,ven,721944704])) (.leaf (5722165,7,[53,217088,266241,4259856,4657201]))) (.branch 2046 (.leaf (2359872,3,[576,2097664])) (.leaf (654313959,6,[39,16777281,33554562,67111364,654313924]))))) (.branch 2201 (.branch 2139 (.branch 2108 (.leaf (1994791,6,[39,159744,266241,vgNe,1597446])) (.leaf (vem,6,[2752,vgN8,vdh,587991232,ven]))) (.branch 2170 (.leaf (860622067,6,[51,3264,veo,34078850,859833360])) (.leaf (5725557,7,[217088,217141,266305,1065220,4263248])))) (.branch 2263 (.branch 2232 (.leaf (860622067,6,[51,3264,788707,veo,34078850])) (.leaf (vem,7,[2752,vdh,vdg,153354816,ven]))) (.branch 2294 (.leaf (656308672,7,[159744,vb4,vcl,68176320,vfn])) (.leaf (758385517,7,[45,veo,136315400,756023556,756026180])))))) (.branch 2542 (.branch 2418 (.branch 2356 (.leaf (656308672,7,[159744,17199168,vcl,68176320,vfn])) (.branch 2387 (.leaf (3410797,6,[45,2880,262209,2097672,2361961])) (.leaf (1464677,6,[37,151552,266305,397345])))) (.branch 2480 (.branch 2449 (.leaf (724482752,7,[178880,17215552,vcl,136348160,ven])) (.leaf (656308672,7,[159744,vb4,vcl,588132352,vfn]))) (.branch 2511 (.leaf (911958070,6,[54,221184,1728550,vc4,vdi])) (.leaf (187433675,6,[704,veo,34078850,136315403,186647051]))))) (.branch 2666 (.branch 2604 (.branch 2573 (.leaf (656308672,7,[159744,vb4,vcl,68176320,654577728])) (.leaf (724482752,7,[2752,vb4,vcl,136491520,721686592]))) (.branch 2635 (.leaf (5725557,7,[53,217088,266305,1068356,4527185])) (.leaf (3185,4,[65,113,3152])))) (.branch 2728 (.branch 2697 (.leaf (4459633,4,[262209,262257,4197456])) (.leaf (6557305,5,[262209,262265,2097672,4197968]))) (.branch 2759 (.leaf (6555225,5,[262209,262233,2097672,4195920])) (.leaf (3705,5,[65,121,520,3664]))))))) (.branch 3255 (.branch 3007 (.branch 2883 (.branch 2821 (.leaf (1625,5,[65,89,520,1616])) (.branch 2852 (.leaf (3315,5,[65,115,130,3280])) (.leaf (4984051,5,[262209,262259,524418,4197584])))) (.branch 2945 (.branch 2914 (.leaf (3835,6,[65,123,130,520,3792])) (.leaf (7081723,6,[262209,262267,524418,2097672,4198096]))) (.branch 2976 (.leaf (7079643,6,[262209,262235,524418,2097672,4196048])) (.leaf (3461952,6,[53248,54080,316224,vgN9,2130432]))))) (.branch 3131 (.branch 3069 (.branch 3038 (.leaf (3595072,6,[184320,187200,449344,vgN9,2130432])) (.leaf (1755,6,[65,91,130,520,1744]))) (.branch 3100 (.leaf (656148967,6,[2496,veo,17039463,34078850,655360260])) (.leaf (860622067,6,[3264,veo,17039475,34078850,859833360])))) (.branch 3193 (.branch 3162 (.leaf (860622067,6,[veo,17039475,34078850,272633040,855638016])) (.leaf (vem,6,[vgN8,vdh,34081472,vdg,ven]))) (.branch 3224 (.leaf (724306667,7,[2752,veo,34078850,136315435,723517995])) (.leaf (656308672,6,[159744,1730944,vb4,vcl,68176320])))))) (.branch 3472 (.branch 3348 (.branch 3286 (.leaf (656308672,7,[159744,vb4,vcl,68176320,655376640])) (.branch 3317 (.leaf (656306176,7,[vcb,vgNc,vea,vfn,654471168])) (.leaf (855641331,6,[16777281,16777331,33554562,268438736,855638016])))) (.branch 3410 (.branch 3379 (.leaf (656306176,6,[159744,vcb,vgNc,vea,654577664])) (.leaf (843784242,5,[204800,204850,vc4,843120656]))) (.branch 3441 (.leaf (724482752,6,[2752,2796160,vb4,vcl,136491520])) (.leaf (654473664,6,[158080,159744,vfe,33562752,67127744]))))) (.branch 3596 (.branch 3534 (.branch 3503 (.leaf (656306176,6,[159744,vgNc,vea,639262720,vfn])) (.leaf (775613312,7,[188416,191360,vcl,68174080,773882368]))) (.branch 3565 (.leaf (3935168,6,[262208,1048832,1573248,1575872,2097664])) (.leaf (1313125,4,[262209,262245,1050948])))) (.branch 3658 (.branch 3627 (.leaf (2405,4,[65,101,2372])) (.leaf (3595117,7,[2880,266305,266349,1065220,2281992]))) (.branch 3689 (.leaf (5508469,5,[262209,262261,1051972,4195344])) (.leaf (721599168,6,[2752,174720,vfe,33562752,134394368])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK40 : vav vdj 17588887 vex = true := by decide +kernel
abbrev vgP40 : List (Nat × Nat) := [(11983680,7),(14110773,7),(732695232,7),(664694784,7),(16244605,10),(801045440,10),(937390135,10)]
abbrev vjg := vck vdj 17588887 12 [63,4032,258048,17043521,34087042,68174084,136348168,272696336,1056964608] vgP40
abbrev vjd := vca vdj 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vfo 12 vjg
abbrev vje := va0 (vbp vex vf2) vdj 17588887 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vfo 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck40_0 : ((vjd.drop 0).take 11).all vje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck40_1 : (vjd.drop 11).all vje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved40 : vjg.all (va0 (vbp vex vf2) vdj 17588887 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vfo 12) = true := ve2 (vbp vex vf2) vdj 17588887 1056152936 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff vfo 9 vjg (by decide +kernel) (vr (xs:=vjd) (p:=vje) (d:=0) vgCheck40_0 vgCheck40_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU40 : V vdj 17588887 [63,4032,258048,17043521,34087042,68174084,136348168,272696336,1056964608] 12 := vh (Q:=17588887) (M:=vdj) (A:=[63,4032,258048,17043521,34087042,68174084,136348168,272696336,1056964608]) (K:=12) (target:=17588887) (ngoal:=1056152936) (m60:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=vfo) (binit:=2373549709669) (lanes:=[(11983680,7),(14110773,7),(732695232,7),(664694784,7),(16244605,10),(801045440,10),(937390135,10)]) (v2 vf2 vgTreeOK40) (by decide +kernel) (bc (vc 0x130560950d41171581851d02072462912c830135a3832c229b44430945c38b2ca31d61f3623a146032376460f45e352 vjj rfl) (bc (vc 0x560820d410314418d1d020f24e2912d218525b2061de2872c848949c50a29a58b5cc61f5a25214a07235e4613618517 vjk rfl) (bc (vc 0x130560950d41171581811c220f2432912c431a36221f3de2a04641852c625b1c71dd2c860930a3216cb2e33cc60d6d260e610 vir rfl) (bc (vc 0x130560950d411715818d1d020f24e2912d21812422031de2a12c41852c620725a21d2c860968b6e062379b6e4 vir rfl) (bc (vc 0x560820c31041451861d92072482892ca30b35a38c3cd40e44f4904dc5114925935d459f5226a15e072376459d5d769e vgU27 rfl) (bc (vc 0x210560950e41171581861c72482a22ca3013423843c341944548b4cc3ce3cd45d4cf4106516936d26e37547de65b660 vgU35 rfl) (bc (vc 0xe410414519b1df21e25d2a22e13063473883d940944a48b4cc50d55a58e5cf5515926e05935545e36d75556d6 vgU38 rfl) vb))))))) vgSolved40
lemma vis : V 9850917 1310721 [37,151552,266241,vgNe] 4 := va (Q:=1310721) (M:=9850917) (A:=[37,151552,266241,vgNe]) (K:=4) (target:=1310721) (ngoal:=8540196) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj3 : V 834931776 21233664 [3136,vgN8,272630784,822083584] 4 := vc 0x1909d15e18d28f2d2517 vis rfl
set_option maxRecDepth 10000 in
lemma vjl : V 903089472 22282496 [3392,889192448,vgN8,68157696,272630784] 6 := va (Q:=22282496) (M:=903089472) (A:=[3392,889192448,vgN8,68157696,272630784]) (K:=6) (target:=22282496) (ngoal:=880806976) (m60:=vdw) (guard:=32) (binit:=33) (lanes:=[(834931776,5)]) (by decide +kernel) (bc (vk rfl vj3) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj4 : V 48330362880 1077182464 [184320,vgNb,vdx,vgN5,vh4] 6 := vc 0x18d21028f2d251755561f6a2721764 vjl rfl
set_option maxRecDepth 10000 in
lemma vjm : V 48330362925 1077182473 [45,184320,vh4,vf6,vf7,8592064520] 8 := va (Q:=1077182473) (M:=48330362925) (A:=[45,184320,vh4,vf6,vf7,8592064520]) (K:=8) (target:=1077182473) (ngoal:=47253180452) (m60:=vih) (guard:=133152) (binit:=137443) (lanes:=[(9850917,5),(47256174636,5),(48330362880,7)]) (by decide +kernel) (bc (vk rfl vis) (bc (vc 1181028517823638 vis rfl) (bc (vk rfl vj4) vb))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj5 : V 903306560 22282496 [3392,217088,889192448,vb4,68174080,272696320] 8 := va (Q:=22282496) (M:=903306560) (A:=[3392,217088,889192448,vb4,68174080,272696320]) (K:=8) (target:=22282496) (ngoal:=881024064) (m60:=36028797018963967) (guard:=133152) (binit:=137443) (lanes:=[(9853248,5),(834931776,5),(903089472,7)]) (by decide +kernel) (bc (vc 2542557492999317 vis rfl) (bc (vk rfl vj3) (bc (vc 0 vjl rfl) vb))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU55 : V 66537905984 1232372480 [3904,249856,1023410176,65498251264,1090785344,4363141376,8726282752,17452565504] 11 := va (Q:=1232372480) (M:=66537905984) (A:=[3904,249856,1023410176,65498251264,1090785344,4363141376,8726282752,17452565504]) (K:=11) (target:=1232372480) (ngoal:=65305533504) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=8521760) (binit:=9054370) (lanes:=[(62174531136,9),(49085337600,9),(56922430784,9),(903306560,9)]) (by decide +kernel) (bc (vc 0x1909d0dc15e18d25028f2d2517823 vjm rfl) (bc (vc 1720588288350 vjm rfl) (bc (vc 107711898466148 vj5 rfl) (bc (vc 0 vj5 rfl) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj6 : V 318844947 16785425 [19,16781313,vdz,268501008,318767104] 6 := vc 0xa04710932235f39d3d942164d vgU7 rfl
set_option maxRecDepth 10000 in
lemma vj7 : V 12291 8193 [3,4097,8194] 3 := vc 619669730137 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vj8 : V vf8 1073750016 [vfa,2147491840,vha] 3 := vc 28596415607641 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vj9 : V vc3 1073774592 [vfa,8589967360,vbx] 3 := vc 28733854561241 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vjn : V 218104640 150995712 [832,16777280,67109120,134218240] 4 := va (Q:=150995712) (M:=218104640) (A:=[832,16777280,67109120,134218240]) (K:=4) (target:=150995712) (ngoal:=67108928) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(vej,4)]) (by decide +kernel) (bc (vk rfl vgU0) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vka : V 46171074603 1073782793 [43,vh5,vep,vfp,8589967368] 7 := va (Q:=1073782793) (M:=46171074603) (A:=[43,vh5,vep,vfp,8589967368]) (K:=7) (target:=1073782793) (ngoal:=45097291810) (m60:=vdw) (guard:=133152) (binit:=145635) (lanes:=[(12291,4),(vf8,4),(vc3,4)]) (by decide +kernel) (bc (vk rfl vj7) (bc (vk rfl vj8) (bc (vk rfl vj9) vb))) (by decide +kernel)
def vhq : va4 := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (vcv,3,[vd0,vdy])) (.branch 80 (.leaf (12291,3,[3,4097])) (.leaf (50343939,4,[3,16781313,vdy])))) (.branch 160 (.leaf (vcv,3,[veb,vdy])) (.branch 200 (.leaf (12291,3,[3,8194])) (.leaf (50343939,4,[3,vdz,vdy]))))) (.branch 360 (.branch 280 (.leaf (vf8,3,[vfa,vha])) (.branch 320 (.leaf (855715891,6,[51,16781313,vdz,855703568])) (.leaf (3271569408,4,[vdy,vgN6,vha])))) (.branch 400 (.leaf (73746,3,[18,8194])) (.branch 440 (.leaf (318844947,6,[19,16781313,vdz,318832656])) (.leaf (855715891,7,[51,vdz,50343939,268501008,855638016])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (3221237763,4,[3,vep,vha])) (.branch 560 (.leaf (302063634,4,[18,vdz,301989888])) (.leaf (3271569411,5,[3,vdy,vgl,vha])))) (.branch 640 (.leaf (12323,4,[35,8194,12291])) (.branch 680 (.leaf (587214848,4,[veb,vcv,587202560])) (.leaf (54760910899,7,[51,vfp,3221237763,17179934736,54760833024]))))) (.branch 840 (.branch 760 (.leaf (587214883,5,[35,vdz,50343939,587202560])) (.branch 800 (.leaf (73778,4,[50,8194,73746])) (.leaf (838934578,5,[50,vdz,302063634,838860800])))) (.branch 880 (.leaf (vc3,3,[8589967360,vbx])) (.branch 920 (.leaf (vf8,3,[2147491840,vha])) (.leaf (3221237763,4,[3,vfp,vha])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK64 : vav 64340865083 1224777753 vhq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkb : V 64340865083 1224777753 [59,989855744,63350767616,vgl,vhb,vfq,17448370192] 10 := vh (Q:=1224777753) (M:=64340865083) (A:=[59,989855744,63350767616,vgl,vhb,vfq,17448370192]) (K:=10) (target:=1224777753) (ngoal:=63116087330) (m60:=0xffffffffffffffffffffffff) (guard:=133152) (binit:=141475) (lanes:=[(318844947,7),(46892494848,8),(46171074603,8)]) (v2 (vg4 vhq) vgTreeOK64) (by decide +kernel) (bc (vk rfl vj6) (bc (vc 1719497769310 vka rfl) (bc (vc 0 vka rfl) vb))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjo : V 798720 270336 [12288,266240,532480] 3 := vc 27290461902043 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vjp : V 1597440 1056768 [24576,532480,1064960] 3 := vc 27427901125913 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vgU68 : V 10383399 1318913 [39,159744,266241,532482,vgNe] 6 := va (Q:=1318913) (M:=10383399) (A:=[39,159744,266241,532482,vgNe]) (K:=6) (target:=1318913) (ngoal:=9064486) (m60:=4294967295) (guard:=2080) (binit:=2210) (lanes:=[(798720,4),(1597440,4)]) (by decide +kernel) (bc (vk rfl vjo) (bc (vk rfl vjp) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkc : V 49404370944 3186688 [188416,49392123904,vdk,vdx,vgN5] 6 := va (Q:=3186688) (M:=49404370944) (A:=[188416,49392123904,vdk,vdx,vgN5]) (K:=6) (target:=3186688) (ngoal:=49401184256) (m60:=4294967295) (guard:=32) (binit:=34) (lanes:=[(1597440,4)]) (by decide +kernel) (bc (vk rfl vjp) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU71 : V 49073359680 1224737536 [2880,vh4,vhc,4362076416,8724152832] 6 := va (Q:=1224737536) (M:=49073359680) (A:=[2880,vh4,vhc,4362076416,8724152832]) (K:=6) (target:=1224737536) (ngoal:=47848622144) (m60:=vdw) (guard:=2080) (binit:=2146) (lanes:=[(vej,4),(218104640,5)]) (by decide +kernel) (bc (vk rfl vgU0) (bc (vk rfl vjn) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkd : V 46182346752 1076142080 [176128,vgNb,vdk,vgN5,vh5] 6 := vc 0x18d20e2502d24994db55c5de7e1 vgU71 rfl
set_option maxRecDepth 10000 in
lemma vgU74 : V 63366475776 1080336384 [241664,63350767616,vgNb,vdk,vgN5,vgk] 8 := va (Q:=1080336384) (M:=63366475776) (A:=[241664,63350767616,vgNb,vdk,vgN5,vgk]) (K:=8) (target:=1080336384) (ngoal:=62286139392) (m60:=18014398509481983) (guard:=133152) (binit:=137316) (lanes:=[(798720,4),(46182346752,7),(61218459648,7)]) (by decide +kernel) (bc (vk rfl vjo) (bc (vk rfl vkd) (bc (vc 0x18d2102912d251661f6a2723764 vjl rfl) vb))) (by decide +kernel)
def vf3 : Nat → List W → Nat := vd5 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xb0030002c00003ae000000038e000018018600001c01c700000001a602601401450050a4026900009c01e700000001e700000001c7000000018600601401450000000165025030030000c00001e70270240249000000036d02d0ac002b02b0000145005000018600000001a60000a402690000ac02eb000018018600000000e30230ac02eb0000000023023000014500500001a602600001a600000002eb00000001860060000186000024024900000000c3003000018600000001e7000030030000c0000003003024024900003c03c000f0bc03c002f0b4034002d00000e3000038038000e0b8038002e00000c3000 0x200200008000002e000000000e00000000060000000007000000000002600000000050000029000000002700000000670000000047000000000000600000050000000000025020020000800000270000000009000000000002d000002b0000000000005000000600000000260000000029000000002b00000000060000000023000000002b0000000001001000000000500000000260000026000000002b000000000000600000060000000009000000000300000000060000000027000000000000c00000010010000009000000000000f000000002f000000002d0000023000000000000e000000002e0000003000 0xa0020002c0000082000000008200000800800000040041000000002600000000050000040069000004004100000000820000000082000000000600000400450000000065001020020000c00000410010040049000000002d000004000100100000050000000080000000008000000400410000040041000010010400000000410010040041000000000302300000050000000026000000010400000000410000000006000000010400000400410000000041001000008200000000410000200200008000000300002002080000040040001004004000101001000040000041000010010000401001000040000041000 0xb0000000000002080000000208000008008200000800820000000080022004004500102002080000080082000000012700000001070000000080002014000000000001250040300000000000004102702002080000000041001008000200200000450010000082000000008200002002080000080082000018000000000000c30230080082000000002300000000410010000104004000018600000000c30000000104004000000000002400000000000000000000000000000000c300003000000000000000000024000000001001000040100100004014014000500000c3000020020000802002000080000000000 0x280000000028000001800000000100107000000008200201400000000a40000000010012700000000000000000000000000008200200000000000000000000000000000000000820020240000000000010400402000080080000000000000000000000000000000a40000000020020800000000000000000000000024024900000000000000000000000000018600600000000000000208000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000020020000802002000080200200008000000000003800000000b800000000000000000 0x1c000000000000000000000000000000000000009c000000000000000000000000000000000000000000000000000000000000000000000001040040000000000000030c00c0ac000000000000000000000000000000000000000000000000ac0000000000000000000000000000ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000bc00000000b400000000000000000000000000000000000000000000000 0x300000000040000000004000000000400000000050000000004000000000400000000040000000005000000000400000000040000000004000000000300000000040000000003000000000600000000040000000006000000000600000000030000000003000000000300000000040000000006000000000400000000040000000007000000000400000000030000000005000000000400000000050000000004000000000300000000040000000003000000000300000000050000000003000000000300000000040000000005000000000500000000060000000004000000000400000000040000000003
def vey : va4 := (.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (798720,3,[12288,266240])) (.branch 80 (.leaf (49395793966,4,[46,vhd,vgm,49392123904])) (.leaf (15036055566,4,[14,vhd,vgm,15032385536])))) (.branch 160 (.leaf (929792,4,[143360,266240,798720])) (.branch 200 (.leaf (48321789997,6,[45,vhd,5370019845,vgm,vh4])) (.leaf (50469797935,5,[47,1074003969,vhd,vgm,vh6]))))) (.branch 360 (.branch 280 (.leaf (16110059535,5,[15,1074003969,vhd,vgm,vh7])) (.branch 320 (.leaf (vgn,4,[36864,vgN5,vbx])) (.leaf (12291,3,[4097,12288])))) (.branch 400 (.leaf (12888047628,3,[12,vgm,12884901888])) (.branch 440 (.leaf (1994752,5,[159744,266240,798720,1064960])) (.leaf (1597440,3,[24576,532480])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (798723,3,[12288,266241])) (.branch 560 (.leaf (vgn,4,[36864,vgNb,vbx])) (.leaf (1597440,3,[24576,1064960])))) (.branch 640 (.leaf (1597446,4,[6,24576,vgNe])) (.branch 680 (.leaf (3059712,5,[176128,266240,798720,2129920])) (.leaf (1728512,4,[155648,1064960,1597440]))))) (.branch 840 (.branch 760 (.leaf (1728550,5,[38,155648,vgNe,1597446])) (.branch 800 (.leaf (1331205,3,[5,20480,266241])) (.leaf (143395,4,[4097,12323,143360])))) (.branch 880 (.leaf (46173958144,7,[176128,vgNb,vdk,vgn,vh5])) (.branch 920 (.leaf (929827,4,[143360,266241,798755])) (.leaf (6444048384,4,[24576,vdx,6442450944]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (46173958144,6,[176128,vgNb,vdk,vgN5,vh5])) (.branch 1040 (.leaf (44025942016,4,[167936,vgNb,vgN5,44023414784])) (.leaf (1728512,3,[155648,524288,532480])))) (.branch 1120 (.leaf (1597440,3,[24576,524288,532480])) (.branch 1160 (.leaf (1331205,3,[5,20480,282625])) (.leaf (46171074603,6,[176128,vep,vfp,8589967368,vh5]))))) (.branch 1320 (.branch 1240 (.leaf (3592237,6,[45,184320,266241,vgNe,3194892])) (.branch 1280 (.leaf (vgn,4,[36864,1074040832,vgN5,vbx])) (.leaf (1994791,6,[159744,266241,266279,532482,vgNe])))) (.branch 1360 (.leaf (12888047628,3,[vgm,8592031756,12884901888])) (.branch 1400 (.leaf (1462309,4,[37,413697,1200132])) (.leaf (5370040320,3,[20480,1074024448,5368709120])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (1597446,4,[6,24576,524290,532482])) (.branch 1520 (.leaf (1863680,4,[290816,532480,1077248])) (.leaf (1994752,4,[421888,532480,1208320])))) (.branch 1600 (.leaf (41877925888,5,[159744,vgNb,vdk,4296175616,41875931136])) (.branch 1640 (.leaf (44025942016,4,[167936,1074171904,vgN5,44023414784])) (.leaf (5370040325,4,[5,20480,1074024449,5368709120]))))) (.branch 1800 (.branch 1720 (.leaf (1728550,4,[38,155648,524322,532482])) (.branch 1760 (.leaf (7518056448,5,[28672,vgNb,vdk,4296044544,7516192768])) (.leaf (6444048384,4,[24576,2148007936,vdk,6442450944])))) (.branch 1840 (.leaf (3727360,4,[57344,532480,2129920,2621440])) (.branch 1880 (.leaf (3858432,4,[188416,532480,2129920,2621440])) (.leaf (47247786028,3,[vgm,42951770156,47244640256]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK77 : vav vgo vgp vey = true := by decide +kernel
abbrev vgP77 : List (Nat × Nat) := [(10383399,7),(49404370944,7),(46182346752,7),(48330362880,7),(50478379008,9),(48330362925,9)]
abbrev vjh := vck vgo vgp 10 [47,192512,vh6,vf6,vhe,vf7,8592064520] vgP77
abbrev vif := vca vgo 0xffffffffffffffffffffffff vf5 10 vjh
abbrev vig := va0 (vbp vey vf3) vgo vgp 0xffffffffffffffffffffffff vf5 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_0 : ((vif.drop 0).take 10).all vig = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_1 : ((vif.drop 10).take 28).all vig = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck77_2 : (vif.drop 38).all vig = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved77 : vjh.all (va0 (vbp vey vf3) vgo vgp 0xffffffffffffffffffffffff vf5 10) = true := ve2 (vbp vey vf3) vgo vgp 49401188390 0xffffffffffffffffffffffff vf5 7 vjh (by decide +kernel) (vr (xs:=vif) (p:=vig) (d:=0) vgCheck77_0 (vr (xs:=vif) (p:=vig) (d:=10) vgCheck77_1 vgCheck77_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU77 : V vgo vgp [47,192512,vh6,vf6,vhe,vf7,8592064520] 10 := vh (Q:=vgp) (M:=vgo) (A:=[47,192512,vh6,vf6,vhe,vf7,8592064520]) (K:=10) (target:=vgp) (ngoal:=49401188390) (m60:=0xffffffffffffffffffffffff) (guard:=vf5) (binit:=35996448995) (lanes:=[(10383399,7),(49404370944,7),(46182346752,7),(48330362880,7),(50478379008,9),(48330362925,9)]) (v2 vf3 vgTreeOK77) (by decide +kernel) (bc (vk rfl vgU68) (bc (vc 0 vkc rfl) (bc (vk rfl vkd) (bc (vk rfl vj4) (bc (vc 15322937379 vgU74 rfl) (bc (vc 0 vjm rfl) vb)))))) vgSolved77
set_option maxRecDepth 10000 in
lemma vgU79 : V 66537656189 1232339737 [3904,15990784,1023410176,65498251264,1090781249,4363124996,8726249992,17452499984] 11 := va (Q:=1232339737) (M:=66537656189) (A:=[3904,15990784,1023410176,65498251264,1090781249,4363124996,8726249992,17452499984]) (K:=11) (target:=1232339737) (ngoal:=65305316452) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(66521665405,11)]) (by decide +kernel) (bc (vc 0x1305b0940d611515818d20e25028f2d201909d0dc15e7e3820 vgU77 rfl) vb) (by decide +kernel)
def vhr : va4 := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (396814,3,[14,3584,131586,263172])) (.branch 62 (.leaf (199600,3,[176,2816,65808,131616])) (.leaf (327901,3,[13,208,65553,262212])))) (.branch 124 (.leaf (196795,3,[11,176,65553,131106])) (.branch 155 (.leaf (397024,3,[224,3584,131616,263232])) (.leaf (331021,3,[13,3328,65793,263172]))))) (.branch 279 (.branch 217 (.leaf (381136,3,[208,53248,69648,278592])) (.branch 248 (.leaf (241840,3,[176,45056,69648,139296])) (.leaf (327901,3,[208,65565,262212])))) (.branch 310 (.leaf (384256,3,[3328,53248,69888,279552])) (.branch 341 (.leaf (196795,3,[176,65563,131106])) (.leaf (331021,3,[3328,65805,263172])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (459007,4,[15,240,65553,131106,262212])) (.branch 434 (.leaf (397038,4,[14,224,3584,131618,263236])) (.leaf (459007,4,[240,65567,131106,262212])))) (.branch 496 (.leaf (462832,4,[240,3840,65808,131616,263232])) (.branch 527 (.leaf (462607,4,[15,3840,65793,131586,263172])) (.leaf (460551,4,[7,1792,65793,131586,263172]))))) (.branch 651 (.branch 589 (.leaf (199611,4,[11,176,2816,65809,131618])) (.branch 620 (.leaf (3003,4,[11,176,273,546,2816])) (.leaf (331229,4,[13,208,3328,65809,263236])))) (.branch 682 (.leaf (520432,4,[240,61440,69648,139296,278592])) (.branch 713 (.leaf (381149,4,[13,208,53248,69649,278596])) (.leaf (53469,4,[13,208,4113,16452,53248])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK80 : vav vgNa 5494 vhr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU80 : V vgNa 5494 [15,240,3840,61440,69905,139810,279620] 8 := vh (Q:=5494) (M:=vgNa) (A:=[15,240,3840,61440,69905,139810,279620]) (K:=8) (target:=5494) (ngoal:=1043081) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vhr) vgTreeOK80) (by decide +kernel) (vb) (by decide +kernel)
def vhs : va4 := (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (219158,3,[22,22528,67586,135172])) (.branch 62 (.leaf (185365,3,[21,21504,33793,135172])) (.leaf (118368,3,[608,19456,33824,67648])))) (.branch 155 (.branch 124 (.leaf (219840,3,[704,22528,67648,135296])) (.leaf (98931,3,[19,608,32801,65602]))) (.branch 186 (.leaf (164533,3,[21,672,32801,131204])) (.leaf (321312,3,[800,25600,33824,270592]))))) (.branch 310 (.branch 248 (.leaf (328538,3,[26,832,65602,262408])) (.branch 279 (.leaf (422784,3,[896,28672,135296,270592])) (.leaf (394140,3,[28,896,131204,262408])))) (.branch 372 (.branch 341 (.leaf (219862,4,[22,704,22528,67650,135300])) (.leaf (253664,4,[736,23552,33824,67648,135296]))) (.branch 403 (.leaf (252951,4,[23,23552,33793,67586,135172])) (.leaf (186037,4,[21,672,21504,33825,135300])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (236551,4,[7,7168,33793,67586,135172])) (.branch 496 (.leaf (230135,4,[23,736,32801,65602,131204])) (.leaf (118387,4,[19,608,19456,33825,67650])))) (.branch 589 (.branch 558 (.leaf (20083,4,[19,608,1057,2114,19456])) (.leaf (164533,3,[672,32821,131204]))) (.branch 620 (.leaf (185365,3,[21504,33813,135172])) (.leaf (219840,3,[704,88128,135296]))))) (.branch 744 (.branch 682 (.leaf (219158,3,[22,88066,135172])) (.branch 713 (.leaf (98931,3,[608,32819,65602])) (.leaf (118368,3,[608,33824,85056])))) (.branch 806 (.branch 775 (.leaf (328538,3,[832,65602,262426])) (.leaf (321312,3,[800,33824,288000]))) (.branch 837 (.leaf (394140,3,[896,131204,262428])) (.leaf (422784,3,[896,135296,291072])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK82 : vav vgNa 5606 vhs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU82 : V vgNa 5606 vgA3 8 := vh (Q:=5606) (M:=vgNa) (A:=vgA3) (K:=8) (target:=5606) (ngoal:=1042969) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vhs) vgTreeOK82) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU84 : V 8191 110 [7,56,448,585,1170,2340] 6 := va (Q:=110) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=6) (target:=110) (ngoal:=8081) (m60:=1099511627775) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjq : V 65535 370 [15,240,3840,4369,8738,17476] 6 := va (Q:=370) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=6) (target:=370) (ngoal:=65165) (m60:=36028797018963967) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vf4 : Nat → List W → Nat := vcc 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x180073801ef7b800382f7b8050541500609cc0002f7b80005ad600090672000f7bdc002720ce40683bde80a0035a0140d6b40381ef000182739807bdee001a0ef4003000e7006018c6005056b500e0bdc0003bde80001ce03807bdee000e7380e002f7b8005837bd80505415016006f602800d680683bd0000b5ac000a0a82a016a0ad406f41de800e83bd01390640016a0a8005001ad00739ce000b5a8000001bdec0703de00030027300a0056a02f60dec006c1bd800a82b50000def600e7398006039c000def7a0001d074002c1bdec0380e0380739c0000e0380e0301ce700302c0b00de83a0001d077a037a0ef40302c0b00304e60017b06f600e60980001ce03809067200019067202720ce402d6b50005ad40000b5a800002f705c03dee0b80d077a000e7380e037a0e8000037bd80de83bd016006f6002a0ad402d415a80e07bc000b505400301ce70048339c800067390000ffc000019ce405001ad00006f7b0160def600360dec05ec1bd80c0739c0000f78001c17b8006001ce00004e7301a0ef7a002d605803dee0b805a82a000c0b58002800d68018273000ff83e001c0f78002720c8000739c0009c8320017bdec000360dec0056a0a805ad41501c0f7bc003a0ef403dc17000c0739c0139ce40037a0e80004c13980398273017b06f601c0701c01ce73000705c1701bdef40037a0ef40282a0a80e07bc001bdef400181605805801bd805a82a0006004e60301ce0006039ce006058160120ce4000e609cc00739c0007002f7001304e603c0f03c0683bde80e0380e00b5a8000381ef7801ce730000ad41500b5a82a002b505402d6a0a805ad40001ad681a014150540035a0680d0741d00e0b82e02800d680681a068060581601ad680001816b0002d6a0a80701c070015a82a02720c800701c07005002b500c0b02c02f60d8006b5a0000300273007304c0016b50000681a0680505415 0x3800000b800002f7000000015000004c000000b80000016000000320000005c00000006400001d0000003400000003400000f000000130000002e00000e8000000007000000c6000002a00000b80000000e800000003800002e00000000e00000b80000000d80000015000006c0000000680003a00000002c00000a8000000005400001d0000003a00000064000000a8000001a0000000e00000a80000000d8000001e0000002600000002a00000d8000001b000000015000006c00000098000001c0000003a00000074000000d800000e0000001c000000000e000000700002c00000003a00000074000000e80000000b00000260000006c0000009800000003800003200000064000000c800002a00000a80000000a8000000005c000000b800074000000000e00000e8000001b0000003a0000006c000000054000000a800003c00000054000000e70000019000000320000007c000000c80000000d00000360000006c000000d8000001b000000380000007800001700000001c0000000130000003a00000058000000b800a800000000580000000680000130000003e0000007800032000000001c0000003200000dec00000006c0002a0000005400000007bc0000007400001700000001c0000ce4000000e800000130000002600000003600007000000273000005c0000000740000000740002a00000003c0000007400000005800001b0000002a0000004c000000e0000001ce00000016000006400000098000001c0000002e0000004c00000f00000001d00000000e0000a800000000780000130000054000000a80000000054000000a8000540000006800000150000001a00000074000000b800000000680000006800000160000680000000b000002a0000001c000000a80000000c800000007000002a00000002c00000d800001a0000000260000004c0000150000001a0000005400 0x70000017000008021b8000540000200840000170000002c00001004200021084000000ce40003a00002000420000d0000001e0000002600001084200020084000000e0000018c00000540000200dc00001d0000000e0000108420000038000002108000001b0000054000020007600000d0000803d0000158400020080200000a8000741d00000802100210040002a0000010002100001c0000150000000010840003c00001000330000054000360d800004010800002a0000008420042108000038000000740000050140004010840080203801084000000380000000e700100401004e80800000077a00000ef4010040100004c0000210042004200800000e0000006400000100420042008400842100010840000150000000170000002e00001007a000003800003a000000001bd800e80000020007600000a80000015000007bc0002100400001c00000802108000042100000840000010e400001a0000004210020084200000dec00001bd80007000000031800040108002000420000026000000740000160000084200801080200000b000008001080080210001080200000f000004200800010840000c8000001b06c000000d80000420a800a80000000f78000000e800084010000003800019064000420080000401980098000000006c00040101c004c13000100417001d000000000e80008020a802078400000e80000802008008001d80108020002000660100420000039c0000058000020084000260000000380000100037000100660040103c0003a00002038020015000000000f0000026000000840100150000000150000002a0000108400000d00000040100400042068010041d0020082e00000d000001a000000580000210800008161000054000001004070001082a004200800001c00001000350040b004004200800034000001000330021004000421000008020680100415 0x80010800421080010042100100415004014c0000210800010840001067200042b8800032000000803de8080010a0000d68000802100000260980215c4000200f40020004200200842001006b500401080000a5280000420080215c400021080200057100008021080401004004000840080010802009d00002108000802008002a000000840108002008401080200004200800400084001084200084200000002108010042000200042002000420042008400080210000802100000876008531000200840004e908000090240004010ec020080200421000002008020001ce000200802005280a0000100420042008402008020010042000210076008409800004200801004200001067200420ce40084350004210000021080000021004008420080401080002108020108020000002108010802100400084000200840084010806018c0009501000001ce00008039c80000739000031800000842004000840000077b00200ef6000200840084010804010840000630000401b80040008e000004210020084200084010010ae01004200800040b0800200042001026200021004000c031800210040000238800084010000210840000200840006a0080108415004010840002008401080200040108400210840013a02000004130801080330021004200407004008421000105c0100210840004200840082a0080401080002108400081600800801b0804a8080002004c20201c4000200842002058020100ca00004200cc0010840002000420002008400802008008021e80401004002108000081e10800842100000841500210802000210040084200804a90000021081a004010540010802004010040040100400800108008020080200802008d200001004200008420a8020080200042008023204000100401004000840080200800b601000084200002000420053008001084000020080200401004 0x80052801084b800200842004010040040988000084200005ac2000806500008421000042008402008420000000000401084018063000080210804210800080274002000c60000000000105435008025c0001294800010802002bdc40008420080008420001004210040501401000210020004200280a500000000000a0a8000042008402100420004011d011902000108020005001a0004210800094a0000000846c0200840002002400080010800840108002008d800200840000108400a621000403880005294a0001d0100008021080300c030063980000401004010042100302c00009481200004010801080210030000b001046200042008400a601000018c030080210000190210023204200210950005a800000318800000c6018025c802004013a000872008014a028000004210042008401000236000a0a94025404200c0318000a50540010042100403284000065080000630000019000040018c00000842004010840004010801080210080211c0000000001004b8000000000000084200802108002d6008015c401005a800000802100028000680000000004f808001806300027200000000000008c0300004210800004010800108020010d4010080210800080210025c04000807108010842000210040000080210010826100420084008020080108420002008020084210001080210020080200807900009d2100010040100100021000000000040008400000000040108400401004000000000084010800210800040008400130000010040100200842000000000084200001004210014c420000210040021082a000840100210802000000000084200801004010003400000000000008020080200046802008020040100400000000000000000210802004010040015000000000000020080200000000000000000210040002108000000000000000000012a4000000000000000000 0x1ae630002009720000000000000000002f710000000000000000000d7b9800210042004812948000000001004210020084000100421004b92e0018063000000000000000000040108400a02940003a4200001cc030042108000c7300c0000000004036840000000001400680000000000401080000000000000000001080210042008e800e83a000000000000000000000000006398c0000000000001bd800403c8000000000000000000210046c006c1b0000a80000000da100000000000000000094a520000000000201b4200000000000000000080200802008420000000000000000001d0210023a0420000000000000000011b021000000000001c80200000000000000000000000002548400000000000000000002e40100318c030090252000c6300c0252048000036840084011d00000000002a021002941528000000000000000020084200000000000000000000000000000000000000000006d080100da1000360420046c084000000000000000001806300000000000004c000100ea100000000002108020000000000000000000000000000000008401000000000000000000000000000000000010842000036042000540000042100401004210003a04200000000000000000000000000000000004c00000210042011b0210010040100000000004010040108ea00023a0420000000000000000010842000000000004000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010840000000000000000020084200000000000a800000842008002a4010025480200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80000001400000028000000300000006000000100000001800000030000000a000000140000002800000030000000a00000014000000300000005000000080000001000000018000000400000008000000100000002000000050000000800000010000000300000004000000080000000c0000002000000030000000800000010000000280000005000000060000000c000000200000004000000080000001400000020000000300000006000000140000002800000040000000a00000010000000180000005000000060000001400000018000000300000008000000100000002000000040000000a000000140000002000000040000000a0000000c000000280000003000000060000000c00000020000000400000008000000140000002800000040000000a0000001000000028000000600000008000000100000002000000040000000600000010000000180000003000000080000000c0000002000000050000000a0000001400000028000000400000006000000100000001800000040000000c0000000c000000280000004000000060000001000000018000000500000008000000100000001800000040000000a000000180000002000000040000000a0000001800000020000000400000008000000100000002000000040000000c000000100000002000000040000000c000000180000001800000040000000c0000000c000000200000003000000060000000c0000002000000030000000600000010000000180000004000000080000001000000030000000300000006000000180000002000000040000000800000010000000200000003000000080000000c000000200000003000000080000000c000000180000003000000060000000c000000200000004000000080000000c0000001800000030000000600000010000000180000003000000060000000c000000180000003
def vez : va4 := (.branch 2790 (.branch 1395 (.branch 682 (.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (5264405,3,[21504,1049621,vgNd])) (.leaf (13644813,3,[13312,1049613,vgNd]))) (.branch 93 (.leaf (5952512,3,[21504,1082368,4329472,4886528])) (.branch 124 (.leaf (3768928,3,[608,1081376,2719808])) (.leaf (3146355,3,[608,1048627,2097218]))))) (.branch 248 (.branch 186 (.leaf (14070784,3,[13312,425984,1082368,4329472])) (.branch 217 (.leaf (12419936,4,[864,1081376,2981952,8651008])) (.leaf (6314006,3,[22,2119682,vgNd])))) (.branch 279 (.leaf (5243573,3,[672,1048629,4194436])) (.branch 310 (.leaf (14694414,3,[14,14336,2099202,vgNd])) (.leaf (10257184,3,[800,1081376,9208064])))))) (.branch 496 (.branch 403 (.branch 372 (.leaf (709653,4,[21504,33813,135172,688128])) (.leaf (7347207,4,[7168,1049607,2099202,vgNd]))) (.branch 434 (.leaf (5952533,4,[21504,688128,1082389,4329476])) (.branch 465 (.leaf (6314688,3,[704,2119744,4198528])) (.leaf (14070784,3,[13312,1082368,4624384]))))) (.branch 589 (.branch 527 (.leaf (6314006,3,[22,22528,2099202,vgNd])) (.branch 558 (.leaf (13644813,3,[13,13312,1049601,vgNd])) (.leaf (10486618,3,[26,832,2097218,8388890])))) (.branch 620 (.leaf (7363607,4,[23552,1049623,2099202,vgNd])) (.branch 651 (.leaf (13661213,3,[29696,1049629,vgNd])) (.leaf (439309,4,[13312,33805,135172,425984]))))))) (.branch 1023 (.branch 837 (.branch 744 (.branch 713 (.leaf (5264405,3,[21504,1049601,1049621,vgNd])) (.leaf (14070797,4,[13312,425984,1082381,4329476]))) (.branch 775 (.leaf (5952512,3,[21504,1082368,4886528])) (.branch 806 (.leaf (5952533,4,[21,21504,1082369,4329476,4886532])) (.leaf (709653,4,[21,21504,33793,135172,692228]))))) (.branch 930 (.branch 868 (.leaf (5952533,4,[21504,688128,1082369,1082389,4329476])) (.branch 899 (.leaf (709653,4,[21504,33793,33813,135172,688128])) (.leaf (3788384,4,[608,19456,1082400,2721856])))) (.branch 961 (.leaf (14711774,6,[30,960,2127938,4198532,8397064])) (.branch 992 (.leaf (5952512,3,[21504,688128,1082368,4329472])) (.leaf (14694414,3,[14,2111490,vgNd])))))) (.branch 1209 (.branch 1116 (.branch 1054 (.leaf (13662141,6,[928,29696,1049661,4198532,8397064])) (.branch 1085 (.leaf (15744015,4,[15360,1049615,2099202,vgNd])) (.leaf (623219,4,[608,32819,65602,622592])))) (.branch 1147 (.leaf (7340791,4,[736,1048631,2097218,4194436])) (.branch 1178 (.leaf (947072,3,[896,28672,135296,270592])) (.leaf (3768947,4,[608,622592,1081395,2162754]))))) (.branch 1302 (.branch 1240 (.leaf (9463584,3,[800,1049632,8414464])) (.branch 1271 (.leaf (6314006,3,[22,22528,2119682,vgNd])) (.leaf (12612508,4,[924,29568,4198532,8397064])))) (.branch 1333 (.leaf (12612480,3,[896,4198528,8417536])) (.branch 1364 (.leaf (3146355,3,[608,1048627,1049185,2097218])) (.leaf (5931680,3,[672,1081376,4882560])))))))) (.branch 2077 (.branch 1736 (.branch 1550 (.branch 1457 (.branch 1426 (.leaf (11535227,4,[864,1048635,1049441,2097218,8388872])) (.leaf (6314006,3,[22,2099202,2119682,vgNd]))) (.branch 1488 (.leaf (14612384,6,[928,29696,1082400,5148800,8659200])) (.branch 1519 (.leaf (14711744,4,[960,2127936,4198528,8419584])) (.leaf (5264405,3,[21504,1049621,1070081,vgNd]))))) (.branch 1643 (.branch 1581 (.leaf (14582717,6,[29,928,1081377,4325508,9339144])) (.branch 1612 (.leaf (14612384,6,[928,950272,1082400,4329600,8680704])) (.leaf (7363607,4,[23552,1049623,1072129,2099202,vgNd])))) (.branch 1674 (.leaf (3788384,4,[20064,623200,1082400,2164800])) (.branch 1705 (.leaf (7347207,4,[7168,1049607,1055745,2099202,vgNd])) (.leaf (12419963,6,[27,864,1081377,2162754,9273608])))))) (.branch 1891 (.branch 1798 (.branch 1767 (.leaf (3768947,4,[608,622592,1081395,1081953,2162754])) (.leaf (623219,4,[608,32819,33377,65602,622592]))) (.branch 1829 (.leaf (14582688,4,[928,1081376,5144704,8651008])) (.branch 1860 (.leaf (10282784,4,[26400,820000,1082400,8659200])) (.leaf (12612508,4,[28,896,4198532,8417544]))))) (.branch 1984 (.branch 1922 (.leaf (8094432,4,[736,1081376,2162752,4948096])) (.branch 1953 (.leaf (951229,6,[29,928,32801,131204,950536])) (.leaf (14711774,5,[990,31680,2099266,4198532,8397064])))) (.branch 2015 (.leaf (5952533,4,[21504,688128,1082389,1102849,4329476])) (.branch 2046 (.leaf (709653,4,[21504,33813,54273,135172,688128])) (.leaf (885627,6,[27,864,32801,65602,885000]))))))) (.branch 2418 (.branch 2232 (.branch 2139 (.branch 2108 (.leaf (12447584,5,[28512,885600,1082400,2164800,8659200])) (.leaf (10257184,4,[800,819200,8651008,9175808]))) (.branch 2170 (.leaf (947072,3,[896,135296,291072])) (.branch 2201 (.leaf (10257184,4,[819200,1081376,8651008,10256384])) (.leaf (14711744,4,[960,30720,6297792,12595584]))))) (.branch 2325 (.branch 2263 (.leaf (16745440,5,[992,1081376,2162752,5210240,8651008])) (.branch 2294 (.leaf (3165792,3,[608,1049632,2116672])) (.leaf (10486618,4,[26,2097218,8388872,10485786])))) (.branch 2356 (.leaf (6314688,3,[704,22528,2119744,4198528])) (.branch 2387 (.leaf (5931680,4,[688128,1081376,4325504,5931008])) (.leaf (8117271,5,[23,1082369,2186242,2852866,4329476])))))) (.branch 2604 (.branch 2511 (.branch 2449 (.leaf (743446,3,[22,22528,135172,743426])) (.branch 2480 (.leaf (13662141,6,[29,928,1049633,4198532,8418568])) (.leaf (20083,4,[19,608,1057,2114,19456])))) (.branch 2542 (.leaf (12583836,3,[896,4194436,8388892])) (.branch 2573 (.leaf (7364320,4,[23552,1049632,1050336,4199136,6297792])) (.leaf (31680,3,[960,6336,12672]))))) (.branch 2697 (.branch 2635 (.leaf (12612508,4,[896,28672,4198532,8397084])) (.branch 2666 (.leaf (12419963,5,[864,891,1081377,2162754,9273608])) (.leaf (885627,5,[864,891,32801,65602,885000])))) (.branch 2728 (.leaf (11562875,5,[864,1049633,1050491,2099266,8416520])) (.branch 2759 (.leaf (28539,5,[864,1057,1915,2114,27912])) (.leaf (10486618,4,[26,832,8388872,8389400]))))))))) (.branch 4185 (.branch 3472 (.branch 3131 (.branch 2945 (.branch 2852 (.branch 2821 (.leaf (26425,3,[800,1081,8456,25600])) (.leaf (32736,4,[992,1056,6336,12672]))) (.branch 2883 (.leaf (26425,3,[800,1057,1849,25864])) (.branch 2914 (.leaf (9463609,3,[800,1049633,1050425,8414472])) (.leaf (12612508,4,[924,28672,29568,4198532,8397064]))))) (.branch 3038 (.branch 2976 (.leaf (5931680,3,[672,1081376,4882560,5407392])) (.branch 3007 (.leaf (14711744,4,[960,31680,6297792,12595584])) (.leaf (5931701,4,[21,672,1081377,4882564,5407397])))) (.branch 3069 (.leaf (688821,4,[21,672,32801,164517,688260])) (.branch 3100 (.leaf (11535227,4,[864,1048635,2097218,8388891])) (.leaf (14582717,6,[928,950272,1081377,4325508,8651037])))))) (.branch 3286 (.branch 3193 (.branch 3162 (.leaf (28539,5,[864,891,1057,2114,27912])) (.leaf (14582688,4,[928,950272,4325504,5406880,9732384]))) (.branch 3224 (.leaf (7576583,5,[7,7168,1082369,4427780,6494214])) (.branch 3255 (.leaf (13662112,4,[29696,1050528,4198528,4199328,9446688])) (.leaf (8117271,5,[23,23552,1082369,4952068,6494214]))))) (.branch 3379 (.branch 3317 (.leaf (777239,5,[23,23552,33793,202758,757764])) (.branch 3348 (.leaf (5952512,4,[21504,688128,1082368,1623040])) (.leaf (5952512,4,[688128,1082368,4329472,5931008])))) (.branch 3410 (.leaf (5953184,4,[21504,1082400,1083040,4330144,4886656])) (.branch 3441 (.leaf (10257209,3,[800,1081377,1082169,9208072])) (.leaf (820025,3,[800,32801,33593,819464]))))))) (.branch 3813 (.branch 3627 (.branch 3534 (.branch 3503 (.leaf (9463584,3,[800,25600,1049632,8397056])) (.leaf (236551,5,[7,7168,33793,202758,233476]))) (.branch 3565 (.leaf (3768928,3,[608,1081376,2163296,2719808])) (.branch 3596 (.leaf (12419963,5,[864,1081377,1081403,2162754,9273608])) (.leaf (3165792,4,[608,19456,1049632,1066528]))))) (.branch 3720 (.branch 3658 (.leaf (6314006,4,[22,2099202,vgNd,6291478])) (.branch 3689 (.leaf (14582717,5,[928,957,1081377,4325508,9339144])) (.leaf (951229,5,[928,957,32801,131204,950536])))) (.branch 3751 (.leaf (14582688,4,[928,5144704,5406880,9732384])) (.branch 3782 (.leaf (6314006,4,[22528,2099202,vgNd,6313984])) (.leaf (12612508,4,[28,924,29568,4198532,8397064])))))) (.branch 3999 (.branch 3906 (.branch 3844 (.leaf (7347207,4,[7,7168,1049601,2099202,vgNd])) (.branch 3875 (.leaf (7576576,3,[7168,1082368,4329472,6526976])) (.leaf (7347207,3,[7168,1049607,vgNd,6297606])))) (.branch 3937 (.leaf (11562875,5,[864,1049633,1049659,2099266,8416520])) (.branch 3968 (.leaf (951200,3,[928,164000,295200,950400])) (.leaf (14612384,5,[928,29696,5148800,5412000,9741600]))))) (.branch 4092 (.branch 4030 (.leaf (12612480,3,[896,28672,4198528,8417536])) (.branch 4061 (.leaf (3788384,4,[608,1082400,2182208,2721856])) (.leaf (28539,5,[864,1057,1083,2114,27912])))) (.branch 4123 (.leaf (688821,4,[21,672,32801,131204,688128])) (.branch 4154 (.leaf (885627,5,[864,32801,65602,262427,885600])) (.leaf (12419963,5,[864,885600,1081377,2162754,8651035])))))))) (.branch 4867 (.branch 4526 (.branch 4340 (.branch 4247 (.branch 4216 (.leaf (5243573,3,[21,672,1048609,4194436])) (.leaf (3146355,3,[608,1048627,2097218,2097728]))) (.branch 4278 (.leaf (14711744,4,[960,30720,2099264,4198528,8419584])) (.branch 4309 (.leaf (28539,5,[864,1057,2114,8475,28512])) (.leaf (5952512,4,[21504,688128,4329472,4870144]))))) (.branch 4433 (.branch 4371 (.leaf (7576800,4,[224,7168,1082400,4329600,6527168])) (.branch 4402 (.leaf (10486618,4,[832,2097218,8388872,10486592])) (.leaf (5931680,3,[672,688128,1081376,4325504])))) (.branch 4464 (.leaf (10257184,3,[800,1081376,8651008,9208064])) (.branch 4495 (.leaf (951229,5,[928,32801,131204,262429,951200])) (.leaf (14582717,5,[928,951200,1081377,4325508,8651037])))))) (.branch 4681 (.branch 4588 (.branch 4557 (.leaf (5931701,4,[21,672,688128,1081377,4325508])) (.leaf (5264405,4,[21504,1049601,vgNd,5264384]))) (.branch 4619 (.leaf (744128,3,[704,88128,135296])) (.branch 4650 (.leaf (13662112,4,[29696,1050528,4199328,5248160,8397056])) (.leaf (10486618,3,[26,832,2097218,8388872]))))) (.branch 4774 (.branch 4712 (.leaf (11535227,4,[864,1048635,2097218,8388872,10486592])) (.branch 4743 (.leaf (5264405,4,[21,21504,vgNd,4214804])) (.leaf (11562875,6,[27,864,1049633,2099266,8416520])))) (.branch 4805 (.leaf (777952,4,[736,33824,89152,135296])) (.branch 4836 (.leaf (7576583,4,[7,7168,1082369,4329476,6526982])) (.leaf (8117984,5,[736,1082400,2186304,2874432,4329600]))))))) (.branch 5208 (.branch 5022 (.branch 4929 (.branch 4898 (.leaf (236551,4,[7,7168,33793,135172,235526])) (.leaf (980896,4,[928,29696,169120,304416,954496]))) (.branch 4960 (.leaf (7364320,4,[23552,1050336,2099264,4199136,5248160])) (.branch 4991 (.leaf (5265077,4,[672,21504,1050293,1070133,4198532])) (.leaf (12595596,3,[396,12672,4198532]))))) (.branch 5115 (.branch 5053 (.leaf (12583836,4,[28,896,8388872,8389400])) (.branch 5084 (.leaf (13662112,4,[29696,1049632,1050528,4199328,12595584])) (.leaf (8117984,5,[736,1082400,2186304,4329600,4952800])))) (.branch 5146 (.leaf (3165811,6,[608,19456,19475,1049633,2099266])) (.branch 5177 (.leaf (14711744,5,[960,30720,2099264,6297792,8397056])) (.leaf (10513242,5,[26,26624,27456,2099266,8397064])))))) (.branch 5394 (.branch 5301 (.branch 5239 (.leaf (10486618,3,[832,2097218,8388874])) (.branch 5270 (.leaf (13662141,5,[928,29696,1050557,4198532,9446697])) (.leaf (10257209,5,[25,825,819200,1081377,8651016])))) (.branch 5332 (.leaf (8117984,5,[736,1082400,2186304,4329600,7068864])) (.branch 5363 (.leaf (9463584,3,[800,1049632,1074976,8414464])) (.leaf (744128,3,[704,22528,135296,743488]))))) (.branch 5487 (.branch 5425 (.leaf (777952,4,[736,23552,33824,135296,777280])) (.branch 5456 (.leaf (3165792,3,[608,1049632,2099808,2116672])) (.leaf (5264405,3,[21,21504,1049621,vgNd])))) (.branch 5518 (.leaf (7364343,5,[24288,1049655,2099266,4198532,4199140])) (.branch 5549 (.leaf (8117984,5,[736,23552,1082400,4330208,7051456])) (.leaf (12583836,4,[28,896,4194436,4194964]))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK91 : vav 33554431 38374 vez = true := by decide +kernel
abbrev vgP91 : List (Nat × Nat) := [(24895223,9),(32538623,9),(24353799,7),(28340091,7),(29197179,7),(31359933,7),(29389696,4)]
abbrev vji := vck 33554431 38374 10 [31,992,31744,1015808,1082401,2164802,4329604,8659208] vgP91
abbrev vg7 := vca 33554431 0xffffffffffffffffffffffffffffffffffff vfo 10 vji
abbrev vg8 := va0 (vbp vez vf4) 33554431 38374 0xffffffffffffffffffffffffffffffffffff vfo 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck91_0 : ((vg7.drop 0).take 10).all vg8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck91_1 : ((vg7.drop 10).take 10).all vg8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck91_2 : ((vg7.drop 20).take 25).all vg8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck91_3 : (vg7.drop 45).all vg8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved91 : vji.all (va0 (vbp vez vf4) 33554431 38374 0xffffffffffffffffffffffffffffffffffff vfo 10) = true := ve2 (vbp vez vf4) 33554431 38374 33516057 0xffffffffffffffffffffffffffffffffffff vfo 7 vji (by decide +kernel) (vr (xs:=vg7) (p:=vg8) (d:=0) vgCheck91_0 (vr (xs:=vg7) (p:=vg8) (d:=10) vgCheck91_1 (vr (xs:=vg7) (p:=vg8) (d:=20) vgCheck91_2 vgCheck91_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU91 : V 33554431 38374 [31,992,31744,1015808,1082401,2164802,4329604,8659208] 10 := vh (Q:=38374) (M:=33554431) (A:=[31,992,31744,1015808,1082401,2164802,4329604,8659208]) (K:=10) (target:=38374) (ngoal:=33516057) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=vfo) (binit:=2649517602913) (lanes:=[(24895223,9),(32538623,9),(24353799,7),(28340091,7),(29197179,7),(31359933,7),(29389696,4)]) (v2 vf4 vgTreeOK91) (by decide +kernel) (bc (vc 0xd61041451861c72192482892ca30b35538c3cd40e44f4974d0 vgU80 rfl) (bc (vc 276198851370124505 vgU82 rfl) (bc (vc 0xd61171591901d12122552842c5306 vgU84 rfl) (bc (vc 0x960c31041451861d82072482892ca31534b38c3d9 vjq rfl) (bc (vc 0x990c31041451861d12072482932d43153563983c9 vjq rfl) (bc (vc 0x520820c31041451991c62072482932d43153573983c9 vjq rfl) (bc (vc 0x1805908a0cd10e14f1971c1202 vgU16 rfl) vb))))))) vgSolved91
lemma vgU93 : V 16383 5958 [15,240,546,3840,4369,9284] 8 := va (Q:=5958) (M:=16383) (A:=[15,240,546,3840,4369,9284]) (K:=8) (target:=5958) (ngoal:=10425) (m60:=562949953421311) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vht : va4 := (.branch 155 (.branch 62 (.branch 31 (.leaf (3549,4,[208,273,1092,3328])) (.leaf (4912,3,[48,272,768]))) (.branch 93 (.leaf (4147,3,[3,17,48])) (.branch 124 (.leaf (5728,3,[96,1088,1536])) (.leaf (5638,3,[6,1028,1536]))))) (.branch 248 (.branch 186 (.leaf (4915,4,[3,48,273,768])) (.branch 217 (.leaf (5734,4,[6,96,1092,1536])) (.leaf (7099,5,[2,176,273,2816,4642])))) (.branch 279 (.leaf (7918,5,[2,224,1092,3584,4642])) (.branch 310 (.leaf (4147,3,[17,19,48])) (.leaf (5638,3,[1028,1030,1536]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK95 : vav 16383 4421 vht = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU95 : V 16383 4421 [15,240,273,1092,3840,4642] 8 := vh (Q:=4421) (M:=16383) (A:=[15,240,273,1092,3840,4642]) (K:=8) (target:=4421) (ngoal:=11962) (m60:=35184372088831) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vht) vgTreeOK95) (by decide +kernel) (vb) (by decide +kernel)
def vhu : va4 := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (98931,3,[19,608,32801,65602])) (.branch 62 (.leaf (328538,3,[26,832,65602,262408])) (.leaf (361339,4,[27,864,32801,65602,262408])))) (.branch 124 (.leaf (456608,6,[928,29696,33824,135296,270592])) (.branch 155 (.leaf (98931,3,[608,32801,65619])) (.leaf (328538,3,[832,65626,262408]))))) (.branch 279 (.branch 217 (.leaf (455709,6,[29,29696,33793,135172,270344])) (.branch 248 (.leaf (361339,4,[864,32801,65627,262408])) (.leaf (321312,3,[800,25600,33824,270592])))) (.branch 310 (.leaf (320537,3,[25,25600,33793,270344])) (.branch 341 (.leaf (321337,4,[25,800,25600,33825,270600])) (.leaf (118368,3,[608,19456,33824,67648])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (253664,6,[736,33824,89152,135296])) (.branch 434 (.leaf (118387,4,[19,608,19456,33825,67650])) (.leaf (230135,4,[23,736,32801,65602,131204])))) (.branch 496 (.leaf (253664,6,[736,23552,33824,89152,135296])) (.branch 527 (.leaf (230135,4,[736,32801,65623,131204])) (.leaf (388960,4,[864,27648,33824,67648,270592]))))) (.branch 651 (.branch 589 (.leaf (253664,6,[736,23552,33824,67648,135296])) (.branch 620 (.leaf (459742,4,[960,65630,131204,262408])) (.leaf (459742,4,[30,960,65602,131204,262408])))) (.branch 682 (.leaf (506895,6,[15,15360,33793,135172,270344])) (.branch 713 (.leaf (523295,6,[31,31744,33793,135172,270344])) (.leaf (320537,3,[25,33793,287752])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK97 : vav vgNa 132589 vhu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU97 : V vgNa 132589 vgA3 9 := vh (Q:=132589) (M:=vgNa) (A:=vgA3) (K:=9) (target:=132589) (ngoal:=915986) (m60:=0x7ffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vhu) vgTreeOK97) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU99 : V 255 84 [7,18,36,56,73] 6 := va (Q:=84) (M:=255) (A:=[7,18,36,56,73]) (K:=6) (target:=84) (ngoal:=171) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vit : V 511 206 [7,18,56,73,164] 5 := va (Q:=206) (M:=511) (A:=[7,18,56,73,164]) (K:=5) (target:=206) (ngoal:=305) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma viu : V 127 54 [3,12,21,42] 4 := va (Q:=54) (M:=127) (A:=[3,12,21,42]) (K:=4) (target:=54) (ngoal:=73) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vgKey107 : Nat → List W → Nat := vcc 0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x6e800000b0b00000e0e00001dc0000068680000bb0000020aa000040cc000083b8000107700001320000024240001d8580003dd000000a0a00000cc00001cc80000390900002a0a0000eec00001e868000066600000ccc000003b8000007700000066000000cc0000541400009980000033000000a0a0000e664000083b80001077000001dc000003b8000019800000505000073200000e424000003300000066 0x880000010100000202000004400000080800001100000000a0000008c00000038000000700000220000004040000005800000d000000202000004400000048000000090000000a000002c00000006800000600000000c000000880000022000000220000000c000000140000018000000300000000a000000240000003800000440000001c000001100000018000000050000012000000024000000300000044 0x6a000000b0200000e0400001d00000068000000b00000000a8000000c0000001100000044000012000000240000008808000111000000a0000000c000000480000009000000220200002c8000006820000044400000444000002380000074000000600000008800001010000011000000220000008080000024000000110000007000000044000002200000088000001010000120000002400000001100000060 0x380000007000000000000000000000d8080001d100000000000000000000144000002808000000000000444000008808000060000000c000000000000000000000000000000000000000000000000000000000000000000002400000003b8000007700000110000003800000000000000000000222000004404000000000000000 0x8088000101100000000000000000001404000028800000000000000000000000000000000000000000000a20000014040000000000000000000000000000000000000000000000000000000000000000000000000000000000444400008088000101100000000000000000000000000000000000000000000000000000000000000 0 0x180000003000000060000000c000000180000003000000060000000c000000280000005000000060000000c000000200000004000000060000000c0000002000000040000000600000014000000280000004000000080000000c000000180000003000000060000000c000000180000003000000060000001400000030000000600000008000000100000001800000030000000800000010000000180000003
def vgTree107 : va4 := (.branch 651 (.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (102,3,[68,96])) (.leaf (102,3,[6,34]))) (.branch 93 (.leaf (14601,4,[9,2304,4353])) (.branch 124 (.leaf (14736,4,[144,2304,4368])) (.leaf (1285,3,[5,257]))))) (.branch 217 (.branch 186 (.leaf (816,3,[48,272])) (.leaf (238,4,[68,136,224]))) (.branch 248 (.leaf (238,4,[14,34,136])) (.branch 279 (.leaf (4215,6,[68,112,119,4113])) (.leaf (4215,6,[7,34,119,4113])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (14745,5,[9,144,2304,4369])) (.leaf (1285,3,[5,1028]))) (.branch 403 (.leaf (816,3,[48,544])) (.branch 434 (.leaf (4912,3,[48,544])) (.leaf (5381,3,[5,1028]))))) (.branch 558 (.branch 496 (.leaf (102,3,[6,68])) (.branch 527 (.leaf (102,3,[34,96])) (.leaf (238,3,[68,232])))) (.branch 589 (.leaf (238,3,[34,142])) (.branch 620 (.leaf (1638,4,[6,546,1536])) (.leaf (1638,4,[96,1092,1536]))))))) (.branch 961 (.branch 806 (.branch 713 (.branch 682 (.leaf (15629,5,[13,3332,4353,10248])) (.leaf (15280,5,[176,2848,4368,10368]))) (.branch 744 (.leaf (5381,3,[5,4353])) (.branch 775 (.leaf (14601,4,[9,2304,10248])) (.leaf (14736,4,[144,2304,10368]))))) (.branch 868 (.branch 837 (.leaf (816,3,[272,768])) (.leaf (1285,3,[257,1280]))) (.branch 899 (.leaf (15824,4,[208,4368,7440,10368])) (.branch 930 (.leaf (15115,4,[11,4353,6913,10248])) (.leaf (2313,3,[257,2304])))))) (.branch 1116 (.branch 1023 (.branch 992 (.leaf (2448,3,[272,2304])) (.leaf (4215,5,[7,68,112,4113]))) (.branch 1054 (.leaf (4215,5,[7,34,112,4113])) (.branch 1085 (.leaf (4147,3,[35,48])) (.leaf (4181,3,[5,84]))))) (.branch 1209 (.branch 1147 (.leaf (2992,3,[272,2816])) (.branch 1178 (.leaf (3341,3,[257,3328])) (.leaf (1904,3,[272,1856])))) (.branch 1240 (.leaf (1799,3,[257,1794])) (.branch 1271 (.leaf (2827,3,[257,2818])) (.leaf (3536,3,[272,3392]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK107 : vav 32767 12716 vgTree107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU107 : V 32767 12716 [15,240,546,1092,3840,4369,10376] 9 := vh (Q:=12716) (M:=32767) (A:=[15,240,546,1092,3840,4369,10376]) (K:=9) (target:=12716) (ngoal:=20051) (m60:=72057594037927935) (guard:=545392672) (binit:=613562594) (lanes:=[(20599,7),(31664,6),(32013,6),(30985,5),(31120,5)]) (v2 vgKey107 vgTreeOK107) (by decide +kernel) (bc (vc 57720242743828943 vgU99 rfl) (bc (vc 0xa04c08e0cf10114218d1c3204 vit rfl) (bc (vc 0x4f0820c310b14c18d1ce204 vit rfl) (bc (vc 87660609758022656399 viu rfl) (bc (vc 0xd0480890cc10114e18f viu rfl) vb))))) (by decide +kernel)
def vgt : va4 := (.branch 155 (.branch 62 (.branch 31 (.leaf (3003,4,[11,273,546,2816])) (.leaf (5381,3,[5,257,1280]))) (.branch 93 (.leaf (4181,3,[5,17,80])) (.branch 124 (.leaf (5638,3,[6,514,1536])) (.leaf (5728,3,[96,544,1536]))))) (.branch 248 (.branch 186 (.leaf (5461,4,[5,80,273,1280])) (.branch 217 (.leaf (5734,4,[6,96,546,1536])) (.leaf (7645,5,[13,64,273,3328,5188])))) (.branch 279 (.leaf (7918,5,[14,64,546,3584,5188])) (.branch 310 (.leaf (4181,3,[5,17,81])) (.leaf (5728,3,[544,608,1536]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK109 : vav 16383 4402 vgt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU109 : V 16383 4402 [15,240,273,546,3840,5188] 8 := vh (Q:=4402) (M:=16383) (A:=[15,240,273,546,3840,5188]) (K:=8) (target:=4402) (ngoal:=11981) (m60:=35184372088831) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vgt) vgTreeOK109) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU111 : V 1023 595 [7,56,73,146,448] 7 := va (Q:=595) (M:=1023) (A:=[7,56,73,146,448]) (K:=7) (target:=595) (ngoal:=428) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma viv : V 27917395610 41496 [26,1664,106496,2147491970,vgq] 6 := vc 0x470d31191cb20e2571dd2e03d541b5e2763 vgU1 rfl
set_option maxRecDepth 10000 in
lemma viw : V 30064887580 33560 [28,1792,114688,vhf,vgq] 6 := vc 0x870d311925529b2e138b3d741d5e2763 vgU1 rfl
set_option maxRecDepth 10000 in
lemma vhv : V 1300 272 [20,260,1280] 3 := vc 2266075803 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vix : V 73746 8208 [18,8194,73728] 3 := vc 4883799401499 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vgU118 : V 32212379550 41752 [30,1920,122880,2147491970,vhf,vgq] 8 := va (Q:=41752) (M:=32212379550) (A:=[30,1920,122880,2147491970,vhf,vgq]) (K:=8) (target:=41752) (ngoal:=32212337798) (m60:=1152921504606846975) (guard:=8521760) (binit:=8788260) (lanes:=[(1300,4),(73746,4),(27917395610,7),(30064887580,7)]) (by decide +kernel) (bc (vk rfl vhv) (bc (vk rfl vix) (bc (vk rfl viv) (bc (vk rfl viw) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhw : V 24960 8448 [384,8320,16640] 3 := vc 0x160530940d51171581901c120224f2912d231c34324419b29d2de20e21925a1cd vjw rfl
set_option maxRecDepth 10000 in
lemma vgU120 : V 50466061248 veq [3008,vh6,vd8,vf9,vd9,vfl] 8 := va (Q:=veq) (M:=50466061248) (A:=[3008,vh6,vd8,vf9,vd9,vfl]) (K:=8) (target:=veq) (ngoal:=49392277696) (m60:=1125899906842623) (guard:=133152) (binit:=149796) (lanes:=[(vc3,4),(vf8,4),(24960,4)]) (by decide +kernel) (bc (vk rfl vj9) (bc (vk rfl vj8) (bc (vk rfl vhw) vb))) (by decide +kernel)
def vgKey122 : Nat → List W → Nat := vd5 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x30001c71c028069a680030070071c030000071c028069a680000000071c000069a00000004920000000000514000001a01a0000012012028069a01a02006186180200618600028069a680000000071c0000000514030001c71c028069a000030001c71c030070071c028001a69a028069a680028069a680 0x1c0000000680000000001c0000000700000001a000000000001c000001a0000000012000000000001400000020020000002002000000001a00000000180000000600000001a000000000010400000001040000000700000001a000000000001c000000001c000000001a000001a0000000000680 0x700000001a0000000700700000000071c0000680000000000010400000820000000082000000000010400000080080000012000000001a00000000006000000018000008008268000000002080000000500000000071c008008200000000007000000000700000001a0000000680000000001a000 0x10000410400006806800100100104010000010400800820800000000208000020800000000000000000000000000001a0000000000000008008200200000180000000600600008068268000000007000000000000000001c0000080682000010001c1040000700700008000268200800826800000680000 0x10001c10400800820800100100704020000020800800826800000000000000000000000000000000000000000000000000000000000000080682002000060060002002082000200208200000000000000000000000100004104020020800002000082080100100104020000820802002082000080082080 0x20000820802002082000200200208000000000002002082000000000000000000000000000000000000000000000000000000000000000200208008020020820800000000000000000000000000000000000000000200008208000000000000000000000200200208000000000000000000000200208200 0x600000000060000000005000000000500000000060000000004000000000400000000030000000003000000000400000000030000000005000000000500000000040000000005000000000400000000030000000007000000000400000000060000000006000000000600000000060000000006
def vgTree122 : va4 := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (10744342144,6,[1664,106496,6815744,2148016256,vdf])) (.branch 80 (.leaf (10744342144,6,[106496,6815744,2148017792,vdf])) (.leaf (10737526426,6,[26,106496,2147493506,vgq])))) (.branch 160 (.leaf (12892243740,6,[28,1792,7341824,4296016132,8592032264])) (.branch 200 (.leaf (12885018396,6,[28,1792,4295082244,vgq])) (.leaf (10744340480,4,[106496,vdk,2154307584,vgN5]))))) (.branch 360 (.branch 280 (.leaf (12885018396,7,[1792,1820,114688,vhf,vgq])) (.branch 320 (.leaf (1300,3,[260,1280])) (.leaf (1820,4,[260,520,1792])))) (.branch 400 (.leaf (10744342144,5,[106496,2148017792,2154309248,vdf])) (.branch 440 (.leaf (8596325888,4,[1536,98304,6292992,vdf])) (.leaf (8596325912,5,[24,1536,98304,6292992,8592065032])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (10744340506,5,[26,106496,vhe,2154307586,8592064520])) (.branch 560 (.leaf (73746,3,[8194,73728])) (.leaf (106522,4,[8194,32776,106496])))) (.branch 640 (.leaf (1300,3,[20,260])) (.branch 680 (.leaf (4792320,3,[73728,532480])) (.leaf (6922240,4,[106496,532480,2129920]))))) (.branch 840 (.branch 760 (.leaf (1820,4,[28,260,520])) (.branch 800 (.leaf (10744342144,6,[106496,6815744,2148016256,2148017792,vdf])) (.leaf (12884903708,5,[1792,1820,4294967556,8589935112])))) (.branch 880 (.leaf (12892243740,5,[28,7341824,4296016132,4296017668,8592032264])) (.branch 920 (.leaf (10744342144,6,[1664,106496,6817408,2148016256,vdf])) (.leaf (12885018396,6,[28,1792,vhf,4295082244,vgq])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK122 : vav 32220243870 7381784 vgTree122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU122 : V 32220243870 7381784 [30,1920,122880,7864320,2148016258,4296032516,8592065032] 10 := vh (Q:=7381784) (M:=32220243870) (A:=[30,1920,122880,7864320,2148016258,4296032516,8592065032]) (K:=10) (target:=7381784) (ngoal:=32212862086) (m60:=0x7ffffffffffffffffffffffff) (guard:=545392672) (binit:=562444515) (lanes:=[(27917395610,7),(30064887580,7),(23628088726,7),(32212379550,9),(23628178838,9)]) (v2 vgKey122 vgTreeOK122) (by decide +kernel) (bc (vk rfl viv) (bc (vk rfl viw) (bc (vc 0x6108f1151e020e2943c54422a25575e31e4 vkc rfl) (bc (vk rfl vgU118) (bc (vc 0x6008810e18b0a125518f2c331111f3d74634e2064 vgU120 rfl) vb))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma viy : V 22548579669 1073742097 [21,1344,vhg,4294967556] 5 := va (Q:=1073742097) (M:=22548579669) (A:=[21,1344,vhg,4294967556]) (K:=5) (target:=1073742097) (ngoal:=21474837572) (m60:=vgNa) (guard:=2080) (binit:=2145) (lanes:=[(vfk,4),(1300,4)]) (by decide +kernel) (bc (vk rfl vgU6) (bc (vk rfl vhv) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU125 : V 24702185495 1079255057 [23,94208,6029312,vf6,vhe,vf7] 8 := va (Q:=1079255057) (M:=24702185495) (A:=[23,94208,6029312,vf6,vhe,vf7]) (K:=8) (target:=1079255057) (ngoal:=23622930438) (m60:=vih) (guard:=2080) (binit:=2212) (lanes:=[(73746,4),(20406153216,6)]) (by decide +kernel) (bc (vk rfl vix) (bc (vc 0x1309411718d20e2917e1 viy rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma viz : V 31625054045 1224737561 [29,1856,vdl,1090519105,4362076420,8724152840] 8 := va (Q:=1224737561) (M:=31625054045) (A:=[29,1856,vdl,1090519105,4362076420,8724152840]) (K:=8) (target:=1224737561) (ngoal:=30400316484) (m60:=vjf) (guard:=133152) (binit:=141604) (lanes:=[(vej,4),(1300,4),(352322901,6)]) (by decide +kernel) (bc (vk rfl vgU0) (bc (vk rfl vhv) (bc (vc 26296850211 viy rfl) vb))) (by decide +kernel)
def vc2 : Nat → List W → Nat := vd5 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x71c01c000c71c01c058659601601c71c700005c75d700006cb6db000000f3cf000000f7df00005c75d7000000e38e00e000e79e01e06cb01b00007cf00001f03cf00000f064901900006400190190649019019068a01a01a068a69a0000003003000000079e01e000e79e01e000e79e01e000078001e000001e01e06cb01b00006cb6db0000000186000074d74001d034d34000d000e01e01e000e79e01e000e38e00e0007017017000058001600034d3000000d34d00d000d75d01d06cb01b01b000659601600071c700006cb01b01b064901900004c001301304c3013013034d00000d074d00001d04c00130130006596016000001b01b000b01b01b000f01f01f02490090000649019000000e38000006cb6db0000003013013000b01b000000f7df000000f3cf00000030130000003003000000b01b000000b00b0000000580016000e38e000000b00b000000b01b00002490090000649019000024900900006cb6db0000649019000064901900000005960160006596016074001d01d074d01d01d000a01a00006cb01b00000075d700000071c700000071c700002cb00b000000000001e02cb00b00006cb01b00006cb01b00004c001301304c3013013000659600000000120120649019000000f3cf000000f7df00000c300300002490090000649019000000701701705c05d7000000659601606cb01b00006cb01b00000075d700000071c700000075d7000064901900000c000300004c34d30000000596016000659601604c04d300001c71c70000000596016000659601606cb6db00001c01c7000064901900006cb01b01b0249009000064901900000071c7000000f00f000000f01f000000f00f000000f01f00000075d700000030030000586596016034d00d00d074d01d01d034d00d000074d01d000074d01d01d034d34d000074d75d00006490190190649019000064965900006490190190249009009034d34d000074d75d000034d00d000074d01d000064965900006cb01b000024900900006cb01b000024924900006490190190006596016034034000d074074001d034d34000d074d74001d0249009000034d34d000074d75d00006496590000649019000034d00d000074d01d00006cb01b00006cb01b00006490190000249009000064901900001c0187000024024900000000030030580592016024000900900000c30000000492000000079a01e0000012012000059e01e0000003003000079e01c 0x1c000000001c000000000001600000070000000017000000001b000000000f000000001f00000005c0000000000e000000001e000000001b00000000000040000000004000000100000000010000000001000000000001a000001a0000000003000000001e000000001e000000001e00000000800020000004004000001b000000001b000000000600000000000040000000004000001e000000001e000000000e000000000001700000800020000013000000000d000000001d000000001b00000000160000000007000000001b00000410010000000000013000000001300000000040000000004000001300000000000160000001001000001b000000001f000000000900000000190000000380000000001b0000000013000000001b00000007c000000003c000000000130000000003000000101b000000100b0000000080002000000e000000000b000000001b00000000090000000019000000000900000410410000000019000004101900000000820020000580000000001d000000001d0000000010000000001b00000005c000000001c00000000007000000000b0000000000002000000b000000001b000000001b00000000130000000013000000001600000000000120000019000000000f000000001f000000000300000000090000000019000000001700000000170000000016000000001b000000001b000000001700000000070000000017000000001900000000030000000013000000001600000000160000000013000000000700000000000160000000016000001b00000000070000000019000000001b000000000900000000190000000007000000000f000000001f000000000f000000001f000000001700000000030000000000016004100100d004100101d000000d000000001d000000001d000000034000000007400000000019000000001900000000190000000019000000000900000410410000041041000004100d000004101d0000000019000000001b0000000009000000001b000000000900000000190000000000016004004000d004004001d004104000d004104001d0000009000000034000000007400000000019000000001900000410010000041001000000001b000000001b0000000019000000000900000000190000000007000000000900000000010010000000016000000900000000030000000012000000001a0000000002002000000801e0000002002000001e000 0x104004000071c000000001600000001c000000005c0000008208200000013c100000017c10000041041000000038000000007800000041001000004100001f004100000f004100100000400010190041001019000001a000000068000000020020000000082002000208200200007800000000100004000000801e004100100000416c1000000008200000007400000000340000000400400400007800000000380000000001700000001000040001041000000104d001000105d001004100101b000059600000001c00000009019019020800800000000130000000013000004100000d004100001d0040001013000208200200000020020001001001000100100102080000000208008000000208000000416c100000010010010001001000000105f000000104f000000100100000010010000002002000000200200000001000040000380000000100100000010110000041001000004100100000410010000082082000004101900002080080000000082016000208200200400010010041001001000001a00000410010000001057000000104700000001c00000041001000000000000a0041001000004100100000410010000040001001004100100100005800000000002002004100100000003c000000007c0000004100100000410090000041019000000100100100405c100000005800000041001000004100100000005c000000001c000000015c10000041001000004000100000414c10000000082002000058000000404c100000411c10000000002000000000200000416db00000401c10000041019000004101b01b0041009000004101900000011c1000000100100000010010000001001000000100100000005c000000010010000000016000010400d004010401d004004100100000410010000041001001004104d000004105d00000410190010208008000004164100000410010010041009001010410d000010411d000010400d000010401d0000041059000004100100000410010000041001000004104900000410010190000580000010010000401001000040104100004010410000402080080000041041000004104100000410410000041001000010400d000010401d00000410010000082002000004101900000410090000041001000000018000000400410000000003000000001200000400010010000082000000008200000000820020000012000000001e00000000030000000082000 0x20801c000410400401041040040041041000004104100002086c8000000618600000061860000082082000000208200200020820020082002000008200000200820000020208008000020000800802080080080208008008020820800000000000000000104004000278200200041040040000780008000001c01c008200200000820820000000000000004104001d004104000d000800801e000208200200020820020001001001000058000000024c200000041040040004104004008200200200020820020002082000004100101b0208019000004000100100410010010208000008020800000800800020020002582002000000901b0002002002000200200202080080000608000000000410000000820820000002002013000201b0000002082000000208200000020130000002003000000a00a000000a00a00000005800020002082000000100b000000101b00002400000000640000000004100900002086c80000441011000020801900000001040040002082016010001d004010401d004000201a0000082002000000208200000020820000001041000020800a000000000000e0082002000020800a00000820020000080002002008200200200041040000000000000020001900000010410000001041000000000000002080080000208008000000200200600800820000002082016008200200002820020000001057000000104700000020820000208008000000000000000820820000000082016000208200200800820000082082000000008200200005800000082082000008008200002080080000082002002020800800002080080000002082000000200f000000201f0000002002000000200200000010410000000000000000058000002080080080208008008020800800002080080000104004004010410d000010411d000020800801902490090000208208000020800801902080080090208348000020874800002080080000208008000020864800000820020000240000000008200200002082480000208008008000208200202003400080200740008020834000802087400080240000000010410d000010411d0000208648000020800800002080080000208008000008200200000c3003000020800800002080080000208008000004000100002400000000000000000000058000002400000000000000000000000000000001000040000000000000008200200000000000000104004 0x71c000000820801c058209600201c208200005c208200002496c9000000a28a000000a28a0000104117000000410e004000411e00406c301300002080000080208000008064000000006400000000640000000060801801806086180000000000000000020801e0004104004000820801e0000000000000001e00004c30130000208208000000000000002082000080208200008000c01c01c000411e004000410e0040002002002000000000000030c3000000820800d000820801d02080080080002082016000618600000820020020640000000008000200200820020020340000000074000000000000000000004104004000001b000000900901b0005005005024000000006400000000000000000020820800000030030030003003000000619f000000618f00000030030000000000000000a01b000000a00b000000000000000061860000002002000000200200002480080000648008000024000000002086db0000640000000064000000000005800000004104004020000801d020800801d0000000000028a00a00000061970000006187000000208200002c2002000000000000002c000000006c2002000044101100000800020130082002013000618600000000000000208008000000208200000020820000000000000024100900006410190000002002017000000000000020960020208008000028a00a0000002082000000208200000000000000641001000000000000000000000000000104004000208201600000000000000000000000010400400020820020208208000000000000006410010000208008008024000900006400190000000000000000a00a000000a00a000000a00a000000a00a00000030c3000000000000001041040040340000000074000000003440040000744004000020800801d02082080000208208000064000000006400000000640000000064000000002400000000340000000074000000003400000000740000000064000000002080080000000000000020800800002400000000640000000000410400403400000000740000000034000000007400000000000000000020820800002082080000640000000064001900003400000000740000000024900900002080080000640000000024000000006400000000080082000000000000000000000000080082002000000000000000000000000000000000020801e000000000000001040040000000000000020801c 0x58258200201c618700005c619700006c00000000000000000000000000005c0000000000a28a00e000a28a01e000000000007c000000003c00000000000000000000000000000000000000680000000068000000000000000000000782002000820801e000c71c01c0000000000000000000006c000000006c10410000000000000074000000003400000000000000000000820801e000820800e000501700500000000000000000000000834800d000874801d06c2002002000410400400000000000208008008000000000000000000000000000000000000000000000000000000000000000658001600000000000000000000000800801f00000000000000000000000000000006c208200000000000000008008000000820800000082080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c0000000000000000000000000000000580016000658001607400000000740000000000000000006c1001000000000000000000000000000000000000000000000000000000000000000000000000006c000000000000000000000000000000000000000000000000000000000000a28a000000a28a00000000000000000000000000000000000000000000000000000000410400406c3003000000000000000000000000000000000000000000000000000000000000000000000000000005800000004104004000000000000000000000000580000000410400406c00000000000000000000000000006c000000000000000000000000000000000000000000000000000000000000000000000000000000004104000000000000005820820020000000000000000000000000000000000000000074000000003400000000740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c0000000000000000006c001b0000000000000000000000000065800160000000000000000000000000000000000000000000000000003400000000740000000000000000000000000000000000000000000000006c000000006c0000000000000000000000000000000000000000000000000000000000000000000058010000400000000000000000000000000000000007800000000000000000058000000000000000000780000 0x400000000040000000005000000000600000000060000000007000000000600000000060000000006000000000500000000050000000005000000000500000000050000000004000000000400000000040000000006000000000600000000030000000005000000000500000000060000000003000000000500000000060000000007000000000300000000050000000005000000000500000000060000000006000000000600000000030000000005000000000500000000050000000007000000000600000000060000000006000000000400000000050000000005000000000400000000040000000004000000000500000000050000000005000000000700000000040000000004000000000300000000070000000005000000000500000000060000000006000000000400000000030000000004000000000400000000030000000005000000000400000000040000000004000000000400000000040000000007000000000400000000040000000005000000000500000000050000000005000000000300000000060000000005000000000500000000050000000005000000000300000000060000000005000000000600000000050000000005000000000500000000030000000004000000000600000000060000000003000000000400000000040000000005000000000400000000050000000006000000000500000000050000000005000000000400000000040000000003000000000400000000050000000005000000000400000000040000000005000000000500000000070000000004000000000400000000070000000004000000000400000000040000000004000000000400000000050000000005000000000700000000030000000006000000000400000000040000000004000000000400000000050000000005000000000500000000040000000005000000000400000000040000000004000000000400000000040000000004000000000400000000040000000006000000000400000000070000000004000000000400000000060000000004000000000400000000040000000004000000000400000000050000000005000000000400000000050000000004000000000400000000070000000007000000000400000000040000000004000000000500000000040000000003000000000600000000040000000003000000000300000000060000000003000000000600000000030000000006
def vcd : va4 := (.branch 3600 (.branch 1800 (.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (7987228,6,[122880,532480,vgNe,2129948,7864320])) (.leaf (12291,3,[8194,12288]))) (.branch 120 (.leaf (5890078,6,[32798,122880,532482,vgNe,5767168])) (.branch 160 (.leaf (73746,3,[8194,73728])) (.leaf (7970846,6,[106496,532482,1048580,2129950,7864320]))))) (.branch 320 (.branch 240 (.leaf (4792320,3,[73728,532480])) (.branch 280 (.leaf (798720,3,[12288,532480])) (.leaf (9663713289,4,[36864,vep,vbx])))) (.branch 360 (.leaf (23628161046,6,[22,73728,5767168,vhe,23623368708])) (.branch 400 (.leaf (12291,3,[4097,12288])) (.leaf (vgn,4,[36864,vgNb,vbx])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (7517794304,5,[28672,1572864,vfa,vdk])) (.leaf (vdm,4,[102400,vgN6,vgN7,vby]))) (.branch 560 (.leaf (vec,4,[36864,1090555904,vgN7,vbx])) (.branch 600 (.leaf (vdm,4,[102400,1090621440,vgN7,vby])) (.leaf (vff,7,[110592,ver,3271569408,vgN7,ved]))))) (.branch 760 (.branch 680 (.leaf (vff,7,[110592,vgN6,ver,vec,ved])) (.branch 720 (.leaf (31356735488,4,[vgN6,4362194944,vgN7,vdl])) (.leaf (14176800768,4,[vgN6,4362129408,vgN7,vgNf])))) (.branch 800 (.leaf (vdm,5,[102400,vgN6,vgN7,26843648000])) (.branch 840 (.leaf (27001196544,4,[102400,vee,8730738688,vby])) (.leaf (31364337664,5,[7602176,vee,4363243520,vfg,vdl]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (14180208640,5,[3407872,vee,4363177984,vfg,vgNf])) (.leaf (vec,4,[36864,vgN7,vbx]))) (.branch 1000 (.leaf (31364218909,4,[1090781213,4363124740,8731754504,vdl])) (.branch 1040 (.leaf (14180155405,4,[1090781197,4363124740,8727560200,vgNf])) (.leaf (31146115101,4,[1074003997,vhd,8597536776,vdl]))))) (.branch 1200 (.branch 1120 (.leaf (13962051597,4,[1074003981,vhd,8593342472,vgNf])) (.branch 1160 (.leaf (106520598,6,[22,5767168,vc4,vdi,106430486])) (.leaf (26994642969,4,[102400,1090523161,vfq,vby])))) (.branch 1240 (.leaf (9817067520,4,[36864,1090818048,8726544384,vbx])) (.branch 1280 (.leaf (vff,7,[110592,vgN6,ver,vgN7,28991139840])) (.leaf (vec,4,[36864,vgN6,vbx])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (vff,6,[110592,vgN6,ver,vgN7,ved])) (.branch 1400 (.leaf (27001196544,4,[102400,1090883584,8730738688,vby])) (.leaf (31356735488,4,[1090637824,4362194944,vgN7,vdl])))) (.branch 1480 (.leaf (14176800768,4,[1090572288,4362129408,vgN7,vgNf])) (.branch 1520 (.leaf (31364337664,4,[vee,4363243520,8731787264,vdl])) (.leaf (14180208640,4,[vee,4363177984,8727592960,vgNf]))))) (.branch 1680 (.branch 1600 (.leaf (9814708233,4,[36864,1090555905,8724185097,vbx])) (.branch 1640 (.leaf (26994642969,4,[102400,vgl,8724185113,vby])) (.leaf (27001196544,4,[102400,1097076736,vfg,vby])))) (.branch 1720 (.leaf (vdm,5,[102400,vgN7,vec,vby])) (.branch 1760 (.leaf (26994642969,4,[102400,1090621441,8724185113,vby])) (.leaf (31364337664,5,[7602176,1090899968,4363243520,vfg,vdl])))))))) (.branch 2680 (.branch 2240 (.branch 2000 (.branch 1880 (.branch 1840 (.leaf (14180208640,5,[3407872,1090834432,4363177984,vfg,vgNf])) (.leaf (31356735517,5,[118784,vgl,4362092548,8724185117,vdl]))) (.branch 1920 (.leaf (31356735488,4,[118784,vgN6,vgN7,31205638144])) (.branch 1960 (.leaf (14176800768,4,[53248,vgN6,vgN7,14025768960])) (.leaf (31356735517,4,[1090523165,4362194948,vfq,vdl]))))) (.branch 2120 (.branch 2040 (.leaf (14176800781,4,[1090523149,4362129412,vfq,vgNf])) (.branch 2080 (.leaf (23728840726,6,[22,90112,5767168,4363141124,23656407042])) (.leaf (vcv,3,[12288,vd0])))) (.branch 2160 (.leaf (123564032,7,[94208,6029312,vcb,51130368,vea])) (.branch 2200 (.leaf (251785216,5,[126976,vd0,veb,167813120])) (.leaf (251719680,5,[61440,vd0,veb,167813120])))))) (.branch 2440 (.branch 2320 (.branch 2280 (.leaf (251785216,4,[126976,vd0,33681408,167813120])) (.leaf (251719680,4,[61440,vd0,33615872,167813120]))) (.branch 2360 (.leaf (vga,4,[28672,18616320,vgNc])) (.branch 2400 (.leaf (vdm,4,[102400,1090621440,vgN7,26843648000])) (.leaf (vec,4,[36864,1090555904,vgN7,vc3]))))) (.branch 2560 (.branch 2480 (.leaf (29175689243,7,[110592,1090629659,vhb,vfq,ved])) (.branch 2520 (.leaf (vdm,4,[102400,1090621440,vgN7,26860326912])) (.leaf (7518056448,4,[28672,1075580928,vdk])))) (.branch 2600 (.leaf (29182767104,7,[110592,1097707520,ves,vfg,ved])) (.branch 2640 (.leaf (106520598,5,[22,8192,5767168,vc4,vdi])) (.leaf (5857302,5,[22,8192,532482,vgNe,5767168]))))))) (.branch 3120 (.branch 2880 (.branch 2760 (.branch 2720 (.leaf (7635496960,4,[28672,1092358144,ves])) (.leaf (20406153216,4,[77824,1078726656,vdk]))) (.branch 2800 (.leaf (106520598,5,[90112,5767168,vc4,34086934,vdi])) (.branch 2840 (.leaf (5857302,5,[90112,532482,532502,vgNe,5767168])) (.leaf (20456484864,4,[77824,1095503872,ves]))))) (.branch 3000 (.branch 2920 (.leaf (vf8,3,[12288,vfa])) (.branch 2960 (.leaf (vdm,4,[102400,vgN6,vgN7,26860326912])) (.leaf (123564032,4,[94208,22810624,vgNc])))) (.branch 3040 (.leaf (vga,5,[28672,1835008,17068032,vgNc])) (.branch 3080 (.leaf (123564032,5,[94208,6029312,17133568,vgNc])) (.leaf (vff,5,[110592,vgN6,10770980864,10905231360])))))) (.branch 3360 (.branch 3240 (.branch 3160 (.leaf (vff,6,[110592,vgN6,ver,vgN7,29041373184])) (.branch 3200 (.leaf (106520598,5,[90112,5767168,34086934,34168834,vdi])) (.leaf (24702185472,4,[94208,1079775232,vdk])))) (.branch 3280 (.leaf (117534743,5,[94208,16781313,33562630,33562647])) (.branch 3320 (.leaf (vdm,4,[102400,1090621440,vgN7,26860425216])) (.leaf (vec,4,[36864,1090555904,vgN7,9680490496]))))) (.branch 3480 (.branch 3400 (.leaf (3271569408,3,[12288,vgN6])) (.branch 3440 (.leaf (259911680,6,[126976,8126464,vcb,vgNc,170434560])) (.leaf (255651840,6,[61440,3932160,vcb,vgNc,170434560])))) (.branch 3520 (.leaf (vdm,4,[102400,vgN6,8590036992,vgN7])) (.branch 3560 (.leaf (73746,3,[18,8194])) (.leaf (106520576,5,[90112,5767168,vea,102260736]))))))))) (.branch 5400 (.branch 4480 (.branch 4040 (.branch 3800 (.branch 3680 (.branch 3640 (.leaf (20451504147,5,[77824,vgl,vhb,2181046291])) (.leaf (20401172499,5,[77824,vep,vfp,2147491859]))) (.branch 3720 (.leaf (vff,6,[110592,vgN6,ver,18270457856,ved])) (.branch 3760 (.leaf (vff,5,[110592,vgN6,8724193280,29024591872])) (.leaf (11995754496,6,[45056,vgN6,ver,vgr]))))) (.branch 3920 (.branch 3840 (.leaf (30,3,[2,10,14])) (.branch 3880 (.leaf (11995754496,5,[45056,vgN6,8724193280,11844722688])) (.leaf (vga,5,[28672,1835008,vcb,vgNc])))) (.branch 3960 (.leaf (vga,5,[1835008,17068032,vgNc,102264832])) (.branch 4000 (.leaf (123564032,5,[6029312,17133568,vgNc,102330368])) (.leaf (vff,6,[110592,vgN6,ver,10905231360,29007810560])))))) (.branch 4240 (.branch 4120 (.branch 4080 (.leaf (167878656,3,[65536,106496,33660928])) (.leaf (31356735517,5,[118784,vgl,4362194948,8724185117,vdl]))) (.branch 4160 (.leaf (31138631709,5,[118784,vep,4295086084,8589967389,vdl])) (.branch 4200 (.leaf (106520598,5,[5767168,vc4,34086934,vdi,106430486])) (.leaf (5857302,5,[532482,532502,vgNe,5767168,5767190]))))) (.branch 4360 (.branch 4280 (.leaf (vdm,4,[1090621440,vgN7,8724254720,vby])) (.branch 4320 (.leaf (vdm,4,[102400,1090621440,18270457856,vby])) (.leaf (29182767104,7,[vee,ves,8731262976,8731340800,ved])))) (.branch 4400 (.leaf (vec,4,[36864,vgN6,1090555904,vbx])) (.branch 4440 (.leaf (vdm,4,[102400,vgN6,vby,26977796096])) (.leaf (vec,4,[36864,vgN6,vbx,9797926912]))))))) (.branch 4920 (.branch 4680 (.branch 4560 (.branch 4520 (.leaf (184659968,4,[110592,16846848,16887808,veb])) (.leaf (184594432,4,[45056,vd0,16822272,veb]))) (.branch 4600 (.leaf (238608384,5,[57344,3670016,vgNc,102260736])) (.branch 4640 (.leaf (5767190,3,[524290,1048580,5767170])) (.leaf (184594432,4,[16822272,veb,167813120,167817216]))))) (.branch 4800 (.branch 4720 (.leaf (184659968,4,[16887808,veb,167813120,167882752])) (.branch 4760 (.leaf (vcv,3,[12288,vd0,33566720])) (.leaf (50409472,4,[77824,vd0,33632256,vcv])))) (.branch 4840 (.leaf (255651840,6,[3932160,17100800,vgNc,102297600,136347648])) (.branch 4880 (.leaf (259911680,6,[8126464,17166336,vgNc,102363136,136347648])) (.leaf (184659968,5,[110592,vd0,33665024,vcv,134250496])))))) (.branch 5160 (.branch 5040 (.branch 4960 (.leaf (50409491,5,[77824,16781313,33562643,50343939])) (.branch 5000 (.leaf (29182767104,7,[110592,1097601024,ves,vfg,29025116160])) (.leaf (238551040,3,[3670016,34078720,68157440])))) (.branch 5080 (.leaf (vdm,4,[102400,vgN7,25904021504,vby])) (.branch 5120 (.leaf (vec,4,[36864,8724152320,vgN7,vbx])) (.leaf (251785247,7,[126976,16781313,vdz,83906565,134250527]))))) (.branch 5280 (.branch 5200 (.leaf (184659995,5,[110592,16781313,vdz,151031835])) (.branch 5240 (.leaf (110619,5,[4097,8194,36891,110592])) (.leaf (106520598,5,[22,vc4,39329794,vdi,106430486])))) (.branch 5320 (.leaf (20401172499,4,[77824,1073745939,vfp])) (.branch 5360 (.leaf (31356616733,4,[4,1090519069,8724152328,vdl])) (.leaf (14176747533,4,[4,1090519053,8724152328,vgNf])))))))) (.branch 6280 (.branch 5840 (.branch 5600 (.branch 5480 (.branch 5440 (.leaf (20451504147,5,[19,77824,vgl,vhb])) (.leaf (20401172499,5,[19,77824,vep,vfp]))) (.branch 5520 (.leaf (vdm,4,[vgN6,vgN7,8724254720,vby])) (.branch 5560 (.leaf (29175689243,6,[110592,151097369,1090523163,vhb,vfq])) (.leaf (vga,6,[28672,1835008,vgNc,102260736]))))) (.branch 5720 (.branch 5640 (.leaf (106520598,6,[90112,5857280,vc4,34086934,vdi])) (.branch 5680 (.leaf (29175689243,7,[110592,1090523163,vhb,vfq,29024591874])) (.leaf (225824797,5,[118784,17158145,vdi,136347677,141852701])))) (.branch 5760 (.leaf (221564941,5,[53248,17092609,vdi,136347661,137658381])) (.branch 5800 (.leaf (55390208,5,[77824,vcb,38543360,51130368])) (.leaf (5767190,3,[524290,1048580,5767168])))))) (.branch 6040 (.branch 5920 (.branch 5880 (.leaf (117534743,6,[23,94208,16781313,vdz,83980293])) (.leaf (238608398,6,[57344,3670016,vc4,68214788,136347662]))) (.branch 5960 (.leaf (242868254,6,[122880,7864320,vc4,68280324,136347678])) (.branch 6000 (.leaf (235003934,5,[122880,67125252,134250526,201441308])) (.leaf (14180155405,5,[4,3407872,1090781197,8726249480,vgNf]))))) (.branch 6160 (.branch 6080 (.leaf (31364218909,5,[4,7602176,1090781213,8726249480,vdl])) (.branch 6120 (.leaf (1597440,3,[24576,532480])) (.leaf (29182767104,7,[110592,1097601024,ves,vfg,29008072704])))) (.branch 6200 (.leaf (vff,6,[110592,vgN6,ver,20451504128,ved])) (.branch 6240 (.leaf (122910,5,[16388,32798,114716,122880])) (.leaf (7864350,3,[524290,1048580,7864328]))))))) (.branch 6720 (.branch 6480 (.branch 6360 (.branch 6320 (.leaf (242868254,6,[122880,7864320,vdi,136347678,208781340])) (.leaf (242868254,5,[122880,vc4,41426946,vdi,136347678]))) (.branch 6400 (.leaf (7987230,5,[122880,532482,vgNe,2129950,7872514])) (.branch 6440 (.leaf (vcv,3,[12288,veb])) (.leaf (28091981824,6,[106496,6815744,vfg,25910411264,27917287424]))))) (.branch 6600 (.branch 6520 (.leaf (28085166106,6,[26,106496,vfq,25904119832,27917287424])) (.branch 6560 (.leaf (26994642969,4,[4096,1090523161,vfq,vby])) (.leaf (26843648025,4,[4096,1073745945,8589967368,vby])))) (.branch 6640 (.leaf (vdm,4,[4096,vgN6,vgN7,vby])) (.branch 6680 (.leaf (16357785615,5,[4,1090519055,2181038082,8724152328,vh7])) (.leaf (33537654815,5,[4,1090519071,2181038082,8724152328,vh8])))))) (.branch 6960 (.branch 6840 (.branch 6760 (.leaf (vff,5,[110592,vgN6,ver,29041438720])) (.branch 6800 (.leaf (242868254,5,[122880,7864320,vc4,68280324,170434590])) (.leaf (238608398,5,[57344,3670016,vc4,68214788,170434574])))) (.branch 6880 (.leaf (24819625984,6,[6029312,vee,ves,4363218944,24696061952])) (.branch 6920 (.leaf (259911680,6,[126976,24907776,102260736,170434560])) (.leaf (255651840,6,[61440,20713472,102260736,170434560]))))) (.branch 7080 (.branch 7000 (.leaf (29182767104,7,[110592,ves,8731262976,9821786112,ved])) (.branch 7040 (.leaf (24819625984,6,[94208,6029312,vee,24730148864,24798392320])) (.leaf (7635496960,6,[28672,1835008,vee,7550279680,7618457600])))) (.branch 7120 (.leaf (23728840726,5,[22,90112,4363141124,23656488962,23661649922])) (.branch 7160 (.leaf (208781340,4,[114688,7454720,vdi,136347676])) (.leaf (7454748,4,[114688,vgNe,2129948,7454720]))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK131 : vav vet vfr vcd = true := by decide +kernel
abbrev vgP131 : List (Nat × Nat) := [(391999511,9),(29444124699,9),(vgb,9)]
abbrev vii := vck vet vfr 11 [31,126976,8126464,vh8,1090785281,2181570562,4363141124,8726282248] vgP131
abbrev va2 := vca vet 0xfffffffffffffffffffffffffffffffffffffff 133152 11 vii
abbrev va7 := va0 (vbp vcd vc2) vet vfr 0xfffffffffffffffffffffffffffffffffffffff 133152 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_0 : ((va2.drop 0).take 2).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_1 : ((va2.drop 2).take 2).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_2 : ((va2.drop 4).take 4).all va7 = true := by decide +kernel
abbrev vhp := ((va2.drop 8).take 1)
abbrev vf0 := vca vet 0xfffffffffffffffffffffffffffffffffffffff 133152 10 vhp
abbrev vf1 := va0 (vbp vcd vc2) vet vfr 0xfffffffffffffffffffffffffffffffffffffff 133152 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested131_3_0 : ((vf0.drop 0).take 20).all vf1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested131_3_1 : (vf0.drop 20).all vf1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_3 : ((va2.drop 8).take 1).all va7 = true := ve2 (vbp vcd vc2) vet vfr 32581963782 0xfffffffffffffffffffffffffffffffffffffff 133152 7 vhp (by decide +kernel) (vr (xs:=vf0) (p:=vf1) (d:=0) vgNested131_3_0 vgNested131_3_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_4 : ((va2.drop 9).take 2).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_5 : ((va2.drop 11).take 2).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_6 : ((va2.drop 13).take 1).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_7 : ((va2.drop 14).take 2).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_8 : ((va2.drop 16).take 3).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_9 : ((va2.drop 19).take 8).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck131_10 : (va2.drop 27).all va7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved131 : vii.all (va0 (vbp vcd vc2) vet vfr 0xfffffffffffffffffffffffffffffffffffffff 133152 11) = true := ve2 (vbp vcd vc2) vet vfr 32581963782 0xfffffffffffffffffffffffffffffffffffffff 133152 8 vii (by decide +kernel) (vr (xs:=va2) (p:=va7) (d:=0) vgCheck131_0 (vr (xs:=va2) (p:=va7) (d:=2) vgCheck131_1 (vr (xs:=va2) (p:=va7) (d:=4) vgCheck131_2 (vr (xs:=va2) (p:=va7) (d:=8) vgCheck131_3 (vr (xs:=va2) (p:=va7) (d:=9) vgCheck131_4 (vr (xs:=va2) (p:=va7) (d:=11) vgCheck131_5 (vr (xs:=va2) (p:=va7) (d:=13) vgCheck131_6 (vr (xs:=va2) (p:=va7) (d:=14) vgCheck131_7 (vr (xs:=va2) (p:=va7) (d:=16) vgCheck131_8 (vr (xs:=va2) (p:=va7) (d:=19) vgCheck131_9 vgCheck131_10))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU131 : V vet vfr [31,126976,8126464,vh8,1090785281,2181570562,4363141124,8726282248] 11 := vh (Q:=vfr) (M:=vet) (A:=[31,126976,8126464,vh8,1090785281,2181570562,4363141124,8726282248]) (K:=11) (target:=vfr) (ngoal:=32581963782) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=133152) (binit:=141474) (lanes:=[(391999511,9),(29444124699,9),(vgb,9)]) (v2 vc2 vgTreeOK131) (by decide +kernel) (bc (vc 107710807414563 vgU125 rfl) (bc (vc 0x4318d20e25029165b7e1 viz rfl) (bc (vc 0x130940d611718d20e25029165b7e1 viz rfl) vb))) vgSolved131
lemma vgz : V 4792320 4202496 [73728,532480] 3 := va (Q:=4202496) (M:=4792320) (A:=[73728,532480]) (K:=3) (target:=4202496) (ngoal:=589824) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi0 : V 6922240 6332416 [106496,532480,2129920] 4 := va (Q:=6332416) (M:=6922240) (A:=[106496,532480,2129920]) (K:=4) (target:=6332416) (ngoal:=589824) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(4792320,4)]) (by decide +kernel) (bc (vk rfl vgz) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU134 : V 27924211328 6332928 [1664,106496,27917287424,2148016256,vdf] 7 := va (Q:=6332928) (M:=27924211328) (A:=[1664,106496,27917287424,2148016256,vdf]) (K:=7) (target:=6332928) (ngoal:=27917878400) (m60:=vdw) (guard:=2080) (binit:=2211) (lanes:=[(4792320,4),(6922240,5)]) (by decide +kernel) (bc (vk rfl vgz) (bc (vk rfl vi0) vb)) (by decide +kernel)
lemma vi1 : V 5244160 5243136 [1280,1048832] 1 := va (Q:=5243136) (M:=5244160) (A:=[1280,1048832]) (K:=1) (target:=5243136) (ngoal:=1024) (m60:=7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi2 : V 5326080 5243136 [1280,81920,vgN9] 3 := va (Q:=5243136) (M:=5326080) (A:=[1280,81920,vgN9]) (K:=3) (target:=5243136) (ngoal:=82944) (m60:=511) (guard:=32) (binit:=33) (lanes:=[(5244160,2)]) (by decide +kernel) (bc (vk rfl vi1) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU140 : V 27269531200 1231290880 [1600,419430400,vby,1090781248,8726249984] 7 := va (Q:=1231290880) (M:=27269531200) (A:=[1600,419430400,vby,1090781248,8726249984]) (K:=7) (target:=1231290880) (ngoal:=26038240320) (m60:=vdw) (guard:=2080) (binit:=2275) (lanes:=[(26178748416,4),(289670208,4)]) (by decide +kernel) (bc (vc 152042476360840470 vi2 rfl) (bc (vc 112345429091931285 vi2 rfl) vb)) (by decide +kernel)
def vgu : va4 := (.branch 80 (.branch 40 (.leaf (26846007296,4,[102400,vgNb,vgN5,vby])) (.leaf (vgn,4,[36864,vgN5,vbx]))) (.branch 120 (.leaf (26846007296,5,[102400,vgN5,9666138112,vby])) (.branch 160 (.leaf (26846007296,4,[102400,1074106368,vgN5,vby])) (.leaf (vgn,4,[36864,1074040832,vgN5,vbx])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK142 : vav vgb vhh vgu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vij : V vgb vhh [110592,452984832,ved,vee,ves,vfg] 9 := vh (Q:=vhh) (M:=vgb) (A:=[110592,452984832,ved,vee,ves,vfg]) (K:=9) (target:=vhh) (ngoal:=28219871232) (m60:=vjf) (guard:=8521760) (binit:=8788261) (lanes:=[(4792320,4),(6922240,5),(28360417280,8),(27269632000,8)]) (v2 (vg4 vgu) vgTreeOK142) (by decide +kernel) (bc (vk rfl vgz) (bc (vk rfl vi0) (bc (vc 7954875037 vgU134 rfl) (bc (vc 6662980241 vgU140 rfl) vb)))) (by decide +kernel)
lemma vik : V 73746 8208 [18,8194] 3 := va (Q:=8208) (M:=73746) (A:=[18,8194]) (K:=3) (target:=8208) (ngoal:=65538) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vcq : V 91542 8464 [22,1408,8322,16644] 7 := va (Q:=8464) (M:=91542) (A:=[22,1408,8322,16644]) (K:=7) (target:=8464) (ngoal:=83078) (m60:=262143) (guard:=133152) (binit:=145635) (lanes:=[(73746,4),(24960,4),(1300,4)]) (by decide +kernel) (bc (vk rfl vik) (bc (vk rfl vhw) (bc (vk rfl vhv) vb))) (by decide +kernel)
lemma vg0 : V 3 1 (inpA 0) 2 := va (Q:=1) (M:=3) (A:=(inpA 0)) (K:=2) (target:=1) (ngoal:=2) (m60:=1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU150 : V 32767 884 [519,1080,2496,4169,8338,16676] 8 := va (Q:=884) (M:=32767) (A:=[519,1080,2496,4169,8338,16676]) (K:=8) (target:=884) (ngoal:=31883) (m60:=18014398509481983) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vi3 : V 255 149 vgA0 6 := va (Q:=149) (M:=255) (A:=vgA0) (K:=6) (target:=149) (ngoal:=106) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU157 : V 255 106 vgA0 6 := va (Q:=106) (M:=255) (A:=vgA0) (K:=6) (target:=106) (ngoal:=149) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU160 : V 255 90 vgA0 6 := va (Q:=90) (M:=255) (A:=vgA0) (K:=6) (target:=90) (ngoal:=165) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU162 : V 32767 1226 [31,1057,2114,4228,8456,31744] 8 := va (Q:=1226) (M:=32767) (A:=[31,1057,2114,4228,8456,31744]) (K:=8) (target:=1226) (ngoal:=31541) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU164 : V 511 84 [7,56,73,146] 6 := va (Q:=84) (M:=511) (A:=[7,56,73,146]) (K:=6) (target:=84) (ngoal:=427) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU166 : V 511 85 [7,146,292,448] 6 := va (Q:=85) (M:=511) (A:=[7,146,292,448]) (K:=6) (target:=85) (ngoal:=426) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU168 : V 511 94 [7,56,146,292] 6 := va (Q:=94) (M:=511) (A:=[7,56,146,292]) (K:=6) (target:=94) (ngoal:=417) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU170 : V 4095 379 [15,240,546,1092,2184] 7 := va (Q:=379) (M:=4095) (A:=[15,240,546,1092,2184]) (K:=7) (target:=379) (ngoal:=3716) (m60:=vdw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi4 : V vgs veq [960,61440,vd8,vf9,vd9] 8 := va (Q:=veq) (M:=vgs) (A:=[960,61440,vd8,vf9,vd9]) (K:=8) (target:=veq) (ngoal:=15032406208) (m60:=vdw) (guard:=2080) (binit:=2340) (lanes:=[(vfj,4),(vc3,4)]) (by decide +kernel) (bc (vc 4883549123618 vik rfl) (bc (vc 5295966647330 vik rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vg1 : V 5244180 5243152 [20,1280,1048836] 4 := va (Q:=5243152) (M:=5244180) (A:=[20,1280,1048836]) (K:=4) (target:=5243152) (ngoal:=1028) (m60:=255) (guard:=32) (binit:=34) (lanes:=[(5244160,2)]) (by decide +kernel) (bc (vk rfl vi1) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi5 : V 218104640 150995712 [832,16777280,67109120] 4 := vc 38018442047632796 vg1 rfl
set_option maxRecDepth 10000 in
lemma vhx : V 251720640 151036672 [960,61440,vfe,33562752,67125504] 8 := va (Q:=151036672) (M:=251720640) (A:=[960,61440,vfe,33562752,67125504]) (K:=8) (target:=151036672) (ngoal:=100683968) (m60:=68719476735) (guard:=2080) (binit:=2275) (lanes:=[(218104640,5),(184594432,5)]) (by decide +kernel) (bc (vk rfl vi5) (bc (vc 0x8d11920e29a3d559c vg1 rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU181 : V 13962104845 1077182473 [13,53248,vgNf,vf6,vf7] 7 := va (Q:=1077182473) (M:=13962104845) (A:=[13,53248,vgNf,vf6,vf7]) (K:=7) (target:=1077182473) (ngoal:=12884922372) (m60:=vdw) (guard:=32) (binit:=34) (lanes:=[(vgn,5)]) (by decide +kernel) (bc (vc 0x8d11021f2a2495557 vg1 rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU183 : V 14176748352 1224737536 [832,vgNf,vhc,4362076416] 6 := va (Q:=1224737536) (M:=14176748352) (A:=[832,vgNf,vhc,4362076416]) (K:=6) (target:=1224737536) (ngoal:=12952010816) (m60:=vgNa) (guard:=32) (binit:=33) (lanes:=[(218104640,5)]) (by decide +kernel) (bc (vk rfl vi5) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU185 : V vgb vhh [110592,452984832,ved,vee,ves,17452564480] 9 := va (Q:=vhh) (M:=vgb) (A:=[110592,452984832,ved,vee,ves,17452564480]) (K:=9) (target:=vhh) (ngoal:=28219871232) (m60:=vjf) (guard:=133152) (binit:=141412) (lanes:=[(6922240,5),(27269632000,8),(11814088704,7)]) (by decide +kernel) (bc (vc 0x9111620e2943d5117 vg1 rfl) (bc (vc 28867244320122566691 vgU181 rfl) (bc (vc 0x18d20e2504994db55c7e1 vgU183 rfl) vb))) (by decide +kernel)
lemma vgU191 : V 124830 41752 [30,1920,122880,8322,16644,66576] 7 := va (Q:=41752) (M:=124830) (A:=[30,1920,122880,8322,16644,66576]) (K:=7) (target:=41752) (ngoal:=83078) (m60:=68719476735) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vil : V 119304640 18096384 [448,28672,veu,vb4,vcl,68174080] 7 := va (Q:=18096384) (M:=119304640) (A:=[448,28672,veu,vb4,vcl,68174080]) (K:=7) (target:=18096384) (ngoal:=101208256) (m60:=vdw) (guard:=2080) (binit:=2275) (lanes:=[(798720,4),(1597440,4)]) (by decide +kernel) (bc (vk rfl vjo) (bc (vk rfl vjp) vb)) (by decide +kernel)
def vgv : va4 := (.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (13958644557,6,[832,vhg,4294967556,vgNf])) (.branch 80 (.leaf (11811205131,6,[45056,vep,vfp,vgr])) (.leaf (845,5,[65,325,832])))) (.branch 160 (.leaf (45067,5,[4097,12291,45056])) (.branch 200 (.leaf (vfk,3,[320,vfb])) (.leaf (vf8,3,[12288,vfa]))))) (.branch 360 (.branch 280 (.leaf (325,3,[65,320])) (.branch 320 (.leaf (12291,3,[4097,12288])) (.leaf (58240,4,[896,8320,16640])))) (.branch 400 (.leaf (58240,4,[8320,16640,57344])) (.branch 440 (.leaf (45771,6,[704,4161,12483,45056])) (.leaf (54093,6,[832,4161,20805,53248])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (61455,6,[4097,12291,16388,61440])) (.branch 560 (.leaf (13958644557,6,[13,vhg,4294967556,vgNf])) (.leaf (vfj,3,[576,vfb])))) (.branch 640 (.leaf (13958644557,6,[832,vhg,5368709445,vgNf])) (.branch 680 (.leaf (vc3,3,[36864,vfa])) (.leaf (11811205131,6,[45056,vep,3221237763,vgr]))))) (.branch 840 (.branch 760 (.leaf (20805,4,[320,4161,20480])) (.branch 800 (.leaf (12483,4,[192,4161,12288])) (.leaf (11811205131,6,[11,vep,vfp,vgr])))) (.branch 880 (.leaf (12291,3,[3,4097])) (.branch 920 (.leaf (845,4,[65,260,832])) (.leaf (45067,4,[4097,8194,45056]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (58254,5,[14,896,16644,57474])) (.branch 1040 (.leaf (vfj,3,[576,vfb,9663676480])) (.leaf (vc3,3,[36864,vfa,9663680512])))) (.branch 1120 (.leaf (58254,5,[14,8322,17284,57344])) (.branch 1160 (.leaf (vfk,3,[vfb,5368709120])) (.leaf (24960,3,[8320,24576]))))) (.branch 1320 (.branch 1240 (.leaf (vfj,3,[576,8589935104])) (.branch 1280 (.leaf (vc3,3,[36864,8589967360])) (.leaf (325,3,[5,65])))) (.branch 1360 (.leaf (11811205824,5,[704,vd8,2147528832,vgr])) (.branch 1400 (.leaf (vg9,5,[53248,vd8,4294984512,vgNf])) (.leaf (vg9,6,[832,53248,vd8,vd9])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (11811205824,6,[704,45056,vd8,vf9])) (.branch 1520 (.leaf (24960,3,[384,16640])) (.leaf (54093,5,[832,4173,16644,53248])))) (.branch 1600 (.leaf (5368709445,4,[5,vhg,5368709120])) (.branch 1640 (.leaf (13958696960,5,[53248,4294983680,12884951040])) (.leaf (11811160768,5,[704,2147483776,10737418880]))))) (.branch 1800 (.branch 1720 (.leaf (11811205131,5,[11,vep,2147528706,vgr])) (.branch 1760 (.leaf (13958644557,5,[13,vhg,4294968132,vgNf])) (.leaf (9663713856,4,[576,36864,vd8,9663680576])))) (.branch 1840 (.leaf (24966,4,[6,8322,24576])) (.branch 1880 (.leaf (11811160768,4,[704,vfb,2147483776,11811160128])) (.leaf (9663713856,4,[576,36864,vfl]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK195 : vav 16106189775 1073783561 vgv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU195 : V 16106189775 1073783561 [15,960,61440,vh7,1073745985,2147491970,vhf] 9 := vh (Q:=1073783561) (M:=16106189775) (A:=[15,960,61440,vh7,1073745985,2147491970,vhf]) (K:=9) (target:=1073783561) (ngoal:=15032406214) (m60:=vih) (guard:=8521760) (binit:=8788325) (lanes:=[(vc3,4),(vfj,4),(62415,8),(vgs,8)]) (v2 (vg4 vgv) vgTreeOK195) (by decide +kernel) (bc (vc 27290746328738 vgU0 rfl) (bc (vc 9112491682 vgU0 rfl) (bc (vc 85504785 vgU191 rfl) (bc (vc 0x18d1c72192531cf3491db3d54e235f6611e0 vil rfl) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vim : V 352322901 16777489 [21,vfh,16777281,268436496] 7 := va (Q:=16777489) (M:=352322901) (A:=[21,vfh,16777281,268436496]) (K:=7) (target:=16777489) (ngoal:=335545412) (m60:=vgNa) (guard:=32) (binit:=35) (lanes:=[(vej,4)]) (by decide +kernel) (bc (vc 27771647923227 vgz rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi6 : V vcv 16785408 [vd0,veb,vdy] 3 := vc 28183813534233 vgU0 rfl
def vgw : va4 := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (91542,6,[22,1408,8322,16644])) (.branch 62 (.leaf (24960,3,[384,8320])) (.leaf (29127,6,[7,448,8322,16644])))) (.branch 124 (.leaf (91542,6,[22,1430,8322,16644])) (.branch 155 (.leaf (73746,3,[18,65552])) (.leaf (vcv,3,[veb,vdy]))))) (.branch 279 (.branch 217 (.leaf (100688256,4,[384,33562752,100663296])) (.branch 248 (.leaf (12291,3,[3,8194])) (.leaf (1300,3,[20,260])))) (.branch 310 (.leaf (29127,6,[7,448,4161,8322])) (.branch 341 (.leaf (73746,3,[18,8194])) (.leaf (117469632,6,[448,vfe,33562752,veu])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (117469632,6,[448,33562752,67125504,veu])) (.branch 434 (.leaf (91542,6,[22,1408,8322,66576])) (.leaf (24966,4,[6,384,8322])))) (.branch 496 (.leaf (50343939,4,[3,vdz,vdy])) (.branch 527 (.leaf (vcv,3,[vd0,vdy])) (.leaf (12483,4,[3,192,8322]))))) (.branch 651 (.branch 589 (.leaf (50344128,4,[192,33562752,vdy])) (.branch 620 (.leaf (83220,4,[20,1300,16644])) (.leaf (74898,4,[18,1152,8322])))) (.branch 682 (.leaf (74898,4,[18,1152,66576])) (.branch 713 (.leaf (325,3,[5,260])) (.leaf (12291,3,[3,4097])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK204 : vav 385971671 16785681 vgw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi7 : V 385971671 16785681 [23,1472,385875968,16781377,33562754,67125508,268502032] 9 := vh (Q:=16785681) (M:=385971671) (A:=[23,1472,385875968,16781377,33562754,67125508,268502032]) (K:=9) (target:=16785681) (ngoal:=369185990) (m60:=36028797018963967) (guard:=8521760) (binit:=9066853) (lanes:=[(vcv,4),(24960,4),(12291,4),(318844947,7)]) (v2 (vb1 vgw) vgTreeOK204) (by decide +kernel) (bc (vk rfl vi6) (bc (vk rfl vhw) (bc (vk rfl vj7) (bc (vk rfl vj6) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi8 : V 520222687 151036697 [31,1984,126976,520093696,16781377,33562754,134251016,268502032] 10 := va (Q:=151036697) (M:=520222687) (A:=[31,1984,126976,520093696,16781377,33562754,134251016,268502032]) (K:=10) (target:=151036697) (ngoal:=369185990) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(385971671,10)]) (by decide +kernel) (bc (vc 81897134117802845211 vi7 rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vin : V 14176801600 1224770304 [832,53248,vgNf,4362092800,8724185600] 8 := va (Q:=1224770304) (M:=14176801600) (A:=[832,53248,vgNf,4362092800,8724185600]) (K:=8) (target:=1224770304) (ngoal:=12952031296) (m60:=68719476735) (guard:=2080) (binit:=2276) (lanes:=[(vej,4),(vec,5)]) (by decide +kernel) (bc (vc 27565340079513 vgz rfl) (bc (vc 0xa211f21028d51c599 vg1 rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi9 : V 119304640 18096384 [448,1835008,veu,vb4,vcl,68174080] 8 := va (Q:=18096384) (M:=119304640) (A:=[448,1835008,veu,vb4,vcl,68174080]) (K:=8) (target:=18096384) (ngoal:=101208256) (m60:=vdw) (guard:=8521760) (binit:=8788260) (lanes:=[(vcv,4),(24960,4),(vga,7),(1864128,7)]) (by decide +kernel) (bc (vk rfl vi6) (bc (vk rfl vhw) (bc (vc 0x19421525332235f3a13d964d68f vgU7 rfl) (bc (vc 0x18f1cd2102551e135f1a22134c7 vgU7 rfl) vb)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU226 : V 33286125504 veq [1984,126976,vh8,vf9,vd9,vfl,17179935744] 9 := va (Q:=veq) (M:=33286125504) (A:=[1984,126976,vh8,vf9,vd9,vfl,17179935744]) (K:=9) (target:=veq) (ngoal:=32212341952) (m60:=1125899906842623) (guard:=32) (binit:=32) (lanes:=[(vgs,9)]) (by decide +kernel) (bc (vc 0x18d1c72192531cf3491db3d54e235f6611e0 vi9 rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU229 : V vgs veq [960,61440,vd8,vf9,vd9,vfl] 8 := va (Q:=veq) (M:=vgs) (A:=[960,61440,vd8,vf9,vd9,vfl]) (K:=8) (target:=veq) (ngoal:=15032406208) (m60:=vdw) (guard:=vf5) (binit:=35996715300) (lanes:=[(vc3,4),(vf8,4),(vfj,4),(vfk,4),(vg9,7),(11811205824,7)]) (by decide +kernel) (bc (vk rfl vgU4) (bc (vc 27290463499936 vgU0 rfl) (bc (vk rfl vgU5) (bc (vk rfl vgU6) (bc (vk rfl vgU7) (bc (vc 111777391699101665 vgU7 rfl) vb)))))) (by decide +kernel)
def vgKey231 : Nat → List W → Nat := vd5 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xc300300000070071c000070071c0014500014002cb00b000034d000340000b00b000000d0003400249009000024900024000c00030000140000140000300300000050001400249009000024900024000030030c0000500514002cb00b0000003003000034d000340000500014000070071c000070071c0 0x300000000001c000000001c00000000140000000b0000000000340000000b00000000003400000009000000000024000000030000000000140000000300000000001400000009000000000024000000000c00000000140000000b00000000030000000000340000000014000000001c000000001c0 0x4100100000000070000000007000004100004000820020000104000100000100100000010000400208008000020800020000400010000040000040000200200000040001000041001000004100004000000030000000005000004100100000010010000041000040000100004000000070000000007000 0x10010400001001040000000000002080080000208000200000300300000050001400240000000024000000000000000000000000000000000000000000000000240000000024000000000010010400001001040008200200000000000000104000100000000000000010010400001001040 0x30030c00005005140000000000002c0000000034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000340000000000000000000020020800004004100 0 0x300000000060000000006000000000300000000060000000006000000000500000000050000000004000000000400000000030000000003000000000300000000030000000004000000000400000000040000000004000000000600000000030000000006000000000300000000070000000007
def vgTree231 : va4 := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (117469632,7,[448,28672,vfe,67125504])) (.branch 80 (.leaf (117469632,7,[448,28672,vfe,33562752])) (.leaf (vej,3,[320,16777280])))) (.branch 160 (.leaf (14176748352,6,[832,vhc,4362076416,vgNf])) (.branch 200 (.leaf (vcv,3,[12288,vd0])) (.leaf (11995754496,6,[45056,vgN6,ver,vgr]))))) (.branch 360 (.branch 280 (.leaf (83906880,4,[320,20480,vfe])) (.branch 320 (.leaf (50344128,4,[192,12288,vfe])) (.leaf (9814671936,4,[576,vhc,vbx])))) (.branch 400 (.leaf (vec,4,[36864,vgN6,vbx])) (.branch 440 (.leaf (vej,3,[320,67109120])) (.leaf (vcv,3,[12288,veb])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (vfk,3,[320,vfb])) (.branch 560 (.leaf (vf8,3,[12288,vfa])) (.leaf (9814671936,4,[576,8724152832,vbx])))) (.branch 640 (.leaf (vec,4,[36864,vgN7,vbx])) (.branch 680 (.leaf (218104640,5,[832,16777280,vej])) (.leaf (184594432,5,[45056,vd0,vcv]))))) (.branch 840 (.branch 760 (.leaf (14176748352,6,[832,4362076416,8724152832,vgNf])) (.branch 800 (.leaf (11995754496,6,[45056,ver,vgN7,vgr])) (.leaf (5452595520,3,[320,vhc])))) (.branch 880 (.leaf (117469632,6,[448,28672,vfe,83906880])) (.branch 920 (.leaf (117469632,6,[448,28672,vfe,50344128])) (.leaf (3271569408,3,[12288,vgN6])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK231 : vav 16357848000 1224778496 vgTree231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vja : V 16357848000 1224778496 [960,61440,vh7,1090523200,2181046400,4362092800,8724185600] 9 := vh (Q:=1224778496) (M:=16357848000) (A:=[960,61440,vh7,1090523200,2181046400,4362092800,8724185600]) (K:=9) (target:=1224778496) (ngoal:=15133069504) (m60:=vih) (guard:=133152) (binit:=149797) (lanes:=[(vej,4),(218104640,5),(184594432,5)]) (v2 vgKey231 vgTreeOK231) (by decide +kernel) (bc (vk rfl vgU0) (bc (vk rfl vjn) (bc (vc 27290459506267 vjn rfl) vb))) (by decide +kernel)
def vgKey234 : Nat → List W → Nat := vcc 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x38e3800160165800002cb1554054000aaaa8055555500aaaaaa00059601600000a2800500514028028a134d30000e38e0000175d7001801800175d700000bae00055554000b2cb2c0071c70000038e000555555009a69800005965800a28028a0061801830c30001554054000bae02e5140145038e380395540540009a600000618000b2cb00b00540555249240000071c01cbaeb800005960160a2802800030c00000a00a2871c700000a00a28012480009a69800155405550002492401249200924900015540555269a60264c04c04c00c300000000145269a6980492480489009009134d34c000186000014014509249240004920120000600655501554000028a00492480000240244d34c000924900000492000 0x38000000058000000b0000054000000a800000150000002a0000000160000002800000014000000a000130000000e0000005c000000180001057000000ae0000415400000002c0010470000008e000000015000009800000160000000000a000000180003000010400400000002e000000500000003800005400002600000018000000000b00000015000240000000001c000b80000000016000002800000c00000000028000700000000028000480000009800000000150000090000048000000900000000540000260000004c00000030000000010400026000000480000009000000004c000006000000000500000240000120000000400400000054000008200000480000040040004c000000900000012000 0x8e08000001658000004101040040000aa08000054000082a820000160000000020800000500000028a01041000020820000005d7001001000020820000010400010454000000b00002082000001040000005400008208000001658000000280000180002082000041005400002e000000014000003800010400400008200000410000000b00000000540208200000001c000082080000016000020800800010400000000a00104100000000a0001040000082080000000540000041040020920090410000104005502082002040040040041000000001400208208008208008100100100013000001040000000140000090000008200200006000000015000000280000120000002400004104000104100000082000 0x104100002002080000082041001000022a20004104100208a8800009600200000000004004100080082020930000410e000001041000000000041170000022e000540000002082080041070000020e0000415410010410000008208002080082004100103000000104004000008200241001040082080090400400008200000000000020820020004004124000000001040042082000001040040a000000000000000020020841040000080082000000000820800001040041000240000000000000000000410010404104004080080080000000000000000410498048000000900000001041040000000000040041010410400000000000000000104004100000000000820800000000008208000900000000000000 0x20e200004004100000000150005400000000010454400a80000000104004000000000000000000000001041000008208000002082000000000170000000000000000000000b0410400700000000000000104104009809800001041000a00000000000000000000015000000002080085000000020820021500000000000000000000008208008004004100000000000410010820800000410010000000000000000000000000700000000000000000000009800000104004100000000000000000000000015000000260000004c000000000000000000000260000000000000000000000208208000000000000000009000000000000000000000041001040000000000000000000000004c000000000000000000000 0x5400000000000000041001000000000000000000000000130000000e0000000041040000000000000000000000000000000000000000000000000000000054000000000000000000000000000000000000000000000000000000820020000000003800000000000000000000000000000b000000000000000000000000000000b8000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000000000000000000540000000000000000000000000000000000000000000000000000 0xa00000018000000200000005000000080000001800000030000000600000006000000100000002800000060000000c00000018000000180000005000000080000001000000030000000500000008000000180000003000000060000000a000000100000002000000050000000e00000014000000380000005000000080000000c0000003800000050000000800000018000000380000006000000080000000c000000200000006000000080000000c000000300000007000000080000000c0000001800000070000000a000000140000001800000030000000c000000100000002000000060000000600000010000000280000003000000060000001c0000001800000040000000600000014000000200000003
def vgTree234 : va4 := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (4792320,3,[73728,532480])) (.leaf (306782208,4,[73728,vgNc,301989888]))) (.branch 93 (.leaf (323825664,5,[77824,vcb,vgNc,318767104])) (.leaf (73746,3,[8194,73728])))) (.branch 186 (.branch 155 (.leaf (4793472,4,[1152,73728,532608])) (.leaf (1300,3,[260,1280]))) (.branch 217 (.leaf (357827925,7,[21,1344,68157700,272630800,vfh])) (.branch 248 (.leaf (12291,3,[8194,12288])) (.leaf (4792338,3,[73728,532482])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (306783360,5,[1152,73728,vcl,301989888])) (.leaf (5244180,4,[20,1280,1048836]))) (.branch 372 (.leaf (798720,3,[12288,532480])) (.leaf (323826880,6,[1216,77824,vb4,vcl,318767104])))) (.branch 465 (.branch 434 (.leaf (302063634,4,[73728,vdz,301989888])) (.leaf (306782226,4,[73728,vc4,301989888]))) (.branch 496 (.leaf (323826880,6,[77824,vb4,34088128,318767104])) (.branch 527 (.leaf (325,3,[260,320])) (.leaf (1597440,3,[24576,532480]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (318844947,5,[77824,16781313,vdz,318767104])) (.leaf (323825683,5,[77824,17043457,vc4,318767104]))) (.branch 651 (.leaf (357827925,7,[1344,17039445,68157700,vfh])) (.leaf (306782208,3,[73728,302522368])))) (.branch 744 (.branch 713 (.leaf (4793472,3,[73728,533632])) (.leaf (74898,4,[1152,8322,73728]))) (.branch 775 (.leaf (357827925,7,[21,1344,veo,272630800,vfh])) (.branch 806 (.leaf (323825664,6,[77824,vcb,272695296,318767104])) (.leaf (4792320,3,[73728,4259840])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (5244180,4,[20,1280,4195344])) (.leaf (vga,6,[28672,vcb,vea,veu]))) (.branch 930 (.leaf (1311045,4,[5,320,262209])) (.leaf (798720,3,[12288,266240])))) (.branch 1023 (.branch 992 (.leaf (85197120,4,[320,vgN8,83886080])) (.leaf (5857302,6,[22,90112,vgNe,4259856]))) (.branch 1054 (.leaf (391999488,7,[94208,vcb,vea,272695296,385875968])) (.branch 1085 (.leaf (1863687,6,[7,28672,266241,vgNe])) (.leaf (306782208,4,[73728,272695296,301989888])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (5506389,5,[21,1344,262209,4195344])) (.leaf (374956054,7,[22,90112,vdi,272695312,369098752]))) (.branch 1209 (.leaf (1597440,3,[24576,1064960])) (.leaf (5058560,4,[77824,266240,4259840])))) (.branch 1302 (.branch 1271 (.leaf (357827904,5,[1344,vgN8,272630784,vfh])) (.leaf (119304199,7,[7,28672,17043457,vdi,veu]))) (.branch 1333 (.leaf (340788500,5,[20,1280,272630800,335544320])) (.branch 1364 (.leaf (6123543,7,[23,94208,266241,vgNe,4259856])) (.leaf (357827904,5,[vgN8,68158784,272630784,vfh])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (102260736,4,[24576,vea,100663296])) (.leaf (1597446,4,[6,24576,vgNe]))) (.branch 1488 (.leaf (85197125,5,[5,320,veo,83886080])) (.leaf (5858688,6,[90112,91520,532608,vgN9])))) (.branch 1581 (.branch 1550 (.leaf (323825664,6,[77824,vcb,vgNc,318844928])) (.leaf (357913920,6,[1344,86016,17125440,68174080,vfh]))) (.branch 1612 (.leaf (1863680,4,[290816,532480,1077248])) (.branch 1643 (.leaf (vga,5,[17068032,vgNc,68186112,veu])) (.leaf (374957440,6,[1408,90112,68174080,369631360]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (357912576,4,[17125376,68243456,vfh])) (.leaf (6123520,4,[356352,532480,1142784]))) (.branch 1767 (.leaf (391999488,5,[17133568,vgNc,68251648,385875968])) (.leaf (vcv,3,[12288,veb])))) (.branch 1860 (.branch 1829 (.leaf (6124992,6,[94208,95680,266304,532608,vgN9])) (.leaf (vga,6,[28672,vcb,34107392,vea,veu]))) (.branch 1891 (.leaf (323825664,6,[77824,vcb,34156544,272695296,318767104])) (.branch 1922 (.leaf (5244180,5,[20,1300,1048836])) (.leaf (1311045,4,[5,320,1048836])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (1300,3,[20,260])) (.leaf (5857302,6,[22,90112,614402,vgNe,4259856]))) (.branch 2046 (.leaf (357913920,6,[1344,17125440,68243712,vfh])) (.leaf (357913920,6,[1344,86016,vb4,68243712,vfh])))) (.branch 2139 (.branch 2108 (.leaf (5592384,4,[1344,348224,1134848])) (.leaf (357827904,5,[1344,vgN8,68157696,352322880]))) (.branch 2170 (.leaf (1430,4,[22,130,260])) (.branch 2201 (.leaf (5768598,6,[22,1430,524418,1048836])) (.leaf (1864128,5,[448,290880,532608,1077504])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK234 : vav 392000983 22290705 vgTree234 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU234 : V 392000983 22290705 [23,1472,94208,385875968,17043521,34087042,68174084,272696336] 10 := vh (Q:=22290705) (M:=392000983) (A:=[23,1472,94208,385875968,17043521,34087042,68174084,272696336]) (K:=10) (target:=22290705) (ngoal:=369710278) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2210) (lanes:=[(119304640,8),(5858710,8)]) (v2 vgKey234 vgTreeOK234) (by decide +kernel) (bc (vc 0 vil rfl) (bc (vc 0x4808710905a11929b31138d497513 vil rfl) vb)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU236 : V 119304647 18096385 [7,448,1835008,veu,17043521,34087042,68174084] 9 := va (Q:=18096385) (M:=119304647) (A:=[7,448,1835008,veu,17043521,34087042,68174084]) (K:=9) (target:=18096385) (ngoal:=101208262) (m60:=18014398509481983) (guard:=32) (binit:=32) (lanes:=[(119304640,9)]) (by decide +kernel) (bc (vc 0 vi9 rfl) vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU238 : V 25082033623 1090527505 [23,94208,385875968,24696061952,1090523201,2181046402,4362092804,17448371216] 10 := va (Q:=1090527505) (M:=25082033623) (A:=[23,94208,385875968,24696061952,1090523201,2181046402,4362092804,17448371216]) (K:=10) (target:=1090527505) (ngoal:=23991506118) (m60:=0xfffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(385971671,10)]) (by decide +kernel) (bc (vc 77357518200358114907 vi7 rfl) vb) (by decide +kernel)
def vgx : va4 := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (405558,3,[4102,8240,131090,262180])) (.branch 62 (.leaf (340013,3,[4101,8232,65545,262180])) (.leaf (235011,3,[4099,34304,66049,132098])))) (.branch 124 (.leaf (433158,3,[4102,35840,132098,264196])) (.branch 155 (.leaf (239128,3,[8216,34304,66056,132112])) (.leaf (371240,3,[8232,35328,66056,264224]))))) (.branch 279 (.branch 217 (.leaf (418224,3,[8240,16768,131216,262432])) (.branch 248 (.leaf (348485,3,[4101,16704,65601,262404])) (.leaf (445824,3,[16768,35840,132224,264448])))) (.branch 310 (.leaf (379712,3,[16704,35328,66112,264448])) (.branch 341 (.leaf (499207,4,[4103,36352,66049,132098,264196])) (.leaf (441398,4,[4102,8240,35840,132114,264228])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (503352,4,[8248,36352,66056,132112,264224])) (.branch 434 (.leaf (375341,4,[4101,8232,35328,66057,264228])) (.leaf (471103,4,[4103,8248,65545,131090,262180])))) (.branch 496 (.leaf (458815,4,[7,56,65545,131090,262180])) (.branch 527 (.leaf (243227,4,[4099,8216,34304,66057,132114])) (.leaf (46619,4,[521,1042,4099,8216,34304]))))) (.branch 651 (.branch 589 (.leaf (371240,3,[35328,74280,264224])) (.branch 620 (.leaf (433158,3,[35840,136198,264196])) (.leaf (340013,3,[4101,73769,262180])))) (.branch 682 (.leaf (405558,3,[8240,135190,262180])) (.branch 713 (.leaf (239128,3,[34304,74264,132112])) (.leaf (235011,3,[34304,66049,136195])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK240 : vav 524287 3893 vgx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU240 : V 524287 3893 [4103,8248,16832,36352,66121,132242,264484] 8 := vh (Q:=3893) (M:=524287) (A:=[4103,8248,16832,36352,66121,132242,264484]) (K:=8) (target:=3893) (ngoal:=520394) (m60:=0xffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vgx) vgTreeOK240) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU242 : V 2047 121 vgA1 6 := va (Q:=121) (M:=2047) (A:=vgA1) (K:=6) (target:=121) (ngoal:=1926) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vfv : V 511 85 [7,56,73,292,448] 6 := va (Q:=85) (M:=511) (A:=[7,56,73,292,448]) (K:=6) (target:=85) (ngoal:=426) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU248 : V 2047 302 vgA1 6 := va (Q:=302) (M:=2047) (A:=vgA1) (K:=6) (target:=302) (ngoal:=1745) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU250 : V 2047 122 vgA1 6 := va (Q:=122) (M:=2047) (A:=vgA1) (K:=6) (target:=122) (ngoal:=1925) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vhy : V 2047 217 vgA1 6 := va (Q:=217) (M:=2047) (A:=vgA1) (K:=6) (target:=217) (ngoal:=1830) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vd1 : V 511 94 [7,56,146,292,448] 6 := va (Q:=94) (M:=511) (A:=[7,56,146,292,448]) (K:=6) (target:=94) (ngoal:=417) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU264 : V 2047 225 vgA2 6 := va (Q:=225) (M:=2047) (A:=vgA2) (K:=6) (target:=225) (ngoal:=1822) (m60:=268435455) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU267 : V 255 165 vgA0 5 := va (Q:=165) (M:=255) (A:=vgA0) (K:=5) (target:=165) (ngoal:=90) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vhz : V 255 149 vgA0 5 := va (Q:=149) (M:=255) (A:=vgA0) (K:=5) (target:=149) (ngoal:=106) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjb : V 255 177 vgA0 5 := va (Q:=177) (M:=255) (A:=vgA0) (K:=5) (target:=177) (ngoal:=78) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU277 : V 2047 1039 vgA2 6 := va (Q:=1039) (M:=2047) (A:=vgA2) (K:=6) (target:=1039) (ngoal:=1008) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU279 : V 2047 527 vgA2 6 := va (Q:=527) (M:=2047) (A:=vgA2) (K:=6) (target:=527) (ngoal:=1520) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
def vgy : va4 := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (204,3,[68,192])) (.branch 62 (.leaf (2570,3,[514,2560])) (.leaf (3822,6,[14,224,546,1092])))) (.branch 124 (.leaf (3822,6,[14,546,1092,3584])) (.branch 155 (.leaf (2570,3,[10,514])) (.leaf (204,3,[12,68]))))) (.branch 279 (.branch 217 (.leaf (3598,4,[514,1028,3584])) (.branch 248 (.leaf (3276,4,[192,1092,3072])) (.leaf (238,4,[34,68,224])))) (.branch 310 (.leaf (2730,4,[160,546,2560])) (.branch 341 (.leaf (49356,4,[192,16452,49152])) (.leaf (221,4,[17,68,208])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (43530,4,[2560,8706,40960])) (.branch 434 (.leaf (2827,4,[257,514,2816])) (.leaf (4095,7,[15,240,273,546,1092])))) (.branch 496 (.leaf (4095,7,[15,273,546,1092,3840])) (.branch 527 (.leaf (61166,7,[14,224,8738,17476,57344])) (.leaf (61166,7,[14,3584,8738,17476,57344]))))) (.branch 651 (.branch 589 (.leaf (2730,4,[10,160,546])) (.branch 620 (.leaf (3276,4,[12,1092,3072])) (.leaf (3598,4,[14,514,1028])))) (.branch 713 (.branch 682 (.leaf (2827,4,[11,257,514])) (.leaf (238,4,[14,34,68]))) (.branch 744 (.leaf (221,4,[13,17,68])) (.leaf (56797,6,[13,208,3328,4369,17476])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK281 : vav 65535 857 vgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU281 : V 65535 857 [15,240,3840,4369,8738,17476,61440] 8 := vh (Q:=857) (M:=65535) (A:=[15,240,3840,4369,8738,17476,61440]) (K:=8) (target:=857) (ngoal:=64678) (m60:=1152921504606846975) (guard:=0) (binit:=0) (lanes:=[]) (v2 (vb1 vgy) vgTreeOK281) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU283 : V 255 167 vgA0 5 := va (Q:=167) (M:=255) (A:=vgA0) (K:=5) (target:=167) (ngoal:=88) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU285 : V 2047 1294 vgA2 6 := va (Q:=1294) (M:=2047) (A:=vgA2) (K:=6) (target:=1294) (ngoal:=753) (m60:=vdj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU287 : V 255 98 vgA0 5 := va (Q:=98) (M:=255) (A:=vgA0) (K:=5) (target:=98) (ngoal:=157) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU289 : V 255 120 vgA0 5 := va (Q:=120) (M:=255) (A:=vgA0) (K:=5) (target:=120) (ngoal:=135) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU291 : V 255 163 vgA0 5 := va (Q:=163) (M:=255) (A:=vgA0) (K:=5) (target:=163) (ngoal:=92) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU296 : V 255 226 vgA0 5 := va (Q:=226) (M:=255) (A:=vgA0) (K:=5) (target:=226) (ngoal:=29) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU300 : V 2047 1569 vgA1 6 := va (Q:=1569) (M:=2047) (A:=vgA1) (K:=6) (target:=1569) (ngoal:=478) (m60:=268435455) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU302 : V 255 216 vgA0 5 := va (Q:=216) (M:=255) (A:=vgA0) (K:=5) (target:=216) (ngoal:=39) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vjc : V 255 212 vgA0 5 := va (Q:=212) (M:=255) (A:=vgA0) (K:=5) (target:=212) (ngoal:=43) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
lemma vgU307 : V 4095 857 [15,240,546,1092,2184,3840] 7 := va (Q:=857) (M:=4095) (A:=[15,240,546,1092,2184,3840]) (K:=7) (target:=857) (ngoal:=3238) (m60:=68719476735) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vb) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := vaf (Ms:=65514495808) (Ks:=10) (by decide +kernel) (vk rfl vgU9)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := vaf (Ms:=68719476672) (Ks:=12) (by decide +kernel) (vc 0x1f0620a10e012316418d1d020f24e2912d24814c45035425855c66136566956d4717758 vgU40 rfl)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := vaf (Ms:=66537905984) (Ks:=11) (by decide +kernel) (vk rfl vgU55)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := vaf (Ms:=64340865083) (Ks:=10) (by decide +kernel) (vk rfl vkb)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := vaf (Ms:=66521665405) (Ks:=10) (by decide +kernel) (vc 0x4318d20e2502912d265b7e1 vkb rfl)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := vaf (Ms:=66537656189) (Ks:=11) (by decide +kernel) (vk rfl vgU79)
abbrev vgExt2047 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := ve3 2047 6 vgExt2047 (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vde (L:=[(4258425737024,1232339712,10),(618487274304,68722918144,8),(2522219728941,275951681545,8),(4257402323005,550837157913,9),(2833604735936,619549074176,9),(3360694472256,1100736365056,8),(2243046673001,2200096997897,7)]) (by decide +kernel) (bc (vc 0x250680a90ea11b1631811e72022432842c531c35d39e3df4214624864e45075485895ca60b vgU91 rfl) (bc (vc 0x100530950d812514f1811d22022432962c4305368 vgU93 rfl) (bc (vc 0x4f0820c31271441901d221f2612a22e430536a vgU95 rfl) (bc (vc 0x690820c31041451951d621725829f2e13223633a43e54274684864ea vgU97 rfl) (bc (vc 0x2a05009f0e01251681811c22032442a12e2305346387 vgU107 rfl) (bc (vc 0x1d0620a30e411915c1811de21f2422832c432936a vgU109 rfl) (bc (vc 0x5f08c0c212a1431841e2224245 vgU111 rfl) vb))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := vaf (Ms:=32220243870) (Ks:=10) (by decide +kernel) (vk rfl vgU122)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := vaf (Ms:=vet) (Ks:=11) (by decide +kernel) (vk rfl vgU131)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := vaf (Ms:=vgb) (Ks:=9) (by decide +kernel) (vk rfl vij)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := vaf (Ms:=91542) (Ks:=7) (by decide +kernel) (vk rfl vcq)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := vaf (Ms:=91542) (Ks:=7) (by decide +kernel) (vc 4611974947473 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := vaf (Ms:=31625054045) (Ks:=9) (by decide +kernel) (vc 0x130940d611718d20e25029165b7e1 vij rfl)
abbrev vgExt3071 : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,viq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := ve3 3071 12 vgExt3071 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = vf5 then viq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vde (L:=[(68719476752,16,2),(549760008192,4194304,2),(62053687550862,68719518472,8),(137438954496,137438953472,2),(274877972480,274877906944,2),(14362420969475,8864829276161,6),(1099780063232,1099511627776,2),(27075475407232,9345849884928,6),(23158547546117,17660922298369,6),(53120155566092,17660905553928,6),(96757029102998,5251344,8),(96757023334422,17592186052624,6),(96757023245718,26388279066896,6),(109978425753600,105554341003264,6),(109978425755200,109952387514880,7)]) (by decide +kernel) (bc (vc 20581 vg0 rfl) (bc (vc 94312 vg0 rfl) (bc (vc 0x2e0410820c31101651ad1c42052462a62e732c347388 vgU150 rfl) (bc (vc 155723 vg0 rfl) (bc (vc 159825 vg0 rfl) (bc (vc 0x990da1251691ab1ec vi3 rfl) (bc (vc 168029 vg0 rfl) (bc (vc 0x2d0490940d51261681ac1c1 vgU157 rfl) (bc (vc 0x590820db1251691ab1ed vi3 rfl) (bc (vc 0xf0500810c21251671ad1ee vgU160 rfl) (bc (vc 0x2c04d0ed10815119710e20426f2892d405510b381 vgU162 rfl) (bc (vc 0xe0810cf1031511ad1ec22f vgU164 rfl) (bc (vc 0x2d0480820ef14b1ac089 vgU166 rfl) (bc (vc 0x2b05909f0ee11c1621af1dd223 vgU168 rfl) (bc (vc 0x2b05909d0df12e15c1831e222f2472e3 vgU170 rfl) vb))))))))))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := vaf (Ms:=vgs) (Ks:=8) (by decide +kernel) (vk rfl vi4)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := vaf (Ms:=251720640) (Ks:=8) (by decide +kernel) (vk rfl vhx)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := vaf (Ms:=vgb) (Ks:=9) (by decide +kernel) (vk rfl vgU185)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := vaf (Ms:=62415) (Ks:=8) (by decide +kernel) (vc 0x90470880ca04f08d00e0d009b01905a0dc vhx rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := vaf (Ms:=62415) (Ks:=8) (by decide +kernel) (vc 0x90480870ca09b05a0190dc30f vhx rfl)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := vaf (Ms:=62415) (Ks:=8) (by decide +kernel) (vc 1719497502940 vhx rfl)
set_option maxRecDepth 10000 in
lemma sol3583 : root 3583 := vaf (Ms:=16106189775) (Ks:=9) (by decide +kernel) (vk rfl vgU195)
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := vaf (Ms:=7516221888) (Ks:=7) (by decide +kernel) (vc 0x4708d11f1c32052a034938b421 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := vaf (Ms:=117469632) (Ks:=7) (by decide +kernel) (vc 0x4708d1191c320529a34938b41b vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := vaf (Ms:=16110120975) (Ks:=9) (by decide +kernel) (vc 0x1905a09d0dc391517823 vij rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := vaf (Ms:=29127) (Ks:=7) (by decide +kernel) (vc 0x904808b10118330f311 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := vaf (Ms:=352322901) (Ks:=7) (by decide +kernel) (vk rfl vim)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := vaf (Ms:=29127) (Ks:=7) (by decide +kernel) (vc 0xe04f0911011821c3205287308 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3839 : root 3839 := vaf (Ms:=520222687) (Ks:=10) (by decide +kernel) (vk rfl vi8)
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := vaf (Ms:=7516221888) (Ks:=7) (by decide +kernel) (vc 0x4d0a111f18818b345383420 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := vaf (Ms:=117469632) (Ks:=7) (by decide +kernel) (vc 0x4d09b11918818b34538341a vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := vaf (Ms:=1864135) (Ks:=8) (by decide +kernel) (vc 0x906108f1881a000e25330701f08d3d54e2 vi4 rfl)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := vaf (Ms:=1863687) (Ks:=7) (by decide +kernel) (vc 0x1905b09d11518d20e28f4814c3 vim rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := vaf (Ms:=29127) (Ks:=7) (by decide +kernel) (vc 0x904b08810118f09110e047303 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := vaf (Ms:=29127) (Ks:=7) (by decide +kernel) (vc 0xe05108f10118818b302 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol3967 : root 3967 := vaf (Ms:=520222687) (Ks:=10) (by decide +kernel) (vc 0x4318d1cf20e25029165b vi8 rfl)
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := vaf (Ms:=11811205824) (Ks:=7) (by decide +kernel) (vc 0x1008d10e19b1dd21f2592a01a2 vim rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := vaf (Ms:=14176801600) (Ks:=8) (by decide +kernel) (vk rfl vin)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := vaf (Ms:=11814089408) (Ks:=8) (by decide +kernel) (vc 0x18d1cf20e2504994db55c7e1 vin rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := vaf (Ms:=29127) (Ks:=7) (by decide +kernel) (vc 85504785 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := vaf (Ms:=29127) (Ks:=7) (by decide +kernel) (vc 5783493910754026125 vcq rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := vaf (Ms:=11811205835) (Ks:=8) (by decide +kernel) (vc 0x1905b0dc18d1cf20e2507e1 vin rfl)
set_option maxRecDepth 10000 in
lemma sol4031 : root 4031 := vaf (Ms:=33286125504) (Ks:=9) (by decide +kernel) (vk rfl vgU226)
set_option maxRecDepth 10000 in
lemma sol4063 : root 4063 := vaf (Ms:=vgs) (Ks:=8) (by decide +kernel) (vk rfl vgU229)
set_option maxRecDepth 10000 in
lemma sol4079 : root 4079 := vaf (Ms:=16357848000) (Ks:=9) (by decide +kernel) (vk rfl vja)
set_option maxRecDepth 10000 in
lemma sol4087 : root 4087 := vaf (Ms:=392000983) (Ks:=10) (by decide +kernel) (vk rfl vgU234)
set_option maxRecDepth 10000 in
lemma sol4091 : root 4091 := vaf (Ms:=119304647) (Ks:=9) (by decide +kernel) (vk rfl vgU236)
set_option maxRecDepth 10000 in
lemma sol4093 : root 4093 := vaf (Ms:=25082033623) (Ks:=10) (by decide +kernel) (vk rfl vgU238)
set_option maxRecDepth 10000 in
lemma sol4094 : root 4094 := vaf (Ms:=16106189775) (Ks:=9) (by decide +kernel) (vc 1719497502940 vja rfl)
abbrev vgExt4095 : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,viq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := ve3 4095 12 vgExt4095 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = 17452565520 then 70386196743184 else if w = vf5 then viq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vde (L:=[(58205400257357,3441417,8),(22746148110661,68720787713,6),(1305955271761,137455730705,6),(1786996065344,137460187136,6),(893354528773,274879217665,6),(44873820971018,549757952008,6),(44461501489802,68719518216,6),(23295986499909,206175207681,6),(1443394293777,274894684177,6),(14637298888707,343614169089,6),(1305955271761,1236967358481,6),(1718327705620,1168236347408,6),(24400782950725,207232172289,6),(1443394293777,1374406311953,6),(15739981410307,344671133697,6),(2553358098442,2267742773256,6),(2418066588428,2267742733064,6),(30992484008391,206158430465,6),(48378511667904,4398046552576,6),(13812615610371,9345849098241,5),(14362420969475,8864829276161,5),(15465103491075,8865886240769,5),(13400297963715,9002251452417,5),(30786327413184,13194140844288,6),(57174604697613,17592186077193,6),(48378511622859,13194139533833,6),(59937345765376,35185449238528,6),(112245749055513,35185445830681,6),(2695092036494,68719518472,8),(41859825008649,37384469086217,5),(50864223989760,39583492382720,6),(22402549436736,4672924418304,5),(13606456406208,4810363379712,5),(46465103732736,37383395385344,5),(23158547546117,17660922298369,5),(24263343996933,17661979262977,5),(22333829959685,17935783428097,5),(22402549436736,22265110462720,5),(96757029011478,26388284309520,6),(109978425753600,105554341003264,6),(13675175882947,13194139541505,6),(13606456406208,13331578494976,5),(14431140446400,13331595264000,5),(15533822968000,13332652228608,5),(481036366279,481036345601,7)]) (by decide +kernel) (bc (vc 0x650820c312816e1841e72052462952d63073663883c942b46d48a vgU240 rfl) (bc (vc 0x650820e81131551831e620426b2ad vgU242 rfl) (bc (vc 0x650a60d910314b1841e921d vfv rfl) (bc (vc 0x130680970d912614b1841e921d vfv rfl) (bc (vc 0x70680890cd12714f0131e5095 vfv rfl) (bc (vc 0x1004108e0c21141561a51e722826c2ae vgU248 rfl) (bc (vc 0x2c0410a60c210e1501a51c32272442ae vgU250 rfl) (bc (vc 0x650820e911915b1831e620426b2ad vhy rfl) (bc (vc 0x650a70cd1031511991e921d vfv rfl) (bc (vc 0x8d0ce11915a1a51e722926b2ac vhy rfl) (bc (vc 0x20250990e910315d1881a620b vd1 rfl) (bc (vc 0x280570860e50951a91dd21b vd1 rfl) (bc (vc 0x650820ea11f1611831e620426b2ad vhy rfl) (bc (vc 0x20250990e910315d1a71cd211 vd1 rfl) (bc (vc 0x8d0ce11f1601a51e722a26b2ac vhy rfl) (bc (vc 0x2704608e0c50e50501aa1e2220 vd1 rfl) (bc (vc 0x2604a0860c50e50a11aa1e2203 vd1 rfl) (bc (vc 0xe512616b1841c520626c2ad vgU264 rfl) (bc (vc 0x1006e08a0cd12b14e1861c91ec vfv rfl) (bc (vc 0x930d41251681ab1ec vgU267 rfl) (bc (vc 0x990da1251691ab1ec vhz rfl) (bc (vc 0x9f0e012516a1ab1ec vhz rfl) (bc (vc 0xab0ec1251661831c4 vjb rfl) (bc (vc 0x2d0550940eb11316c1861c91c3 vd1 rfl) (bc (vc 0x706e08408112d14f0901eb20d vfv rfl) (bc (vc 0x504808a0c202e16c1860c90eb vd1 rfl) (bc (vc 0x130550960df1211621a81ea22b26d2ae vgU277 rfl) (bc (vc 0x5f0a20c21031631a51ea22b26e2af vgU279 rfl) (bc (vc 0x250c11201661aa1c62072452a12e732234a38b3c9 vgU281 rfl) (bc (vc 0x6209f0c212516a1ab1ee vgU283 rfl) (bc (vc 0xd04e0900df1201621a71ea22b26c2ae vgU285 rfl) (bc (vc 0x2b04908d0cf1261671811ed vgU287 rfl) (bc (vc 0x2b06c08d0ce1261671811c2 vgU289 rfl) (bc (vc 0xe0500a00e212716a1ac1ee vgU291 rfl) (bc (vc 0x590820db1251691ab1ed vhz rfl) (bc (vc 0x5f0820e112516a1ab1ed vhz rfl) (bc (vc 0x4d0820cf1251671ab1ed vjb rfl) (bc (vc 0x2b04908d0cf1261671811ed vgU296 rfl) (bc (vc 0x2f0490860ed1031151ac1d4057 vd1 rfl) (bc (vc 0x2b05909f0ee11c1621af1dd223 vd1 rfl) (bc (vc 0xa50e610d14e1831c422726b2ac vgU300 rfl) (bc (vc 0x2b06c08d0ce1261671811c2 vgU302 rfl) (bc (vc 0x2b06c0990da1261691811c2 vjc rfl) (bc (vc 0x2b06c09f0e012616a1811c2 vjc rfl) (bc (vc 0x402512616718818620724e28f2cd vgU307 rfl) vb))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vcr vd 13 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vb)))))))))))))))))))))))))))))))))))))))))))))))))
def vg2 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[5,7]⟩,⟨.or,[4,12]⟩,⟨.not,[12]⟩,⟨.and,[9,14]⟩,⟨.or,[2,6]⟩,⟨.and,[13,16]⟩,⟨.or,[1,3]⟩,⟨.or,[0,3]⟩,⟨.and,[8,18]⟩,⟨.or,[10,16]⟩,⟨.and,[19,21]⟩,⟨.or,[15,22]⟩,⟨.or,[20,23]⟩,⟨.or,[17,24]⟩],25⟩
end PEqualNP.Outside.V_meta_125251__k14_aux
theorem PEqualNP.Outside.V_meta_125251__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1232380697 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1232380697 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125251__k14_aux.vg2, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125251__k14_aux.vg2], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125251__k14_aux.lower PEqualNP.Outside.V_meta_125251__k14_aux.vgAll C hf rb hr
