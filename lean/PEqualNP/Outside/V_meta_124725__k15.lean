import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_124725__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbh : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbh k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbh k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbh k (insert z av))
def vai : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vai u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vai u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vai u (insert z av0) av)
def vgw (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vba (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgw bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vm : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vba bop uop s z s' ∧ vm zs s'
variable {bop uop goal}
theorem vb6 {k n : ℕ} {av : Finset α} (h : vbh bop uop goal k av) (hle : k ≤ n) :
    vbh bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vb2 {k : ℕ} {av1 av2 : Finset α} (h : vbh bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbh bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va4 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vai bop uop u av0 av1) (hsub : av2 ⊆ av1) : vai bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vdy {u m : ℕ} {av0 av : Finset α}
    (hr : vai bop uop u av0 av) (hb : vbh bop uop goal m av) :
    vbh bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vb2 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vb8 {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av) :
    vai bop uop (u + 1) av0 av := Or.inl h
theorem vcm {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vcn {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vai bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vai bop uop u av0 s) (hs : vba bop uop s z s') :
    vai bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va4 (vcm hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va4 (vcn hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdd {k : ℕ} {av : Finset α} (h : vbh bop uop goal k av) :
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
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vb2 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vb2 hb hsub⟩)
theorem v9 {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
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
theorem vbx (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v9 htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vdj (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgw bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbb : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdj bop uop ls s z s' ∧ vbb z zs s'
variable {bop uop goal}
theorem vp {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbb bop uop goal ls zs s) :
    vm bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vba bop uop s0 z1 s1) (h2 : vba bop uop s1 z2 s2)
    (hnot : ¬ vdj bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vba bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vba bop uop s0 z2 sm ∧ vba bop uop sm z1 s2) := by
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
def ved : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ ved xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : ved xs ys) :
    ved (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ ved ys xs := by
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
  | z :: zs, s0, s => ∃ sm, vba bop uop s0 z sm ∧ v3 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : v3 bop uop q s1 s2) :
    v3 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vba bop uop s1 z s2) :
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
    vai bop uop p.length av0 s := by
  have h0 : vai bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vai bop uop u av0 s1 → v3 bop uop p s1 s2 → vai bop uop (u + p.length) av0 s2 := by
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
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vm bop uop goal ys s') → ¬ ved ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v3 bop uop pfx s0 s →
      vm bop uop goal sfx s →
      vbb bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdj bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v3 bop uop prev_rev.reverse s0 s_prev ∧ vba bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v3 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v3 bop uop L s_cur s_prev ∧ vba bop uop s_prev z1 s := by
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
              change ∃ sm, vba bop uop s_cur u sm ∧ v3 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vai bop uop prev_rev.reverse.length av0 s' :=
            va4 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vm bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbh bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbh bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vdy hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdd hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vm bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : ved ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v3 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdf {k : ℕ} {av0 : Finset ℕ} (h : vbh bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbb bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdd h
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
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vak {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vgu {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vab (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vem (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def vf (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vc4 (x l : ℕ) : vf x l = (x / 64 ^ l) % 64 := by
  unfold vf
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vx (x : ℕ) : vf x 0 = x % 64 := by rw [vc4]; simp
lemma vw (x l : ℕ) : vf x (l + 1) = vf (x / 64) l := by
  rw [vc4, vc4, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vas (x y l : ℕ) : vf (x &&& y) l = vf x l &&& vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbw (x y l : ℕ) : vf (x ||| y) l = vf x l ||| vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb3 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, vf x l + vf y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, vf (x + y) l = vf x l + vf y l := by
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
    have htail : ∀ l < L, vf (x / 64) l + vf (y / 64) l < 64 := fun l hl => by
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
    (∀ l < L, vf y l ≤ vf x l) →
    x - y < 64 ^ L ∧ ∀ l < L, vf (x - y) l = vf x l - vf y l := by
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
    have htail : ∀ l < L, vf (y / 64) l ≤ vf (x / 64) l := fun l hl => by
      simpa [vw] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, vf b l ≤ vf a l) → b ≤ a := by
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
def v2 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v2 K rest
lemma vae : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vj L = vj L ↔ ∀ l < L, 32 ≤ vf x l) := by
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
    v2 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (v2 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v2], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v2
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vx]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vw]
        have hdiv : ((32 + K - p.2) + 64 * v2 K rest) / 64 = v2 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vah {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vgc {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma ve8 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma vav {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vq (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vgp (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vr (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v5 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbd {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vat {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vb9 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vq M' av (a &&& M')) (hb : vq M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vq M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vr] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vr]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v5] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vat (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vca {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vq M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vq M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbd hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vg (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vv (M' w : ℕ) : vg M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vg; simp
theorem vaj {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vm (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vq M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vg M' w = true)).card ≤ zs.length ∧
        vbh (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vg M' target = false := by
      cases h : vg M' target
      · rfl
      · rcases (vv M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vg M' w = true) = ∅ := by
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
    have hinv_rest : ∀ w ∈ rest, vq M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vg M' w = true)).card ≤
          (rest.filter (fun w => vg M' w = true)).card +
          (if vg M' a = true then 1 else 0) + (if vg M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vg M' w = true))
          (rest.filter (fun w => vg M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vg M' w = true)).card ≤
            (if vg M' a = true then 1 else 0) + (if vg M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vg M' w = true)).card =
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vg M' a = true → vg M' b = true → vg M' z = true := by
        intro hfa hfb
        rw [vv] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vr]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v5]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vg M' a = true ∨ vg M' b = true ∨ vg M' z = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vv M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v5, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v5, h1, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v5, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v5, h1, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vg M' a <;> cases hfb : vg M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vg M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vg M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vg M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vb9 av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' (insert (z &&& M') av) (w &&& M') := by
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
      have hflat_eq : vg M' z = vg M' a := by
        rw [hzeq, Bool.eq_iff_iff, vv, vv, vbd hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vg M' w = true)).card ≤
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vg M' a = true then {a} else ∅)
          (rest.filter (fun w => vg M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vg M' w = true)).card =
          (rest.filter (fun w => vg M' w = true)).card + (if vg M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vg M' a = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases (vv M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vca hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vq M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vdl (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vdv {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v7 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdl, vdv]
lemma v6 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdl, vdv]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v7, v7, v7]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v7, v7, v7]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v6, v6, v6]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v6, v6, v6]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v7, v7]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v6, v6]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vaw (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcg (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vaw M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vaw, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem vfd (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbz (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgs (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vfa (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgs ls a b s = true := by
  unfold vgs; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vfa ls a s = true := by
  unfold vfa; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def v0 (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbl (d : Bool) : v0 d [] = 0 := rfl
theorem vap (d : Bool) (w : W) (ws : List W) : v0 d (w :: ws) = (wsep d w) ||| v0 d ws := rfl
theorem vek (d : Bool) (l1 l2 : List W) : v0 d (l1 ++ l2) = v0 d l1 ||| v0 d l2 := by
  induction l1 with
  | nil => simp [vbl]
  | cons x xs ih => simp [vap, ih, Nat.or_assoc]
theorem vcf (d : Bool) (ws : List W) (r : ℕ) :
    (v0 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbl]
  | cons w ws ih => simp [vap, ih]
def vbs (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (v0 true tl) (fun suf =>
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
def vc2 (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbs m60 ws 0 0) true (Nat.beq (v0 false ws) m60)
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
def va1 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vdw {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va1 cell z ws = true := by
  unfold va1; simp only [brec, memW_eq]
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
theorem vjj (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vcc (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vc3 (target : ℕ) (ws : List W) : vcc target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vcc]; rfl
    | cons _ _ => simp [vcc]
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
theorem vjh (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcs (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vc2 m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v0 false c) m60))
    chkT
def vk9 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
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
def vla (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vk9 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va1 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vla cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgs ls a.tt b.tt tt)
def vij (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vik (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vij cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vlb (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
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
def vlc (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vlb m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va1 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vlc cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfa ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgv (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vcc target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vik cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vik cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v0 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vfs (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcc target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbn target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcu cell target ngoal ws)
            (fun k2 _ => vgv cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb5 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v0 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vc2 m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vf4 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcs m60 chkT chkS next ls pz c = (vb5 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcs vb5; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v0 false c) m60 <;> cases vc2 m60 c <;> simp
def va9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgs ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va1 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v0 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb5 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb5 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb5 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb5 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbc (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    va9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    va9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbc cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vao (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbc cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vao cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcd (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfa ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va1 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v0 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb5 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb5 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vge (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcd cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vge cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vgd (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v0 false st0.ws) m60 then vao cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vao cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vge cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdi {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vje (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (va9 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vla vk9 va9 rOfW
  simp only [vfd, brec, vjj, vbz, vf4]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgs ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va1 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdi, hd, Bool.and_assoc]
  · cases vgs ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va1 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdi, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vij cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbc cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vij cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vfd, brec, brec, ih, vje, vje]
    simp only [vbc, List.any_append]
    cases (va9 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (va9 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vik cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vao cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vik cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vij cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vfd, brec, ih, bInner_eq]
    simp only [vao, List.any_append]
    cases (vbc cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcd cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vlc vlb vcd
  simp only [vfd, brec, vjj, vbz, vf4]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfa ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va1 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdi, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vge cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vge, List.any_append]
    cases (vcd cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vgg (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgv cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vcc target st0.ws || (vgd cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgv vgd
  simp only [vfd, vbz, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v0 false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va6 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v0 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vc2 m60 l else true)
end FastEval
section Soundness
def vdh (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, vf x l ≤ 1 ∧ (vf x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdh w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdh w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdh w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdh w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vac {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdh w.c lanes.length (fun l => vg (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vav hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbw]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vgc ha1 hb1
  refine ⟨h1, fun he => (vv _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vay {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v7, v6]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbk {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v7, v6]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va5 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v7, v6]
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
  · rw [vr, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨vav ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbw]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vgc u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vah ha.hb.1, fun l hl => ?_⟩
    rw [vas]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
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
  · rw [v5, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vah ha.ha.1, fun l hl => ?_⟩
    rw [vas]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v5, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vav ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbw]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vgc u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v5]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vat (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v7, v6]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbd (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbd (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      vf (a.c &&& b.c) l ≤ vf zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vas, vbw]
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
lemma vdu (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma vaa {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v0 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcf, Nat.testBit_two_pow_sub_one]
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
lemma vam {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v0 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v9 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcf, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbx (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdu M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vay (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vay (hwf w hw)] at hwr; simp [hr] at hwr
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
    have htcard := v9 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vbx (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdu M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdu M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vdu M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vbx (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdu M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vc6 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v0 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vab, vab]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcf, Nat.testBit_two_pow_sub_one]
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
      vbs (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, vab]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v0 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbs (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbs (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbs (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbs (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vfd, brec]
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
        rw [vab, Nat.testBit_lor, vay hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vab, Nat.testBit_lor, vy, vbk hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vab, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vab, Nat.testBit_lor, vay hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [vab, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbk hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [vab, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, vab, Nat.testBit_lor, vay hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbk hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vc6 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [vab, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vab, Nat.testBit_lor, vay hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vab, Nat.testBit_lor, vy, vbk hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vc6 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbz, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vc6 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vc6 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma va8 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vc2 (2 ^ pairs.length - 1) ws = true := by
  unfold vc2; rw [brec]
  by_cases h0 : Nat.beq (v0 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v9 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vam hp hnd hwf h (Nat.le_refl _) (by omega)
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
    obtain ⟨a, rfl, ha⟩ := vak hnd h
    simp [vbn, vbz, ha]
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
        · rcases hz.1 with he | he <;> simp [vbn, vbz, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbn, vbz, Bool.or_eq_true, Nat.beq_eq, vy]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbn, vbz, Bool.or_eq_true, Nat.beq_eq, vab]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vak hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbn, vbz, hx, hae]
lemma vcl {M target : ℕ} {zs : List ℕ} {ws : List W}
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
          simp only [vbn, vbz, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vcu, vfd, vbz, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbn] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v9 h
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
            simp [vcu, vbz, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vcu, vfd, vbz, Bool.or_eq_true, Nat.beq_eq, vy, vab, vem]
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
            simp only [vcu, vfd, vbz, Bool.or_eq_true, Nat.beq_eq, vy, vab]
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
def vl (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => vf w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vl ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vl]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vac hwf_w).2 l hl
    simp only [vl, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vg (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vl at iht; omega
    · have hc0 : vf w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbf (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    vf pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vai (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vq M_l av (w.tt &&& M_l)) ∧
      vf pz l + lb_l + vl ws l = 32 + u + k
lemma va2 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbf avM_fn lanes k pz ws)
    (htr : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vj lanes.length = vj lanes.length := by
  rw [vae lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vq (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vaj hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vdy hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb6 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ va9 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ va9 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbc cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbc, List.mem_append, List.reverse_nil, vbl, vab, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbc, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vap, vab, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ va9 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ va9 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vao cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vao, List.mem_append, List.reverse_nil, vbl, vab, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vao, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vap, vab, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcd cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v0 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vge cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vge, List.mem_append, List.reverse_nil, vbl, vab, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vge, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vap, vab, Nat.or_assoc] using hc
lemma vdz {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vl l1 l = vl l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbf avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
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
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧
      vf pz0 l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l) := by
  have hac_bl := vac hwf_a
  have hbc_bl := vac hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vah hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vav (vav hwf_a.ha.1 hwf_b.ha.1) (vah hwf_a.hb.1)
    · exact vav (vah hwf_a.ha.1) (vav hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, vf nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vas, vbw]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, vf (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vas]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve8 h1 h2).1
  have hadd := vb3 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vi lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, vf ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ vf ((pz + (a.c &&& b.c)) - nw.c) l ∧
      vf ((pz + (a.c &&& b.c)) - nw.c) l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : vf (a.c &&& b.c) l ≤ vf nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vq M_l av' (w.tt &&& M_l)) ∧
        vf ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = vf a.c l + vf b.c l + vl r l := by
      rw [vdz hperm l]; simp only [vl, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vl (nw :: r) l = vf nw.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : vf a.c l = 0 ∧ vf b.c l = 0
    · rcases vb9 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vb8 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vas, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcm hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vas, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : vf a.c l = 1 ∨ vf b.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v5, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v5, h1, Nat.or_comm, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vv _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v5, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v5, h1, vat (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vas] at hpz0_eq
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
    have hsc : vl (nw :: b :: r) l = vf b.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vl (nw :: a :: r) l = vf a.c l + vl (nw :: r) l := by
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
    have hsc : vl (nw :: a :: b :: r) l = vf a.c l + vf b.c l + vl (nw :: r) l := by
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
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbf avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧ vf pz0 l = vf pz l - vf a.c l) := by
  have hac_bl := vac hwf_a
  have hsub0 := vi lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vai (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vq M_l av' (w.tt &&& M_l)) ∧
        vf (pz - a.c) l + lb_l + vl (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vl ws l = vf a.c l + vl r l := by
      rw [vdz hperm l]; simp only [vl, List.map_cons, List.sum_cons]
    have hsum_nwr : vl (nw :: r) l = vf a.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : vf a.c l = 0
    · rcases vca (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vb8 hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcn hr_av ha' hz', ?_, by omega⟩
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
    · have hca1' : vf a.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbd (hL_sub _ hmem)]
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
    have hsc : vl (nw :: a :: r) l = vf a.c l + vl (nw :: r) l := by
      simp only [vl, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vf6 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbf avM_fn lanes (k + 3) pz ws)
    (hpor : vbb (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vgd M (2 ^ pairs.length - 1) (vj lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbf avM_fn lanes (k + 2) c.pz c.ws ∧
        vbb (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vp hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vp htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v9 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ vf pz l :=
      (vae lanes.length pz hinv.1).mp (va2 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vj lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb5 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb5; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := va8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vam hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → v0 d cws = m60) →
          ∃ c ∈ vao M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbf avM_fn lanes (k + 2) c.pz c.ws ∧
              vbb (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : va1 M z ws = true :=
          vdw hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgs ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hcpz_gd : cpz &&& gd = gd := va2 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vae lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vae lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : vf cpz l ≤ vf pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vac hwf_a; have hbc_bl := vac hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ vf pz0 j := by
              intro j hj
              have hq : vf pz0 j + vf nw.c j = vf pz j + vf (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vac hwf_nw).2 j hj |>.1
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
        have hcut : v0 d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post) = v0 d r := by
          simp [r, vek, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ va9 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) r post isOr := by
          unfold va9
          have hpor' : vgs ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vy, vab, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va1 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v0 d r := by
            rw [hbase_cut, vab, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) (v0 d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| v0 d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vy, vab, vem] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v0 d r) m60 = true := by simpa [Nat.beq_eq, vap] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vap, vap]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v0 d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vap, vap]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v0 d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vao M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vao M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vgd; simp only [vjh]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v0 false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vam hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgu hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgp M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vam hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgu hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => vaa hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgp M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => vaa hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va1 M z ws = true :=
        vdw hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vfa ls a.tt z = true := porOk1_of ls a.tt z (by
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
      have hcpz_gd : cpz &&& gd = gd := va2 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vae lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vae lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vac hwf_a
          have hsa := vi lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v0 true cws = m60 := vaa hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post) = v0 true r := by
        simp [r, vek]
      have hun : ⟨z, cpz, cws⟩ ∈ vcd M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v0 true l0)) r post := by
        unfold vcd
        have hpor' : vfa ls a.tt (Nat.xor M a.tt) = true := by simpa [vem, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va1 M (Nat.xor M a.tt) ws = true := by simpa [vem, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post)) a.s1 = wsep true nw ||| v0 true r := by
          rw [hbase_cut, vab, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v0 true r) m60 = true := by simpa [Nat.beq_eq, vap] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vge M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vge M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vgd; simp only [vjh]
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
      vbb (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vfs M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vfs, vc3, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbo hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcl hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgv M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vfs M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws = true
        have hst := vgg M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vfs M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vc3, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf6 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vaq (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vaq tt rest
def var (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * var tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdh (vaq tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vaq], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vaq
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vaq tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vaq tt rest) / 64 =
            vaq tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdh (var tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [var], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold var
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * var tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * var tt rest) / 64 =
            var tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vee {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (sumC ws) l = vl ws l ∧ vl ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vl, vc4], by simp [vl]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vac hwf_w
    have hadd := vb3 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change vf (w.c + sumC rest) l = vf w.c l + vl rest l ∧
      vf w.c l + vl rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vh : ℕ := 3469223224
lemma vgq : vd = 2 ^ NM - 1 := by decide +kernel
lemma vad (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vgq, Nat.testBit_two_pow_sub_one]
def vii : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdt : List (List Bool) := vii.map oneRow
def vbu : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbu.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vcr (M k : ℕ) : Prop := ¬ vbh (bopM M) (uopM M) (vh &&& M) k (avM M)
def vej (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vaq w.tt lanes) && Nat.beq w.b (var w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vaq w lanes
  let b := var w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va7 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va7 xs acc else va7 xs (x :: acc)
lemma vec {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vej M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vej at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vy, vab, vem] at h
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
theorem vag (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vdl, getD_map_row]
theorem vfc {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vfb {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem ve9 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vh7 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vag, vag, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfc h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfb (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vag, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfc h)]; exact hi)
  · rw [vfb (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vag, vfb (by omega)]; rfl
lemma vgr {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vim {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vh8 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vcb {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vag, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfc h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vq vd av (beh W i))
    (g : Gate) (hg : vh8 g) :
    ∃ z, (vq vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [vad]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [vad]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vcb hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vcb hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vcb hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vcb hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vag, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vcb hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vag, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vcb hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vag, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vcb hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vgr (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vgr (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vag, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vcb hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vim (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vim (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vag, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vcb hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vag, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfe (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfe gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfe]
  | cons g gs ih => intro W; show vfe gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vh8 g)
    (ht0 : vh ≠ 0) (ht1 : vh ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vq vd av (beh W i)) → ∀ o, beh (vfe gs W) o = vh →
      vbh (bopM vd) (uopM vd) vh gs.length av := by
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
    · have hinv' : ∀ i, vq vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vh7 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vq vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vh7 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vq vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vh7 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdt.length = NM := by decide +kernel
lemma vjg : ∀ w ∈ vdt, w.length = 12 := by decide +kernel
lemma vb4 : vh ≠ 0 ∧ vh ≠ vd ∧ vh &&& vd = vh := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdt i
    Nat.beq x 0 || Nat.beq x vd || (vbu.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vii.map (fun p => (3469223224 : ℕ).testBit (6 * p.1.val + p.2.val))) = vh := by decide +kernel
def vau (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vau i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vau]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vau, if_pos h] using h
    · simp only [vau, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vau, if_pos h] using h.symm
    · simp only [vau, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vau
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vo : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vau i j (vo xs w)
def vce : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vce xs)
theorem vax (xs : List (Nat × Nat)) (w k : Nat) :
    (vo xs w).testBit k = w.testBit (vce xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vo xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vce xs).surjective k
  simpa only [vax] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vo xs (a &&& b) = vo xs a &&& vo xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vax, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vo xs (a ||| b) = vo xs a ||| vo xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vax, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vo xs (a ^^^ b) = vo xs a ^^^ vo xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vax, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vo xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vax]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbh (bopM m) (uopM m) g k s →
    vbh (bopM (vo xs m)) (uopM (vo xs m))
      (vo xs g) k (s.image (vo xs)) := by
  let f := vo xs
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
  ¬ vbh (bopM M) (uopM M) (vh &&& M) k (avMA M A)
def vdx : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vdx xs (am / 2) else vdx xs (am / 2)
def inpA (am : ℕ) : List ℕ := vdx vbu am
theorem subRefute_of_all {M k : ℕ} (h : vbg M vbu k) : vcr M k := h
def vds (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbb (bopM M) (uopM M) (vh &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vds M A K []) :
    vbg M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdf hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vdk (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbi (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vaw M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va7 raw []).map (mkW pairs lanes)
def vc1 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vej M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def veb (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vc1 M target ngoal m60 guard binit K lanes inpw A =
      (veb M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vej M (vaw M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vct : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va7 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va7]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va7, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va7, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vde : ∀ (xs acc : List ℕ), acc.Nodup → (va7 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va7]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va7, if_pos hc]; exact ih acc h
    · rw [va7, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vc5 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbi M target lanes A).map W.tt =
      va7 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vf5 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vej M pairs lanes (mkW pairs lanes y) = true := by
  have e : vej M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vaq y lanes) (vaq y lanes) && Nat.beq (var y lanes) (var y lanes) &&
      Nat.beq (Nat.lor (vaq y lanes) (var y lanes))
        (Nat.lor (vaq y lanes) (var y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vby {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbi M target lanes A) :
    ∃ x ∈ A, w = mkW (vaw M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbi, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vct _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : veb M target ngoal m60 guard binit K lanes = true) :
    vc1 M target ngoal m60 guard binit K lanes (vbi M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vc5]; exact vde _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vby hw
    exact vf5 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbi M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vc5]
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
    obtain ⟨x, hx, rfl, _, _⟩ := vby hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgx : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgx n (Nat.div h 4096)
abbrev vio (h : ℕ) : List (ℕ × ℕ) := vgx 96 h

theorem vbm : ∀ (L : List ℕ) (am : ℕ), (vdx L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vdx]
    split_ifs
    · exact (vbm xs (am / 2)).cons₂ x
    · exact (vbm xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbu.map (· &&& vd)).Nodup := by decide +kernel
def vjf (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vh Ms) 0 &&
  !Nat.beq (Nat.land vh Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vaz {Ms Ks K m : ℕ} (h : vjf Ms Ks K (inpA m) = true) (hL : vbg Ms (inpA m) Ks) :
    vds vd (inpA m) K (inpA m) := by
  unfold vjf at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vh &&& Ms ≠ 0 := fun he => by simp [vy, he] at ht0b
  have ht1 : vh &&& Ms ≠ Ms := fun he => by simp [vy, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vp hpor
  have hinv : ∀ w ∈ S, vq Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := vaj (M := vd) (M' := Ms)
    (target := vh &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vg Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbu.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbm vbu m)).map _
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
  have hb2 := vb6 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vc1 M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbg p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdk M req l && va6 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbb (bopM M) (uopM M) (vh &&& M) 0 zs (l.map W.tt).toFinset) :
    vds M A K req := by
  unfold vc1 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vem,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaw M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcg M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbh (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vh &&& p.1 := by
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
    vec (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbb (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v9 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vee hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    exact va2 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vaa hpairs hwf_l htr'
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
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaw, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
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
      · simp only [Bool.not_false]; exact vaa hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va8 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdk M req l = true := by
    simp only [vdk, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdk M req l && va6 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vaw vd vh (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (veb vd vh (Nat.xor vd vh) m60F 0 0 K [] &&
      (((vbi vd vh [] vbu).sublists.filter (va6 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vds vd (inpA m) K (inpA m)) : vbg vd vbu K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbu) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va6 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbi vd vh [] vbu).sublists.filter (va6 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vby (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vy, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vy, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vds vd (inpA a) 14 (inpA a)
def vil : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vil,root a):vcr vd 14 :=
 subRefute_of_all (coverTop (masks:=vil) (by decide +kernel) ha)
theorem refute_core (main_refute:vcr vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vh8 g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3469223224 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vq vd (avM vd) (beh vdt i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdt i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdt i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vjg (Nat.le_of_not_lt h))
  have hfin : beh (vfe C.gates vdt) C.output = vh := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdt; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb6 (to_buildM C.gates hF vb4.1 vb4.2.1 12 vdt (avM vd) vjg hX_len hinv C.output hfin) hs
  rw [← vb4.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vcr vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (3469223224 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124725__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124725__k15_aux
namespace PEqualNP.Outside.V_meta_124725__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgw (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgw (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vgw (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vr,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v5,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbd sub,hx,Finset.mem_singleton.mp hm]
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
def Y (j:Nat):Nat:=3469223224+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vh) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgq,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=3469223224 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=3469223224+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vu (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbh (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve7 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbb (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va3 {M K : ℕ} {A : List ℕ} (h : ve7 Q M A K []) :
    vu Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdf hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va0 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vej M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdk M req l && va6 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfs M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va0 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vem,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaw M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcg M target (List.range NM)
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
    vec (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbb (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v9 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vee hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    exact va2 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vaa hpairs hwf_l htr'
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
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaw, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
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
      · simp only [Bool.not_false]; exact vaa hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va8 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdk M req l = true := by
    simp only [vdk, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdk M req l && va6 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vfs M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vb7 (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdk M [] l && p l) = L.filter p := by
  have h : (fun l => vdk M [] l && p l) = p := by
    funext l; simp [vdk]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfs M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va3 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vb7]; exact hRoots
def vbv (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vaw M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va0 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbv Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vej M (vaw M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdc {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbv Q M target ngoal m60 guard binit K lanes = true) :
    va0 Q M target ngoal m60 guard binit K lanes (vbi M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vc5]; exact vde _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vby hw
    exact vf5 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbi M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vc5]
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
    obtain ⟨x, hx, rfl, _, _⟩ := vby hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbv Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbi M target lanes A).sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfs M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAV (vdc hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124725__k15_aux
namespace PEqualNP.Outside.V_meta_124725__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbh (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vo (vio code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vio code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vm (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vk8 (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vg m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vk8 d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vk8,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vq m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vaj sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb6 hb (by omega))
lemma van (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vp tr) hok
 have et:vh &&& vd=vh:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_124725__k15_aux
namespace PEqualNP.Outside.V_meta_124725__k15_aux
abbrev ven:=Nat × Nat × List Nat
def vjk (M T:Nat) (b:ven):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vu T b.1 b.2.2 b.2.1
def vh9 (M T:Nat) (b:ven):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vaw m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbv T m t (m ^^^ t) q 0 0 k [] &&
 (((vbi m t [] b.2.2).sublists.filter (va6 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vfs m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:ven} (h:vh9 M T b=true):vjk M T b:=by
 simp only [vh9,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:ven) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vg b.1)).length)) &&
 words.all (fun x=>vg b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vm (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:ven} (h:vjk M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vq b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vv _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vg b.1)).toFinset=xs.toFinset.filter (fun w=>vg b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vg b.1))
  change (xs.filter (vg b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vaj hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb6 hv (by omega))
inductive vaf where
| leaf : ven → vaf
| branch : Nat → vaf → vaf → vaf
def v4 (M T:Nat):vaf → Bool
| .leaf b => vh9 M T b
| .branch _ l r => v4 M T l && v4 M T r
def vi1 (x:Nat):vaf → ven
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vi1 x l else vi1 x r
lemma goodPick {M T} (t:vaf) (x:Nat) (h:v4 M T t=true):vjk M T (vi1 x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [v4,Bool.and_eq_true] at h
  simp only [vi1];split
  · exact il h.1
  · exact ir h.2
def vjy : vaf → List ven
 | .leaf x => [x]
 | .branch _ a b => vjy a ++ vjy b
def vjz (f: ven → Nat) (l:List ven):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vd0 (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcc target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbn target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcu cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgv cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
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
      vbb (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vd0 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vd0, vc3, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbo hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcl hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgv M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vd0 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vp hpor) hle]
        dsimp only
        have hst := vgg M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vd0 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vc3, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf6 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdk M req l && va6 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd0 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va0 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vem,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaw M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcg M target (List.range NM)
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
    vec (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbb (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v9 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbj K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vee hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    exact va2 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vaa hpairs hwf_l htr'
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
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vad] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaw, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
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
      · simp only [Bool.not_false]; exact vaa hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va8 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdk M req l = true := by
    simp only [vdk, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdk M req l && va6 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vd0 f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd0 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va3 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vb7]; exact hRoots
theorem ve {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbv Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbi M target lanes A).sublists.filter (va6 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd0 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAVX safe (vdc hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124725__k15_aux
namespace PEqualNP.Outside.V_meta_124725__k15_aux
section
variable {Q:Nat}
end
def ve4 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ve4 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ve4 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ve4 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vg m)).length ∧
 (ws.map W.tt).all (fun x=>vg m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve4 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vfd,vy] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vg m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbz,vg]
   rw [hh,allowedBeq] at h
   cases hf:vg m w.tt with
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
def vgt (t:vaf) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vi1 x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vk {M T} {t:vaf} (key:Nat → List W → Nat) (h:v4 M T t=true):
 Safe M T (vgt t key):=by
 intro k ws zs nd tr hl
 unfold vgt
 rw [vfd]
 cases Nat.beq (key k ws) 0
 · let b:=vi1 (key k ws) t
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
def vin (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vji (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vin (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vgf (t:vaf):Nat → List W → Nat:=
 let a:=vjy t
 let col:=fun (i:Nat)=>vjz (fun b=>b.2.2.getD i 0) a
 stT (vjz (fun _=>1) a) fun rep=>
 stT (vjz Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vjz (fun b=>b.2.1) a) fun k=>vji rep m p q r s t k
end PEqualNP.Outside.V_meta_124725__k15_aux

namespace PEqualNP.Outside.V_meta_124725__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [585,1170,2340,4103,8248,19968]
abbrev vgA2 : List Nat := [21,42,67,140,304]
abbrev vgA3 : List Nat := [73,146,292,519,1472]
abbrev vgA4 : List Nat := [273,546,1092,2184,4111,8432]
abbrev vgA5 : List Nat := [585,1170,2340,4103,8248,16832]
abbrev vgA6 : List Nat := [4369,8738,17476,34952,65551,131312,323584]
abbrev vgA7 : List Nat := [4681,9362,18724,32775,65592,134656,290816]
abbrev vgA8 : List Nat := [4111,8432,20224,33041,66082,132164,264328]
abbrev vgN9 : Nat := 33554434
abbrev vgNa : Nat := 67108868
abbrev vgNb : Nat := 1048575
abbrev vgNc : Nat := 8521760
abbrev vgNd : Nat := 2105376
abbrev vgNe : Nat := 4210692
abbrev vgNf : Nat := 637534208
abbrev vbp : Nat := 67125508
abbrev vbq : Nat := 8519712
abbrev vbr : Nat := 1052928
abbrev vb0 : Nat := 33562752
abbrev vci : Nat := 2147491970
abbrev vcj : Nat := 34359738367
abbrev vck : Nat := 67109124
abbrev vcp : Nat := 603979776
abbrev vcq : Nat := 67125504
abbrev vcv : Nat := 1073745985
abbrev vcw : Nat := 68719476735
abbrev vcx : Nat := 37580963840
abbrev vcy : Nat := 268502032
abbrev vcz : Nat := 33562754
abbrev vc7 : Nat := 33554562
abbrev vc8 : Nat := 4296016132
abbrev vc9 : Nat := 44023414784
abbrev vda : Nat := 570425378
abbrev vdb : Nat := 8589934600
abbrev vdm : Nat := 3221233696
abbrev vdn : Nat := 2181038082
abbrev vdo : Nat := 2147483650
abbrev vdp : Nat := 33562626
abbrev vdq : Nat := 9223372036854775807
abbrev vdr : Nat := 17179869200
abbrev vd3 : Nat := 2148008066
abbrev vd4 : Nat := 1073741825
abbrev vd5 : Nat := 17179870224
abbrev vd6 : Nat := 34905131040
abbrev vd7 : Nat := 11272192
abbrev vd8 : Nat := 134217736
abbrev vd9 : Nat := 10747904
abbrev veg : Nat := 2147491842
abbrev veh : Nat := 34078722
abbrev vei : Nat := 268436480
abbrev veo : Nat := 4294983940
abbrev vep : Nat := 1090519041
abbrev veq : Nat := 17184064528
abbrev ver : Nat := 14942208
abbrev ves : Nat := 13369344
abbrev vet : Nat := 34368258080
abbrev veu : Nat := 34359738400
abbrev vev : Nat := 16515072
abbrev vew : Nat := 1056964608
abbrev vex : Nat := 67645734912
abbrev vey : Nat := 1090785345
abbrev vez : Nat := 2181570690
abbrev ve0 : Nat := 4363141380
abbrev ve1 : Nat := 8726282760
abbrev ve2 : Nat := 17452565520
abbrev ve3 : Nat := 68719476799
abbrev vff : Nat := 1073741889
abbrev vfg : Nat := 4294967556
abbrev vfh : Nat := 4294967295
abbrev vfi : Nat := 570425344
abbrev vfj : Nat := 905969664
abbrev vfk : Nat := 100672816
abbrev vfl : Nat := 973078528
abbrev vfm : Nat := 545261568
abbrev vfn : Nat := 1152921504606846975
abbrev vfo : Nat := 52613349376
abbrev vfp : Nat := 33554431
abbrev vft : Nat := 17179935760
abbrev vfu : Nat := 52613352561
abbrev vfv : Nat := 1074004033
abbrev vfw : Nat := 34368129056
abbrev vfx : Nat := 17179870208
abbrev vfy : Nat := 69810262081
abbrev vfz : Nat := 1134416758816
abbrev vf0 : Nat := 137438957504
abbrev vf1 : Nat := 1167157362688
abbrev vgh : Nat := 134218248
abbrev vgi : Nat := 603979812
abbrev vgj : Nat := 536872992
abbrev vgk : Nat := 100688256
abbrev vgl : Nat := 2148016130
abbrev vgm : Nat := 268435472
abbrev vgn : Nat := 63350767616
abbrev vgo : Nat := 63366479611
abbrev vgy : Nat := 1073745921
abbrev vgz : Nat := 37581107235
abbrev vg0 : Nat := 4294967552
abbrev vg1 : Nat := 36028797018963967
abbrev vg2 : Nat := 46170898432
abbrev vg3 : Nat := 8724152328
abbrev vg4 : Nat := 8592032264
abbrev vg5 : Nat := 17184130048
abbrev vg6 : Nat := 8592064520
abbrev vg7 : Nat := 17184129040
abbrev vg8 : Nat := 61203283968
abbrev vg9 : Nat := 26843545600
abbrev vha : Nat := 8592031752
abbrev vhb : Nat := 44034162729
abbrev vhc : Nat := 34368127008
abbrev vhd : Nat := 34368126976
abbrev vhe : Nat := 3234341944
abbrev vhf : Nat := 139620524162
abbrev vhg : Nat := 567208379408
abbrev vhh : Nat := 274878164992
abbrev vhi : Nat := 550812778496
abbrev via : Nat := 2147483778
abbrev vib : Nat := 4362076164
abbrev vic : Nat := 9663676425
abbrev vid : Nat := 61218229881
abbrev vie : Nat := 26843547225
abbrev vif : Nat := 34368260096
abbrev vig : Nat := 17184063488
abbrev vi2 : Nat := 44023414825
abbrev vi3 : Nat := 11811160064
abbrev vi4 : Nat := 72057594037927935
abbrev vi5 : Nat := 26850099225
abbrev vi6 : Nat := 17184064512
abbrev vi7 : Nat := 37590278179
abbrev vi8 : Nat := 50478189551
abbrev vi9 : Nat := 279241048324
abbrev vja : Nat := 283604189704
abbrev vjb : Nat := 549772328960
abbrev vjc : Nat := 274894422016
abbrev vj0 : Nat := 18446744073709551615
abbrev vj1 : Nat := 142971416741920
abbrev vgFullK : Nat := 14
abbrev vef := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vef) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vg b.1 w = true)).card)

def vco (d K : Nat) (A : List Nat) (L : List vef) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v8 {d : Nat} {A : List Nat} {L : List vef}
    (checked : vco d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vco,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vk8
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vch {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vgFreeRoots (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vaw M T (List.range NM)).length-1
  let guard := vj L.length
  let init := v2 K L
  (((vbi M T L A).sublists.filter (va6 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vgFreeTail (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vgd M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vfs M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem expandV (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vcc target s.ws) = true)
    (h2 : (L.flatMap (vgd cell m60 guard (k + 2))).all
      (fun (s : St) => !vd0 f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vd0 f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgv cell target m60 guard (k + 2) (vd0 f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgv cell target m60 guard (k+2) (vd0 f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vgg]
  have hng : vcc target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vgd cell m60 guard (k + 2) s).any (fun c => vd0 f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vgd cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vgb (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vd0 f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve6 (f : ven → Nat) (entries : List ven) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def vbt (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vin (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vz (tree : vaf) : Nat → List W → Nat :=
  let a := vjy tree
  let col := fun i => ve6 (fun b => b.2.2.getD i 0) a
  stT (ve6 (fun _ => 1) a) fun rep =>
  stT (ve6 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve6 (fun e => e.2.1) a) (vbt rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vb2 trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vn {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 511 146 [21,42,67,140] 7 := va (Q:=146) (M:=511) (A:=[21,42,67,140]) (K:=7) (target:=146) (ngoal:=365) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU1 : V 39728449893 1073742112 [37,2368,vff,vfg] 7 := vb 0x30640e110c1451841df202 vgU0 rfl
lemma vgU2 : V 37581109475 vdm [35,2240,143360,vcv,vci] 7 := va (Q:=vdm) (M:=37581109475) (A:=[35,2240,143360,vcv,vci]) (K:=7) (target:=vdm) (ngoal:=34359875779) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU3 : V 41876090919 vdm [39,159744,vgy,veg,4294983684] 7 := va (Q:=vdm) (M:=41876090919) (A:=[39,159744,vgy,veg,4294983684]) (K:=7) (target:=vdm) (ngoal:=38654857223) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU4 : V vgz vdm [35,143360,vgy,veg] 6 := va (Q:=vdm) (M:=vgz) (A:=[35,143360,vgy,veg]) (K:=6) (target:=vdm) (ngoal:=34359873539) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU5 : V 40802191782 2147483936 [38,2432,via,vfg] 7 := vb 0x240430410e110c14519f1c42021a0188 vgU0 rfl
def vjm : vaf := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (139298,3,[34,8194])) (.branch 80 (.leaf (3221368867,6,[35,143395,vgy,veg])) (.leaf (5368709440,3,[320,vg0])))) (.branch 160 (.leaf (3221368867,5,[35,143360,vgy,veg])) (.branch 200 (.leaf (2340,3,[260,2304])) (.leaf (5368729920,3,[320,4294988032]))))) (.branch 360 (.branch 280 (.leaf (2147622946,3,[34,veg])) (.branch 320 (.leaf (155686,4,[38,8194,16388])) (.leaf (6442451328,3,[384,vg0])))) (.branch 400 (.leaf (5368729920,4,[320,20480,4294983936])) (.branch 440 (.leaf (2470,4,[130,260,2432])) (.leaf (143395,4,[35,4097,8194])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (139298,3,[8194,139264])) (.branch 560 (.leaf (6442606630,4,[38,veg,4295122948])) (.leaf (2405,4,[65,260,2368])))) (.branch 640 (.leaf (7516195264,4,[1073744320,2147486144,vg0])) (.branch 680 (.leaf (7516193216,4,[1073742272,2147484096,vg0])) (.leaf (5368709445,4,[5,320,vfg]))))) (.branch 840 (.branch 760 (.leaf (3221371107,6,[35,2240,143360,vcv,vci])) (.branch 800 (.leaf (6442453414,5,[2432,2470,via,vfg])) (.leaf (158118,6,[38,2432,8322,16644])))) (.branch 880 (.leaf (141474,4,[34,2176,8322])) (.branch 920 (.leaf (3221371072,4,[143360,1073748160,2147494080])) (.leaf (143395,4,[4097,8194,143360])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK6 : v4 41876093415 3221233952 vjm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU6 : V 41876093415 3221233952 [39,2496,159744,vcv,vci,veo] 10 := ve (Q:=3221233952) (M:=41876093415) (A:=[39,2496,159744,vcv,vci,veo]) (K:=10) (target:=3221233952) (ngoal:=38654859463) (m60:=vg1) (guard:=545392672) (binit:=579741858) (lanes:=[(39728449893,8),(37581109475,8),(41876090919,8),(vgz,7),(40802191782,8)]) (vk (vgf vjm) vgTreeOK6) (by decide +kernel) (bc (vn rfl vgU1) (bc (vn rfl vgU2) (bc (vn rfl vgU3) (bc (vn rfl vgU4) (bc (vn rfl vgU5) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU7 : V 59056029175 3221234992 [55,3520,225280,vcv,vci,veo,vft] 11 := va (Q:=3221234992) (M:=59056029175) (A:=[55,3520,225280,vcv,vci,veo,vft]) (K:=11) (target:=3221234992) (ngoal:=55834794183) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(41876093415,11)]) (by decide +kernel) (bc (vn rfl vgU6) vc) (by decide +kernel)
lemma vgU8 : V 46892318763 3388997672 [43,vg2,vep,vdn,vg3] 8 := va (Q:=3388997672) (M:=46892318763) (A:=[43,vg2,vep,vdn,vg3]) (K:=8) (target:=3388997672) (ngoal:=43503321091) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU9 : V 42530242599 3321888800 [39,654311424,vep,vdn,vib] 8 := va (Q:=3321888800) (M:=42530242599) (A:=[39,654311424,vep,vdn,vib]) (K:=8) (target:=3321888800) (ngoal:=39208353799) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vip : vaf := (.branch 155 (.branch 62 (.branch 31 (.leaf (100665766,5,[38,2432,vc7,vck])) (.leaf (2340,3,[36,260]))) (.branch 93 (.leaf (2340,3,[260,2304])) (.branch 124 (.leaf (201329452,4,[2816,vck,134218284])) (.leaf (67111204,3,[36,vck]))))) (.branch 248 (.branch 186 (.leaf (67111204,4,[2304,2340,vck])) (.branch 217 (.leaf (201327372,4,[12,768,vck])) (.leaf (780,3,[260,768])))) (.branch 279 (.leaf (2860,3,[260,2816])) (.branch 310 (.leaf (33556642,4,[34,128,vc7])) (.leaf (2470,4,[130,260,2432]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK11 : v4 771754926 234881320 vip = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vld : V 771754926 234881320 [46,2944,vc7,vck,vgh] 8 := ve (Q:=234881320) (M:=771754926) (A:=[46,2944,vc7,vck,vgh]) (K:=8) (target:=234881320) (ngoal:=536873606) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vip) vgTreeOK11) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU13 : V 40812153254 2156396832 [38,2432,9961472,vd3,vc8] 8 := va (Q:=2156396832) (M:=40812153254) (A:=[38,2432,9961472,vd3,vc8]) (K:=8) (target:=2156396832) (ngoal:=38655756422) (m60:=vcj) (guard:=32) (binit:=32) (lanes:=[(40802191782,8)]) (by decide +kernel) (bc (vn rfl vgU5) vc) (by decide +kernel)
def viq : vaf := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (37631295523,6,[35,vep,vdn,vcx])) (.branch 80 (.leaf (36507222050,3,[vdo,36507222016])) (.leaf (35433480225,3,[vd4,35433480192])))) (.branch 160 (.leaf (37580963875,4,[vd4,vdo,vcx])) (.branch 200 (.leaf (41993371687,7,[39,vep,vdn,vib,41875931136])) (.leaf (45097156650,3,[vdo,45097156608]))))) (.branch 360 (.branch 280 (.leaf (10737418250,3,[vdo,10737418240])) (.branch 320 (.leaf (vic,3,[vd4,9663676416])) (.leaf (vi2,3,[vd4,vc9])))) (.branch 400 (.leaf (11811160075,4,[vd4,vdo,vi3])) (.branch 440 (.leaf (46170898475,4,[vd4,vdo,vg2])) (.leaf (36540776482,4,[vdn,36507222016,36507222050])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (40802189350,4,[vdo,4294967300,40802189312])) (.branch 560 (.leaf (40802189350,3,[vdo,40802189316])) (.leaf (39728447525,4,[vd4,4294967300,39728447488])))) (.branch 640 (.leaf (37631295523,5,[vep,vdn,vcx,37580963875])) (.branch 680 (.leaf (39728447525,3,[vd4,39728447492])) (.leaf (41875931175,5,[vd4,vdo,4294967300,41875931136]))))) (.branch 840 (.branch 760 (.leaf (41875931175,4,[vd4,vdo,41875931140])) (.branch 800 (.leaf (37631295523,6,[50331648,vep,vdn,vcx])) (.leaf (35433480225,3,[33,vd4])))) (.branch 880 (.leaf (36507222050,3,[34,vdo])) (.branch 920 (.leaf (37580963875,4,[35,vd4,vdo])) (.leaf (15032385550,3,[vdo,15032385540])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK15 : v4 51254394927 3456106536 viq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vih : V 51254394927 3456106536 [47,50465865728,vep,vdn,vib,vg3] 10 := ve (Q:=3456106536) (M:=51254394927) (A:=[47,50465865728,vep,vdn,vib,vg3]) (K:=10) (target:=3456106536) (ngoal:=47798288391) (m60:=vi4) (guard:=vgNc) (binit:=8788065) (lanes:=[(46892318763,9),(42530242599,9),(50163875886,9),(49073356845,9)]) (vk (vgf viq) vgTreeOK15) (by decide +kernel) (bc (vn rfl vgU8) (bc (vb 952273176491876 vgU9 rfl) (bc (vb 77381167666089051739 vld rfl) (bc (vb 0x805e0820d416021f2d95225dc6860a4803 vgU13 rfl) vc)))) (by decide +kernel)
def vir : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (vgi,3,[vgNa,vcp])) (.branch 62 (.leaf (639107110,6,[38,veh,68157444,vgNf])) (.leaf (605028388,3,[68157444,vcp])))) (.branch 124 (.leaf (604127268,4,[147456,67125252,vcp])) (.branch 155 (.leaf (605175844,4,[147456,68173828,vcp])) (.leaf (139298,3,[34,8194,139266]))))) (.branch 279 (.branch 217 (.leaf (663586,3,[34,532482,663554])) (.branch 248 (.leaf (1572902,3,[38,524290,1572870])) (.leaf (vda,3,[34,vgN9,570425346])))) (.branch 310 (.leaf (570949666,3,[34,veh,570949634])) (.branch 341 (.leaf (1728550,4,[38,532482,1204228])) (.leaf (1728550,3,[38,532482,1728518])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (155686,3,[38,8194,155654])) (.branch 434 (.leaf (604127268,3,[67256324,vcp])) (.leaf (139298,3,[8194,139264])))) (.branch 496 (.leaf (605175844,3,[68304900,vcp])) (.branch 527 (.leaf (vgi,3,[36,vgNa])) (.leaf (vda,3,[vgN9,vfi]))))) (.branch 651 (.branch 589 (.leaf (663586,3,[2,139264,532482])) (.branch 620 (.leaf (139298,3,[2,8194,139264])) (.leaf (vda,3,[34,vgN9])))) (.branch 682 (.leaf (570564642,3,[34,vdp,570564610])) (.branch 713 (.leaf (571088930,3,[34,34086914,571088898])) (.leaf (637534246,4,[vgN9,vgNa,vgNf])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK16 : v4 647651366 109584416 vir = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU16 : V 647651366 109584416 [38,155648,vgNf,34086914,68173828] 8 := ve (Q:=109584416) (M:=647651366) (A:=[38,155648,vgNf,34086914,68173828]) (K:=8) (target:=109584416) (ngoal:=538066950) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vir) vgTreeOK16) (by decide +kernel) (vc) (by decide +kernel)
def vis : vaf := (.branch 93 (.branch 31 (.leaf (1573248,3,[384,1048832])) (.branch 62 (.leaf (1573248,3,[384,524416])) (.leaf (1575296,3,[2432,1048832])))) (.branch 155 (.branch 124 (.leaf (1575296,4,[2432,524416,1573248])) (.leaf (102236544,4,[384,34078848,100663296]))) (.branch 186 (.leaf (24960,3,[384,8320])) (.leaf (1597824,3,[384,532608])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK17 : v4 647653760 109584640 vis = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vle : V 647653760 109584640 [2432,155648,vgNf,34087040,68174080] 8 := ve (Q:=109584640) (M:=647653760) (A:=[2432,155648,vgNf,34087040,68174080]) (K:=8) (target:=109584640) (ngoal:=538069120) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vis) vgTreeOK17) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU18 : V 10119590 8921376 [38,2432,155648,532610,1065220] 7 := va (Q:=8921376) (M:=10119590) (A:=[38,2432,155648,532610,1065220]) (K:=7) (target:=8921376) (ngoal:=1198214) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjn : V 647495718 109576224 [38,vgNf,veh,68157444] 6 := va (Q:=109576224) (M:=647495718) (A:=[38,vgNf,veh,68157444]) (K:=6) (target:=109576224) (ngoal:=537919494) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj2 : V 647498112 109576448 [2432,vgNf,34078848,68157696] 6 := va (Q:=109576448) (M:=647498112) (A:=[2432,vgNf,34078848,68157696]) (K:=6) (target:=109576448) (ngoal:=537921664) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjo : V 255 212 [9,18,36,71] 5 := va (Q:=212) (M:=255) (A:=[9,18,36,71]) (K:=5) (target:=212) (ngoal:=43) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU23 : V 579477538 42475552 [34,139264,vfi,34086914] 5 := va (Q:=42475552) (M:=579477538) (A:=[34,139264,vfi,34086914]) (K:=5) (target:=42475552) (ngoal:=537001986) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU24 : V 613566720 75497728 [2304,147456,vcp,68174080] 5 := va (Q:=75497728) (M:=613566720) (A:=[2304,147456,vcp,68174080]) (K:=5) (target:=75497728) (ngoal:=538068992) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vit : vaf := (.branch 744 (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (vgi,3,[vgNa,vcp])) (.branch 62 (.leaf (2340,3,[260,2304])) (.leaf (1050916,3,[2304,1048836])))) (.branch 124 (.leaf (vda,3,[vgN9,vfi])) (.branch 155 (.leaf (605028388,3,[68157444,vcp])) (.leaf (1573248,3,[384,1048832]))))) (.branch 279 (.branch 217 (.leaf (139298,3,[8194,139264])) (.branch 248 (.leaf (637534246,4,[vgN9,vgNa,vgNf])) (.leaf (1573248,3,[384,524416])))) (.branch 310 (.leaf (1575334,6,[38,2432,524418,1573254])) (.branch 341 (.leaf (603982116,4,[2304,vck,vcp])) (.leaf (605030692,4,[2304,68157700,vcp])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (570949666,4,[veh,vfi,vda])) (.branch 434 (.leaf (149796,4,[2304,16644,147456])) (.leaf (663586,4,[139264,139298,532482])))) (.branch 496 (.leaf (1198372,4,[2304,147456,1065220])) (.branch 527 (.leaf (1575334,5,[38,2432,524418,1048836])) (.leaf (1573254,4,[6,384,524418]))))) (.branch 651 (.branch 589 (.leaf (34078850,3,[vgN9,33554560])) (.branch 620 (.leaf (1575334,5,[2432,524418,1048836,1048870])) (.leaf (665762,5,[2176,139264,139298,532610])))) (.branch 682 (.leaf (1575296,4,[2432,524416,1573248])) (.branch 713 (.leaf (604127268,4,[147456,67125252,vcp])) (.leaf (570564642,4,[139264,vdp,vfi]))))))) (.branch 1116 (.branch 930 (.branch 837 (.branch 775 (.leaf (1575334,6,[38,2432,1048836,1050916])) (.branch 806 (.leaf (vda,3,[34,vgN9])) (.leaf (vgi,3,[36,vgNa])))) (.branch 868 (.leaf (34078850,3,[524290,vgN9])) (.branch 899 (.leaf (639107110,6,[38,veh,570949666,vgNf])) (.leaf (139298,3,[34,8194]))))) (.branch 1023 (.branch 961 (.leaf (639107110,6,[38,veh,68157444,vgNf])) (.branch 992 (.leaf (639107110,6,[38,68157444,605028388,vgNf])) (.leaf (639109542,7,[38,2432,34078850,570951842,vgNf])))) (.branch 1054 (.leaf (1575334,5,[38,2432,524418,526498])) (.branch 1085 (.leaf (570949666,4,[524322,veh,vda])) (.leaf (570427554,4,[34,vc7,vda])))))) (.branch 1302 (.branch 1209 (.branch 1147 (.leaf (570951842,4,[524322,34078850,vda])) (.branch 1178 (.leaf (637534246,4,[38,vgN9,vgNa])) (.leaf (1575334,5,[38,524418,1048836,1572902])))) (.branch 1240 (.leaf (1728550,4,[38,532482,1204228])) (.branch 1271 (.leaf (639107110,5,[38,veh,68157444,638058498])) (.leaf (663586,5,[131104,139264,139298]))))) (.branch 1395 (.branch 1333 (.leaf (139298,3,[131104,139264])) (.branch 1364 (.leaf (2340,3,[2080,2304])) (.leaf (570564642,4,[34,33693698,570433538])))) (.branch 1426 (.leaf (571088930,4,[34,34217986,570957826])) (.branch 1457 (.leaf (570951842,5,[34,vgj,vfi,570427520])) (.leaf (570566818,5,[34,2176,33693826,570433666]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK26 : v4 647653798 109584672 vit = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vlf : V 647653798 109584672 [38,2432,155648,vgNf,34087042,68174084] 10 := ve (Q:=109584672) (M:=647653798) (A:=[38,2432,155648,vgNf,34087042,68174084]) (K:=10) (target:=109584672) (ngoal:=538069126) (m60:=vi4) (guard:=9150170671482912) (binit:=10293941988370529) (lanes:=[(647651366,9),(647653760,9),(10119590,8),(647495718,7),(647498112,7),(9054370,6),(579477538,6),(613566720,6),(579340450,6)]) (vk (vz vit) vgTreeOK26) (by decide +kernel) (bc (vn rfl vgU16) (bc (vn rfl vle) (bc (vn rfl vgU18) (bc (vn rfl vjn) (bc (vn rfl vj2) (bc (vb 0x1808e0cc1121451941c1 vjo rfl) (bc (vn rfl vgU23) (bc (vn rfl vgU24) (bc (vb 0x1808e0cc1121451941c109a15e vjo rfl) vc))))))))) (by decide +kernel)
lemma vj3 : V vfu 1073742896 [49,3136,vff,vd5] 6 := va (Q:=1073742896) (M:=vfu) (A:=[49,3136,vff,vd5]) (K:=6) (target:=1073742896) (ngoal:=51539609665) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjd : V 4095 334 vgA3 6 := va (Q:=334) (M:=4095) (A:=vgA3) (K:=6) (target:=334) (ngoal:=3761) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk6 : V 56908320117 1073743152 [53,3392,vff,vfg,vd5] 8 := va (Q:=1073743152) (M:=56908320117) (A:=[53,3392,vff,vfg,vd5]) (K:=8) (target:=1073743152) (ngoal:=55834576965) (m60:=vcj) (guard:=32) (binit:=32) (lanes:=[(39728449893,8)]) (by decide +kernel) (bc (vn rfl vgU1) vc) (by decide +kernel)
def vgKey37 : Nat → List W → Nat := vbt 0x8000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x30c00000092400024924000034d0000049200014d340000c30c000534d00009659260069804c00004c9801a601900965932000cb22c02cb00d805b601a00069a34014d3400024924000580592000012000069a64c00d300000534d00009659000124804400004400048049b00b6c034014d344c00c04c0004b2c9a00a69a36016d804c00004c18018600000924936016d806400006400002490900900934014d3468000068000480c91001011240040240000c300480492000009640000009240000c300500000509000240240000242400002400049201100001100012012 0x20800000002400000024000010400000410000000340000000c000000d0000064000000980040000040000260000000190000003204004b000800b600000068000000d0000000024000000582000002000000260400530000003400000001900000480040000040000004800006c0000000340000004c000000c8000001a00000d800000004c00000600000000900000d80000000640000041000000090000003400000068000000c8000001100000024000003000000120000006400000002400000300000000500000240000000240000002400001200000001100000012 0x30000000082000004104000030c0000048000000d0000000300000104100001041020029800800000808008200000064000000c800800820010010400200009a04004134000009000001001120000000000098008008200000104d00000640000104004400000000040040100104000000d00040040040000320000006800200208004000004080082000000240020020800400000400002400100100100000d340800000800008008100100104004004000082000800820000010400000010400004100100000101000040040000040400000400008200100000100002002 0x24024000034000000000000041040000430c000410400001059040041004c0000008800a20010010410200008208008b0010013600200068204004d040002082000050050000000000002082080093000001341000082080000000000000000000000002002080040041040800800800008208200208204004100080000081800000000010410600618000000000000000000000000040041040000000000000000000000024000024000000000000000000092400000000000000000000000000000000000000000000000000000000000000000000000 0x1043000008208000500d00008219260000000000000098000000800820810000410200208004004100080002081001041000000000000000000000000000041044c000000000410400008618000000000000000000000001b008200340104104c00000000041040800820810010400000000000000000000000001001040000000000000000000000000100104100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x19000000000000002c000000d8000001a000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000036000000000000000000000000000003600000000000000000000000000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1800000030000000a00000010000000180000003000000080000001400000028000000400000008000000140000003000000060000000a0000001400000028000000500000008000000140000001800000050000000800000010000000300000003000000060000000c0000003000000060000000c000000180000003000000060000000800000010000000200000007000000060000000c000000180000007000000060000000c000000180000004000000060000000c000000200000003000000060000000c000000180000003000000060000000c000000180000003
def vgTree37 : vaf := (.branch 899 (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (73746,3,[18,8194])) (.branch 62 (.leaf (vda,3,[34,vgN9])) (.leaf (74880,3,[1152,8320])))) (.branch 155 (.branch 124 (.leaf (301989906,3,[18,vgN9])) (.leaf (vgi,3,[36,vgNa]))) (.branch 186 (.leaf (301991040,3,[1152,33554560])) (.leaf (335544340,3,[20,vgNa]))))) (.branch 310 (.branch 248 (.leaf (24960,3,[384,8320])) (.branch 279 (.leaf (2340,3,[36,260])) (.leaf (76928,4,[3200,8320,74880])))) (.branch 372 (.branch 341 (.leaf (302064768,3,[1152,vb0])) (.leaf (24960,3,[384,16640]))) (.branch 403 (.leaf (603996196,4,[36,67125252,vgi])) (.leaf (570433570,3,[34,vdp])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (73778,3,[50,8194])) (.branch 496 (.leaf (872415284,3,[52,vgNa])) (.leaf (872500532,7,[52,3380,vbp,vcy,872415232])))) (.branch 589 (.branch 558 (.leaf (302063634,3,[18,vdp])) (.leaf (2340,3,[260,2304]))) (.branch 620 (.leaf (838860850,3,[50,vgN9])) (.leaf (906063232,7,[3456,vb0,vgk,268502016,vfj]))))) (.branch 775 (.branch 713 (.branch 682 (.leaf (74898,4,[18,1152,8322])) (.leaf (vgk,4,[384,vb0,100663296]))) (.branch 744 (.leaf (637534246,4,[38,vgN9,vgNa])) (.leaf (906063232,6,[3456,vb0,vcq,268502016,vfj])))) (.branch 837 (.branch 806 (.leaf (872500532,6,[52,3328,vbp,vcy,872415232])) (.leaf (76978,6,[50,3200,8322,66576]))) (.branch 868 (.leaf (637558822,6,[38,vdp,67125252,vgNf])) (.leaf (872500532,6,[52,3328,vbp,872481808]))))))) (.branch 1333 (.branch 1116 (.branch 992 (.branch 930 (.leaf (906063232,6,[3456,vb0,vcq,906036224])) (.branch 961 (.leaf (73746,3,[18,65552])) (.leaf (vda,3,[vgN9,vfi])))) (.branch 1054 (.branch 1023 (.leaf (74880,3,[1152,66560])) (.leaf (76978,6,[50,3200,66576,68656]))) (.branch 1085 (.leaf (85300,4,[3328,16692,19716,66576])) (.leaf (637561216,4,[33565056,vcq,67127680,vgNf]))))) (.branch 1209 (.branch 1147 (.leaf (27046,5,[38,2432,8322,16644])) (.branch 1178 (.leaf (vgi,3,[vgNa,vcp])) (.leaf (90134,5,[22,16388,81940])))) (.branch 1271 (.branch 1240 (.leaf (74898,4,[18,1152,66576])) (.leaf (872500532,5,[3328,67125556,67128580,vcy,872415232]))) (.branch 1302 (.leaf (872418612,5,[3328,67109172,67112196,268436496,872415232])) (.leaf (906063232,5,[33566080,vcq,67128704,268502016,vfj])))))) (.branch 1550 (.branch 1426 (.branch 1364 (.leaf (369190272,5,[33564032,vcq,67126656,268502016,369098752])) (.branch 1395 (.leaf (838864050,6,[50,3200,vc7,268436496])) (.leaf (838937778,6,[50,3200,vcz,vcy,838860800])))) (.branch 1488 (.branch 1457 (.leaf (637561216,5,[2432,vb0,570435712,vgNf])) (.leaf (637534246,4,[vgN9,vgNa,vgNf]))) (.branch 1519 (.leaf (637561216,4,[2432,33565056,vcq,vgNf])) (.leaf (76978,5,[3200,8322,8370,66610]))))) (.branch 1674 (.branch 1612 (.branch 1581 (.leaf (85300,5,[52,16644,66576,81972])) (.leaf (24966,4,[6,384,8582,16644]))) (.branch 1643 (.leaf (85300,3,[52,3328,16644,66608])) (.leaf (2340,3,[2080,2304])))) (.branch 1736 (.branch 1705 (.leaf (3380,4,[1040,3120,3328])) (.leaf (74898,5,[18,8322,73746]))) (.branch 1767 (.leaf (2340,3,[36,2080])) (.leaf (24960,3,[16640,24576]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK37 : v4 906194358 vfk vgTree37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU37 : V 906194358 vfk [54,3456,vfj,vcz,vbp,vcy] 10 := ve (Q:=vfk) (M:=906194358) (A:=[54,3456,vfj,vcz,vbp,vcy]) (K:=10) (target:=vfk) (ngoal:=805521542) (m60:=vdq) (guard:=vd6) (binit:=36030003426) (lanes:=[(158118,8),(208050,7),(637689894,7),(872631604,7),(906194304,7),(224694,9)]) (vk vgKey37 vgTreeOK37) (by decide +kernel) (bc (vb 0x240430410e110c14519f1c420234838744938e vgU0 rfl) (bc (vb 589902471378020 vj3 rfl) (bc (vb 0x208711a15f29b2cf346464763 vj3 rfl) (bc (vb 0x1b05c0810d210714411e1cf20325d2892c61ca3d13cb3c2 vjd rfl) (bc (vb 0x1b05c08f0da11214e19e1c120325d2822ca1442063d13c53cc2071c9290288 vjd rfl) (bc (vb 2416240520583066724 vk6 rfl) vc)))))) (by decide +kernel)
lemma vf2 : V 4095 206 [73,146,292,568,1472] 7 := va (Q:=206) (M:=4095) (A:=[73,146,292,568,1472]) (K:=7) (target:=206) (ngoal:=3889) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlg : V 158118 8480 [38,8322,16644,155648] 7 := vb 0x240410e110c14518f1c720814934214444678e45f vgU0 rfl
def viu : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (74880,3,[8320,73728])) (.branch 62 (.leaf (301991040,3,[33554560,301989888])) (.leaf (302064768,4,[73728,vb0,301989888])))) (.branch 124 (.leaf (24960,3,[8320,24576])) (.branch 155 (.leaf (24960,3,[16640,24576])) (.leaf (vgi,3,[36,vgNa]))))) (.branch 279 (.branch 217 (.leaf (vda,3,[34,vgN9])) (.branch 248 (.leaf (73746,3,[8194,73728])) (.leaf (vgk,4,[24576,vb0,100663296])))) (.branch 310 (.leaf (74898,3,[8322,73728])) (.branch 341 (.leaf (vgk,4,[24576,vcq,100663296])) (.leaf (301989906,3,[vgN9,301989888])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (301991058,3,[vc7,301989888])) (.branch 434 (.leaf (302064786,4,[73728,vcz,301989888])) (.leaf (302063634,4,[73728,vdp,301989888])))) (.branch 496 (.leaf (139298,3,[34,8194])) (.branch 527 (.leaf (872416564,4,[vck,268436532,872415232])) (.leaf (872629556,5,[212992,vbp,268502068,872415232]))))) (.branch 651 (.branch 589 (.leaf (156032,4,[16640,24960,155648])) (.branch 620 (.leaf (335544340,3,[20,vgNa])) (.leaf (301989906,3,[18,vgN9])))) (.branch 682 (.leaf (570564770,6,[139298,vcz,vda])) (.branch 713 (.leaf (906192256,6,[221184,vb0,vcq,268502016,vfj])) (.leaf (637690240,5,[155648,vb0,vgk,vgNf])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK43 : v4 906194358 vfk viu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU43 : V 906194358 vfk [54,221184,vfj,vcz,vbp,vcy] 10 := ve (Q:=vfk) (M:=906194358) (A:=[54,221184,vfj,vcz,vbp,vcy]) (K:=10) (target:=vfk) (ngoal:=805521542) (m60:=vdq) (guard:=vgNc) (binit:=8792162) (lanes:=[(906194304,8),(905973174,9),(158118,8),(637692326,9)]) (vk (vz viu) vgTreeOK43) (by decide +kernel) (bc (vb 0x1b05d09e0ce10f15119a1c1202252283 vf2 rfl) (bc (vb 0x30410c51d921a29c2de21f6a07222e4 vgU8 rfl) (bc (vn rfl vlg) (bc (vb 0xf04708111b15f1cc20629a1e4349461763 vk6 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU44 : V 922975735 vfk [55,225280,922746880,16781377,vcz,vbp,vcy] 11 := va (Q:=vfk) (M:=922975735) (A:=[55,225280,922746880,16781377,vcz,vbp,vcy]) (K:=11) (target:=vfk) (ngoal:=822302919) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(906194358,11)]) (by decide +kernel) (bc (vn rfl vgU43) vc) (by decide +kernel)
lemma vj4 : V 715825194 176693288 [172032,11010048,704643072,34086914,136347656] 8 := va (Q:=176693288) (M:=715825194) (A:=[172032,11010048,704643072,34086914,136347656]) (K:=8) (target:=176693288) (ngoal:=539131906) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vb1 : V vgz vdm [143360,vcx,vgy,veg] 7 := va (Q:=vdm) (M:=vgz) (A:=[143360,vcx,vgy,veg]) (K:=7) (target:=vdm) (ngoal:=34359873539) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU48 : V 37590282275 3230146592 [143360,9175040,vcx,1074008065,vgl] 8 := va (Q:=3230146592) (M:=37590282275) (A:=[143360,9175040,vcx,1074008065,vgl]) (K:=8) (target:=3230146592) (ngoal:=34360135683) (m60:=vcw) (guard:=32) (binit:=32) (lanes:=[(vgz,8)]) (by decide +kernel) (bc (vn rfl vb1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU49 : V 38168309795 3254788128 [143360,587202560,vcx,1090523137,2181046274] 8 := va (Q:=3254788128) (M:=38168309795) (A:=[143360,587202560,vcx,1090523137,2181046274]) (K:=8) (target:=3254788128) (ngoal:=34913521667) (m60:=vcj) (guard:=32) (binit:=32) (lanes:=[(vgz,8)]) (by decide +kernel) (bc (vn rfl vb1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU50 : V 46903767083 3397918760 [176128,vd7,721420288,vg2,1090785281,2181570562,8726282248] 11 := va (Q:=3397918760) (M:=46903767083) (A:=[176128,vd7,721420288,vg2,1090785281,2181570562,8726282248]) (K:=11) (target:=3397918760) (ngoal:=43505848323) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgNc) (binit:=9054370) (lanes:=[(715825194,9),(45812809770,9),(37590282275,9),(38168309795,9)]) (by decide +kernel) (bc (vn rfl vj4) (bc (vb 14499587172 vj4 rfl) (bc (vn rfl vgU48) (bc (vn rfl vgU49) vc)))) (by decide +kernel)
lemma vf3 : V 469878556 201327896 [28,1792,469762048,vbp,134251016] 7 := va (Q:=201327896) (M:=469878556) (A:=[28,1792,469762048,vbp,134251016]) (K:=7) (target:=201327896) (ngoal:=268550660) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh4 : V 4095 53 [15,240,290,580,1160] 6 := va (Q:=53) (M:=4095) (A:=[15,240,290,580,1160]) (K:=6) (target:=53) (ngoal:=4042) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU57 : V 65535 1948 [15,240,3840,4369,8738,17476] 9 := va (Q:=1948) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=1948) (ngoal:=63587) (m60:=vdq) (guard:=vgNc) (binit:=9050209) (lanes:=[(48059,8),(56797,8),(61166,8),(61695,7)]) (by decide +kernel) (bc (vb 0x904608d0c310804519000724428e2c124b vf2 rfl) (bc (vb 0x304600400500904118a1cb05b18d1dc2dd18f19019118c047 vf3 rfl) (bc (vb 0xf0450880c20ce1891902442872c12cb vf2 rfl) (bc (vb 0x200410610820d24e28f2d024b vh4 rfl) vc)))) (by decide +kernel)
lemma vh5 : V 511 248 [21,42,67,140] 7 := va (Q:=248) (M:=511) (A:=[21,42,67,140]) (K:=7) (target:=248) (ngoal:=263) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vbe : V 715653162 176685096 [11010048,704643072,veh,136314888] 7 := va (Q:=176685096) (M:=715653162) (A:=[11010048,704643072,veh,136314888]) (K:=7) (target:=176685096) (ngoal:=538968066) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def viv : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (325,3,[65,320])) (.branch 62 (.leaf (390,3,[6,130,386])) (.leaf (902,3,[6,642,898])))) (.branch 124 (.leaf (54,3,[6,18,50])) (.branch 155 (.leaf (566,3,[2,48,530])) (.leaf (54,3,[2,18,48]))))) (.branch 279 (.branch 217 (.leaf (566,3,[6,530,562])) (.branch 248 (.leaf (902,3,[2,384,642])) (.leaf (390,3,[2,130,384])))) (.branch 310 (.leaf (365,4,[40,73,320])) (.branch 341 (.leaf (325,3,[5,65,321])) (.leaf (950,4,[2,48,384,658])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (438,4,[2,48,146,384])) (.branch 434 (.leaf (325,3,[1,65,320])) (.leaf (575,4,[7,57,530])))) (.branch 496 (.leaf (325,3,[5,65])) (.branch 527 (.leaf (575,3,[7,530,571])) (.leaf (63,3,[7,18,59]))))) (.branch 651 (.branch 589 (.leaf (390,3,[6,130])) (.branch 620 (.leaf (54,3,[18,48])) (.leaf (950,3,[6,658,946])))) (.branch 682 (.leaf (438,3,[6,146,434])) (.branch 713 (.leaf (390,3,[130,384])) (.leaf (365,3,[105,320])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK68 : v4 2047 1748 viv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vlh : V 2047 1748 [7,56,73,448,658] 8 := ve (Q:=1748) (M:=2047) (A:=[7,56,73,448,658]) (K:=8) (target:=1748) (ngoal:=299) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz viv) vgTreeOK68) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU70 : V 22554084693 1077937424 [21,1344,5505024,vfv,vc8] 7 := va (Q:=1077937424) (M:=22554084693) (A:=[21,1344,5505024,vfv,vc8]) (K:=7) (target:=1077937424) (ngoal:=21476147269) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU71 : V 24696063447 3221226768 [23,1472,vff,via,vfg] 7 := va (Q:=3221226768) (M:=24696063447) (A:=[23,1472,vff,via,vfg]) (K:=7) (target:=3221226768) (ngoal:=21474836679) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU75 : V 24702092759 3225945360 [23,1472,6029312,vfv,vd3,vc8] 10 := va (Q:=3225945360) (M:=24702092759) (A:=[23,1472,6029312,vfv,vd3,vc8]) (K:=10) (target:=3225945360) (ngoal:=21476147399) (m60:=vdq) (guard:=545392672) (binit:=579475618) (lanes:=[(22554084693,8),(24696063447,8),(23628088726,9),(20406075411,8),(20406076608,8)]) (by decide +kernel) (bc (vn rfl vgU70) (bc (vn rfl vgU71) (bc (vb 0x880d411a16025529b2e159c763 vld rfl) (bc (vb 0x930d410715f1201d8224588145889 vh5 rfl) (bc (vb 0x200580930d411f14b1811c2224147588889 vh5 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU76 : V 33294125023 3225945368 [31,1984,8126464,vfv,vd3,vc8,vg4] 11 := va (Q:=3225945368) (M:=33294125023) (A:=[31,1984,8126464,vfv,vd3,vc8,vg4]) (K:=11) (target:=3225945368) (ngoal:=30068179655) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(24702092759,11)]) (by decide +kernel) (bc (vn rfl vgU75) vc) (by decide +kernel)
lemma vgU78 : V 988286592 180880384 [3712,vfl,34078848,136315392,vfm] 7 := va (Q:=180880384) (M:=988286592) (A:=[3712,vfl,34078848,136315392,vfm]) (K:=7) (target:=180880384) (ngoal:=807406208) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU79 : V 14159232 13108480 [3456,524416,1048832,8390656] 5 := va (Q:=13108480) (M:=14159232) (A:=[3456,524416,1048832,8390656]) (K:=5) (target:=13108480) (ngoal:=1050752) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU82 : V 647498150 109576480 [38,2432,vgNf,34078850,68157700] 7 := va (Q:=109576480) (M:=647498150) (A:=[38,2432,vgNf,34078850,68157700]) (K:=7) (target:=109576480) (ngoal:=537921670) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def viw : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (613416960,3,[68157440,vcp])) (.branch 62 (.leaf (681574400,3,[136314880,671088640])) (.leaf (950009856,3,[136314880,939524096])))) (.branch 124 (.leaf (881852416,3,[68157440,872415232])) (.branch 155 (.leaf (402654720,3,[134218240,402653184])) (.leaf (9439488,3,[2304,1048832]))))) (.branch 279 (.branch 217 (.leaf (715653120,4,[34078720,136314880,704643072])) (.branch 248 (.leaf (9440512,4,[3328,1048832,9439488])) (.leaf (1018167296,4,[68157440,136314880,1006632960])))) (.branch 310 (.leaf (749731840,4,[68157440,136314880,738197504])) (.branch 341 (.leaf (984088576,4,[34078720,136314880,vfl])) (.leaf (402654720,3,[1536,134218240])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (950013440,5,[3584,136315392,vfm,939524096])) (.branch 434 (.leaf (438830720,6,[1664,34078848,136315392,436207616])) (.leaf (1573248,3,[384,1048832])))) (.branch 496 (.leaf (647495680,4,[34078720,68157440,vgNf])) (.branch 527 (.leaf (3840,3,[768,2304])) (.leaf (613419264,4,[2304,68157696,vcp]))))) (.branch 651 (.branch 589 (.leaf (939527680,4,[134218240,536872960,939524096])) (.branch 620 (.leaf (1573248,3,[384,524416])) (.leaf (915931136,4,[34078720,68157440,vfj])))) (.branch 682 (.leaf (950013440,6,[3584,136315392,vfm,939527680])) (.branch 713 (.leaf (950013440,5,[3584,136315392,939524096,947914752])) (.leaf (939527680,4,[3584,134218240,536872960])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK89 : v4 1056444288 247989504 viw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk7 : V 1056444288 247989504 [3968,1040187392,34078848,68157696,136315392,vfm] 10 := ve (Q:=247989504) (M:=1056444288) (A:=[3968,1040187392,34078848,68157696,136315392,vfm]) (K:=10) (target:=247989504) (ngoal:=808454784) (m60:=vi4) (guard:=585610922974906400) (binit:=658807820472949026) (lanes:=[(988286592,8),(14159232,6),(511182720,9),(374867328,8),(1022365440,8),(443025024,7),(477103872,7),(886050048,7),(7866240,6),(15732480,6)]) (vk (vz viw) vgTreeOK89) (by decide +kernel) (bc (vn rfl vgU78) (bc (vn rfl vgU79) (bc (vb 0x5d0cb1571d621c2503494484d851e4db654 vj4 rfl) (bc (vb 0x550c91571d60d429865c69a71e vbe rfl) (bc (vb 0x5609d1571ca21a2942c251e15821c095 vgU82 rfl) (bc (vb 0x4808a14b51659869c71e vjn rfl) (bc (vb 0x1ca21a2942d651e59821c715 vj2 rfl) (bc (vb 0x4c09d15721a29451e158095 vjn rfl) (bc (vb 0x1804a08e0cc11214b1941c22031c11470d6115145588 vjo rfl) (bc (vb 0x1805608e0cc1121571941ca2031c12870c2115106108 vjo rfl) vc)))))))))) (by decide +kernel)
lemma vli : V 46892318763 3388997672 [43,721420288,vep,vdn,vg3] 7 := va (Q:=3388997672) (M:=46892318763) (A:=[43,721420288,vep,vdn,vg3]) (K:=7) (target:=3388997672) (ngoal:=43503321091) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlj : V 50163875886 2382364712 [46,771751936,vdn,vib,vg3] 7 := va (Q:=2382364712) (M:=50163875886) (A:=[46,771751936,vdn,vib,vg3]) (K:=7) (target:=2382364712) (ngoal:=47781511174) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU100 : V 637692326 100671776 [38,2432,155648,vcz,vbp] 8 := va (Q:=100671776) (M:=637692326) (A:=[38,2432,155648,vcz,vbp]) (K:=8) (target:=100671776) (ngoal:=537020550) (m60:=vcj) (guard:=2080) (binit:=2145) (lanes:=[(637536678,7),(637689894,7)]) (by decide +kernel) (bc (vb 0x30411cd20e2d265f6a0764 vgU4 rfl) (bc (vb 898259667777380 vgU4 rfl) vc)) (by decide +kernel)
def vhj : vaf := (.branch 744 (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (335544340,3,[20,vgNa])) (.branch 62 (.leaf (402654720,3,[1536,134218240])) (.leaf (301989906,3,[18,vgN9])))) (.branch 124 (.leaf (301991040,3,[1152,33554560])) (.branch 155 (.leaf (24960,3,[384,8320])) (.leaf (40970,3,[10,8194]))))) (.branch 279 (.branch 217 (.leaf (369098774,4,[22,vgN9,vgNa])) (.branch 248 (.leaf (402687488,4,[1536,134251008,402654720])) (.leaf (436209280,4,[1664,33554560,134218240])))) (.branch 310 (.leaf (335560724,4,[20,67125252,335544340])) (.branch 341 (.leaf (vgk,4,[384,vb0,100663296])) (.leaf (167813130,4,[10,vdp,167772160])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (301998098,3,[18,vdp])) (.branch 434 (.leaf (469762076,4,[28,vgNa,vd8])) (.leaf (301999232,3,[1152,vb0])))) (.branch 496 (.leaf (469763840,4,[1792,67109120,134218240])) (.branch 527 (.leaf (436207642,4,[26,vgN9,vd8])) (.leaf (369100160,4,[1408,33554560,67109120]))))) (.branch 651 (.branch 589 (.leaf (469762076,3,[vgNa,134217756])) (.branch 620 (.leaf (25984,3,[1408,8320])) (.leaf (469813020,7,[28,1792,67127044,134251016,469762048])))) (.branch 682 (.leaf (503316510,5,[30,vgN9,vgNa,vd8])) (.branch 713 (.leaf (469763840,3,[67110656,134218240])) (.leaf (40986,3,[26,8194]))))))) (.branch 1116 (.branch 930 (.branch 837 (.branch 775 (.leaf (40970,3,[10,32776])) (.branch 806 (.leaf (24960,3,[384,16640])) (.leaf (41610,4,[10,640,33288])))) (.branch 868 (.leaf (1820,4,[260,520,1792])) (.branch 899 (.leaf (1820,4,[28,260,520])) (.leaf (24966,4,[6,384,16644]))))) (.branch 1023 (.branch 961 (.leaf (vgk,4,[384,vcq,100663296])) (.branch 992 (.leaf (167813130,4,[10,134250504,167772160])) (.leaf (369124736,5,[1408,vb0,vcq,369098752])))) (.branch 1054 (.leaf (436248602,5,[26,vdp,134250504,436207616])) (.branch 1085 (.leaf (436250240,6,[1664,vb0,301999232,436207616])) (.leaf (469813020,7,[28,1820,vbp,134251016,469762048])))))) (.branch 1302 (.branch 1209 (.branch 1147 (.leaf (469813020,7,[1792,1820,vbp,134251016,469762048])) (.branch 1178 (.leaf (369124736,6,[1408,vcq,vgk,369098752])) (.leaf (436248602,6,[26,134250504,167813130,436207616])))) (.branch 1240 (.leaf (369123350,6,[22,vdp,301998098,369098752])) (.branch 1271 (.leaf (436250240,5,[1664,34304,vb0,134251008])) (.leaf (369124736,5,[1408,17664,vb0,vcq]))))) (.branch 1395 (.branch 1333 (.leaf (369124736,5,[1408,vb0,vcq,369107072])) (.branch 1364 (.leaf (436248602,5,[26,32792,vdp,134250504])) (.leaf (369123350,5,[22,16404,vdp,67125252])))) (.branch 1426 (.leaf (100688262,5,[6,384,vbp,100663296])) (.branch 1457 (.leaf (167813770,5,[10,640,134251016,167772160])) (.leaf (436248602,5,[26,vdp,134250504,436215810]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK102 : v4 503441310 234890520 vhj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU102 : V 503441310 234890520 [30,1920,503316480,vcz,vbp,134251016] 10 := ve (Q:=234890520) (M:=503441310) (A:=[30,1920,503316480,vcz,vbp,134251016]) (K:=10) (target:=234890520) (ngoal:=268550790) (m60:=vj0) (guard:=vj1) (binit:=147578876995746) (lanes:=[(469878556,8),(369190294,8),(436315802,8),(503439390,8),(503441280,8),(369188886,7),(436315776,7),(124830,9)]) (vk (vz vhj) vgTreeOK102) (by decide +kernel) (bc (vn rfl vf3) (bc (vb 0x80410990c911f14e0da2a039e42469c722 vli rfl) (bc (vb 0x80da12014e25929f3de424722 vli rfl) (bc (vb 0x1063603a13e242471e vlj rfl) (bc (vb 0x4808a0c914b3603a23e142469c71e vlj rfl) (bc (vb 0x208711f14e29b2cf424645723 vj3 rfl) (bc (vb 0x811a14e18a29f2d04246cb723 vj3 rfl) (bc (vb 0x880ce11a14424f29b2ca3d241e vgU100 rfl) vc)))))))) (by decide +kernel)
lemma vj5 : V 11182122 8921128 [42,172032,532482,2129928] 6 := va (Q:=8921128) (M:=11182122) (A:=[42,172032,532482,2129928]) (K:=6) (target:=8921128) (ngoal:=2260994) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU108 : V 905973174 100664624 [54,vfj,vc7,vck,vgj] 8 := va (Q:=100664624) (M:=905973174) (A:=[54,vfj,vc7,vck,vgj]) (K:=8) (target:=100664624) (ngoal:=805308550) (m60:=vcw) (guard:=2080) (binit:=2145) (lanes:=[(369100182,7),(872418612,7)]) (by decide +kernel) (bc (vb 0x431061d521429865b71e vjn rfl) (bc (vb 0x430c50c62142982d635b3de45d vj5 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj6 : V 1006636860 201327928 [60,1006632960,vck,vgh,vgj] 8 := va (Q:=201327928) (M:=1006636860) (A:=[60,1006632960,vck,vgh,vgj]) (K:=8) (target:=201327928) (ngoal:=805308932) (m60:=vcj) (guard:=32) (binit:=32) (lanes:=[(469763868,8)]) (by decide +kernel) (bc (vb 0x4a0960d411814b20465b65c71e vbe rfl) vc) (by decide +kernel)
def vhk : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (369099158,6,[22,vc7,vck,369098752])) (.branch 62 (.leaf (301989906,3,[18,vgN9])) (.leaf (335544340,3,[20,vgNa])))) (.branch 124 (.leaf (369098774,4,[22,vgN9,vgNa])) (.branch 155 (.leaf (503317406,7,[30,vc7,vck,vgh,503316480])) (.leaf (838860850,3,[50,vgN9]))))) (.branch 279 (.branch 217 (.leaf (vda,3,[34,vgN9])) (.branch 248 (.leaf (872415284,3,[52,vgNa])) (.leaf (vgi,3,[36,vgNa])))) (.branch 310 (.leaf (905969718,4,[54,vgN9,vgNa])) (.branch 341 (.leaf (637534246,4,[38,vgN9,vgNa])) (.leaf (436207642,3,[vgN9,134217754])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (369099158,6,[22,384,vc7,vck])) (.branch 434 (.leaf (469762076,3,[vgNa,134217756])) (.leaf (503316510,4,[vgN9,vgNa,134217758])))) (.branch 496 (.leaf (301990034,4,[18,vc7,301989906])) (.branch 527 (.leaf (436207642,4,[26,vgN9,vd8])) (.leaf (469762076,4,[28,vgNa,vd8]))))) (.branch 651 (.branch 589 (.leaf (503316510,5,[30,vgN9,vgNa,vd8])) (.branch 620 (.leaf (369099158,5,[22,vc7,vck,369098774])) (.leaf (704643114,3,[vgN9,134217770])))) (.branch 682 (.leaf (973078586,3,[vgN9,134217786])) (.branch 713 (.leaf (738197548,3,[vgNa,134217772])) (.leaf (1006633020,3,[vgNa,134217788])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK111 : v4 1040191422 234882360 vhk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh3 : V 1040191422 234882360 [62,1040187392,vc7,vck,vgh,vgj] 10 := ve (Q:=234882360) (M:=1040191422) (A:=[62,1040187392,vc7,vck,vgh,vgj]) (K:=10) (target:=234882360) (ngoal:=805309062) (m60:=vi4) (guard:=vgNc) (binit:=8788065) (lanes:=[(503318430,9),(973082298,9),(905973174,9),(1006636860,9)]) (vk (vz vhk) vgTreeOK111) (by decide +kernel) (bc (vb 0x500960dc10414b1d221825e34505d4db64e vj4 rfl) (bc (vb 0x480da11414e04c20425e29805238a51d69c vle rfl) (bc (vn rfl vgU108) (bc (vn rfl vj6) vc)))) (by decide +kernel)
lemma vel : V 4095 166 [7,56,448,585,1170] 6 := va (Q:=166) (M:=4095) (A:=[7,56,448,585,1170]) (K:=6) (target:=166) (ngoal:=3929) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhl : vaf := (.branch 589 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (2570,3,[514,2560])) (.leaf (3264,3,[1088,3072]))) (.branch 93 (.leaf (30471,3,[1792,8711,17412])) (.leaf (30576,3,[1792,8736,17520])))) (.branch 186 (.branch 155 (.leaf (3598,4,[514,1028,3584])) (.leaf (3808,4,[544,1088,3584]))) (.branch 217 (.leaf (3536,4,[272,1088,3328])) (.branch 248 (.leaf (2827,4,[257,514,2816])) (.leaf (30576,3,[112,1792,8736,17472])))))) (.branch 434 (.branch 341 (.branch 310 (.leaf (30471,3,[7,1792,8706,17412])) (.leaf (3264,3,[192,1088]))) (.branch 372 (.leaf (2570,3,[10,514])) (.branch 403 (.leaf (2827,3,[514,2817])) (.leaf (3536,3,[1088,3344]))))) (.branch 496 (.branch 465 (.leaf (3536,4,[208,272,1088])) (.leaf (32527,5,[15,3840,8706,17412,32519]))) (.branch 527 (.leaf (32752,5,[240,3840,8736,17472,32624])) (.branch 558 (.leaf (2827,4,[11,257,514])) (.leaf (32752,5,[3840,8736,17648,30576]))))))) (.branch 899 (.branch 744 (.branch 651 (.branch 620 (.leaf (32527,5,[3840,8719,17412,30471])) (.leaf (30583,4,[112,1792,8743,17476]))) (.branch 682 (.leaf (1911,4,[112,551,1092,1792])) (.branch 713 (.leaf (30583,4,[7,1792,8738,17524])) (.leaf (1911,4,[7,546,1140,1792]))))) (.branch 806 (.branch 775 (.leaf (32752,6,[240,3840,8736,13104,17472])) (.leaf (15280,4,[176,2816,8736,13104]))) (.branch 837 (.leaf (23821,4,[13,3328,17412,21765])) (.branch 868 (.leaf (32527,5,[15,7937,8706,17412])) (.leaf (32752,5,[240,7952,8736,17472])))))) (.branch 1054 (.branch 961 (.branch 930 (.leaf (238,4,[34,68,224])) (.leaf (238,4,[14,34,68]))) (.branch 992 (.leaf (24814,5,[14,224,8226,24678])) (.branch 1023 (.leaf (24814,5,[14,224,16452,24678])) (.leaf (240,3,[48,96]))))) (.branch 1116 (.branch 1085 (.leaf (15,3,[5,6])) (.leaf (240,3,[48,64,96]))) (.branch 1147 (.leaf (15,3,[2,5,6])) (.branch 1178 (.leaf (255,5,[17,34,68,240])) (.leaf (255,5,[15,17,34,68]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK118 : v4 65535 1708 vhl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU118 : V 65535 1708 [15,240,3840,4369,8738,17476] 9 := ve (Q:=1708) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=1708) (ngoal:=63827) (m60:=vfn) (guard:=vgNc) (binit:=9054369) (lanes:=[(61166,8),(48059,7),(56797,7),(61695,7)]) (vk (vz vhl) vgTreeOK118) (by decide +kernel) (bc (vb 0x4304404504e14918a1cb19b1dc2dd04f05005104c vf3 rfl) (bc (vb 0x404508d0060411901c320724828e2c9 vel rfl) (bc (vb 0x500820c310414f1851c620724d2882c9 vel rfl) (bc (vb 0x410820d24e28f2d020b249 vh4 rfl) vc)))) (by decide +kernel)
def vhm : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (402654720,3,[1536,vei])) (.branch 62 (.leaf (469763840,4,[1792,67109120,vei])) (.leaf (469845788,7,[28,1792,vbp,vcy,469762048])))) (.branch 124 (.leaf (780,3,[12,260])) (.branch 155 (.leaf (780,3,[260,768])) (.leaf (24960,3,[384,8320]))))) (.branch 279 (.branch 217 (.leaf (1820,4,[260,1040,1792])) (.branch 248 (.leaf (469845760,5,[1792,vcq,268502016,469763840])) (.leaf (1820,4,[28,260,1040])))) (.branch 310 (.leaf (73746,3,[18,8194])) (.branch 341 (.leaf (469845788,7,[28,1820,vbp,vcy,469762048])) (.leaf (301991040,3,[1152,vei])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (469762076,4,[28,vgNa,vgm])) (.branch 434 (.leaf (25472,4,[896,8320,24960])) (.leaf (74880,3,[1152,8320])))) (.branch 496 (.leaf (436209280,3,[1664,vei])) (.branch 527 (.leaf (234905614,4,[14,67125252,234889218])) (.leaf (369100160,4,[1408,67109120,vei]))))) (.branch 651 (.branch 589 (.leaf (503318400,4,[1920,67109120,vei])) (.branch 620 (.leaf (17164,4,[12,780,16644])) (.leaf (436281370,4,[26,268501008,436215810])))) (.branch 682 (.leaf (vgk,4,[384,vb0,100663296])) (.branch 713 (.leaf (469845788,7,[1792,1820,vbp,vcy,469762048])) (.leaf (503406622,5,[30,67125252,268501008,503324674])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK134 : v4 503441310 234890520 vhm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU134 : V 503441310 234890520 [30,1920,503316480,vcz,vbp,vcy] 10 := ve (Q:=234890520) (M:=503441310) (A:=[30,1920,503316480,vcz,vbp,vcy]) (K:=10) (target:=234890520) (ngoal:=268550790) (m60:=vj0) (guard:=vgNc) (binit:=8792225) (lanes:=[(436315802,9),(58254,8),(469878556,8),(124830,9)]) (vk (vz vhm) vgTreeOK134) (by decide +kernel) (bc (vb 0x80da12014e25929f3de424722 vgU8 rfl) (bc (vb 0x240430410c50cc16119f1c42022461ca3483873c938e vgU0 rfl) (bc (vb 55487620362912721 vf3 rfl) (bc (vb 0x20c618824c35f3a13e4423 vk6 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj7 : V 39728601445 1073742112 [37,2368,151552,vcv,veo] 8 := va (Q:=1073742112) (M:=39728601445) (A:=[37,2368,151552,vcv,veo]) (K:=8) (target:=1073742112) (ngoal:=38654859333) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(39728449893,8)]) (by decide +kernel) (bc (vn rfl vgU1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj8 : V 40802347430 2147492128 [38,155648,40802189312,vci,veo] 8 := va (Q:=2147492128) (M:=40802347430) (A:=[38,155648,40802189312,vci,veo]) (K:=8) (target:=2147492128) (ngoal:=38654855302) (m60:=vfh) (guard:=32) (binit:=32) (lanes:=[(158118,8)]) (by decide +kernel) (bc (vn rfl vlg) vc) (by decide +kernel)
def vhn : vaf := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (11811205323,6,[11,1073786945,vci,vi3])) (.branch 80 (.leaf (11811205131,6,[11,1073786881,veg,vi3])) (.leaf (16106189248,6,[1073803328,2147491968,4294983936,16106127360])))) (.branch 160 (.leaf (7516221888,6,[1073770560,2147491968,4294983936,7516192768])) (.branch 200 (.leaf (10737418250,3,[10,vdo])) (.leaf (6442451328,3,[vg0,6442450944]))))) (.branch 360 (.branch 280 (.leaf (24960,3,[16640,24576])) (.branch 320 (.leaf (vic,3,[9,vd4])) (.leaf (11811160075,4,[11,vd4,vdo])))) (.branch 400 (.leaf (6442475904,4,[24576,4294983936,6442450944])) (.branch 440 (.leaf (15032385920,4,[vg0,6442451328,15032385536])) (.leaf (57728,4,[16640,24960,57344])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (5368709440,3,[vg0,5368709120])) (.branch 560 (.leaf (10737418378,4,[10,via,10737418250])) (.leaf (15032385934,5,[14,via,vfg,15032385536])))) (.branch 640 (.leaf (15032443264,5,[57344,4294983936,6442475904,15032385536])) (.branch 680 (.leaf (40970,3,[10,8194])) (.leaf (16106127808,5,[1073741888,vg0,6442451328,16106127360]))))) (.branch 840 (.branch 760 (.leaf (9663676489,4,[9,vff,vic])) (.branch 800 (.leaf (11811205323,7,[11,45067,vcv,vci,vi3])) (.leaf (5368729920,4,[20480,4294983936,5368709120])))) (.branch 880 (.leaf (11811205323,6,[11,45056,vcv,vci,vi3])) (.branch 920 (.leaf (40970,3,[8194,40960])) (.leaf (11811160267,5,[11,vff,via,11811160075])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK141 : v4 16106189775 3221233928 vhn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj9 : V 16106189775 3221233928 [15,61440,16106127360,vcv,vci,veo] 10 := ve (Q:=3221233928) (M:=16106189775) (A:=[15,61440,16106127360,vcv,vci,veo]) (K:=10) (target:=3221233928) (ngoal:=12884955847) (m60:=vg1) (guard:=vgNc) (binit:=8788065) (lanes:=[(62415,9),(13958697805,9),(15032443790,9),(16106128335,9)]) (vk (vgf vhn) vgTreeOK141) (by decide +kernel) (bc (vb 0xd0470810df14e0521cc20626408f3e1 vj7 rfl) (bc (vb 0x30c61a121f2642e230f3d2 vj7 rfl) (bc (vb 13616325404772 vj8 rfl) (bc (vb 0xf0610c91441921e424c35f848 vj8 rfl) vc)))) (by decide +kernel)
def vho : vaf := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (3264,3,[192,2176])) (.leaf (102,3,[34,96]))) (.branch 93 (.leaf (28859,3,[176,8235,16520])) (.leaf (31664,3,[176,8736,19328])))) (.branch 186 (.branch 155 (.leaf (238,4,[34,136,224])) (.leaf (3808,4,[224,544,2176]))) (.branch 217 (.leaf (3536,4,[208,272,2176])) (.branch 248 (.leaf (3264,3,[2176,3072])) (.leaf (119,4,[17,34,112])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (31664,3,[176,2816,8736,18560])) (.leaf (28859,3,[11,176,8226,16520]))) (.branch 372 (.leaf (102,3,[6,34])) (.leaf (3536,4,[272,2176,3328])))) (.branch 465 (.branch 434 (.leaf (119,4,[7,17,34])) (.leaf (3536,3,[464,2176]))) (.branch 496 (.leaf (119,3,[34,113])) (.branch 527 (.leaf (32752,5,[240,3840,8736,18560,31728])) (.leaf (28927,5,[15,240,8226,16520,28923]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (32752,5,[240,8736,20352,31664])) (.leaf (28927,5,[240,8239,16520,28859]))) (.branch 651 (.leaf (31675,4,[176,2816,8747,18568])) (.leaf (3003,4,[176,555,2184,2816])))) (.branch 744 (.branch 713 (.leaf (31675,4,[11,176,8738,19336])) (.leaf (3003,4,[11,176,546,2952]))) (.branch 775 (.leaf (32752,6,[240,3840,8736,13104,18560])) (.branch 806 (.leaf (14192,4,[112,1792,8736,13104])) (.leaf (20701,4,[13,208,16520,20633])))))) (.branch 992 (.branch 899 (.branch 868 (.leaf (28927,5,[15,4337,8226,16520])) (.leaf (32752,5,[3840,4592,8736,18560]))) (.branch 930 (.leaf (3598,4,[514,2056,3584])) (.branch 961 (.leaf (3598,4,[14,514,2056])) (.leaf (28174,5,[14,3584,8706,27146]))))) (.branch 1054 (.branch 1023 (.leaf (28174,5,[14,3584,18440,27146])) (.leaf (3840,3,[768,2560]))) (.branch 1085 (.leaf (15,3,[9,10])) (.branch 1116 (.leaf (3840,3,[768,2048,2560])) (.leaf (15,3,[2,9,10]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK147 : v4 65535 1708 vho = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU147 : V 65535 1708 [15,240,3840,4369,8738,18568] 9 := ve (Q:=1708) (M:=65535) (A:=[15,240,3840,4369,8738,18568]) (K:=9) (target:=1708) (ngoal:=63827) (m60:=vfn) (guard:=vgNc) (binit:=9054369) (lanes:=[(61166,8),(46967,7),(56797,7),(65295,7)]) (vk (vz vho) vgTreeOK147) (by decide +kernel) (bc (vb 0x704304504e15b01d1dc2082492ca04f05005104c141046 vf3 rfl) (bc (vb 0x404508600e04708804908d0412422832d028a vel rfl) (bc (vb 0x500c210714f10910424d2862c5 vel rfl) (bc (vb 0x408110d14e18f1d02082462852c72492ca vh4 rfl) vc)))) (by decide +kernel)
def vhp : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (325,3,[260,320])) (.branch 62 (.leaf (54,3,[36,48])) (.leaf (1349,3,[260,1344])))) (.branch 124 (.leaf (566,3,[36,560])) (.branch 155 (.leaf (1974,5,[146,292,560,1408])) (.leaf (1901,5,[73,292,552,1344]))))) (.branch 279 (.branch 217 (.leaf (455,4,[130,260,448])) (.branch 248 (.leaf (63,4,[9,36,56])) (.leaf (1479,4,[130,260,1472])))) (.branch 310 (.leaf (575,4,[9,36,568])) (.branch 341 (.leaf (1414,4,[128,260,1408])) (.leaf (557,4,[8,36,552])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (54,3,[18,48])) (.branch 434 (.leaf (325,3,[65,320])) (.leaf (1974,5,[128,292,560,1408])))) (.branch 496 (.leaf (1901,5,[8,292,552,1344])) (.branch 527 (.leaf (438,4,[48,146,384])) (.leaf (566,4,[18,54,560]))))) (.branch 651 (.branch 589 (.leaf (1349,4,[65,325,1344])) (.branch 620 (.leaf (566,3,[18,32,560])) (.leaf (1349,3,[65,256,1344])))) (.branch 682 (.leaf (54,3,[18,32,48])) (.branch 713 (.leaf (325,3,[65,256,320])) (.leaf (365,4,[40,73,320])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK151 : v4 2047 1620 vhp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc0 : V 2047 1620 [73,146,292,568,1472] 8 := ve (Q:=1620) (M:=2047) (A:=[73,146,292,568,1472]) (K:=8) (target:=1620) (ngoal:=427) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vhp) vgTreeOK151) (by decide +kernel) (vc) (by decide +kernel)
def vhq : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (74880,3,[8320,73728])) (.branch 62 (.leaf (24960,3,[8320,24576])) (.leaf (4793472,4,[73728,532608,4718592])))) (.branch 124 (.leaf (1573248,3,[524416,1572864])) (.branch 155 (.leaf (1597824,4,[24576,532608,1572864])) (.leaf (2621450,3,[10,524290]))))) (.branch 279 (.branch 217 (.leaf (24960,3,[16640,24576])) (.branch 248 (.leaf (1573248,3,[1048832,1572864])) (.leaf (6923392,5,[106496,532608,4793472,6815744])))) (.branch 310 (.leaf (1597824,4,[24576,1065216,1572864])) (.branch 341 (.leaf (7341340,4,[1048836,4195356,7340032])) (.leaf (7456028,5,[114688,1065220,4260892,7340032])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (73746,3,[8194,73728])) (.branch 434 (.leaf (2621578,4,[10,524418,2621450])) (.leaf (74898,3,[8322,73728])))) (.branch 496 (.leaf (7988608,6,[122880,532608,1065216,4260864,7864320])) (.branch 527 (.leaf (4792338,4,[73728,532482,4718592])) (.leaf (4793490,4,[73728,532610,4718592]))))) (.branch 651 (.branch 589 (.leaf (6815770,3,[524290,4194330])) (.branch 620 (.leaf (6815770,4,[26,524290,4194320])) (.leaf (57728,4,[16640,24960,57344])))) (.branch 682 (.leaf (7988608,7,[122880,1065216,1597824,4260864,7864320])) (.branch 713 (.leaf (5858688,6,[90112,532608,1065216,4260864,5767168])) (.leaf (40970,3,[10,8194])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK164 : v4 7989150 4728088 vhq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vka : V 7989150 4728088 [30,122880,7864320,532610,1065220,4260880] 10 := ve (Q:=4728088) (M:=7989150) (A:=[30,122880,7864320,532610,1065220,4260880]) (K:=10) (target:=4728088) (ngoal:=3261062) (m60:=vdq) (guard:=133152) (binit:=141474) (lanes:=[(58254,8),(3670926,8),(7989120,8)]) (vk (vz vhq) vgTreeOK164) (by decide +kernel) (bc (vb 0x240410c50cc16118f1c72082490d034224424678e25f vgU0 rfl) (bc (vb 0x240410c50cc1611951c72082490d64c224424679425f vgU0 rfl) (bc (vb 0x1b05d09e0ce10f15119a1c120324c2822521063ca4c750954b588555 vf2 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU167 : V 8255455 4728088 [31,126976,8126464,266305,532610,1065220,4260880] 11 := va (Q:=4728088) (M:=8255455) (A:=[31,126976,8126464,266305,532610,1065220,4260880]) (K:=11) (target:=4728088) (ngoal:=3527367) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(7989150,11)]) (by decide +kernel) (bc (vn rfl vka) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU173 : V 65535 862 [15,240,3840,4642,9284,18568] 9 := va (Q:=862) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=9) (target:=862) (ngoal:=64673) (m60:=vdq) (guard:=vgNc) (binit:=9050209) (lanes:=[(46967,8),(56251,8),(60893,8),(65520,7)]) (by decide +kernel) (bc (vb 0x1d05b09c0ce1431841cd20b2492c71cf2d02d1 vf3 rfl) (bc (vb 0x4708d1031490501c61c224828f2c52cb2ca vf2 rfl) (bc (vb 0x5008710214f08808520324e2892c624b2ca vf2 rfl) (bc (vb 0xd04e08f0d01011421831c42052462872c8 vh4 rfl) vc)))) (by decide +kernel)
def vhr : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (9439488,3,[1048832,9437184,9439232])) (.branch 62 (.leaf (5767190,3,[524290,1048580,5767168])) (.leaf (2340,3,[36,260,2084])))) (.branch 124 (.leaf (13633792,3,[1048832,13631488,13633536])) (.branch 155 (.leaf (2356,3,[52,260,2100])) (.leaf (5767574,5,[22,524418,1048836,5767168]))))) (.branch 279 (.branch 217 (.leaf (13633792,3,[1048576,8390656,13631488])) (.branch 248 (.leaf (5767552,3,[524416,1048576,5767168])) (.leaf (9439488,3,[1048576,8390656,9437184])))) (.branch 310 (.leaf (1573248,3,[524416,1048576,1572864])) (.branch 341 (.leaf (2340,3,[4,36,2080])) (.leaf (2356,3,[4,52,2080])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (1573248,3,[1048832,1572864,1572992])) (.branch 434 (.leaf (9439488,3,[1048832,9437184])) (.leaf (2340,3,[36,260])))) (.branch 496 (.leaf (5767552,3,[1048832,5767168,5767296])) (.branch 527 (.leaf (14158208,4,[524416,1048576,8390656,14155776])) (.leaf (9963904,4,[524416,1048576,8390656,9961472]))))) (.branch 651 (.branch 589 (.leaf (9439524,4,[36,1048836,9437184])) (.branch 620 (.leaf (1573248,3,[1048832,1572864])) (.leaf (5767574,4,[524418,1048836,5767168,5767190])))) (.branch 682 (.leaf (2340,3,[36,2080])) (.branch 713 (.leaf (9439524,4,[36,1048836,9437184,9439268])) (.leaf (2486,4,[54,130,260,2102])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK186 : v4 14159286 13108528 vhr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU186 : V 14159286 13108528 [54,14155776,524418,1048836,8390688] 8 := ve (Q:=13108528) (M:=14159286) (A:=[54,14155776,524418,1048836,8390688]) (K:=8) (target:=13108528) (ngoal:=1050758) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vhr) vgTreeOK186) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU188 : V 732692523 176685096 [vd7,721420288,17039361,veh,136314888] 8 := va (Q:=176685096) (M:=732692523) (A:=[vd7,721420288,17039361,veh,136314888]) (K:=8) (target:=176685096) (ngoal:=556007427) (m60:=vcw) (guard:=32) (binit:=32) (lanes:=[(715653162,8)]) (by decide +kernel) (bc (vn rfl vbe) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU191 : V 988282938 180879416 [58,vfl,136314888,272629776,545259552] 8 := va (Q:=180879416) (M:=988282938) (A:=[58,vfl,136314888,272629776,545259552]) (K:=8) (target:=180879416) (ngoal:=807403522) (m60:=vfh) (guard:=32) (binit:=32) (lanes:=[(443023386,8)]) (by decide +kernel) (bc (vb 0x5e0da11c1454c65425845d7716 vbe rfl) vc) (by decide +kernel)
def vhs : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (301989906,3,[vgm,301989888])) (.branch 62 (.leaf (vda,3,[536870944,vfi])) (.leaf (838860850,4,[vgm,536870944,838860800])))) (.branch 124 (.leaf (301991040,3,[vei,301989888])) (.branch 155 (.leaf (838864000,4,[vei,536872960,838860800])) (.leaf (851446912,6,[272630784,vfm,838860800,838864000]))))) (.branch 279 (.branch 217 (.leaf (851446912,5,[3200,272630784,vfm,838860800])) (.branch 248 (.leaf (301989906,3,[18,vgm])) (.leaf (vda,3,[34,536870944])))) (.branch 310 (.leaf (838860850,4,[50,vgm,536870944])) (.branch 341 (.leaf (402654720,3,[vei,402653184])) (.leaf (436209280,3,[vei,436207616])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (973082240,4,[vei,536872960,vfl])) (.branch 434 (.leaf (939527680,4,[vei,536872960,939524096])) (.leaf (987762304,6,[136318592,272630784,vfm,vfl])))) (.branch 496 (.leaf (436207642,4,[vd8,vgm,436207616])) (.branch 527 (.leaf (704643114,4,[vd8,536870944,704643072])) (.leaf (973078586,5,[vd8,vgm,536870944,vfl]))))) (.branch 651 (.branch 589 (.leaf (987762304,6,[272630784,vfm,vfl,975179392])) (.branch 620 (.leaf (954207744,6,[272630784,vfm,939524096,941624832])) (.leaf (301991040,3,[1152,vei])))) (.branch 682 (.leaf (436207642,4,[26,vd8,vgm])) (.branch 713 (.leaf (704643114,4,[42,vd8,536870944])) (.leaf (973078586,5,[58,vd8,vgm,536870944])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK193 : v4 988286650 180880440 vhs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU193 : V 988286650 180880440 [58,3712,vfl,136315400,272630800,545261600] 10 := ve (Q:=180880440) (M:=988286650) (A:=[58,3712,vfl,136315400,272630800,545261600]) (K:=10) (target:=180880440) (ngoal:=807406210) (m60:=vdq) (guard:=vgNc) (binit:=8788065) (lanes:=[(851971250,9),(715655850,9),(988282938,9),(443025050,9)]) (vk (vz vhs) vgTreeOK193) (by decide +kernel) (bc (vb 87666526646922986781 vgU186 rfl) (bc (vb 9284756956485858654 vgU188 rfl) (bc (vn rfl vgU191) (bc (vb 0x4a0960dc1041541cc21a05e28609d585697 vj6 rfl) vc)))) (by decide +kernel)
lemma vgU196 : V 721596459 167780392 [176128,721420288,16781313,vdp,134250504] 7 := va (Q:=167780392) (M:=721596459) (A:=[176128,721420288,16781313,vdp,134250504]) (K:=7) (target:=167780392) (ngoal:=553816067) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU198 : V 956305017 134218808 [57,956301312,16777281,vgh,vgj] 7 := va (Q:=134218808) (M:=956305017) (A:=[57,956301312,16777281,vgh,vgj]) (K:=7) (target:=134218808) (ngoal:=822086209) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU202 : V 37077786658 2181046304 [139264,vfi,36507222016,2181046274] 5 := va (Q:=2181046304) (M:=37077786658) (A:=[139264,vfi,36507222016,2181046274]) (K:=5) (target:=2181046304) (ngoal:=34896740354) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU204 : V 39268270080 75497472 [147456,vcp,38654705664,4363141120] 5 := va (Q:=75497472) (M:=39268270080) (A:=[147456,vcp,38654705664,4363141120]) (K:=5) (target:=75497472) (ngoal:=39192772608) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU206 : V 15445690 13116472 [58,3712,15204352,2130440,4260880,vgNc] 10 := va (Q:=13116472) (M:=15445690) (A:=[58,3712,15204352,2130440,4260880,vgNc]) (K:=10) (target:=13116472) (ngoal:=2329218) (m60:=vj0) (guard:=vj1) (binit:=160841752783010) (lanes:=[(108186,8),(208050,8),(11184810,8),(15445632,8),(6922266,7),(11182122,7),(237626,6),(241280,6)]) (by decide +kernel) (bc (vb 0x100640df12014b1d224d14e402 vb1 rfl) (bc (vb 0x806412015f01228e2cd286402 vb1 rfl) (bc (vb 0x80ce15a24d2d90c63d23de4c45505dc vgU196 rfl) (bc (vb 0x160d71141581901dd25929c2de34b40a44c vgU198 rfl) (bc (vb 0x550c911b1d62d035841e59a vj2 rfl) (bc (vb 0x550c915b1d62d035845e35a vj2 rfl) (bc (vb 0xce11a1600c63d241e3e4 vgU202 rfl) (bc (vb 0x1d524f29b2e13583d241e3e4 vgU204 rfl) vc)))))))) (by decide +kernel)
def vht : vaf := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (2570,3,[10,2056])) (.leaf (102,3,[6,68]))) (.branch 93 (.leaf (28893,3,[13,8404,16520])) (.leaf (32013,3,[13,9220,19720])))) (.branch 186 (.branch 155 (.leaf (238,4,[14,68,136])) (.leaf (3598,4,[14,1028,2056]))) (.branch 217 (.leaf (2827,4,[11,257,2056])) (.branch 248 (.leaf (119,4,[7,17,68])) (.leaf (32013,3,[13,3328,9220,18440])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (28893,3,[13,208,8260,16520])) (.leaf (2570,3,[2056,2560]))) (.branch 372 (.leaf (102,3,[68,96])) (.leaf (2827,4,[257,2056,2816])))) (.branch 465 (.branch 434 (.leaf (119,4,[17,68,112])) (.leaf (2827,3,[267,2056]))) (.branch 496 (.leaf (119,3,[23,68])) (.branch 527 (.leaf (32527,5,[15,3840,9220,18440,32015])) (.leaf (28927,5,[15,240,8260,16520,28895]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (32527,5,[15,9220,20232,32013])) (.leaf (28927,5,[15,8436,16520,28893]))) (.branch 651 (.leaf (32221,4,[13,3328,9428,18568])) (.leaf (3549,4,[13,1236,2184,3328])))) (.branch 744 (.branch 713 (.leaf (32221,4,[13,208,9284,19848])) (.leaf (3549,4,[13,208,1092,3464]))) (.branch 775 (.leaf (32527,6,[15,3840,9220,13573,18440])) (.branch 806 (.leaf (14087,4,[7,1792,9220,13573])) (.leaf (20667,4,[11,176,16520,20633])))))) (.branch 992 (.branch 899 (.branch 868 (.leaf (28927,5,[240,4127,8260,16520])) (.leaf (32527,5,[3840,4367,9220,18440]))) (.branch 930 (.leaf (3808,4,[1088,2176,3584])) (.branch 961 (.leaf (3808,4,[224,1088,2176])) (.leaf (28384,5,[224,3584,9280,27840]))))) (.branch 1054 (.branch 1023 (.leaf (28384,5,[224,3584,18560,27840])) (.leaf (240,3,[144,192]))) (.branch 1085 (.leaf (3840,3,[1280,3072])) (.branch 1116 (.leaf (3840,3,[1280,2048,3072])) (.leaf (240,3,[64,144,192]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK213 : v4 65535 1708 vht = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU213 : V 65535 1708 [15,240,3840,4369,9284,18568] 9 := ve (Q:=1708) (M:=65535) (A:=[15,240,3840,4369,9284,18568]) (K:=9) (target:=1708) (ngoal:=63827) (m60:=vfn) (guard:=vgNc) (binit:=9054369) (lanes:=[(61166,8),(46967,7),(56251,7),(65520,7)]) (vk (vz vht) vgTreeOK213) (by decide +kernel) (bc (vb 0x805d09b0dc10e14518300420724b2492ca14f15015114c142006 vf3 rfl) (bc (vb 0x70490880ce10400508d0412432822d0 vel rfl) (bc (vb 0x704908d0c81011431100c224628f2c5 vel rfl) (bc (vb 0xd04e08f0d01041411821c32082452862c72c92ca vh4 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkb : V 37581109475 vdm [2240,143360,vcx,vcv,vci] 8 := va (Q:=vdm) (M:=37581109475) (A:=[2240,143360,vcx,vcv,vci]) (K:=8) (target:=vdm) (ngoal:=34359875779) (m60:=vfh) (guard:=32) (binit:=32) (lanes:=[(vgz,8)]) (by decide +kernel) (bc (vn rfl vb1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU230 : V 52626197617 1086325808 [49,3136,12845056,veq,vfw] 8 := va (Q:=1086325808) (M:=52626197617) (A:=[49,3136,12845056,veq,vfw]) (K:=8) (target:=1086325808) (ngoal:=51539871809) (m60:=vcw) (guard:=32) (binit:=32) (lanes:=[(vfu,8)]) (by decide +kernel) (bc (vb 0x2406312015f19228e2cd vb1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU232 : V vid 1086325816 [57,3648,ver,vg4,veq,vfw] 10 := va (Q:=1086325816) (M:=vid) (A:=[57,3648,ver,vg4,veq,vfw]) (K:=10) (target:=1086325816) (ngoal:=60131904065) (m60:=vdq) (guard:=545392672) (binit:=562436258) (lanes:=[(vie,8),(vi5,8),(44034165353,9),(52626197617,9),(61218229824,9)]) (by decide +kernel) (bc (vb 0x240630df12014419224d28e841 vb1 rfl) (bc (vb 0x240630df120144316357453841 vb1 rfl) (bc (vb 0x240620df16018c1ca1c73163584530c6041 vkb rfl) (bc (vn rfl vgU230) (bc (vb 0xa05314b1811d615f2cd2e23584635a0464 vkb rfl) vc))))) (by decide +kernel)
lemma vgU235 : V 63366479552 3234341888 [3776,15466496,vgn,2148016256,8592065024,vg5,vif] 9 := va (Q:=3234341888) (M:=63366479552) (A:=[3776,15466496,vgn,2148016256,8592065024,vg5,vif]) (K:=9) (target:=3234341888) (ngoal:=60132137664) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkc : V 28998217755 3225952280 [27,7077888,28991029248,vgl,vg6,vg7] 8 := va (Q:=3225952280) (M:=28998217755) (A:=[27,7077888,28991029248,vgl,vg6,vg7]) (K:=8) (target:=3225952280) (ngoal:=25772265475) (m60:=vdq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU237 : V 54774414528 3234341888 [3264,ves,54760833024,2148016256,vg5,vif] 8 := va (Q:=3234341888) (M:=54774414528) (A:=[3264,ves,54760833024,2148016256,vg5,vif]) (K:=8) (target:=3234341888) (ngoal:=51540072640) (m60:=vdq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU238 : V 63351009339 3221233720 [59,vgn,veg,8589967368,17179934736,34359869472] 7 := va (Q:=3221233720) (M:=63351009339) (A:=[59,vgn,veg,8589967368,17179934736,34359869472]) (K:=7) (target:=3221233720) (ngoal:=60129775619) (m60:=18014398509481983) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU239 : V 63351013056 3221234688 [3776,vgn,2147491968,8589967872,17179935744,34359871488] 7 := va (Q:=3221234688) (M:=63351013056) (A:=[3776,vgn,2147491968,8589967872,17179935744,34359871488]) (K:=7) (target:=3221234688) (ngoal:=60129778368) (m60:=17592186044415) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU240 : V 54774411315 3234340912 [51,ves,54760833024,vgl,vg7,vet] 7 := va (Q:=3234340912) (M:=54774411315) (A:=[51,ves,54760833024,vgl,vg7,vet]) (K:=7) (target:=3234340912) (ngoal:=51540070403) (m60:=vj0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkd : V 46182346795 3230146600 [43,vd7,vgl,vg6,vet,vg2] 8 := vb 18021990631588 vkc rfl
lemma vgU242 : V 22554084693 1077937424 [21,1344,5505024,vfv,vc8,veq] 7 := va (Q:=1077937424) (M:=22554084693) (A:=[21,1344,5505024,vfv,vc8,veq]) (K:=7) (target:=1077937424) (ngoal:=21476147269) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vke : V 61203287673 1073742904 [57,3648,8589935112,vd5,34359740448,vg8] 7 := vb 0x2308a0c50cb1571a12042d54a41a2181 vgU242 rfl
lemma vgU244 : V 22548665685 1073743120 [21,1344,86016,vcv,veo,vft] 7 := va (Q:=1073743120) (M:=22548665685) (A:=[21,1344,86016,vcv,veo,vft]) (K:=7) (target:=1073743120) (ngoal:=21474922565) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkf : V 61218229824 1086325760 [3648,ver,8592032256,vi6,34368129024,vg8] 7 := vb 0x2408c1181a121724f2893224164a3193 vgU244 rfl
lemma vkg : V 16506942 13115448 [62,16252928,532482,2129928,4259856,vbq] 7 := va (Q:=13115448) (M:=16506942) (A:=[62,16252928,532482,2129928,4259856,vbq]) (K:=7) (target:=13115448) (ngoal:=3391494) (m60:=vi4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkh : V 32767 334 vgA4 7 := va (Q:=334) (M:=32767) (A:=vgA4) (K:=7) (target:=334) (ngoal:=32433) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU250 : V 520222656 234890496 [1984,520093696,16781376,vb0,vcq,268502016] 7 := va (Q:=234890496) (M:=520222656) (A:=[1984,520093696,16781376,vb0,vcq,268502016]) (K:=7) (target:=234890496) (ngoal:=285332160) (m60:=18014398509481983) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vki : V 65535 2630 vgA1 7 := va (Q:=2630) (M:=65535) (A:=vgA1) (K:=7) (target:=2630) (ngoal:=62905) (m60:=vg1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkj : V 11451115 8921128 [43,2752,532610,2130440,vgNc,vd7] 7 := vb 0xd04109e0c211914318e1c421424529b2c61d039c44948f44a54b5cc453552558 vki rfl
lemma vfq : V 22548579669 1073743120 [21,1344,vff,vfg,vd5] 6 := va (Q:=1073743120) (M:=22548579669) (A:=[21,1344,vff,vfg,vd5]) (K:=6) (target:=1073743120) (ngoal:=21474836549) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjp : V vie 1073742872 [25,1600,8589935112,vd5,vg9] 6 := vb 0x2308a0c50cb1a12041a2181 vfq rfl
set_option maxRecDepth 10000 in
lemma vkk : V vi5 1077936152 [25,6553600,vha,17184063504,vg9] 6 := vb 0x230960c50cb1a22174a1181 vfq rfl
set_option maxRecDepth 10000 in
lemma vkl : V vhb 1082130472 [41,vd9,vha,vhc,vc9] 6 := vb 0x230960c514b1a42184a1841 vfq rfl
set_option maxRecDepth 10000 in
lemma vkm : V vfu 1073742896 [49,3136,vd5,34359740448,vfo] 6 := vb 0x2308c10b1451a12061a4007 vfq rfl
set_option maxRecDepth 10000 in
lemma vkn : V 52626197568 1086325760 [3136,12845056,vi6,34368129024,vfo] 6 := vb 0x2408c1181a12172894a3193 vfq rfl
lemma vgU260 : V 788529199 234881064 [47,788529152,16777217,vgN9,vgNa,vd8] 6 := va (Q:=234881064) (M:=788529199) (A:=[47,788529152,16777217,vgN9,vgNa,vd8]) (K:=6) (target:=234881064) (ngoal:=553648135) (m60:=vfp) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vko : V 7188507 4726808 [27,532482,2129928,4259856,7077888] 6 := vb 0xa04109c0c210314e19e1cf2140d62902d330c1441db28540644d44b207408589412417 vjd rfl
lemma vkp : V 771943296 234889472 [2944,771751936,vb0,vcq,134251008] 6 := va (Q:=234889472) (M:=771943296) (A:=[2944,771751936,vb0,vcq,134251008]) (K:=6) (target:=234889472) (ngoal:=537053824) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkq : V 13581504 13116416 [3264,532608,4260864,8521728,ves] 6 := vb 0x18c20b2473123913cd49e4da59b5dc vkp rfl
lemma vix : V 4095 1100 vgA3 6 := va (Q:=1100) (M:=4095) (A:=vgA3) (K:=6) (target:=1100) (ngoal:=2995) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkr : V 11811205835 3221233672 [11,704,vci,8589967880,vi3] 6 := vb 0x60490950c31220211850602422982d030c34b30a4df0e4554544307016301 vix rfl
lemma vks : V 57996217728 2160592128 [3456,14155776,2148008064,4296016128,vi6] 6 := va (Q:=2160592128) (M:=57996217728) (A:=[3456,14155776,2148008064,4296016128,vi6]) (K:=6) (target:=2160592128) (ngoal:=55835625600) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU270 : V 46182349547 3230146600 [43,2752,vd7,vg2,2148016258,8592065032,34368260128] 9 := va (Q:=3230146600) (M:=46182349547) (A:=[43,2752,vd7,vg2,2148016258,8592065032,34368260128]) (K:=9) (target:=3230146600) (ngoal:=42952202947) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(46182346795,9)]) (by decide +kernel) (bc (vn rfl vkd) vc) (by decide +kernel)
lemma vgU271 : V 61218226233 1086324792 [57,ver,vg8,vha,17184063504,vhc] 7 := va (Q:=1086324792) (M:=61218226233) (A:=[57,ver,vg8,vha,17184063504,vhc]) (K:=7) (target:=1086324792) (ngoal:=60131901441) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU272 : V vid 1086325816 [57,3648,ver,vg8,vg4,veq,vfw] 9 := va (Q:=1086325816) (M:=vid) (A:=[57,3648,ver,vg8,vg4,veq,vfw]) (K:=9) (target:=1086325816) (ngoal:=60131904065) (m60:=vdq) (guard:=vj1) (binit:=151907130284129) (lanes:=[(61218226233,8),(61203287673,8),(61218229824,8),(vie,7),(vi5,7),(vhb,7),(vfu,7),(52626197568,7)]) (by decide +kernel) (bc (vn rfl vgU271) (bc (vn rfl vke) (bc (vn rfl vkf) (bc (vn rfl vjp) (bc (vn rfl vkk) (bc (vn rfl vkl) (bc (vn rfl vkm) (bc (vn rfl vkn) vc)))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkt : V 108186 9240 [26,1664,8322,33288,66576] 6 := vb 0x804708a0c910b35f3e1423 vfq rfl
lemma vjq : V 839068850 33563696 [50,204800,838860800,vcz,vcy] 6 := va (Q:=33563696) (M:=839068850) (A:=[50,204800,838860800,vcz,vcy]) (K:=6) (target:=33563696) (ngoal:=805505154) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viy : V 511 150 [21,42,67,176] 5 := va (Q:=150) (M:=511) (A:=[21,42,67,176]) (K:=5) (target:=150) (ngoal:=361) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhu : vaf := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (18253611025,3,[17,vdr])) (.branch 80 (.leaf (vic,3,[9,vdb])) (.leaf (19327352850,3,[18,vdr])))) (.branch 160 (.leaf (10737418250,3,[10,vdb])) (.branch 200 (.leaf (74880,3,[1152,66560])) (.leaf (26843545625,4,[25,vdb,vdr]))))) (.branch 360 (.branch 280 (.leaf (73746,3,[18,65552])) (.branch 320 (.leaf (19327353984,3,[1152,vfx])) (.leaf (40970,3,[10,32776])))) (.branch 400 (.leaf (20401094675,3,[19,vdr])) (.branch 440 (.leaf (11811160075,3,[11,vdb])) (.leaf (27917287450,4,[26,vdb,vdr])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (74898,4,[18,1152,66576])) (.branch 560 (.leaf (18253612096,3,[1088,vfx])) (.leaf (19327427712,3,[1152,17179935744])))) (.branch 640 (.leaf (28991029275,4,[27,vdb,vdr])) (.branch 680 (.leaf (19327354002,4,[18,1152,vd5])) (.leaf (19327426578,3,[18,17179934736]))))) (.branch 840 (.branch 760 (.leaf (10737459210,3,[10,8589967368])) (.branch 800 (.leaf (41610,4,[10,640,33288])) (.leaf (19327427730,4,[18,1152,vft])))) (.branch 880 (.leaf (41610,3,[10,33416])) (.branch 920 (.leaf (20401095872,3,[1216,vfx])) (.leaf (10737418890,4,[10,640,8589935112])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK280 : v4 28991141595 3221234712 vhu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vku : V 28991141595 3221234712 [27,1728,28991029248,vci,8589967880,vft] 9 := ve (Q:=3221234712) (M:=28991141595) (A:=[27,1728,28991029248,vci,8589967880,vft]) (K:=9) (target:=3221234712) (ngoal:=25769906883) (m60:=vfn) (guard:=2233928386592) (binit:=2443342129314) (lanes:=[(108186,7),(vie,7),(11811205835,7),(20401173715,7),(28991141568,7),(11811205131,6),(20401172499,6)]) (vk (vgf vhu) vgTreeOK280) (by decide +kernel) (bc (vn rfl vkt) (bc (vn rfl vjp) (bc (vn rfl vkr) (bc (vb 0x1205110e15f19e1dd29a2cd10b048120063 vjq rfl) (bc (vb 0x160640950e012216118a1c12181822832d430c3443c540630e2a31d021f20b307 vix rfl) (bc (vb 0x40460980021140201a11e420c2153093483c710e32209f005301 viy rfl) (bc (vb 0x404609800c1021201a11e421401530934840730e02309f viy rfl) vc))))))) (by decide +kernel)
lemma vkv : V 15179385 12583992 [57,3648,ver,2130440,4260880,vgNc] 6 := va (Q:=12583992) (M:=15179385) (A:=[57,3648,ver,2130440,4260880,vgNc]) (K:=6) (target:=12583992) (ngoal:=2595393) (m60:=vfn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkw : V 15978300 12584248 [60,3840,15728640,2130440,4260880,vgNc] 8 := va (Q:=12584248) (M:=15978300) (A:=[60,3840,15728640,2130440,4260880,vgNc]) (K:=8) (target:=12584248) (ngoal:=3394052) (m60:=vdq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU285 : V 23628088726 2152203536 [22,1408,5767168,vd3,vc8,veq] 7 := va (Q:=2152203536) (M:=23628088726) (A:=[22,1408,5767168,vd3,vc8,veq]) (K:=7) (target:=2152203536) (ngoal:=21475885190) (m60:=vcw) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU289 : V 19332072594 2152203280 [18,1152,4718592,vd3,veq] 5 := va (Q:=2152203280) (M:=19332072594) (A:=[18,1152,4718592,vd3,veq]) (K:=5) (target:=2152203280) (ngoal:=17179869314) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU291 : V 3445 1328 [53,3392,65,260,1040] 5 := va (Q:=1328) (M:=3445) (A:=[53,3392,65,260,1040]) (K:=5) (target:=1328) (ngoal:=2117) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey293 : Nat → List W → Nat := vbt 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x240240002802c00110118002202201cf0072013493000638638804d2013011c404601960064053401480a68029011c404600028a28000073c8001a6db019e598000a280280471011802ca00b00030cb20196196406796600000a00a015d4056033c80cc057501580a40a690004514401349300047101180aea02b015540540238808c0269009806da01b00db403601a68068045101100a68a69009a4026033cb300052053480cf2cc0009a4980000880880575015806da01b014d005202ba80ac036d00d800124920002492401248048000d34d0001a6db000145140004804c000d36d80cf2cc001144044000480480679660000220230002490000049200001967980012012000440440002802c000500500c70c40 0x240000002c000001180000022000000720000130000000188008201300104046000000640000014800000290010404600000028000001c8000001b0000198000208008000001180082002000000320000196400410400000000a00000056000000cc000001580000029000000440000130000000118000002b000000540000008c00000098000001b00000036000000680000011000000290000002600208200000001480082080000009800000008800000158000001b00000052000000ac000000d800000120000002400000048000000d0000001b000000140000004c000000d8008208000000044000000480000660000000230000090000001200000001980000012000000440000002c000000500000c40 0x2000000020000001000000020000008200200020820002082080041001001040040010400400410010008200200104004000020a20000030c000006c0008208000082002000410118020800800010c900082082002082000000800800104004000c80cc010400400200208000011000004930000110000008202b001040540008808c0009000002080080010403600208068041001000000a6900024026010410000000534804104000002400000080080004100100082002004100100020800800410010000048000000900002080080001041000020820000050000008008000036000410400001040040004004000410400000200200004100000410000000660000020020000400400008008000100100410400 0x200200002002000100100002002001040040003083000410410004c00000118000001900000052000000a4800801180000000000000000618000020820104100000a000000410010002c000000020820010410400410400000000000041001000208008041001000800820000410400020820000410010082002001040040002080080041001004100100082002001040040044000000208208001040040208330001001040082080000104100000000000410010004100100104004000a2802801040040001041000004104012000000004344000086c80000410400048048000104100820800011000000000000002492400002202200000000000000000001041000000000000000000028028000000000820800 0x1c80000013000000620620004c00130118004601960020053400400000000011c400000000000000000000010410018e188000a000280460000002c000b00000000019000640660000000000000104004001040040053401480a400000000000001041000041001000ac8008015100100208008002080080065801900d9001001a200200000000008208200082002003300000040041000820cc000820800000000000564004006c8008014800000208008002490090000000000000000000000000008208000104100000000000000000000514500cc0000000000000000000004104000000000000000000000000000009249000000000000000000000000000000000c40000 0x1cf00100000000006380000000000000000000000000000000000000000000000000000000000000000000018618019800000000000000000000000000000000000019600000679000000000000158400402080080056000000000000000000000000000004600000000000000000000000000000260000006c00000000000000000000000000000a40a690000000000000000000000000cc000000980000000000000000000000000000000000002b0000003600000000000000000000000000000000000000000000000000000000000000820800cc0cc0000000000000000006600000000000000000000000000000010410000000000000000000000000000000000000000 0x60000000c0000001800000030000000800000014000000200000004000000080000000c000000180000003000000060000000c0000001800000060000000c0000001400000020000000500000006000000100000003000000030000000c0000001800000030000000300000008000000140000002000000050000000a000000140000002000000060000000a000000140000002000000050000000a00000018000000200000006000000080000000c000000300000006000000060000001c00000038000000400000008000000100000003000000060000000800000010000000380000006000000080000000c000000380000004000000060000000c0000003800000030000000600000010000000180000003
def vgTree293 : vaf := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (13044800,3,[3136,4260864,8521728,12845056])) (.leaf (40970,3,[10,8194]))) (.branch 93 (.leaf (40971,4,[11,8194,40970])) (.leaf (139298,3,[34,8194])))) (.branch 186 (.branch 155 (.leaf (73746,3,[18,8194])) (.leaf (208115,7,[51,3264,8322,74898,133152]))) (.branch 217 (.leaf (74880,3,[1152,66560])) (.branch 248 (.leaf (74880,3,[1152,8320])) (.leaf (139299,4,[35,8194,139298])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (13577408,7,[3264,532608,4793472,8521728,ves])) (.leaf (73746,3,[18,65552]))) (.branch 372 (.leaf (9052194,4,[34,532482,8912896])) (.leaf (13577408,6,[532608,4260864,8521728,ves,13372608])))) (.branch 465 (.branch 434 (.leaf (108251,7,[27,1728,8322,41610,66576])) (.leaf (73747,4,[19,8194,73746]))) (.branch 496 (.leaf (41610,4,[10,640,8322])) (.branch 527 (.leaf (108251,6,[27,8322,34504,66576])) (.leaf (108186,6,[26,8322,34440,66576]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (4792338,4,[18,532482,4718592])) (.leaf (74898,4,[18,1152,8322]))) (.branch 651 (.leaf (74898,4,[18,1152,66576])) (.leaf (7184411,7,[27,532482,2129928,4792338,7077888])))) (.branch 744 (.branch 713 (.leaf (11444267,7,[43,532482,2662410,vbq,vd7])) (.leaf (10911785,3,[41,2129928,vbq,vd9]))) (.branch 775 (.leaf (7184411,6,[27,532482,4259856,7110664])) (.branch 806 (.leaf (11444267,6,[43,532482,vbq,11304968])) (.leaf (139298,3,[34,131104])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (5055680,4,[1216,73728,532608,4260864,4980736])) (.leaf (13577408,6,[532608,4260864,8521728,8522944,ves]))) (.branch 930 (.leaf (10750569,4,[41,2665,2097672,8390688])) (.leaf (13577408,6,[532608,4260864,8522944,ves])))) (.branch 1023 (.branch 992 (.leaf (5054483,5,[19,73747,532482,4259856])) (.leaf (10914409,5,[41,2665,2130440,vgNc,10750569]))) (.branch 1054 (.leaf (9052194,4,[34,vbq,8912896])) (.branch 1085 (.leaf (6922266,5,[26,532506,4259856,6848520])) (.leaf (7184411,5,[27,532507,4259856,7110664])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (7184411,6,[27,2129928,4259856,6651929,7077888])) (.leaf (5054483,4,[19,73728,532482,4259856,4980736]))) (.branch 1209 (.leaf (9314339,5,[35,139299,532482,vbq])) (.leaf (11182122,5,[42,532522,vbq,11042824])))) (.branch 1302 (.branch 1271 (.leaf (11444267,5,[43,532523,vbq,11304968])) (.leaf (9314339,4,[35,139264,532482,vbq,9175040]))) (.branch 1333 (.leaf (5055680,5,[1216,74944,532608,4260864])) (.branch 1364 (.leaf (141474,4,[34,2176,133152])) (.leaf (10750569,3,[41,2097672,8390688,vd9])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (11444267,6,[43,2129928,vbq,10911785,vd7])) (.leaf (13574195,6,[51,204851,532482,4259856,vbq]))) (.branch 1488 (.leaf (11444267,6,[43,532482,2129928,vbq,11280386])) (.leaf (40970,3,[10,32776])))) (.branch 1581 (.branch 1550 (.leaf (13577408,6,[532608,4260864,8521728,ves,13574144])) (.leaf (6653529,4,[1625,2130440,4260880,6553625,6651904]))) (.branch 1612 (.leaf (99929,3,[25,34376,66576])) (.branch 1643 (.leaf (2924555,5,[532482,2129928,2883584,2883595])) (.leaf (9314339,4,[35,532515,vbq,9175040]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (2662410,5,[532482,2129928,2621440,2621450])) (.leaf (13577408,6,[3264,4260864,8521728,13044800,ves]))) (.branch 1767 (.leaf (108251,6,[27,1728,8322,66576,99864])) (.leaf (3705,3,[57,1560,3120])))) (.branch 1860 (.branch 1829 (.leaf (41610,3,[10,33416])) (.leaf (9314339,3,[532515,vbq,9175040,9314304]))) (.branch 1891 (.leaf (10911785,3,[41,vbq,10780680])) (.branch 1922 (.leaf (10911785,3,[41,vbq,vd9,10911752])) (.leaf (6651929,3,[25,4259856,6553600,6651912])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (9314339,4,[532515,vbq,9175040,9175075])) (.leaf (5054483,4,[532499,4259856,4980736,4980755]))) (.branch 2046 (.leaf (13044849,4,[49,4260880,vgNc,12848192,13041664])) (.leaf (5055680,5,[1216,532608,794816,4980736])))) (.branch 2139 (.branch 2108 (.leaf (15171641,4,[57,4259856,vbq,ver,15171592])) (.leaf (139298,3,[34,131072,131104]))) (.branch 2170 (.leaf (139299,3,[35,131072,131104])) (.branch 2201 (.leaf (40971,3,[11,32768,32776])) (.leaf (73746,3,[18,65536,65552])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK293 : v4 15711995 13116472 vgTree293 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU293 : V 15711995 13116472 [59,3776,15466496,532610,2130440,4260880,vgNc] 10 := ve (Q:=13116472) (M:=15711995) (A:=[59,3776,15466496,532610,2130440,4260880,vgNc]) (K:=10) (target:=13116472) (ngoal:=2595523) (m60:=0xffffffffffffffffffffffff) (guard:=37479099070394009632) (binit:=42163700511359510627) (lanes:=[(15179385,7),(13581555,9),(6923930,8),(11451115,8),(108186,7),(208050,7),(7188507,7),(11448363,7),(13581504,7),(4793490,6),(9054370,6)]) (vk vgKey293 vgTreeOK293) (by decide +kernel) (bc (vn rfl vkv) (bc (vb 0x1204c0930d41061181901ca20e28405630f403015585 vkw rfl) (bc (vb 0x4808a0c910b3603e1423516 vgU285 rfl) (bc (vn rfl vkj) (bc (vn rfl vkt) (bc (vb 0x804708c10b14935f423461 vfq rfl) (bc (vn rfl vko) (bc (vb 0xa04109c0c211214319e1cf2140d62902d330c3441db28528630b2073485c9318 vjd rfl) (bc (vn rfl vkq) (bc (vb 3540003 vgU289 rfl) (bc (vb 0x804311414919214e2982c7 vgU291 rfl) vc))))))))))) (by decide +kernel)
def ve5 : Nat → List W → Nat := vji 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x120120000ac0aeb00006586590000e40e790000a680290000a40a690000a68a6900008e28e304c04d2013064001865908c08e20230000aea02b0000aea02b0000038e79000001865904c04c04c00000aea02b04c04d24c00c400000310a400000290c40c70c4002400000090c40030c7104400000110c40c70c400000032cb2084000002106400186590c40000c710000030c7100008e202304c04d20130a400280290a400000290c40c400000c40000c710a400280290a4000002906400006590c40000c4008c08e202304400004400e40e7800000000220220e40e400000a40a400290a40a6802908c08e202306406400000cc0cc000008c08e20230ac0ac002b0a40a4000004c04c00000a40a68a400440450000000000a00a08c08c00000c40c70c400c40c40c400c40c400000000cf2cc00840860000044044000008408400000a40a680000a40a680290a40a4002906406400190640658019084086084000006da01b000028000a044044000000000120120a40a6802900000228a20a40a40029000000a28a000002a02b08c08c002300000124800000aea02b084084000008c08e202308c08e2023000000a00a0a40a400290a40a6802900000220220a8000002a0c40000c710c80000032064000064006400006400000012480064065801904c000001302c000000b08c00000230c40000c4008800000220480000480028000000a04800000120a40a680290e40000039044000044006400000190c400000310a40000029044000001102400000090840000021 0x12000000002b000000001900000000390000000029000000002900000000290000000023000000001300000000190000000023000000002b000000002b0000000039000000001900000004c0000000002b00000004c0040000001002000000080000000c400200000008000000003104000000100000000c400000000032080000002000000000190000000031000000003100000000230000000013000000002900000000290000c4000000000000310000000029000000002900000000190400000400000000002304000004000000e4000000000000220200200000000000002900000000290000000023020020000004004000000000000023000000002b020020000004004000000000a400000400410000000000000a08008000000000c400000000c4000004004000000000000cc00800820000040040000008008000000000a4000000000000290000000029000000001900000000190000000840000000001b000000000a00004400000000000012000000002900000000220000000029000000000a000000002b00000000230000000480000000002b000084000000000000230000000023000000000a000000002900000000290000000022000000002a0000000031000000003202000006400000000640000000048000000000190000000013000000000b00000000230000000c4000000000220000000480000000000a0000000012000000002900000000390000000440000000001900000000310000000029000000001100000000090000000021 0x10010000008008200002086480000200e4800002080080000200a480000208a48000008208200004c0000000000065900008c0000000020800800000820020000008e48000000864800000c00c0000008200200000c20c0080000002008000000200000c400000240000000040001041004400000000000c400000000000c80084000000002000086480000000c4000000104100000082002000045001108000200200800000020080080000004000004100200008008020000000802000006480800000800000086002104400000000200208000000002002004004000000000a400000000a4000000008c00000400400000080080000000800820020000a40029080080000004c00800000200208a400440000000000000800808c0080000040041040004004004000800800000000041040008400000000440000000084000000002002080000000a400000000a4000002006400080200648008000084084000000820020000080002040040000000000020020000a4002900000008800000a400290000000280000000a00a00808c000200000020800000082002080080000000808c200200008c000000000020020200a400080200a48008000000200202000000080000000c4004000000100400000400020000020000000104000000640000040000001002000000080800000020040000040008000000200400000400020000000804000000100000a4000002000000080400000400020000000804000000100200000008040000001002000000080800000020 0x200ac80000410410000040041000008200200000800820000082082000008208e0040041001002000082080800820020000082002000008200200000010410000001041000004c0000000028a00a00004c00000c400000000a400000000000c70c4000000000000800020c60000000000004004104000000002082000000000004000104100000000c710000020c6000000c200300004c00000840020021084000002108408400000800000c600240008009024000000904000004100c4000000000008c0000000000000004004100000000000000080080000002002000080200208008008008202306400000000cc008000000808c20020000ac00000a4000000000000000000a00a28a400440440000000000000000000000000800820c400800800c400c4000000000004924800840840000000000000000000000000a00a280000000a680290000a40029040040001004004100100800820800000041001000000000000000000000000000000002002080080000002082020020000800000020820000022022088088002200000000000000820020000000000008808a202200800820020000000000080080002008008200200000000000080000002004000004100800000020000000000004000004000000000000020020800800000000000000000000000000000008000008000000000000000000000000000000000000000000020020800804000000100000000000040000001008000000200800000020000000000000000000000000000000 0x80082000006400000000c00c300000a400000000a400000000a4000000008c000004c0082002040001041008c00820020000a680290000ac80080000030c30000000000000800800800000820020008008208000000000000000000000040041040000000000000c40000000000000000008008208000000010410000000000006400000000400000410000000000000008c000004004100100a400000000a400000000c400000000c400000000a400000000a4000000006400000000000000000080082002000000000000a00a2800000000000000e400000000800800020080082002008008200200000000000000000000008008200200200200008000000000000000000000a400000000000000000000000000000000000000c400000000c40000000000000000000008208000000000000000000000000000000000a400000000200208008020020000806400000000640000000084000000000006ca00a0000000000000000000000000000000800820020000000000008008000200000000000000000000008c000000000000000000000aca00a000000000008c000000008808a202200000000000a400000000a400000000000000000000000000008000008200000000000000000000000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000080082002008000000200000000000000000000000000000000000000000000000000000000000000000000000 0xac000000000000000000e4000000000000000000000000000000000000000000000000000000064000000000000000000000ac000000000000000000000000000000000004004004000000ac000004004104000000000000000000000008008208000000000000000000000000000000000c400000000000030c3000000000000000000000080000082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40000000000000000000000000000a400000000a4000000008c00000000000000000000000000008c000000008008000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc000000000000000000000000000000000000000000000800820020080080002000000000000000000000000000000000000000000000000000000000000000000000000a4000000000000000000a40000000000000000000000000000000000000000000000000000000000000000000000000000008c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000640000019000000000000000000000000000000000000000000000000000000000000000000000000000000000a4000002900000000000000000000000000000000000000000000000000000000000000000000000000000000 0x300000000040000000004000000000400000000030000000003000000000300000000050000000005000000000600000000050000000006000000000600000000030000000003000000000600000000070000000006000000000400000000040000000006000000000300000000060000000003000000000600000000060000000003000000000600000000060000000003000000000500000000050000000005000000000500000000050000000006000000000500000000050000000006000000000400000000050000000003000000000600000000030000000005000000000600000000060000000006000000000400000000040000000006000000000700000000040000000003000000000500000000040000000003000000000300000000060000000006000000000400000000070000000004000000000300000000030000000005000000000600000000060000000006000000000600000000050000000007000000000300000000030000000003000000000600000000040000000006000000000400000000060000000007000000000300000000070000000003000000000700000000070000000003000000000600000000060000000003000000000400000000070000000004000000000300000000040000000003000000000700000000030000000003000000000300000000040000000003000000000300000000030000000003000000000700000000050000000003000000000400000000040000000004000000000300000000030000000003
def vea : vaf := (.branch 2280 (.branch 1120 (.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (35433480225,3,[33,veu])) (.branch 80 (.leaf (vic,3,[9,vdb])) (.leaf (18253611025,3,[17,vdr])))) (.branch 200 (.branch 160 (.leaf (vi2,4,[41,vdb,veu])) (.leaf (52613349425,4,[49,vdr,veu]))) (.branch 240 (.leaf (26843545625,4,[25,vdb,vdr])) (.leaf (18253612096,3,[1088,vfx]))))) (.branch 400 (.branch 320 (.leaf (61203284025,5,[57,vdb,vdr,veu])) (.branch 360 (.leaf (44034326569,7,[41,vd9,vg6,vet,vi2])) (.leaf (19327352850,3,[18,vdr])))) (.branch 480 (.branch 440 (.leaf (10737418250,3,[10,vdb])) (.leaf (19327353984,3,[1152,vfx]))) (.branch 520 (.leaf (36507222050,3,[34,veu])) (.leaf (52613352512,4,[3136,vfx,34359740416])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (37580963875,3,[35,veu])) (.branch 640 (.leaf (11811160075,3,[11,vdb])) (.leaf (20401094675,3,[19,vdr])))) (.branch 760 (.branch 720 (.leaf (26850197529,7,[25,6553600,vg6,vg7,26843545625])) (.leaf (74880,3,[1152,66560]))) (.branch 800 (.leaf (26843547200,4,[1600,8589935104,vfx])) (.leaf (26843547200,3,[8589936192,vfx]))))) (.branch 960 (.branch 880 (.leaf (53687091250,4,[50,vdr,veu])) (.branch 920 (.leaf (vfu,7,[49,3136,vd5,34359740448])) (.leaf (45097156650,4,[42,vdb,veu])))) (.branch 1040 (.branch 1000 (.leaf (139298,3,[34,8194])) (.leaf (44034326569,6,[41,8600715272,vet,vc9]))) (.branch 1080 (.leaf (vhb,6,[41,8600682504,vhc,vc9])) (.leaf (40970,3,[10,8194]))))))) (.branch 1680 (.branch 1400 (.branch 1240 (.branch 1160 (.leaf (vi7,7,[35,9175040,vgl,36516274210,vcx])) (.branch 1200 (.leaf (vi7,7,[35,2156666882,36516274210,vcx])) (.leaf (35442130944,3,[8650752,vhd])))) (.branch 1320 (.branch 1280 (.leaf (11444267,7,[43,532482,vbq,11313162])) (.leaf (74880,3,[1152,8320]))) (.branch 1360 (.leaf (37590138915,7,[35,2156658690,36516134946,vcx])) (.leaf (172075,6,[43,40970,139298]))))) (.branch 1520 (.branch 1440 (.leaf (41610,4,[10,640,8322])) (.branch 1480 (.leaf (vhb,6,[41,10747945,vha,vhc,vc9])) (.leaf (141474,4,[34,2176,8322])))) (.branch 1600 (.branch 1560 (.leaf (44034326569,6,[41,10747945,vg6,vet,vc9])) (.leaf (73746,3,[18,8194]))) (.branch 1640 (.leaf (18258067456,3,[4456448,vig])) (.leaf (2621450,3,[10,524290])))))) (.branch 1960 (.branch 1800 (.branch 1720 (.leaf (7184411,7,[27,532482,4259856,7118858])) (.branch 1760 (.leaf (35442264128,5,[2112,8652864,vif,35433480192])) (.leaf (26850197529,6,[25,8596520968,vg7,vg9])))) (.branch 1880 (.branch 1840 (.leaf (vi5,6,[25,8596488200,17184063504,vg9])) (.leaf (vhb,6,[41,vd9,10747945,vha,vhc]))) (.branch 1920 (.leaf (44034326569,6,[41,vd9,10911785,vg6,vet])) (.leaf (44034326528,5,[vd9,8592064512,42960322560,vc9]))))) (.branch 2120 (.branch 2040 (.branch 2000 (.leaf (35442130944,3,[vhd,35433480192])) (.leaf (18258067456,3,[vig,18253611008]))) (.branch 2080 (.leaf (35442262016,4,[34368258048,35433480192,35442130944])) (.leaf (13577408,7,[3264,4260864,4793472,8521728,ves])))) (.branch 2200 (.branch 2160 (.leaf (52626194432,4,[vig,vhd,vfo])) (.leaf (52626197568,6,[12845056,vi6,34368130112,vfo]))) (.branch 2240 (.leaf (52626394176,6,[12845056,vg5,34368261184,vfo])) (.leaf (37590138880,3,[vhd,37581488128])))))))) (.branch 3400 (.branch 2840 (.branch 2560 (.branch 2400 (.branch 2320 (.leaf (40970,3,[10,32776])) (.branch 2360 (.leaf (18258132992,4,[17184129024,18253611008,18258067456])) (.leaf (44034329152,5,[vd9,8592067136,42960325184,vc9])))) (.branch 2480 (.branch 2440 (.leaf (20406075392,3,[vig,20401618944])) (.leaf (44034162688,4,[8592031744,vhd,vc9]))) (.branch 2520 (.leaf (46182170667,7,[43,10747945,vd7,vha,vhc])) (.leaf (vi7,6,[35,vgl,2156666882,vet,vcx]))))) (.branch 2680 (.branch 2600 (.leaf (54774202368,4,[vig,vhd,54761357312])) (.branch 2640 (.leaf (26850099200,4,[8592031744,vig,vg9])) (.leaf (vi7,6,[35,9175040,2148016163,vet,vcx])))) (.branch 2760 (.branch 2720 (.leaf (44034326569,6,[41,vd9,vg6,vet,vc9])) (.leaf (vhb,6,[41,vd9,vha,vhc,vc9]))) (.branch 2800 (.leaf (61218226176,5,[8592031744,vig,vhd,vg8])) (.leaf (139298,3,[34,131104])))))) (.branch 3120 (.branch 2960 (.branch 2880 (.leaf (61218455552,6,[ver,8592064512,17184129024,42960322560,vg8])) (.branch 2920 (.leaf (18253612096,3,[vfx,18253611008])) (.leaf (vi7,5,[35,8781857,9175040,vet])))) (.branch 3040 (.branch 3000 (.leaf (52613352512,4,[vfx,34359740416,vfo])) (.leaf (vie,6,[25,8589936200,vd5,vg9]))) (.branch 3080 (.leaf (vi2,5,[41,vdb,vic,vc9])) (.leaf (44023578665,5,[41,8589967368,9663709193,vc9]))))) (.branch 3240 (.branch 3160 (.leaf (vfu,6,[49,vd5,34359741536,vfo])) (.branch 3200 (.leaf (52626194432,5,[12845056,vhd,35442130944,vfo])) (.leaf (vi2,5,[41,veu,35433480225,vc9])))) (.branch 3320 (.branch 3280 (.leaf (44023578665,5,[41,34359869472,35433611297,vc9])) (.leaf (20406149139,5,[19,4522001,4980736,vg7]))) (.branch 3360 (.leaf (9314339,5,[35,532482,794627,9175040])) (.leaf (199793,3,[49,66576,134240]))))))) (.branch 3960 (.branch 3680 (.branch 3520 (.branch 3440 (.leaf (vfu,6,[49,3136,3185,vd5,34359740448])) (.branch 3480 (.leaf (26843645529,6,[25,8589968968,vft,vg9])) (.leaf (35433480225,3,[veu,35433480192])))) (.branch 3600 (.branch 3560 (.leaf (208050,6,[50,3200,8322,66576,199728])) (.leaf (52626394176,6,[3136,12845056,vg5,vif,vfo]))) (.branch 3640 (.leaf (18253611025,3,[vdr,18253611008])) (.leaf (52613549169,6,[49,vft,34359872608,vfo]))))) (.branch 3800 (.branch 3720 (.leaf (vic,3,[vdb,9663676416])) (.branch 3760 (.leaf (52626394176,6,[3136,12845056,13044800,vg5,vif])) (.leaf (vi2,4,[vdb,veu,vc9])))) (.branch 3880 (.branch 3840 (.leaf (52613349425,4,[vdr,veu,vfo])) (.leaf (20406150336,6,[1216,794816,4980736,2148016256,vg5]))) (.branch 3920 (.leaf (11444267,7,[43,532482,2662410,vbq,vd7])) (.leaf (20406076608,6,[1216,786624,4980736,2148008064,vi6])))))) (.branch 4240 (.branch 4080 (.branch 4000 (.leaf (99929,3,[25,34376,66576])) (.branch 4040 (.leaf (233081,3,[57,36424,66576,199728])) (.leaf (11444267,6,[43,532482,vbq,11304968])))) (.branch 4160 (.branch 4120 (.leaf (11444267,6,[43,2129928,vbq,10911785,vd7])) (.leaf (vi7,5,[35,9175040,vet,37581496322]))) (.branch 4200 (.leaf (26843645529,6,[25,1625,8589967880,vft,vg9])) (.leaf (20406149139,5,[19,4980736,vg7,20401627138]))))) (.branch 4400 (.branch 4320 (.branch 4280 (.leaf (9316579,5,[35,532610,8521952,9175040])) (.leaf (10914409,3,[41,2132552,vgNc,vd9]))) (.branch 4360 (.leaf (10750569,3,[41,2099784,8390688,vd9])) (.leaf (10911785,3,[41,2129928,vbq,vd9])))) (.branch 4480 (.branch 4440 (.leaf (14945913,4,[57,2100808,4195344,12586032,ver])) (.leaf (6653529,4,[25,2131528,4260880,6553600]))) (.branch 4520 (.leaf (11274987,4,[43,524418,2099912,8390688,vd7])) (.leaf (73746,3,[18,65552])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK294 : v4 vgo vhe vea = true := by decide +kernel
abbrev vgP294 : List (Nat × Nat) := [(63366479552,10),(28998217755,9),(54774414528,9),(63351009339,8),(63351013056,8),(54774411315,8),(46182346795,9),(61203287673,8),(61218229824,8),(15708219,8),(26850203225,8),(37590284515,8),(11451115,8),(vie,7),(vi5,7),(vhb,7),(vfu,7),(52626197568,7),(63366234112,7),(7188507,7),(13581504,7),(11811205835,7),(20406153235,7),(37590282275,7),(46182349547,10),(vid,10),(28991141595,10),(54761045235,10),(15711995,11)]
abbrev vjl := vgFreeRoots vgo vhe 12 [59,3776,15466496,vgn,2148016258,8592065032,17184130064,34368260128] vgP294
abbrev vd1 := vgFreeTail vgo 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 12 vjl
abbrev vd2 := vgb (vgt vea ve5) vgo vhe 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck294_0 : ((vd1.drop 0).take 3).all vd2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck294_1 : ((vd1.drop 3).take 7).all vd2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck294_2 : ((vd1.drop 10).take 4).all vd2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck294_3 : ((vd1.drop 14).take 10).all vd2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck294_4 : (vd1.drop 24).all vd2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved294 : vjl.all (vgb (vgt vea ve5) vgo vhe 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 12) = true := expandV (vgt vea ve5) vgo vhe 60132137667 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 9 vjl (by decide +kernel) (vch (xs:=vd1) (p:=vd2) (d:=0) vgCheck294_0 (vch (xs:=vd1) (p:=vd2) (d:=3) vgCheck294_1 (vch (xs:=vd1) (p:=vd2) (d:=10) vgCheck294_2 (vch (xs:=vd1) (p:=vd2) (d:=14) vgCheck294_3 vgCheck294_4))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU294 : V vgo vhe [59,3776,15466496,vgn,2148016258,8592065032,17184130064,34368260128] 12 := ve (Q:=vhe) (M:=vgo) (A:=[59,3776,15466496,vgn,2148016258,8592065032,17184130064,34368260128]) (K:=12) (target:=vhe) (ngoal:=60132137667) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=0x20820820820820820820820820820820820820820820) (binit:=0x218a28a29659659659659659649249249239249238e2) (lanes:=[(63366479552,10),(28998217755,9),(54774414528,9),(63351009339,8),(63351013056,8),(54774411315,8),(46182346795,9),(61203287673,8),(61218229824,8),(15708219,8),(26850203225,8),(37590284515,8),(11451115,8),(vie,7),(vi5,7),(vhb,7),(vfu,7),(52626197568,7),(63366234112,7),(7188507,7),(13581504,7),(11811205835,7),(20406153235,7),(37590282275,7),(46182349547,10),(vid,10),(28991141595,10),(54761045235,10),(15711995,11)]) (vk ve5 vgTreeOK294) (by decide +kernel) (bc (vn rfl vgU235) (bc (vn rfl vkc) (bc (vn rfl vgU237) (bc (vn rfl vgU238) (bc (vn rfl vgU239) (bc (vn rfl vgU240) (bc (vn rfl vkd) (bc (vn rfl vke) (bc (vn rfl vkf) (bc (vb 53539989 vkg rfl) (bc (vb 0xb0630920c71031570ca1e22110c60022d630f35f31030e20d11310c108 vkh rfl) (bc (vb 0x1105d14b18d1d92182522c72d035c3934db1e466035f vgU250 rfl) (bc (vn rfl vkj) (bc (vn rfl vjp) (bc (vn rfl vkk) (bc (vn rfl vkl) (bc (vn rfl vkm) (bc (vn rfl vkn) (bc (vb 0x220630a40e015f49e4dc55959a5db vgU260 rfl) (bc (vn rfl vko) (bc (vn rfl vkq) (bc (vn rfl vkr) (bc (vb 0x210551091d329f2d13243581e34d74cb4e0 vks rfl) (bc (vb 0x210551491cd28e2d21e42984a34d74df4e0 vks rfl) (bc (vn rfl vgU270) (bc (vn rfl vgU272) (bc (vn rfl vku) (bc (vb 13616325404772 vku rfl) (bc (vn rfl vgU293) vc))))))))))))))))))))))))))))) vgSolved294
set_option maxRecDepth 10000 in
lemma vgU296 : V vi8 3230138664 [47,12320768,50465865728,vd3,vc8,vg4,vfw] 11 := va (Q:=3230138664) (M:=vi8) (A:=[47,12320768,50465865728,vd3,vc8,vg4,vfw]) (K:=11) (target:=3230138664) (ngoal:=47248050887) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(48330181485,11)]) (by decide +kernel) (bc (vb 0x220640a10df16018a1cc3163583953d3 vj9 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU298 : V vi8 3230138664 [47,3008,12320768,vfv,vd3,vc8,vfw] 11 := va (Q:=3230138664) (M:=vi8) (A:=[47,3008,12320768,vfv,vd3,vc8,vfw]) (K:=11) (target:=3230138664) (ngoal:=47248050887) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(16110060495,11)]) (by decide +kernel) (bc (vb 0xc624c313354395456864 vgU6 rfl) vc) (by decide +kernel)
lemma viz : V 32767 8246 [271,752,1041,2082,4164,8328] 8 := va (Q:=8246) (M:=32767) (A:=[271,752,1041,2082,4164,8328]) (K:=8) (target:=8246) (ngoal:=24521) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjr : V 65535 362 [15,240,3840,4642,9284,18568] 8 := va (Q:=362) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=8) (target:=362) (ngoal:=65173) (m60:=vg1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU308 : V 4095 84 [7,56,448,658,1316] 6 := va (Q:=84) (M:=4095) (A:=[7,56,448,658,1316]) (K:=6) (target:=84) (ngoal:=4011) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU310 : V vgNb 5804 [15,240,3840,61440,74274,148548,297096] 10 := va (Q:=5804) (M:=vgNb) (A:=[15,240,3840,61440,74274,148548,297096]) (K:=10) (target:=5804) (ngoal:=1042771) (m60:=0x7ffffffffffffffffffffff) (guard:=2233928386592) (binit:=2441177602145) (lanes:=[(751479,9),(900027,9),(974301,9),(1044735,9),(1048335,9),(1048560,9),(749687,7)]) (by decide +kernel) (bc (vb 0xb0410850d208d1431d120c24224621424e244388389 viz rfl) (bc (vb 0xb0410910c50cc1421901c620d2431d30c720e204394208249 viz rfl) (bc (vb 0xc0500820c610b0d41811c520d2521c320e213384249 viz rfl) (bc (vb 0x430441471482112522932d430934b38c3ca30e3cf vjr rfl) (bc (vb 0x431111521931d42052472862c830934b38a3cc30e vjr rfl) (bc (vb 0x110520930d41011421831c42052462872c830934a38b3cc vjr rfl) (bc (vb 0xcd1041451861ce20f2512922d4 vgU308 rfl) vc))))))) (by decide +kernel)
lemma vgU321 : V 32767 1004 vgA4 8 := va (Q:=1004) (M:=32767) (A:=vgA4) (K:=8) (target:=1004) (ngoal:=31763) (m60:=vi4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU323 : V 32767 996 vgA4 8 := va (Q:=996) (M:=32767) (A:=vgA4) (K:=8) (target:=996) (ngoal:=31771) (m60:=18014398509481983) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU325 : V 65535 1956 vgA5 8 := va (Q:=1956) (M:=65535) (A:=vgA5) (K:=8) (target:=1956) (ngoal:=63579) (m60:=vfn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU327 : V 65535 1924 vgA5 8 := va (Q:=1924) (M:=65535) (A:=vgA5) (K:=8) (target:=1924) (ngoal:=63611) (m60:=vg1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhv : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (250077,6,[4113,16452,32904,65549,131280])) (.branch 62 (.leaf (53469,6,[13,208,4113,16452,32904])) (.leaf (250077,6,[4113,16452,65549,164056])))) (.branch 124 (.leaf (53469,6,[13,4113,16452,32984])) (.branch 155 (.leaf (254190,6,[8226,16452,32904,65550,131296])) (.leaf (254190,6,[8226,16452,65550,164072]))))) (.branch 279 (.branch 217 (.leaf (57582,6,[14,8226,16452,33000])) (.branch 248 (.leaf (57582,6,[14,224,8226,16452,32904])) (.leaf (24582,3,[6,8194])))) (.branch 310 (.leaf (254190,7,[8226,24678,32904,65550,131296])) (.branch 341 (.leaf (24672,3,[96,8224])) (.leaf (24678,4,[6,96,8226])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (90118,4,[8194,24582,65542])) (.branch 434 (.leaf (450000,6,[4368,17472,166096,265472])) (.leaf (20485,3,[5,4097])))) (.branch 496 (.leaf (155744,4,[8224,24672,131168])) (.branch 527 (.leaf (56784,6,[3328,4368,17472,35024])) (.leaf (20560,3,[80,4112]))))) (.branch 651 (.branch 589 (.leaf (221286,5,[8226,24678,65542,131168])) (.branch 620 (.leaf (20565,4,[5,80,4113])) (.leaf (40970,3,[10,8194])))) (.branch 682 (.leaf (450000,6,[4368,17472,34944,131280,265472])) (.branch 713 (.leaf (41130,4,[10,160,8226])) (.leaf (86021,4,[4097,20485,65541])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK329 : v4 vgNb 15948 vhv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU329 : V vgNb 15948 [4369,8738,17476,34952,65551,131312,265984] 10 := ve (Q:=15948) (M:=vgNb) (A:=[4369,8738,17476,34952,65551,131312,265984]) (K:=10) (target:=15948) (ngoal:=1032627) (m60:=0xffffffffffffffffffffffff) (guard:=vgNc) (binit:=8788065) (lanes:=[(917263,9),(983024,9),(1013623,9),(1031099,9)]) (vk (vz vhv) vgTreeOK329) (by decide +kernel) (bc (vb 0x1111531941d02052462872c830934a38b vgU321 rfl) (bc (vb 0x120530940d01011421831c42052462872c830934a38b vgU323 rfl) (bc (vb 0xd21041451861d12072482892d330a34b38c3d4 vgU325 rfl) (bc (vb 0x910c31041451941c62072482922c930a34b3933cc vgU327 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU345 : V 65535 1908 vgA5 9 := va (Q:=1908) (M:=65535) (A:=vgA5) (K:=9) (target:=1908) (ngoal:=63627) (m60:=vdq) (guard:=vgNc) (binit:=9050209) (lanes:=[(48703,8),(57287,8),(61432,8),(63195,7)]) (by decide +kernel) (bc (vb 0x604508408904800700d04e0902432822c12ca vf2 rfl) (bc (vb 0x504608408d00f0501881892422832c128a2cb vf2 rfl) (bc (vb 0xe0470880c310915b04404a11c0452dd00f01001100c141046 vf3 rfl) (bc (vb 0x404808e00210610f18300720d2412852d020b249 vh4 rfl) vc)))) (by decide +kernel)
lemma vgU356 : V 255 154 [9,18,36,120] 5 := va (Q:=154) (M:=255) (A:=[9,18,36,120]) (K:=5) (target:=154) (ngoal:=101) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU358 : V 4095 2772 vgA3 8 := va (Q:=2772) (M:=4095) (A:=vgA3) (K:=8) (target:=2772) (ngoal:=1323) (m60:=vcw) (guard:=vgNc) (binit:=9054305) (lanes:=[(3803,7),(4022,7),(2623,6),(3576,6)]) (by decide +kernel) (bc (vb 0x300a0d511414b19b1da20c00601e2181041011c71c5 vjn rfl) (bc (vb 0xb08e0cc10611218a1c42101940161d8081203208 vj5 rfl) (bc (vb 1614284 vjo rfl) (bc (vb 0xb04c0890c11021431841c5 vgU356 rfl) vc)))) (by decide +kernel)
def vhw : vaf := (.branch 589 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (195,3,[3,130])) (.leaf (3456,3,[1152,3072]))) (.branch 93 (.leaf (30235,3,[1042,4619,17920])) (.leaf (31798,3,[1042,4102,19492])))) (.branch 186 (.branch 155 (.leaf (219,4,[3,24,146])) (.leaf (1731,4,[3,1154,1536]))) (.branch 217 (.leaf (3504,4,[48,1168,3072])) (.branch 248 (.leaf (3462,4,[6,1154,3072])) (.leaf (31798,3,[1042,2084,4102,19456])))))) (.branch 434 (.branch 341 (.branch 310 (.leaf (30235,3,[521,1042,4099,17920])) (.leaf (3456,3,[2304,3072]))) (.branch 372 (.leaf (195,3,[3,65])) (.branch 403 (.leaf (219,3,[3,154])) (.leaf (3504,3,[1200,3072]))))) (.branch 496 (.branch 465 (.leaf (3504,4,[48,2336,3072])) (.leaf (30427,5,[585,1170,4099,17920,30363]))) (.branch 527 (.leaf (32182,5,[1170,2340,4102,19456,31926])) (.branch 558 (.leaf (219,4,[3,24,73])) (.leaf (32182,5,[1170,4102,19748,31798]))))))) (.branch 899 (.branch 744 (.branch 651 (.branch 620 (.leaf (30427,5,[1170,4683,17920,30235])) (.leaf (32319,4,[1042,2084,4623,19968]))) (.branch 682 (.leaf (3647,4,[527,1042,2084,3584])) (.branch 713 (.leaf (32319,4,[521,1042,4103,20004])) (.leaf (3647,4,[7,521,1042,3620]))))) (.branch 806 (.branch 775 (.leaf (32182,6,[1170,2340,4102,12342,19456])) (.leaf (12726,4,[146,292,4102,12342]))) (.branch 837 (.leaf (30427,5,[585,4099,9370,17920])) (.branch 868 (.leaf (26328,4,[584,1168,17920,26136])) (.leaf (2885,4,[5,2308,2560])))))) (.branch 1054 (.branch 961 (.branch 930 (.leaf (32182,5,[2340,4102,9394,19456])) (.leaf (23365,5,[577,2308,4101,23045]))) (.branch 992 (.leaf (2885,4,[5,577,2560])) (.branch 1023 (.leaf (23365,5,[577,2308,18944,23045])) (.leaf (2340,3,[36,2052]))))) (.branch 1116 (.branch 1085 (.leaf (2340,3,[36,2048,2052])) (.leaf (2925,5,[5,40,2340,2560]))) (.branch 1147 (.leaf (2925,5,[5,40,585,2560])) (.branch 1178 (.leaf (585,3,[513,520])) (.leaf (585,3,[1,513,520]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK366 : v4 65535 1862 vhw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU366 : V 65535 1862 vgA1 9 := ve (Q:=1862) (M:=65535) (A:=vgA1) (K:=9) (target:=1862) (ngoal:=63673) (m60:=vfn) (guard:=vgNc) (binit:=9054369) (lanes:=[(57287,8),(45567,7),(61432,7),(64365,7)]) (vk (vz vhw) vgTreeOK366) (by decide +kernel) (bc (vb 0x305b0090cd1011851dd18b24419c2ca2cf2d02d1188 vf3 rfl) (bc (vb 0x504808200714108924d28e2d024b vel rfl) (bc (vb 0xe04f0900c11071441031c91c62422882c528a vel rfl) (bc (vb 0x200d08610e08818109020524328f2c72c92cb2ca vh4 rfl) vc)))) (by decide +kernel)
lemma vjs : V 4095 102 [73,146,292,519,1080] 6 := va (Q:=102) (M:=4095) (A:=[73,146,292,519,1080]) (K:=6) (target:=102) (ngoal:=3993) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU388 : V 1023 30 [17,34,68,136,271] 5 := va (Q:=30) (M:=1023) (A:=[17,34,68,136,271]) (K:=5) (target:=30) (ngoal:=993) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey390 : Nat → List W → Nat := vbt 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xbba1a00159818002aa828005aa0a000aaa0a00166424002dd8580079999000f999800000ccc0036ee800030ddd000b3212001664240036ee80005bb0b000aee0e0000cc0c001833300059909000601dc0014cc0c00183bb80000303000fc1dc0016a828003c84c80000999000b7616001e42640032aa80007a0aa000d998000195540001866600076666000132120002ec2c002dd8580000909000f4154001b7740003d555000577070000ee0e001b7740003d0550006ddd0000aee0e000c1ddc0002a828005bb0b000dbba00000155400002aa8005770700000666000014140004c848001050500000aa00004242400002a80006ddd000060eee000c1ddc00002828000090900061bba00040c0c00001818006ccc0 0x8808000110100000880800088080000880800022020000088080008888000088880000000c00022200000011100011010000044040000888000022020000440400004404000022200008808000000cc00004404000008880000003000040440000880800008088000000900002202000202200002220000080880000888000001400000022200002222000000120000002c00044040000000900004044000044400001111000044040000000e00004440000101100001110000022020000044400000028000110100002220000000140000002800011010000000600000014000000480000101000000a00000040400000280000111000000222000004440000002800000090000022200000404000000180004440 0x110100004001800022020001000a0002220a0004442400011010001111900011110000008c80004440000004440002221200022020000222000008808000088080000880800080030001000900000198000088080000222000002020000808800022020000404400000090000044040004406400100280001000a0005118000004440000800600004444000110100000442c00080058000080800010110000111000004444000100070000220e0001110000040440000444000008808000011100000880800033030000888000000140000002800002202000000600000101000008808000050500000880000024240000088000055500000044400000ccc00000808000010100000aaa00000c0c000008080008880 0x2221a0011800000080028004a0000008a000001240000004404000300990002001800000000001006800000ccc000920000004002400044400001000b0002000e0000c0000010131000111090002001c0010c000000033300000000000101100004002800080048000088800011010000c026400108a80004a02200098000000111000010464000300660001200000022020000888580000000000200140008034000080050001110700008808000222000008005000288d00002000e0004001c00028000000880800011100000004440000222000055050000022200000000000480000010005000000000004002400000000000888000000aaa00001110000000000000000000011100004000c0000000000200c0 0x9a0000011980800082828004aa02000aa00a00164024000800580049000000998000000000000268000001000d000932000004242400268000004b0000008e0000000c00c000000000049000000000000014c00c0008003800000000002001c00128000001804c8000000000020016000000000022800000000000000000000080140000000000046600000000000002c80800259010000000000094000000a23400018055000472020000e404000a234000180550004d0000008e404000809c800000000001000b0009a00000000000000000000010007000000000000000000000000000000000000000000000000000000000200d00002000e0004001c0000000000000000002001a0000000000000000004c000 0xba01a000000000000000000000000000000000000000002580000000000000d8180000000000036660000200d000000000000000000026e800005aa0a000acc0c000000000000000000000000000000000000000001003800000000000601dc000000000000000000000000009620200000000000000000000000000000000011400000000000005600600000000000000000000000000000000000000000134000003d055000000000000000000134000000000000000000000000000000000000000000004b000000da1a0000000000000000000470000000000000000000000000000000000000000000000000000000000004d000000400e0000801c0000000000000000000401a000000000000000000000000 0xa0000000c0000002800000030000000800000010000000300000004000000080000000c00000030000000600000006000000140000003000000060000000c0000001400000018000000400000006000000140000003000000030000000a0000000c0000002000000040000000c000000100000002000000030000000600000010000000180000004000000080000001400000028000000300000006000000180000002800000050000000a000000180000002000000060000000c000000180000002000000070000000c00000010000000200000007000000080000000c00000020000000400000006000000100000001800000070000000e0000001c0000001800000030000000e00000010000000180000003
def vgTree390 : vaf := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (445632,3,[17472,34944,131264,311296])) (.leaf (771,3,[3,257]))) (.branch 93 (.leaf (66307,4,[257,771,65539])) (.leaf (200157,7,[273,1365,2184,65549,131280])))) (.branch 186 (.branch 155 (.leaf (2313,3,[9,257])) (.leaf (1285,3,[5,257]))) (.branch 217 (.leaf (198519,7,[273,819,1092,65543,131184])) (.branch 248 (.leaf (198519,7,[273,546,1365,65543,131184])) (.leaf (450000,7,[4368,21840,34944,131280,315392])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (1360,3,[80,272])) (.leaf (67849,4,[257,2313,65545]))) (.branch 372 (.leaf (1360,3,[80,1088])) (.leaf (66821,4,[257,1285,65541])))) (.branch 465 (.branch 434 (.leaf (39177,4,[9,4353,36864])) (.leaf (1285,3,[5,1028]))) (.branch 496 (.leaf (819,4,[3,48,273])) (.branch 527 (.leaf (358151,7,[4353,8706,21765,65543,290816])) (.leaf (1365,4,[5,80,1092]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (1365,4,[5,80,273])) (.leaf (450000,6,[4368,17472,34944,315392,446672]))) (.branch 651 (.leaf (375563,7,[4353,13059,34824,65547,307200])) (.leaf (21765,4,[5,4353,20480])))) (.branch 744 (.branch 713 (.leaf (198519,6,[273,1092,65543,131698])) (.leaf (358151,6,[4353,17412,65543,291330]))) (.branch 775 (.leaf (450000,6,[4368,17472,166096,315392])) (.branch 806 (.leaf (499882,4,[8226,32904,65546,196778])) (.leaf (450000,6,[4368,17472,34944,166096,315392])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (30471,5,[7,4359,17412,29186])) (.leaf (358151,5,[17412,65543,69895,291330]))) (.branch 930 (.leaf (502442,5,[8738,34952,65546,196778,499882])) (.leaf (450000,6,[4368,17472,131280,166096,315392])))) (.branch 1023 (.branch 992 (.leaf (499882,3,[8226,32904,65546,303104])) (.leaf (2313,3,[9,2056]))) (.branch 1054 (.leaf (375563,5,[34824,65547,69899,307714])) (.branch 1085 (.leaf (47883,5,[11,4363,34824,45570])) (.leaf (39177,4,[9,34824,36864])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (484966,4,[8738,17476,196710,288256,352262])) (.leaf (199884,3,[1092,65548,133320]))) (.branch 1209 (.leaf (415056,4,[1280,4368,17472,131152,282624])) (.leaf (445632,3,[17472,166080,311296])))) (.branch 1302 (.branch 1271 (.leaf (499882,3,[32904,65546,303138])) (.leaf (415056,4,[17472,131152,135504,282624]))) (.branch 1333 (.leaf (495769,4,[32904,69657,196761])) (.branch 1364 (.leaf (375563,6,[4353,8706,34824,65547,307457])) (.leaf (2457,4,[9,144,2184])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (495769,4,[4113,32904,65545,196761])) (.leaf (371210,3,[8706,34824,65546,303104]))) (.branch 1488 (.leaf (516334,5,[8226,16452,32904,65550,196846])) (.leaf (771,3,[3,514])))) (.branch 1581 (.branch 1550 (.leaf (198519,6,[273,1092,1638,65543,131184])) (.leaf (340739,5,[4353,8706,274432,339971]))) (.branch 1612 (.leaf (196846,3,[102,204,65550])) (.branch 1643 (.leaf (366857,4,[34824,65545,69897,299008])) (.leaf (198246,3,[1092,65542,131682]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (13059,5,[4353,8706,12288,12291])) (.leaf (358151,6,[8706,17412,65543,290816,353798]))) (.branch 1767 (.leaf (375563,6,[8706,34824,65547,307200,371210])) (.leaf (450000,6,[4368,17472,34944,315392,318720])))) (.branch 1860 (.branch 1829 (.leaf (366857,5,[4353,34824,65545,67849])) (.leaf (366857,3,[34824,69897,299008,301312]))) (.branch 1891 (.leaf (200157,6,[273,1092,3276,65549,131280])) (.branch 1922 (.leaf (450000,6,[17472,34944,131280,315392,445632])) (.leaf (819,3,[3,562])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (511180,4,[17476,34952,65548,314368,442560])) (.leaf (498073,4,[34952,69913,196761,299008]))) (.branch 2046 (.leaf (375563,6,[4353,8706,34824,65547,307200])) (.leaf (366857,4,[34824,69897,299008,364553])))) (.branch 2139 (.branch 2108 (.leaf (349445,4,[17412,69893,282624,348165])) (.leaf (371210,3,[34824,65546,303104,305666]))) (.branch 2170 (.leaf (349445,5,[4353,17412,65541,66821])) (.branch 2201 (.leaf (353798,3,[17412,65542,286720,288258])) (.leaf (384269,5,[17412,34824,69901,315392,380941])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK390 : v4 vgNb 53582 vgTree390 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU390 : V vgNb 53582 vgA6 10 := ve (Q:=53582) (M:=vgNb) (A:=vgA6) (K:=10) (target:=53582) (ngoal:=994993) (m60:=0xffffffffffffffffffffffff) (guard:=37479099070394009632) (binit:=42145686112850028705) (lanes:=[(1039837,9),(724991,8),(917263,8),(1031099,8),(722807,7),(724445,7),(882439,7),(899851,7),(974288,7),(1044206,7),(593679,6)]) (vk vgKey390 vgTreeOK390) (by decide +kernel) (bc (vb 0xc0540860d810a0931841d610e28301530b10d3853d741241039104f0071c21c1 vkw rfl) (bc (vb 13173597076 vkh rfl) (bc (vb 0x20040850060870130891c108e2502912d23140963972582832c82d530f2cd28a2cb vkg rfl) (bc (vb 0x910c31041451941c62072482922c930a34b3933cc vki rfl) (bc (vb 0xd21041451861d12072482892d4 vjs rfl) (bc (vb 0x540c21041521861c52072512892c8 vjs rfl) (bc (vb 0xcf11115318d1ce2042452862d4 vjd rfl) (bc (vb 0x900c311115418d1ce2042452932c6 vjd rfl) (bc (vb 0x1304d0850c60880d418908a18e28f2d005a18429b2dc44c01e192047281 vkp rfl) (bc (vb 0x904b0850d708f14a1841d60141470412d330e30c0863d845031204d vkv rfl) (bc (vb 0x11115418b1cc205246 vgU388 rfl) vc))))))))))) (by decide +kernel)
def vhx : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (59096,7,[584,1168,16576,34304])) (.branch 62 (.leaf (56133,7,[577,2308,16704,35328])) (.leaf (29110,7,[146,292,4102,16768])))) (.branch 124 (.leaf (29110,7,[146,292,8240,16768])) (.branch 155 (.leaf (59096,7,[584,1168,8216,16576])) (.leaf (56133,7,[577,2308,4101,16704]))))) (.branch 279 (.branch 217 (.leaf (24720,3,[144,16512])) (.branch 248 (.leaf (20740,3,[260,16640])) (.leaf (49728,3,[576,16448])))) (.branch 310 (.leaf (50880,4,[576,1152,16576])) (.branch 341 (.leaf (25008,4,[144,288,16768])) (.leaf (52032,4,[576,2304,16704])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (20870,4,[130,260,16768])) (.branch 434 (.leaf (20805,4,[65,260,16704])) (.leaf (24792,4,[72,144,16576])))) (.branch 496 (.leaf (58512,4,[1168,16512,33792])) (.branch 527 (.leaf (55556,4,[2308,16640,34816])) (.leaf (53825,4,[577,4097,16448]))))) (.branch 651 (.branch 589 (.leaf (28818,4,[146,4098,16512])) (.branch 620 (.leaf (28964,4,[292,8224,16640])) (.leaf (57928,4,[584,8200,16448])))) (.branch 682 (.leaf (64950,7,[1170,2340,4102,16768,35840])) (.branch 713 (.leaf (64950,7,[1170,2340,8240,16768,35840])) (.leaf (53184,5,[576,1152,2304,16832])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK395 : v4 131071 16916 vhx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU395 : V 131071 16916 [585,1170,2340,4103,8248,16832,36352] 9 := ve (Q:=16916) (M:=131071) (A:=[585,1170,2340,4103,8248,16832,36352]) (K:=9) (target:=16916) (ngoal:=114155) (m60:=4503599627370495) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vhx) vgTreeOK395) (by decide +kernel) (vc) (by decide +kernel)
def vhy : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (511180,6,[17476,34952,65548,131264,311296])) (.branch 62 (.leaf (502442,6,[8738,34952,65546,131232,303104])) (.leaf (502442,6,[34952,74282,131232,303104])))) (.branch 124 (.leaf (511180,6,[34952,65548,148676,311296])) (.branch 155 (.leaf (388622,5,[17412,34824,74254,319488])) (.leaf (454368,5,[8736,34944,148704,319488]))))) (.branch 279 (.branch 217 (.leaf (511180,5,[17476,52428,65548,131264,311296])) (.branch 248 (.leaf (502442,5,[8738,43690,65546,131232,303104])) (.leaf (379916,4,[17412,34824,65548,312324])))) (.branch 310 (.leaf (436896,4,[8736,34944,131232,303648])) (.branch 341 (.leaf (502442,5,[8738,34952,65546,131232,303650])) (.leaf (511180,5,[17476,34952,65548,131264,312388])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (384269,5,[17412,34824,69901,315392])) (.branch 434 (.leaf (441264,5,[8736,34944,135600,307200])) (.leaf (441264,6,[4368,13104,34944,131248,307200])))) (.branch 496 (.leaf (384269,6,[4353,21765,34824,65549,315392])) (.branch 527 (.leaf (406320,5,[4368,13104,131120,274432])) (.leaf (454368,6,[8736,17472,52416,131296,319488]))))) (.branch 651 (.branch 589 (.leaf (388622,6,[8706,17412,43530,65550,319488])) (.branch 620 (.leaf (349445,5,[4353,21765,65541,282624])) (.leaf (344068,3,[16388,65540])))) (.branch 682 (.leaf (401440,3,[8224,131104])) (.branch 713 (.leaf (434336,4,[8224,32896,131232])) (.leaf (376844,4,[16388,32776,65548])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK397 : v4 vgNb 295084 vhy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU397 : V vgNb 295084 vgA6 9 := ve (Q:=295084) (M:=vgNb) (A:=vgA6) (K:=9) (target:=295084) (ngoal:=753491) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vhy) vgTreeOK397) (by decide +kernel) (vc) (by decide +kernel)
def vhz : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (232886,6,[1170,2340,32774,65584,134144])) (.branch 62 (.leaf (200696,5,[1168,2336,66168,134656])) (.leaf (232886,6,[2340,33942,65584,134144])))) (.branch 124 (.leaf (505371,6,[4617,9234,65560,132608,274432])) (.branch 155 (.leaf (505563,6,[4681,9362,65560,132608,274432])) (.leaf (200112,4,[1168,2336,65584,134288]))))) (.branch 279 (.branch 217 (.leaf (519222,6,[9234,18468,32774,65584,134144])) (.branch 248 (.leaf (519606,6,[9362,18724,32774,65584,134144])) (.leaf (232886,5,[1170,3510,32774,65584,134144])))) (.branch 310 (.leaf (230546,5,[1170,32770,98322,132096])) (.branch 341 (.leaf (232886,6,[1170,2340,32774,98358,134144])) (.leaf (397824,3,[4608,131584])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (407040,4,[4608,9216,132608])) (.branch 434 (.leaf (397888,4,[4672,131584,397824])) (.leaf (407232,5,[4672,9344,132608,407040])))) (.branch 496 (.leaf (197648,3,[1040,65552])) (.branch 527 (.leaf (199728,4,[1040,2080,65584])) (.leaf (200112,5,[1168,2336,65584,199728]))))) (.branch 651 (.branch 589 (.leaf (231131,4,[1170,66137,132608])) (.branch 620 (.leaf (230939,4,[1042,66073,132608])) (.leaf (505563,5,[9362,70233,132608,274432])))) (.branch 682 (.leaf (505371,5,[9234,70169,132608,274432])) (.branch 713 (.leaf (197648,3,[1040,132096])) (.leaf (198168,4,[520,1040,132608])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK399 : v4 vgNb 137268 vhz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU399 : V vgNb 137268 vgA7 9 := ve (Q:=137268) (M:=vgNb) (A:=vgA7) (K:=9) (target:=137268) (ngoal:=911307) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vhz) vgTreeOK399) (by decide +kernel) (vc) (by decide +kernel)
def vh0 : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (232886,6,[1170,2340,32774,65584,134144])) (.branch 62 (.leaf (167879,5,[1154,2308,33351,134656])) (.leaf (232886,6,[2340,32774,66738,134144])))) (.branch 124 (.leaf (505371,6,[4617,9234,32771,132608,274432])) (.branch 155 (.leaf (505563,6,[4681,9362,32771,132608,274432])) (.leaf (167302,4,[1154,2308,32774,134274]))))) (.branch 279 (.branch 217 (.leaf (519606,6,[9362,18724,32774,65584,134144])) (.branch 248 (.leaf (519222,6,[9234,18468,32774,65584,134144])) (.leaf (232886,5,[1170,3510,32774,65584,134144])))) (.branch 310 (.leaf (230546,5,[1170,65552,98322,132096])) (.branch 341 (.leaf (232886,6,[1170,2340,65584,98358,134144])) (.leaf (397824,3,[4608,131584])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (407040,4,[4608,9216,132608])) (.branch 434 (.leaf (397888,4,[4672,131584,397824])) (.leaf (407232,5,[4672,9344,132608,407040])))) (.branch 496 (.leaf (164866,3,[1026,32770])) (.branch 527 (.leaf (166918,4,[1026,2052,32774])) (.leaf (167302,5,[1154,2308,32774,166918]))))) (.branch 651 (.branch 589 (.leaf (230939,4,[1042,33291,132608])) (.branch 620 (.leaf (231131,4,[1170,33355,132608])) (.leaf (505563,5,[9362,37451,132608,274432])))) (.branch 682 (.leaf (505371,5,[9234,37387,132608,274432])) (.branch 713 (.leaf (164866,3,[1026,132096])) (.leaf (165379,4,[513,1026,132608])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK401 : v4 vgNb 137254 vh0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU401 : V vgNb 137254 vgA7 9 := ve (Q:=137254) (M:=vgNb) (A:=vgA7) (K:=9) (target:=137254) (ngoal:=911321) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vk (vz vh0) vgTreeOK401) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU403 : V 65535 18478 vgA1 8 := va (Q:=18478) (M:=65535) (A:=vgA1) (K:=8) (target:=18478) (ngoal:=47057) (m60:=vfn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU405 : V 65535 8588 [273,546,1092,2184,4111,8432,20224] 8 := va (Q:=8588) (M:=65535) (A:=[273,546,1092,2184,4111,8432,20224]) (K:=8) (target:=8588) (ngoal:=56947) (m60:=vg1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey407 : Nat → List W → Nat := vbt 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x50ff0f00c1ffe00183ffc006b330300e6666000a1ba1a0182eec0077707000dee00e00c1ddc00143b83807999998050660600c0ccc0030ccc00062aa800050550500c066600183bb80020700000ebb0b001c66060014374340006e868060bbb0000177600315400006aa80280c3300000c1ffe00182eec0061980000c5500001d321200366402403822220060aaa000a1dc1c0384444006888808050cc0c0182200003a6664006ccc848070666600c0404001c2aaa802820020060e0e000a1c01c0304440003018180050500500e1999801c2aaa8038666600c7700000a198180182aa80061980000c5500000c0c0c001418018038333300c1100000a1801801828280028200200602020 0x440400004440000044400080003002000600000220200004440001101000044004000044400001101000088888000220200008880000888000022200000011010000222000008880000500000011010000220200001101000008868000222000002360000440000008800800110000000444000008880000880000011000000220200004400400022220000222000004404000444400008880800044040002200000044440000888080002222000040400000888800020020000202000004004000444000000808000010010000888800008888000222200011000000088080000888000088000001100000004040000080080001111000110000000800800008080000200200002020 0x880800011100000088800203000004060000000aa0a0000ccc001000700010000e00011100000220200091111800066060000ccc0000ccc00002aa8000005505000066600002220000060000002202000044040004044340002202002011b000004440001100000022002000220000000888000022200041900000854000001101000022002001000200000888000008808008000400080000800088080102000000222200004440400004444008040000002222002020000000404000008008010040000001010000040040001111000022220000444400022000000110100002220000110000004400000008080000100100002222004010000001001000020200008000200200020 0x10110f004023e000022200043110100864440000110100002220002070000040e000000199800002a828010001800100006004000c00100c00002028000010000500400060008113800000000002000b0004000600103400000068000040b000000160000214000000800028083000000011100008046c0000000000000000004001200040002401800220040a000000110100100400002008000040c00000000000008002400080004802000600000000000400028000000000008080000100100304400001000180010000500200018004000280080006000440000020001800800280020180000405000004000c0004000180080003000000000020001800800280000000000000000 0x10220f004089e0008113c00433303008666600020001a008002c00474040008e8008004001c0004000380201800004060000080c000020c0000042800000405000008060000103800000000000040b00000806000010360200006c040040b8800001710000000000020280000000000004023e00102c000000000000000000008120000102400002020000040aa000081c0000284004004880008040cc00000000000102400002048000030006600000000008002800000000002000e00020001c00000000000000000000000004001800080028001000600040700000a180180182828000000000000000000000000000000000180033000000000000000000000000000000000000000 0x40f0000081e0000103c0000000000000000000081a0000102c0000476060008ea00a0081c00001038000041800000000000000000000000000000000000000000000000000000000000000000008b80800146006000000000000000000000000000000000000000004a8002800000000081e0000000000000000000000000001520120026400240000000000000000081dc00000000000000000000000000000000002a4024004c800480406000000000000182828000000000000000000000000000000000000000000000000081800001028000028600600000000000000000000000000000000000000000000000000000000203000000000000000000000000000000000000000000 0x60000000c000000180000002800000050000000c000000180000003000000060000000c000000180000003000000050000000a000000140000002800000050000000a000000140000001800000060000000c000000180000003000000060000000c000000100000003000000040000000c000000140000001800000030000000c000000180000002800000050000000c00000014000000280000005000000060000001c000000380000007000000060000001c0000001800000050000000a000000100000002000000040000000c000000180000003800000050000000a0000001400000020000000400000008000000100000003800000030000000800000010000000180000003
def vgTree407 : vaf := (.branch 1054 (.branch 527 (.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (6299680,3,[8224,2097184])) (.leaf (5259268,3,[16388,1048580]))) (.branch 93 (.leaf (6332576,4,[8224,32896,2097312])) (.leaf (5292044,4,[16388,32776,1048588])))) (.branch 186 (.branch 155 (.leaf (12652544,3,[69632,4198400])) (.leaf (7366246,7,[8738,17476,1048582,3145830,4218880]))) (.branch 217 (.leaf (5267462,4,[8194,16388,1048582])) (.leaf (6316128,4,[8224,16448,2097248]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (12931072,4,[69632,278528,4214784])) (.leaf (12791808,4,[69632,139264,4206592]))) (.branch 341 (.leaf (6335136,5,[8736,34944,2097312,6332576])) (.leaf (5295116,5,[17412,34824,1048588,5292044])))) (.branch 434 (.branch 403 (.leaf (13070336,5,[69632,139264,278528,4222976])) (.leaf (7392460,7,[17476,34952,1048588,2097344,5292044]))) (.branch 465 (.leaf (7383722,6,[8738,34952,1048586,2097312,4235264])) (.branch 496 (.leaf (7392460,6,[17476,34952,1048588,2097344,4243456])) (.leaf (5263365,4,[4097,16388,1048581]))))))) (.branch 775 (.branch 651 (.branch 589 (.branch 558 (.leaf (6303792,4,[4112,8224,2097200])) (.leaf (12652800,4,[69888,4198400,12652544]))) (.branch 620 (.leaf (5300238,5,[8194,16388,32776,1048590])) (.leaf (6349024,5,[8224,16448,32896,2097376])))) (.branch 713 (.branch 682 (.leaf (5259268,3,[16388,4210688])) (.leaf (7383722,7,[8738,34952,1048586,2097312,6332576]))) (.branch 744 (.leaf (6299680,3,[8224,4202496])) (.leaf (7366246,7,[8738,17476,2097248,3145830,4218880]))))) (.branch 899 (.branch 837 (.branch 806 (.leaf (14260489,7,[69889,559112,1048585,4231168,10027017])) (.leaf (15309200,7,[69904,559232,2097296,4231168,11075728]))) (.branch 868 (.leaf (12652544,3,[69632,8454144])) (.leaf (5295116,5,[17412,34824,4243456,4246528])))) (.branch 961 (.branch 930 (.leaf (13701377,5,[69889,1048577,4198400,9502721])) (.leaf (14749968,5,[69904,2097168,4198400,10551312]))) (.branch 992 (.leaf (5303822,6,[8706,17412,34824,4251648,4255232])) (.branch 1023 (.leaf (6335136,5,[8736,34944,4235264,4237824])) (.leaf (7357508,5,[17476,2097216,3145796,4210688])))))))) (.branch 1581 (.branch 1302 (.branch 1178 (.branch 1116 (.branch 1085 (.leaf (14258185,6,[69633,557064,1048585,4231168,10027017])) (.leaf (15306896,6,[69648,557184,2097296,4231168,11075728]))) (.branch 1147 (.leaf (12931072,3,[69632,8732672])) (.leaf (12791808,3,[69632,8593408])))) (.branch 1240 (.branch 1209 (.leaf (6339504,5,[8736,34944,2101680,4239360])) (.leaf (6356976,6,[8736,17472,34944,2101744,4255744]))) (.branch 1271 (.leaf (12791808,4,[69632,139264,8585216])) (.leaf (13979653,6,[69633,278532,1048581,4214784,9764869]))))) (.branch 1426 (.branch 1364 (.branch 1333 (.leaf (12931072,4,[69632,278528,8716288])) (.leaf (48048,6,[4528,8736,45056,47232]))) (.branch 1395 (.leaf (6339504,6,[8736,2101680,4239360,4241536])) (.leaf (56589,6,[4365,17412,53248,55304])))) (.branch 1488 (.branch 1457 (.leaf (5299469,6,[17412,1052941,4247552,4249608])) (.leaf (14889008,6,[69648,139296,2097200,4206592,10682416]))) (.branch 1519 (.leaf (15446192,6,[69648,139296,2097328,4239360,9142400])) (.branch 1550 (.leaf (4251648,3,[40960,49152])) (.leaf (6352608,5,[8736,34944,2114784,4251648]))))))) (.branch 1860 (.branch 1705 (.branch 1643 (.branch 1612 (.leaf (6304560,5,[4368,13104,2097200,4206592])) (.leaf (5264645,5,[4353,21765,1048581,4214784]))) (.branch 1674 (.leaf (12932352,5,[279552,349440,4214784,8716288])) (.leaf (12792576,5,[139776,209664,4206592,8585216])))) (.branch 1767 (.branch 1736 (.leaf (6317664,5,[17472,26208,2097248,4218880])) (.leaf (5268998,5,[8706,26118,1048582,4218880]))) (.branch 1798 (.leaf (15938355,6,[69905,1188387,2097200,4206592,8585216])) (.branch 1829 (.leaf (5303822,6,[17412,34824,43530,1048590,4251648])) (.leaf (6352608,6,[8736,34944,52416,2097376,4251648])))))) (.branch 1984 (.branch 1922 (.branch 1891 (.leaf (14606350,6,[278532,1048590,4251648,9338888,9347082])) (.leaf (15655136,6,[139296,2097376,4251648,9339008,9355456]))) (.branch 1953 (.leaf (6339504,6,[4368,13104,34944,2097328,4239360])) (.leaf (5299469,6,[4353,21765,34824,1048589,4247552])))) (.branch 2046 (.branch 2015 (.leaf (15099488,5,[2097248,4218880,8799296,8808032])) (.leaf (14050822,5,[1048582,4218880,8790530,8807942]))) (.branch 2077 (.leaf (6356976,6,[4368,8736,34944,2114800,4255744])) (.branch 2108 (.leaf (6356976,6,[8736,34944,2101744,2114800,4255744])) (.leaf (5308175,6,[17412,34824,1052943,1057295,4255744])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK407 : v4 vfp 4292780 vgTree407 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU407 : V vfp 4292780 [69905,139810,279620,559240,1048591,2097392,4255744,9371648] 11 := ve (Q:=4292780) (M:=vfp) (A:=[69905,139810,279620,559240,1048591,2097392,4255744,9371648]) (K:=11) (target:=4292780) (ngoal:=29261651) (m60:=0x3fffffffffffffffffffffffffffffff) (guard:=vd6) (binit:=37086435425) (lanes:=[(32993399,10),(24182783,10),(33274811,10),(33414621,10),(24178414,9),(31453199,9)]) (vk vgKey407 vgTreeOK407) (by decide +kernel) (bc (vb 0xd51041451861d62172592922d33073483893d840a vgU395 rfl) (bc (vb 71830480712921 vgU397 rfl) (bc (vb 0x960c31041451951c62072482972c930a34b3993cc40d44e4984cf vgU399 rfl) (bc (vb 0x550820c31041591851c62072562882c930a35838b3cc40d45748e4cf vgU401 rfl) (bc (vb 0x170410820c31161441851c62192472882c931534a38b3cc vgU403 rfl) (bc (vb 0x1151571981d92112522932d43053463873c8 vgU405 rfl) vc)))))) (by decide +kernel)
lemma vgU409 : V 1023 270 vgA2 6 := va (Q:=270) (M:=1023) (A:=vgA2) (K:=6) (target:=270) (ngoal:=753) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh1 : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (2565,3,[5,2052])) (.branch 62 (.leaf (1560,3,[24,1040])) (.leaf (216,3,[24,144])))) (.branch 124 (.leaf (325,3,[5,260])) (.branch 155 (.leaf (22532,3,[2052,4100])) (.leaf (25616,3,[1040,8208]))))) (.branch 279 (.branch 217 (.leaf (360,3,[40,288])) (.branch 248 (.leaf (2600,3,[40,2080])) (.leaf (26656,3,[2080,8224])))) (.branch 310 (.leaf (365,4,[5,40,292])) (.branch 341 (.leaf (27696,4,[1040,2080,8240])) (.leaf (3640,4,[56,1040,2080])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (2605,4,[5,40,2084])) (.branch 434 (.leaf (26136,3,[1040,8216])) (.leaf (2885,3,[5,2308])))) (.branch 496 (.leaf (23045,3,[2052,4101])) (.branch 527 (.leaf (1752,3,[24,1168])) (.leaf (27176,3,[2080,8232]))))) (.branch 651 (.branch 589 (.leaf (2920,3,[40,2336])) (.branch 620 (.leaf (219,3,[24,147])) (.leaf (23558,3,[2052,5126])))) (.branch 682 (.leaf (28216,4,[1040,2080,8248])) (.branch 713 (.leaf (2925,4,[5,40,2340])) (.leaf (219,4,[3,24,146])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK418 : v4 65535 17012 vh1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU418 : V 65535 17012 vgA1 9 := ve (Q:=17012) (M:=65535) (A:=vgA1) (K:=9) (target:=17012) (ngoal:=48523) (m60:=vfn) (guard:=vj1) (binit:=156373896276130) (lanes:=[(64566,7),(45567,7),(57287,7),(61432,7),(63195,7),(64365,7),(56133,6),(59096,6)]) (vk (vz vh1) vgTreeOK418) (by decide +kernel) (bc (vb 0xb0410820cc10314418d1ce20f250 vgU409 rfl) (bc (vb 0x404508624d28e2d024b vjs rfl) (bc (vb 0xcd10f1501841c52062472882c9 vix rfl) (bc (vb 0x4f0900c210e15a1861d221e2452912dd2480cb08c0ca0c70c30c9 vjq rfl) (bc (vb 0x808e0c910314f18b00a0cd0072d00c50c6 vix rfl) (bc (vb 0x1104d08e0dd10715a10b1d020824524f2c22d209e24620c244243 vjq rfl) (bc (vb 0x4d0820d010a14c1831cf204 viy rfl) (bc (vb 0xf04a08e0c110214b1831c4210 viy rfl) vc)))))))) (by decide +kernel)
lemma vkx : V 2047 1054 [7,73,146,292,568] 8 := va (Q:=1054) (M:=2047) (A:=[7,73,146,292,568]) (K:=8) (target:=1054) (ngoal:=993) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vky : V 65535 1870 [585,1170,2340,4152,8640,19968] 9 := va (Q:=1870) (M:=65535) (A:=[585,1170,2340,4152,8640,19968]) (K:=9) (target:=1870) (ngoal:=63665) (m60:=vdq) (guard:=vgNc) (binit:=9050209) (lanes:=[(45567,8),(56895,8),(61383,8),(64950,7)]) (by decide +kernel) (bc (vb 77319518667242267344 vf2 rfl) (bc (vb 0x18d1cf2102472882c9 vf2 rfl) (bc (vb 0x1d04508b0ce04619b1c325c1c42ca1cf1d01d11cc188 vf3 rfl) (bc (vb 0x100410850cd08414818f14220624e2832c72492ca vh4 rfl) vc)))) (by decide +kernel)
lemma vgU452 : V vgNb 2476 vgA8 7 := va (Q:=2476) (M:=vgNb) (A:=vgA8) (K:=7) (target:=2476) (ngoal:=1046099) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU454 : V vgNb 1964 vgA8 7 := va (Q:=1964) (M:=vgNb) (A:=vgA8) (K:=7) (target:=1964) (ngoal:=1046611) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf7 : V 65535 458 vgA0 6 := va (Q:=458) (M:=65535) (A:=vgA0) (K:=6) (target:=458) (ngoal:=65077) (m60:=vg1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf8 : V 65535 244 vgA0 6 := va (Q:=244) (M:=65535) (A:=vgA0) (K:=6) (target:=244) (ngoal:=65291) (m60:=vg1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjt : V 65535 238 vgA0 6 := va (Q:=238) (M:=65535) (A:=vgA0) (K:=6) (target:=238) (ngoal:=65297) (m60:=vfn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf9 : V 32767 122 [259,524,1072,2240,4181,8362] 5 := va (Q:=122) (M:=32767) (A:=[259,524,1072,2240,4181,8362]) (K:=5) (target:=122) (ngoal:=32645) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vju : V 4095 54 [67,140,304,533,1066] 4 := va (Q:=54) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=54) (ngoal:=4041) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey485 : Nat → List W → Nat := vbt 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xd4c0c001a5801802ca802805c55000078660000e8c0c005805d800d00d0d016c17600354343401f1998003e333000baaa0a01755414035b033006b6066012a121202582640034b00300595005013d332003838380070700700eae0e001d3c01c0343403406ce80680c300cc018a181800f0cc0002ca802803a303000d2c00c01a9818002e2a8000a60aa00161616002eac2c004e4c8000aaa0a001938018028c02a8064e00600aaa0a001c1c01c034340340585d8000d0dd0001c1c1c002eac2c0074f00700eae0e0017976000373740006ce806809c990000d4c0c001715400034b003003c330000b2a00a00e8c0c0064e00600aaa0a001393200032700300555050009c99000197819803a78038006cc8480b0bb00013b321202f2ec00005d05500aba0aa01a1a01a036740340585858006a606000b8aa0002eac2c0053055000c50c0c012c1320030c0330034b0030095090900786600028c02a802ca802803a30300160177603403774070077700e000ee0017415403403434006cc8480c9c00c001d332002c02ec0055505000b00bbb01393200002f0330006e60600e00eee001d554003403774051805500950909012c1320030c0330062860600a60aa00175616003ab838004ecc8480dcdd00013d3320032f033005e5d8000cdcc0c015d554003838038068680680b0b0b001c1c1c0034374000585d80000ba0aa001b3212003a6640005e066000dcc0c001d5540032700300555050009c9900 0x400c00004001800080028004050000080600000800c000000580000000d00040160000400340010018000403000002000a00101400000800300020060000200120008024000080030001000500040120000003800000007000200e00002001c0000003400080068001000c000200180020c0000042800000830000010c000002180000042800000200a000000160000802c00020480000200a000020018000400280008006000200a00000001c00000034000058000000d00000001c0000802c00008007000200e00008160000103400000800680040900000400c0001014000008003000403000002000a000800c00008006000200a000081200000400300010050000409000002001800040038000088080000b000008120000102c000001011000200a00000001a0004003400000580002006000080a00000802c000100500001000c00081200000400300008003000409000008060000080280000800280020030000001600000003400000070000000e000040440000003400008808001000c00002220000002c00010050000000b0000812000001011000022020000000e000044400000003400080050001000900040120000400300008006000200a00004016000080380000800480040d00000401200004003000205800001000c00040140000000380000006800000b0000001c00000340000005800000202200002202000044400002022000044040000444000040030001005000040900 0x10c00000218000004280000085000001060000020c000000058000000d000008160000103400003019800060330000a0a0a001414140018033000300660008120000102400004300000085000000812000003800000070000008e0000011c000000340000046800000200c000081800004044000080800801010100040400400808080008088000040a00000160000022c000008088000202020008080080008028000460000008a000004040040040400400808800010110000404040004040400101001002020200020220000404400008080080089000004040400040440001010010010110000202002004040400202002002020200020220001010010010101000101100001180000023800000044040000b000001120000022c00000040440008a0000001a000002340000005800000860000010a0000022c0000100110004004040020022001000110004300000100101001060000080008800428000008300000001600000034000000070000000e0000101100000340000044040008c0000001110000002c00004500000000b0000112000000202200004404000000e000011100000034000010050000409000008120000080300002060000040a0000202020008080800020480001011000008120000080300008088000040c000008140000808008008080080101010004040400040440000808800001000a000200120008024000080060001000c0004014001010010010101000101100 0x40404000808008008080080101100002022000040404000800d80010010d00240360004404340041800000830000010a000002140000043000000860000022021200480640010100100101001002022200080808001010010020202000404004004040040080800804200c400881808008088000088802801210300042400c01010100020220000240a20002020200040404004044000080808001010010008400a8020200200202020008080080101001001011000040440000808080008080800202002004040400040440001011000020200200101100008080800101100002020020020220000808008008080800208002002200200028020001040010011001000140100008080880084803800088848010110000202202004044000009015002020220020201a0044403400808580020202000202200004842c0012051000440c04002403200108031001090030011010900202200008400a800888028012103000200222004004440100111002000220002001400400404000800480404004000401200040044001010100010011b0020220000040030000800600200e220004014000400744010001100100101002002200100011002002020020022000404040010101000080880804044000020222001010110010110000404404004044400101001002020020020202000808080010110000101100000200a00008120000102400001006000040c000008140002230020044504000889800 0x808080010100100202002004044000040440000808080010011000400404004004400100101000808880010111000202202004044040101011002020220100101002002200014900100191001010111000101010002020020040404000808008010100100202002008000880100101000908c00020200200202020008080080109018002222800080088000404040008080800444c000088a080011180100200022004460040088a08000c0000c0140001401801800050050000c000c000c800c0030800300620060006806000150140002880028088980000c400c00150140003080030034030000a2000a00c800c004460040088a08001113000000000000000000000000000084818801010010002048000202b00002222120090ac0000100500021202a008080080101001001010100042406000888a00008080800400440008008080100110002000220020200200800808004846000200022002020020020202000400456010013500200722004000440004014001001010002048000808008000812000080088004040400020022201011000000803000020600004004440008140001001110040004400800808010011000200022004004040080088001116100022382000444c040088d80001113100022302200445c000088c808011151000203802004068040080b0800101c100020360000405c000008a088001130100022620000460440008c8080011510000000000000000000000000 0x40044000800808010011000200202001011100020222000808808010110100202022004040440000000000000000000000000000000011131000203820004070040088e0800111c0100203402004468040000000000000000000000000000000000000000000000000000000000000000000000010161000222c20000000000000000000000000000000000000000000000000101c010020340200405c000080d8000101c1000222c20004470040088e0800111700002236000044680400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101100202002000448000080880001011010020220000045000008080880101001002020020040404000000000000000000202020000000000000000000000000000000000000000000000000000000000000000000000000000000010011100200222004004440080008800114000020020200044800000000000011200002002200000000000800888000000000023000000460000080088800114000020022200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x60000000c000000180000003000000060000000c00000020000000400000008000000100000003000000060000000c00000018000000300000006000000060000000c00000020000000400000008000000100000002000000040000000800000010000000200000003000000060000000c000000180000003000000060000000c0000001800000030000000800000010000000180000003000000060000000c0000001800000030000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000030000000800000010000000200000004000000080000001000000018000000300000006000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000030000000600000010000000180000003000000060000000c000000180000003000000060000000c0000001800000030000000c000000180000003000000040000000800000010000000200000003000000080000001000000018000000600000006000000100000002000000060000000800000018000000180000003000000060000000c00000018000000300000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000000c000000180000003
def vgTree485 : vaf := (.branch 2170 (.branch 1085 (.branch 527 (.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (10262784,3,[264448,vbr,8951808])) (.leaf (11182240,3,[131232,vgNd,8953984]))) (.branch 93 (.leaf (13221900,3,[65548,vgNe,8962056])) (.leaf (961184,4,[8736,131232,264704,567424])))) (.branch 186 (.branch 155 (.leaf (904204,4,[17412,65548,265216,575496])) (.leaf (770252,4,[16452,65548,131264,573576]))) (.branch 217 (.leaf (956816,4,[4368,131216,264448,563328])) (.leaf (891145,4,[4353,65545,264448,563208]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (762026,4,[8226,65546,131232,565384])) (.leaf (11582208,4,[2816,vbr,2105856,8435712]))) (.branch 341 (.leaf (13688064,4,[3328,vbr,4211712,8443904])) (.leaf (14737632,4,[224,vgNd,4210752,8446080])))) (.branch 434 (.branch 403 (.leaf (11579568,4,[176,1052688,vgNd,8433792])) (.leaf (13684749,4,[13,1052673,vgNe,8441864]))) (.branch 465 (.leaf (14737422,4,[14,2105346,vgNe,8445960])) (.branch 496 (.leaf (11446944,4,[131232,264704,2105888,8956032])) (.leaf (13487116,4,[65548,265216,4211716,8964104]))))))) (.branch 806 (.branch 651 (.branch 589 (.branch 558 (.leaf (12368640,4,[264960,vbr,2105856,8960000])) (.leaf (13353164,4,[65548,131264,4210756,8962184]))) (.branch 620 (.leaf (10394000,4,[131216,264448,1052944,8951936])) (.leaf (14474496,4,[265472,vbr,4211712,8968192])))) (.branch 713 (.branch 682 (.leaf (10328329,4,[65545,264448,1052929,8951816])) (.leaf (15392992,4,[131296,vgNd,4210752,8970368]))) (.branch 744 (.leaf (12234928,4,[131248,1052688,vgNd,8958080])) (.branch 775 (.leaf (10881696,3,[131232,264704,2097696,8390784])) (.leaf (12913676,3,[65548,265216,4195332,8390664])))))) (.branch 930 (.branch 868 (.branch 837 (.leaf (12779724,3,[65548,131264,4194372,8388744])) (.leaf (9832848,3,[131216,264448,1048848,8390784]))) (.branch 899 (.leaf (9767177,3,[65545,264448,1048833,8390664])) (.leaf (10682538,3,[65546,131232,2097186,8388744])))) (.branch 992 (.branch 961 (.leaf (13635037,6,[13,3328,1049041,4195396,8390792])) (.leaf (961184,4,[8736,34944,131232,264704,565248]))) (.branch 1023 (.leaf (14683886,6,[14,224,2100770,4195396,8390792])) (.branch 1054 (.leaf (904204,4,[17412,34824,65548,265216,573440])) (.leaf (770252,4,[16452,32904,65548,131264,573440])))))))) (.branch 1612 (.branch 1333 (.branch 1209 (.branch 1147 (.branch 1116 (.leaf (10262784,3,[264448,561152,vbr,8423424])) (.leaf (11537339,6,[176,2816,1048859,2097698,8390792]))) (.branch 1178 (.leaf (11182240,3,[131232,565248,vgNd,8421504])) (.leaf (11537328,4,[176,2816,1048848,2097696,8390784])))) (.branch 1271 (.branch 1240 (.leaf (956816,4,[4368,34944,131216,264448,561152])) (.leaf (13221900,3,[65548,573440,vgNe,8421384]))) (.branch 1302 (.leaf (891145,4,[4353,34824,65545,264448,561152])) (.leaf (13634829,4,[13,3328,1048833,4195332,8390664]))))) (.branch 1457 (.branch 1395 (.branch 1364 (.leaf (762026,4,[8226,32904,65546,131232,565248])) (.leaf (14680302,4,[14,224,2097186,4194372,8388744]))) (.branch 1426 (.leaf (14683886,6,[14,224,2097698,4197956,8390792])) (.leaf (13635037,6,[13,3328,1048849,4195540,8390792])))) (.branch 1519 (.branch 1488 (.leaf (11537339,6,[176,2816,1048849,2097707,8390792])) (.leaf (3813424,3,[131120,536576,1183792,vgNd]))) (.branch 1550 (.leaf (5853189,3,[65541,544768,1118213,vgNe])) (.branch 1581 (.leaf (10682538,3,[131232,2097186,2162730,8388744])) (.leaf (3945216,3,[262912,536576,vbr,2368256]))))))) (.branch 1891 (.branch 1736 (.branch 1674 (.branch 1643 (.leaf (9767177,3,[264448,1048833,1114377,8390664])) (.leaf (6905862,3,[65542,548864,2170886,vgNe]))) (.branch 1705 (.leaf (12779724,3,[65548,4194372,4325572,8388744])) (.leaf (9832848,3,[264448,1048848,1180048,8390784])))) (.branch 1798 (.branch 1767 (.leaf (12913676,3,[65548,4195332,4459524,8390664])) (.leaf (10881696,3,[131232,2097696,2361888,8390784]))) (.branch 1829 (.leaf (12234928,4,[131248,569344,1183920,vgNd,8421504])) (.branch 1860 (.leaf (6051072,3,[263424,544768,vbr,4474112])) (.leaf (6971488,3,[131168,548864,vgNd,4341856])))))) (.branch 2015 (.branch 1953 (.branch 1922 (.leaf (11579568,4,[176,45056,1052848,vgNd,8421504])) (.leaf (14274573,4,[65549,577536,1118221,vgNe,8421384]))) (.branch 1984 (.leaf (13684749,4,[13,53248,1052685,vgNe,8421384])) (.leaf (11247786,4,[131232,565248,2105378,2170922,8421512])))) (.branch 2077 (.branch 2046 (.leaf (762026,4,[8226,32904,73770,131232,565248])) (.leaf (12368640,4,[264960,569344,vbr,2370304,8423424]))) (.branch 2108 (.leaf (10328329,4,[264448,561152,1052929,1118473,8423432])) (.branch 2139 (.leaf (11582208,4,[2816,45056,vbr,2108160,8423424])) (.leaf (891145,4,[4353,34824,69897,264448,561152]))))))))) (.branch 3255 (.branch 2697 (.branch 2418 (.branch 2294 (.branch 2232 (.branch 2201 (.leaf (15327246,4,[65550,581632,2170894,vgNe,8421384])) (.leaf (13353164,4,[65548,573440,4210756,4341956,8421512]))) (.branch 2263 (.leaf (10262784,4,[264448,vbr,1310976])) (.leaf (11182240,4,[131232,vgNd,2228256])))) (.branch 2356 (.branch 2325 (.leaf (13221900,4,[65548,vgNe,4259844])) (.leaf (10262784,3,[264448,vbr,1310976,8951808]))) (.branch 2387 (.leaf (11182240,3,[131232,vgNd,2228256,8953984])) (.leaf (13221900,3,[65548,vgNe,4259844,8962056]))))) (.branch 2542 (.branch 2480 (.branch 2449 (.leaf (3813424,4,[131120,1052688,vgNd,3276848])) (.leaf (5853189,4,[65541,1052673,vgNe,5308421]))) (.branch 2511 (.leaf (3945216,4,[262912,vbr,2105856,3408640])) (.leaf (6905862,4,[65542,2105346,vgNe,6356998])))) (.branch 2604 (.branch 2573 (.leaf (6051072,4,[263424,vbr,4211712,5506304])) (.leaf (6971488,4,[131168,vgNd,4210752,6422624]))) (.branch 2635 (.leaf (10262784,3,[264448,561152,vbr,8951808])) (.branch 2666 (.leaf (14274573,4,[65549,1052673,vgNe,5308421,8966152])) (.leaf (14474496,4,[265472,vbr,4211712,5506304,8968192]))))))) (.branch 2976 (.branch 2821 (.branch 2759 (.branch 2728 (.leaf (12368640,4,[264960,vbr,2105856,3408640,8960000])) (.leaf (15392992,4,[131296,vgNd,4210752,6422624,8970368]))) (.branch 2790 (.leaf (15327246,4,[65550,2105346,vgNe,6356998,8970248])) (.leaf (12234928,4,[131248,1052688,vgNd,3276848,8958080])))) (.branch 2883 (.branch 2852 (.leaf (14737632,4,[224,vgNd,4210752,6291552,8446080])) (.leaf (13688064,4,[3328,vbr,4211712,5244160,8443904]))) (.branch 2914 (.leaf (11582208,4,[2816,vbr,2105856,3146496,8435712])) (.branch 2945 (.leaf (13684749,4,[13,1052673,vgNe,5242885,8441864])) (.leaf (14737422,4,[14,2105346,vgNe,6291462,8445960])))))) (.branch 3100 (.branch 3038 (.branch 3007 (.leaf (11182240,3,[131232,565248,vgNd,8953984])) (.leaf (13221900,3,[65548,573440,vgNe,8962056]))) (.branch 3069 (.leaf (10682538,3,[65546,131232,2162730,8388744])) (.leaf (13221900,3,[65548,vgNe,8421384,8962056])))) (.branch 3162 (.branch 3131 (.leaf (11182240,3,[131232,vgNd,8421504,8953984])) (.leaf (10262784,3,[264448,vbr,8423424,8951808]))) (.branch 3193 (.leaf (12234928,4,[131248,569344,1052688,vgNd,8958080])) (.branch 3224 (.leaf (11579568,4,[176,45056,1052688,vgNd,8433792])) (.leaf (10881696,3,[131232,264704,2361888,8390784])))))))) (.branch 3782 (.branch 3503 (.branch 3379 (.branch 3317 (.branch 3286 (.leaf (6051072,3,[544768,vbr,4211712,4474112])) (.leaf (6971488,3,[548864,vgNd,4210752,4341856]))) (.branch 3348 (.leaf (6905862,3,[548864,2105346,2170886,vgNe])) (.leaf (3813424,3,[536576,1052688,1183792,vgNd])))) (.branch 3441 (.branch 3410 (.leaf (5853189,3,[544768,1052673,1118213,vgNe])) (.leaf (3945216,3,[536576,vbr,2105856,2368256]))) (.branch 3472 (.leaf (12913676,3,[65548,265216,4459524,8390664])) (.leaf (12779724,3,[65548,131264,4325572,8388744]))))) (.branch 3627 (.branch 3565 (.branch 3534 (.leaf (14274573,4,[65549,577536,1052673,vgNe,8966152])) (.leaf (13684749,4,[13,53248,1052673,vgNe,8441864]))) (.branch 3596 (.leaf (15327246,4,[65550,581632,2105346,vgNe,8970248])) (.leaf (15392992,4,[131296,581632,vgNd,4210752,8970368])))) (.branch 3689 (.branch 3658 (.leaf (14737422,4,[14,57344,2105346,vgNe,8445960])) (.leaf (14737632,4,[224,57344,vgNd,4210752,8446080]))) (.branch 3720 (.leaf (10394000,4,[131216,264448,1052944,8423552,8951936])) (.branch 3751 (.leaf (5853189,4,[65541,544768,1052673,1642497])) (.leaf (6905862,4,[65542,548864,2105346,2695170]))))))) (.branch 4061 (.branch 3906 (.branch 3844 (.branch 3813 (.leaf (9832848,3,[131216,264448,1180048,8390784])) (.leaf (9767177,3,[65545,264448,1114377,8390664]))) (.branch 3875 (.leaf (7037030,6,[131168,196710,548864,2105378,4210756])) (.leaf (7037030,6,[65542,196710,548864,2105378,4210756])))) (.branch 3968 (.branch 3937 (.leaf (6116613,6,[263424,328965,544768,1052929,4211716])) (.leaf (6116613,6,[65541,328965,544768,1052929,4211716]))) (.branch 3999 (.leaf (4076336,6,[262912,394032,536576,1052944,2105888])) (.branch 4030 (.leaf (4076336,6,[131120,394032,536576,1052944,2105888])) (.leaf (13962509,4,[65549,265472,1114381,4195332,8390664])))))) (.branch 4185 (.branch 4123 (.branch 4092 (.leaf (11930544,4,[131248,264960,1180080,2097696,8390784])) (.leaf (13634829,4,[13,3328,1048845,4195332,8390664]))) (.branch 4154 (.leaf (11537328,4,[176,2816,1049008,2097696,8390784])) (.leaf (3813424,3,[131120,536576,1052688,vgNd])))) (.branch 4247 (.branch 4216 (.leaf (3945216,3,[262912,536576,vbr,2105856])) (.leaf (6051072,3,[263424,544768,vbr,4211712]))) (.branch 4278 (.leaf (5853189,3,[65541,544768,1052673,vgNe])) (.branch 4309 (.leaf (6905862,3,[65542,548864,2105346,vgNe])) (.leaf (6971488,3,[131168,548864,vgNd,4210752]))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK485 : v4 vfp 31148 vgTree485 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU485 : V vfp 31148 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := ve (Q:=31148) (M:=vfp) (A:=[65551,131312,265984,585728,1052945,2105890,4211780,8423560]) (K:=10) (target:=31148) (ngoal:=33523283) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820) (binit:=0x9659649249249238e38e38e38e38e38e38e38a2) (lanes:=[(32968703,8),(33288447,8),(24866935,7),(24999687,7),(25065328,7),(28773307,7),(29077691,7),(29211403,7),(29277104,7),(30871005,7),(31183069,7),(31317261,7),(31382992,7),(31919854,7),(32235758,7),(32370190,7),(32435936,7),(27236761,6),(28289706,6),(30395596,6),(33157135,6),(33222896,6),(33357568,6),(20853552,5),(22893829,5),(23814246,5)]) (vk vgKey485 vgTreeOK485) (by decide +kernel) (bc (vb 0x3163573983d540d44e48f4d9 vgU452 rfl) (bc (vb 0x2162572992d530934a38b3cc40d44e4984cf vgU454 rfl) (bc (vb 0x30410d51061041851d62172512922d43093473883d934f34d vf7 rfl) (bc (vb 0x430d71111531951d62042462852d43073493883d928a vf7 rfl) (bc (vb 0x120530950d71011421831d62042452862d43073483893d9 vf7 rfl) (bc (vb 0x30460110c91010441931c72452922c83153563983d924f28d2ce28a2cb vf7 rfl) (bc (vb 0x960c31041451951c62192512922d43073483983c9 vf8 rfl) (bc (vb 0x20990c31111541951d62052442932c63083473983c93ca vf8 rfl) (bc (vb 0x120540960d91011421951c32042452932c63073483983c9 vjt rfl) (bc (vb 0x530840871031521061c91c22512852c83153573983d924d28f2ce2cb vf7 rfl) (bc (vb 0x40550850060810981821c32192512922d43073573883c924b vf8 rfl) (bc (vb 0x590820c31131541951d82042512852c63073573883c9 vjt rfl) (bc (vb 0x130550980d91021541811c32052522842c63083573873c938b3ce3cd3cf vf8 rfl) (bc (vb 0x120410840871111420852132432862c93163573983d924d28e2cf vf7 rfl) (bc (vb 0x180410820c31171441851c62192512922d43163473883c9 vjt rfl) (bc (vb 0x110440850460930541971d82192412822c33163473883c924b2ca vf8 rfl) (bc (vb 0x140570980d21131451841c62192422812c33163483873c938b34a38c30e vf8 rfl) (bc (vb 0x500910c21031541951c42052522932c6307358399 vf9 rfl) (bc (vb 0x100410940c21121451981c62112432932c43163473992c82cb2ca vf9 rfl) (bc (vb 0x190500850c60930d41811c22112522832c431735838720b249 vf9 rfl) (bc (vb 0x430450c70571580d91d02112542952d630234438620d24e2892ca38c vf9 rfl) (bc (vb 0x170580990d01011451831c72122542952d630234638438820d24e2892cb vf9 rfl) (bc (vb 0x130540950d61171581991d02052412832c730634238424d38938a38c vf9 rfl) (bc (vb 0xd04e0940d51011421921d32032442962d9 vju rfl) (bc (vb 0x540820d710d14f1911d32032552842d9 vju rfl) (bc (vb 0xf0410820d110e1431841d22142562972d9 vju rfl) vc)))))))))))))))))))))))))) (by decide +kernel)
lemma vga : V 8191 2350 [73,146,519,1080,2496,4388] 8 := va (Q:=2350) (M:=8191) (A:=[73,146,519,1080,2496,4388]) (K:=8) (target:=2350) (ngoal:=5841) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkz : V 4095 1494 [7,56,292,960,1097,2194] 8 := va (Q:=1494) (M:=4095) (A:=[7,56,292,960,1097,2194]) (K:=8) (target:=1494) (ngoal:=2601) (m60:=vcj) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfr : V 1023 411 [42,67,140,304,533] 7 := va (Q:=411) (M:=1023) (A:=[42,67,140,304,533]) (K:=7) (target:=411) (ngoal:=612) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk0 : V 511 210 [3,12,48,85,170] 6 := va (Q:=210) (M:=511) (A:=[3,12,48,85,170]) (K:=6) (target:=210) (ngoal:=301) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk1 : V 1023 454 vgA2 6 := va (Q:=454) (M:=1023) (A:=vgA2) (K:=6) (target:=454) (ngoal:=569) (m60:=vfp) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi0 : V 511 194 [9,18,36,71,184] 5 := va (Q:=194) (M:=511) (A:=[9,18,36,71,184]) (K:=5) (target:=194) (ngoal:=317) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU502 : V 8191 3604 [73,146,292,519,1080,2496] 8 := va (Q:=3604) (M:=8191) (A:=[73,146,292,519,1080,2496]) (K:=8) (target:=3604) (ngoal:=4587) (m60:=1099511627775) (guard:=vgNc) (binit:=9054305) (lanes:=[(5695,7),(8118,7),(7111,6),(7672,6)]) (by decide +kernel) (bc (vb 3477065135562732045 vk0 rfl) (bc (vb 0xb0410820cc10314418d1c5206247 vk1 rfl) (bc (vb 0x430ca10c14d1841c6205208 vi0 rfl) (bc (vb 0xb04c08d0c11021431841c5206 vi0 rfl) vc)))) (by decide +kernel)
lemma vk2 : V 1023 391 vgA2 7 := va (Q:=391) (M:=1023) (A:=vgA2) (K:=7) (target:=391) (ngoal:=632) (m60:=vfp) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk3 : V 255 156 [19,44,69,138] 6 := va (Q:=156) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=156) (ngoal:=99) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjv : V 127 52 [5,12,19,42] 6 := va (Q:=52) (M:=127) (A:=[5,12,19,42]) (K:=6) (target:=52) (ngoal:=75) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU529 : V 8191 3650 [7,56,448,585,1170,2340] 8 := va (Q:=3650) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=8) (target:=3650) (ngoal:=4541) (m60:=1099511627775) (guard:=vgNc) (binit:=9054305) (lanes:=[(5851,7),(8135,7),(7021,6),(7606,6)]) (by decide +kernel) (bc (vb 0x8a0c310414b1851c620d vk0 rfl) (bc (vb 0x430450cd04b14c1821c4206247248 vk1 rfl) (bc (vb 0x4d08410a1821cc205207 vi0 rfl) (bc (vb 0xc0850cd08114418b1c3206 vi0 rfl) vc)))) (by decide +kernel)
lemma vjw : V 127 71 [10,12,19,37] 6 := va (Q:=71) (M:=127) (A:=[10,12,19,37]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk4 : V 1023 566 vgA2 7 := va (Q:=566) (M:=1023) (A:=vgA2) (K:=7) (target:=566) (ngoal:=457) (m60:=vfp) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vdg : V 1023 907 [12,42,67,176,277] 7 := va (Q:=907) (M:=1023) (A:=[12,42,67,176,277]) (K:=7) (target:=907) (ngoal:=116) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk5 : V 1023 714 [18,71,184,265,548] 7 := va (Q:=714) (M:=1023) (A:=[18,71,184,265,548]) (K:=7) (target:=714) (ngoal:=309) (m60:=vfp) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjx : V 65535 65044 vgA0 7 := va (Q:=65044) (M:=65535) (A:=vgA0) (K:=7) (target:=65044) (ngoal:=491) (m60:=vdq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU554 : V 65535 65108 vgA0 7 := va (Q:=65108) (M:=65535) (A:=vgA0) (K:=7) (target:=65108) (ngoal:=427) (m60:=vfn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh2 : vaf := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (247488,4,[16576,99904,132224])) (.branch 62 (.leaf (221400,4,[16576,65608,139416])) (.leaf (379712,4,[16704,100928,264448])))) (.branch 124 (.leaf (418224,4,[16768,139440,262432])) (.branch 155 (.leaf (348485,4,[16704,65601,266501])) (.leaf (414086,4,[16768,131202,266502]))))) (.branch 279 (.branch 217 (.leaf (348485,4,[4101,16704,65601,262404])) (.branch 248 (.leaf (414086,4,[4102,16768,131202,262404])) (.leaf (221400,4,[8216,16576,65608,131216])))) (.branch 310 (.leaf (418224,4,[8240,16768,131216,262432])) (.branch 341 (.leaf (247488,4,[16576,34304,66112,132224])) (.leaf (379712,4,[16704,35328,66112,264448])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (479687,5,[4103,16832,65601,131202,262404])) (.branch 434 (.leaf (483832,5,[8248,16832,65608,131216,262432])) (.leaf (511936,5,[16832,36352,66112,132224,264448])))) (.branch 496 (.leaf (437296,4,[35840,140336,264224])) (.branch 527 (.leaf (454064,5,[16768,35840,140464,264480])) (.leaf (371240,4,[8232,100872,264224]))))) (.branch 651 (.branch 589 (.leaf (433158,4,[35840,132098,268294])) (.branch 620 (.leaf (340013,4,[8232,65545,266277])) (.leaf (387944,5,[8232,16704,100936,264480])))) (.branch 682 (.leaf (449926,5,[16768,35840,132226,268550])) (.branch 713 (.leaf (235011,4,[4099,99841,132098])) (.leaf (356717,5,[8232,16704,65609,266533])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK558 : v4 vgNb 1045012 vh2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU558 : V vgNb 1045012 [4103,8248,16832,36352,66121,132242,264484] 9 := ve (Q:=1045012) (M:=vgNb) (A:=[4103,8248,16832,36352,66121,132242,264484]) (K:=9) (target:=1045012) (ngoal:=3563) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgNc) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (vk (vz vh2) vgTreeOK558) (by decide +kernel) (bc (vb 0x2512922d330a34b38c3d4 vjx rfl) (bc (vb 0x1911d22142472882c930a34b3933cc vgU554 rfl) (bc (vb 0x20d11131541882452842c630a35238c3cb3ce3cd3cf vjx rfl) (bc (vb 0x120530940c21031411881892452862c431134a38c3cb30e3cf3cd vjx rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := vaz (Ms:=59056029175) (Ks:=11) (by decide +kernel) (vn rfl vgU7)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := vaz (Ms:=51254394927) (Ks:=10) (by decide +kernel) (vn rfl vih)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := vaz (Ms:=41449687462) (Ks:=10) (by decide +kernel) (vb 14499320932 vlf rfl)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := vaz (Ms:=906194358) (Ks:=10) (by decide +kernel) (vn rfl vgU37)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := vaz (Ms:=922975735) (Ks:=11) (by decide +kernel) (vn rfl vgU44)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := vaz (Ms:=46903767083) (Ks:=11) (by decide +kernel) (vn rfl vgU50)
abbrev vgExt2047 : List Nat := [63,4032,258048,vev,vew,vex,vfy,vhf,vi9,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := van 2047 6 vgExt2047 (fun w : Nat => if w = vey then vfy else if w = vez then vhf else if w = ve0 then vi9 else if w = ve1 then 558482096648 else if w = ve2 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3161879740462,243793960,9),(2542620641637,68719477024,7),(2611340118438,137438953760,7),(2611340271654,274877915168,7),(2611350077478,412325773344,7),(2861532708864,550837944320,7),(2442762792960,2202244489216,7),(2442771824640,2270972870656,7),(2374043316259,2339683442720,8)]) (by decide +kernel) (bc (vb 0x150410820c31141441961d821a25b29c2de3263673a83ea vgU57 rfl) (bc (vb 0x304c0e512a1451841e7202206188 vgU0 rfl) (bc (vb 0xc0430410e712a1451a61c4202206188 vgU0 rfl) (bc (vb 0x120410ce10f1451a61e722a0c2144 vgU0 rfl) (bc (vb 0x180810d41151471661e722a103108 vh5 rfl) (bc (vb 0x130560980df1221641a51e822a0430450c2 vgU0 rfl) (bc (vb 0x304400704914802516606a35f4418c2164 vb1 rfl) (bc (vb 0x130430470df1201640651e622a0164dc5c46454c97485d4142158 vbe rfl) (bc (vb 0x920cd10e14319f1e02242662aa vlh rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := vaz (Ms:=33294125023) (Ks:=11) (by decide +kernel) (vn rfl vgU76)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := vaz (Ms:=33806092224) (Ks:=10) (by decide +kernel) (vb 0x704808a0c914b69c71e8228a4 vih rfl)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := vaz (Ms:=1056444288) (Ks:=10) (by decide +kernel) (vn rfl vk7)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := vaz (Ms:=503441310) (Ks:=10) (by decide +kernel) (vn rfl vgU102)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := vaz (Ms:=1040191422) (Ks:=10) (by decide +kernel) (vn rfl vh3)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := vaz (Ms:=1040191422) (Ks:=10) (by decide +kernel) (vb 0x560950d41171581ca65c vk7 rfl)
abbrev vgExt3071 : List Nat := [63,4032,258048,vev,vew,vex,vfy,vhf,vi9,558482096648,vfz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := van 3071 6 vgExt3071 (fun w : Nat => if w = vey then vfy else if w = vez then vhf else if w = ve0 then vi9 else if w = ve1 then 558482096648 else if w = vd6 then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3092862994269,201327896,9),(2542972960789,68786585616,7),(2611340206102,274877915152,7),(2611340117398,412316861712,7),(2844342093376,550829556736,7),(2425582858240,2202244489216,7),(2425587761152,2270968676352,7),(2356863381523,2339683442704,8)]) (by decide +kernel) (bc (vb 0x5b0820c31041591851dc2062472882dd3253673a83ea vgU118 rfl) (bc (vb 0x305b0d915d1a51e722a188 vgU0 rfl) (bc (vb 0xf0410ce1511a61e722a0c2 vgU0 rfl) (bc (vb 0x2a0410820e710714b1261c3204148206 vh5 rfl) (bc (vb 0x2504a08b0df1221631811e822a0430450c2 vgU0 rfl) (bc (vb 0x30440110491631a51e606a35f4471428c8 vb1 rfl) (bc (vb 0x130430570df1201631a51e622a0164dc0445c76454c9748054142 vbe rfl) (bc (vb 0x8e0cd10315119f1e02232662aa vlh rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := vaz (Ms:=33286125535) (Ks:=11) (by decide +kernel) (vb 13616325404772 vgU7 rfl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := vaz (Ms:=28360312474) (Ks:=10) (by decide +kernel) (vb 0x430560c911b1601c20d424829a2e259c285297763 vh3 rfl)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := vaz (Ms:=62174531136) (Ks:=10) (by decide +kernel) (vb 0x1e05d09915c18f1e321825228e2cd2e21964a11a45a021f vgU6 rfl)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := vaz (Ms:=503441310) (Ks:=10) (by decide +kernel) (vn rfl vgU134)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := vaz (Ms:=16106189775) (Ks:=10) (by decide +kernel) (vn rfl vj9)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := vaz (Ms:=443131546) (Ks:=10) (by decide +kernel) (vb 0x5d0910cb1571de21424c0c625635a3c808221c35b vh3 rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,vev,vew,vex,vfy,vhf,vi9,vhg,vfz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := van 3583 6 vgExt3583 (fun w : Nat => if w = vey then vfy else if w = vez then vhf else if w = ve0 then vi9 else if w = ve2 then vhg else if w = vd6 then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3092862994269,201327896,9),(2542620640077,68719477000,7),(2611340173326,274877915144,7),(412316918670,412316868872,8),(2844761522176,550963773440,7),(3023664318208,2199027451136,7),(3023656978204,2473901163800,7),(3024126740224,2748980397312,7),(2886661046272,2748951560192,7)]) (by decide +kernel) (bc (vb 0x5b0820c31041591851dc2062472882dd3253673a83ea vgU147 rfl) (bc (vb 0x30650c50ea14a1841e7202208207 vgU0 rfl) (bc (vb 0xe0410c50cf1501a61e722a vgU0 rfl) (bc (vb 0xf0460890c311006618e1c41c72412a71c5248242 vc0 rfl) (bc (vb 0x1905c09d0df1221631a51e822a0450c20c6 vgU0 rfl) (bc (vb 0x2a04a08b0d51161571a71e820e0a030420544720115f1498c8 vb1 rfl) (bc (vb 0xa06a09611c14b1a71e821400215a2050815c7149143748 vbe rfl) (bc (vb 0x2a04a08b0db15d1a71e821a0945495c85410dc156747 vbe rfl) (bc (vb 0x30490170c115d1a61e806a4da5420d45c80dc156747 vbe rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := vaz (Ms:=33286125535) (Ks:=11) (by decide +kernel) (vb 0x704808c0c910b1442433923cf824861 vgU7 rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := vaz (Ms:=374957462) (Ks:=10) (by decide +kernel) (vb 0x880d411a14e25529b2cf41e59c vh3 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := vaz (Ms:=59070221760) (Ks:=10) (by decide +kernel) (vb 0x704808c0cb1494994da51e59c5db824863 vih rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := vaz (Ms:=771943342) (Ks:=10) (by decide +kernel) (vb 0x880d411a14e25529b2cf1442ca3d641e45059c vka rfl)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := vaz (Ms:=23997187478) (Ks:=10) (by decide +kernel) (vb 0x5e08c0d71061201dd20b2552050a14dc65b6491c3063 vh3 rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := vaz (Ms:=8255455) (Ks:=11) (by decide +kernel) (vb 0x704808a0c910b390516 vgU167 rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,vev,vew,vex,vfy,vhf,vja,vhg,vfz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := van 3839 6 vgExt3839 (fun w : Nat => if w = vey then vfy else if w = vez then vhf else if w = ve1 then vja else if w = ve2 then vhg else if w = vd6 then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(4124175241020,201327928,9),(2542620640077,68719477000,7),(2611340174208,274877915392,7),(412316918670,412316868872,8),(2840399446016,550896664576,7),(3406982809920,1100585369856,7),(3023664316444,2199027449880,7),(3023656978204,2473901163800,7),(3024126738460,2748980396056,7),(2886592888832,2748884451328,7)]) (by decide +kernel) (bc (vb 0x1b05c0810c210314419d1de2052462872c83273683a93ea vgU173 rfl) (bc (vb 0x406508600212a08a1831e7205181188 vgU0 rfl) (bc (vb 0x2706a08a0ce10f1501a61c12050c2206204 vgU0 rfl) (bc (vb 0xf04408104711016604e1c62032492a7045242248 vc0 rfl) (bc (vb 0x1905b09d0df1211631a51e822a0450c20c6 vgU0 rfl) (bc (vb 0x2506a08c0df1211641811e92050c2206204 vgU0 rfl) (bc (vb 0x160550820ce1201571a71e822a30544708108d15f1498c8 vb1 rfl) (bc (vb 0xa06a0820d411a14b1a71e820401615c2012055c7203149748 vbe rfl) (bc (vb 0x505b0820da01415d1a71e822a0035495c80c1156747 vbe rfl) (bc (vb 0x30550170c111b15d1a61e822a4da5490d45c80dc104156747 vbe rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := vaz (Ms:=33806090271) (Ks:=10) (by decide +kernel) (vb 0x305500f0db10915f1dd2e33444614dc0595e0654762 vlf rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := vaz (Ms:=374957462) (Ks:=10) (by decide +kernel) (vb 0x5608a11c1d529b2cf35841e59a vk7 rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := vaz (Ms:=988286650) (Ks:=10) (by decide +kernel) (vn rfl vgU193)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := vaz (Ms:=15445690) (Ks:=10) (by decide +kernel) (vn rfl vgU206)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := vaz (Ms:=647653798) (Ks:=10) (by decide +kernel) (vb 0xf0590810ce15f1de2062e40db4614da5025e04dc1e2 vih rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := vaz (Ms:=647653798) (Ks:=10) (by decide +kernel) (vb 0xc05e0a40d81d921f35b3a14434dc522360 vih rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,vev,vew,vex,vfy,141802094852,vja,vhg,vfz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := van 3967 6 vgExt3967 (fun w : Nat => if w = vey then vfy else if w = ve0 then 141802094852 else if w = ve1 then vja else if w = ve2 then vhg else if w = vd6 then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3642864959531,176685096,9),(2542620684299,68719484936,7),(2611340174208,274877915392,7),(412316918670,412316868872,8),(3435973994880,1099511636224,7),(2886218113046,137438961680,7),(2886223880192,687199494144,7),(3023656978074,2199023256600,7),(3023663792154,2473905881112,7),(3024093184026,2748946841624,7),(2886587123072,2748879734016,7)]) (by decide +kernel) (bc (vb 0x940c31131441961d821925a29c2de3253673a93ea vgU213 rfl) (bc (vb 0x404608d00210e0101a51e722a188 vgU0 rfl) (bc (vb 0x2706a08a0ce10f1501a61c62020840850811c3 vgU0 rfl) (bc (vb 0xf04108408711016608e1c22052482a7246 vc0 rfl) (bc (vb 0x2906a08c0ce10f1521a61c62020840850811c3 vgU0 rfl) (bc (vb 0xf04608408e1021111a61e822a085003188 vgU0 rfl) (bc (vb 0xe04f0910d41151571a61e822a0070410820c8103144 vh5 rfl) (bc (vb 0x2808a0ce12014b1a71c122a08d15f0854471498c8 vb1 rfl) (bc (vb 0x850d409a1571a71e822a15c5c7149748 vbe rfl) (bc (vb 0x850da09415d1a71e822a5495c8156747 vbe rfl) (bc (vb 0x2806a08b0c111b15d1a61c221a0945495c854411c156747158 vbe rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := vaz (Ms:=vid) (Ks:=10) (by decide +kernel) (vn rfl vgU232)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := vaz (Ms:=33806090271) (Ks:=10) (by decide +kernel) (vb 0x240620a10e011f14561e65c719881 vih rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := vaz (Ms:=59070221760) (Ks:=10) (by decide +kernel) (vb 0xc0630870cb1490a41e215f0e002149e4dc51959a5db vih rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := vaz (Ms:=vgo) (Ks:=12) (by decide +kernel) (vn rfl vgU294)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := vaz (Ms:=vi8) (Ks:=11) (by decide +kernel) (vn rfl vgU296)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := vaz (Ms:=vi8) (Ks:=11) (by decide +kernel) (vb 0x220640a10df16018a1cc4964d8 vgU298 rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vev,vew,vex,70901047426,141802094852,vja,vhg,vfz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := van 4031 6 vgExt4031 (fun w : Nat => if w = vez then 70901047426 else if w = ve0 then 141802094852 else if w = ve1 then vja else if w = ve2 then vhg else if w = vd6 then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3192720983901,1275069720,10),(3475702284325,138512695328,7),(2625298760512,275951649024,7),(3050919952384,550963773440,7),(851896698432,825841681408,8),(1276688730432,1238032711936,8),(3848290700401,2199023256624,7),(2611558220608,2199224582400,7),(3574100656169,2199157473320,7),(2886570345792,2199090365696,7)]) (by decide +kernel) (bc (vb 0x5b0820c31041591851dc2062472882dd31f3613a23e34264674a84ea vgU310 rfl) (bc (vb 0x606408409f1210021a61e922a085188 vgU0 rfl) (bc (vb 0x2606a08a0df1211621861e7202084085081183 vgU0 rfl) (bc (vb 0x1905c09d0df1221631a71e822a006084085081 vgU0 rfl) (bc (vb 0x1f0670a80d911c15d1811e2223244287242148283 vc0 rfl) (bc (vb 0x1f06408c0d31151581811e12072662a908408210814520314924b vc0 rfl) (bc (vb 0x200b08c0e812014e1811e922a19f08d0891434481851848c7 vb1 rfl) (bc (vb 0x2606a08a0d911b15c1811e721f08d3494480c212014e1448c7 vb1 rfl) (bc (vb 0x201909e0e011c14e1a71e922a30914344811f14d8c7 vb1 rfl) (bc (vb 0x2606a08b0d911b15d1821e822008e3094480c111f14d1448c7164 vb1 rfl) vc)))))))))))
abbrev vgExt4063 : List Nat := [ve3,vf0,vhh,vjb,1100568592384,vey,vez,ve0,ve1,ve2,vd6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := van 4063 6 vgExt4063 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf0 else if w = 258048 then vhh else if w = vev then vjb else if w = vew then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3009711705331,3234333744,10),(3372706955269,69860327424,7),(2414845362761,138512695304,7),(2827164581897,550829555720,7),(3370525917187,1171485884416,7),(1672173846528,1650412486656,8),(2430951491096,2199023256600,7),(2836830617618,2269894934544,7),(3442516951424,2338710356224,7),(3378159550474,2270057988104,7),(2905550095488,2338614412288,7)]) (by decide +kernel) (bc (vb 0x970d81031441851c622826a2872c831f3603a33e44254664894ca vgU329 rfl) (bc (vb 0x305900401b11f1611a51e922a041188 vgU0 rfl) (bc (vb 0x4a0a50c211f1621831e622a vgU0 rfl) (bc (vb 0x560930c211f1621a51e822a vgU0 rfl) (bc (vb 0x990da11f1601a51e922a vh5 rfl) (bc (vb 0x130550970d911b15d19f1e12232682a9006044085049087008 vc0 rfl) (bc (vb 0xb06208a0df1201631a51e622a08d00e0044480050090411428c7 vb1 rfl) (bc (vb 0x200560890d71141631a51e80aa11c0410da5c70c50c3748044142 vbe rfl) (bc (vb 0x2906a0850db0a01611a61d62141c15c765c0da0c3748142 vbe rfl) (bc (vb 0x30560050d40201621a51e922a0c90415c765c748044142 vbe rfl) (bc (vb 0x2804b0890d71201631a61d60aa05405c1c10da5c70c5043748142 vbe rfl) vc))))))))))))
abbrev vgExt4079 : List Nat := [ve3,vf0,vhh,vjb,vf1,vey,vez,ve0,ve1,ve2,vd6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := van 4079 6 vgExt4079 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf0 else if w = 258048 then vhh else if w = vev then vjb else if w = vex then vf1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(2955312366998,105383184,9),(3372706955269,69860327424,7),(2405752113314,137472507936,7),(3853744603136,550896664576,7),(3462146295296,1099645846528,7),(1191132004373,1169371955216,8),(2405986995248,2199023256624,7),(3387974221843,2270997512208,8),(2886524732544,2336500483072,7),(2817907490840,2748917481496,7)]) (by decide +kernel) (bc (vb 0x170410820d510315b1941c420525a2862dd3253663a83ea vgU345 rfl) (bc (vb 0x405901b11f1611a51e922a046005002188 vgU0 rfl) (bc (vb 0x1e0410a60cc11a1421a51c322a vgU0 rfl) (bc (vb 0x130550990db11f1611a81e922a004043046005002188 vgU0 rfl) (bc (vb 0xa04b09c0dd1221631a61e922a0850c6 vgU0 rfl) (bc (vb 0x405b08601909d19f1e12232652a90431c9 vc0 rfl) (bc (vb 0x1d05e08b0cc12015f1a51e622a08e0cd4480021451498c7 vb1 rfl) (bc (vb 0x9a0d910315d19f1e02232652a92ea vgU358 rfl) (bc (vb 0x2804b0890d715d1a61d60aa05405c1c10da5c7043142748 vbe rfl) (bc (vb 0x170410dc11a15d1a51e822a4c50545c8049142747 vbe rfl) vc)))))))))))
abbrev vgExt4087 : List Nat := [ve3,vf0,vhh,vhi,vf1,vey,vez,ve0,ve1,ve2,vd6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := van 4087 6 vgExt4087 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf0 else if w = 258048 then vhh else if w = vew then vhi else if w = vex then vf1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(2955653155498,176685096,9),(2405183259014,68720001280,7),(2405184307850,137439477768,7),(206162101134,206158954760,8),(3866833977344,550833750016,7),(3474637981952,1099520016640,7),(2817703018508,2199224582152,7),(2817668939786,2267911028744,7),(2817907490840,2748917481496,7),(2886558811392,2748850373888,7)]) (by decide +kernel) (bc (vb 0x1604109e0c211a1431941c421824529c2c63253663a83ea vgU366 rfl) (bc (vb 0x2604304406a1141551a51c1202188 vgU0 rfl) (bc (vb 0xa0410a60c21141561a51c322a vgU0 rfl) (bc (vb 0x150460840850960651941c91c72482a6243242 vc0 rfl) (bc (vb 0x130570990dd11f1631a81e922a006045084188 vgU0 rfl) (bc (vb 0x2a04c0950d81211641a61e92022010860c5 vgU0 rfl) (bc (vb 0x1505608d0ce11b15c1a51e822a44711f1601498c8 vb1 rfl) (bc (vb 0x560d41091451a51e816a5c765c748 vbe rfl) (bc (vb 0x170430490da11c15d1a51e806a4c55420045c8156747 vbe rfl) (bc (vb 0x2a04b0950d711b15d1a61e821a05c4c50825495c8541156747 vbe rfl) vc)))))))))))
abbrev vgExt4091 : List Nat := [ve3,vf0,vjc,vhi,vf1,vey,vez,ve0,ve1,ve2,vd6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := van 4091 6 vgExt4091 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf0 else if w = vev then vjc else if w = vew then vhi else if w = vex then vf1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(2680075038394,13116472,10),(2405181710726,68719485184,7),(2405181727370,137438961672,7),(206158488462,206158438664,8),(3810717456221,275955844376,11),(3528315725206,1101659120912,9),(2336462425396,2199023256880,8),(2267742848796,2199023256856,8)]) (by decide +kernel) (bc (vb 0x180410a60c21031441a51c52162462872c832a3493973ca40b44c4a74cd vgU390 rfl) (bc (vb 0x2604304406a10e14f1a51c1202188 vgU0 rfl) (bc (vb 0xa0410a60c210e1501a51c322a vgU0 rfl) (bc (vb 0xf04608408509006518e1c91c72482a6243242 vc0 rfl) (bc (vb 0x660820c31041621851e72062472882df30936538a3cb40c46148d4e350e54f5905e962a vgU407 rfl) (bc (vb 0x110410820e91031611a61c42052602862e33253473883ea vgU418 rfl) (bc (vb 0xc06a0810d210214318f1d1204266285 vkx rfl) (bc (vb 0x250510860aa18f1d02032412821891c7288 vkx rfl) vc)))))))))
abbrev vgExt4093 : List Nat := [ve3,137439211520,vjc,vhi,vf1,vey,vez,ve0,ve1,ve2,vd6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := van 4093 6 vgExt4093 (fun w : Nat => if w = 63 then ve3 else if w = 258048 then 137439211520 else if w = vev then vjc else if w = vew then vhi else if w = vex then vf1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3161470887296,105391360,9),(2405181710726,68719485184,7),(2405181735692,137438953736,7),(2405181768980,206158431504,7),(2542623785740,274877907208,7),(343601054606,343597908232,8),(3866829521984,550829556736,7),(3380139262732,1099511628040,7),(2886385836672,2199191035904,7),(2886318711168,2336562880768,7),(2817901200920,2748913288216,7),(3023963686016,2748817343488,7)]) (by decide +kernel) (bc (vb 0x1505709b0e71281511941c120225a2832dd3263443853ea vky rfl) (bc (vb 0x2604406a10e14f1a51c62052021c1188 vgU0 rfl) (bc (vb 0x2a04a0810c210f1501a51e62050c6203 vgU0 rfl) (bc (vb 0x2a04f0820cb1041511a51e6207108081143206 vh5 rfl) (bc (vb 0x2a04a0810c21151561a51e72050c6203 vgU0 rfl) (bc (vb 0x150440860450560a51941c12032422a71c9248 vc0 rfl) (bc (vb 0x2804b0990dd11f1631861e922a045084181188 vgU0 rfl) (bc (vb 0x2a04a0810c21211621a51e92050c6203 vgU0 rfl) (bc (vb 0x2804a0d011a15c1a61c222a1c130444712015f1498c8 vb1 rfl) (bc (vb 0x2806a08e0cf15b1a61c22040942162015c715c14974815e vbe rfl) (bc (vb 0xb04304a0da11c15d1a51e822a0044c55495c8156747 vbe rfl) (bc (vb 0x2804b0850d715d1a71c222a1c44da5491dc5c85c1156747 vbe rfl) vc)))))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vjc,vhi,vf1,vey,vez,ve0,ve1,ve2,vd6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := van 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = vev then vjc else if w = vew then vhi else if w = vex then vf1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(3161539059738,172498968,9),(2405181727370,68719484936,7),(2405181735692,137438953736,7),(2405181785624,206158431256,7),(2542623785740,274877907208,7),(343601054606,343597908232,8),(3866829520913,550829555728,7),(3380139262732,1099511628040,7),(2817599209862,2199123919104,7),(2817699873548,2267944059144,7),(2817834091796,2748846179600,7),(3023963684882,2748817342480,7)]) (by decide +kernel) (bc (vb 0x270410aa0c21031511941d621725a29c2dd3263443a83c5 vky rfl) (bc (vb 0xa0460a60c50ce0501a51c422a0031c21c1188 vgU0 rfl) (bc (vb 0x2a04a0860c50cf0901a51e6202201 vgU0 rfl) (bc (vb 0xb05008a0c71081510e512622a082004081143 vh5 rfl) (bc (vb 0x2a04a0860c50d50961a51e7202201 vgU0 rfl) (bc (vb 0x150410820c31161651941c42052462a7 vc0 rfl) (bc (vb 0x605f0990dd0231a81e922a084188 vgU0 rfl) (bc (vb 0x2a04a0860c50e10a21a51e9202201 vgU0 rfl) (bc (vb 0x280410820ea11a15b1a51cd20e1c320444711f1601498c8 vb1 rfl) (bc (vb 0x2a04a08211b1491a51e81540961431415c7645748 vbe rfl) (bc (vb 0x2a05b0820cb10415d1a51e821a11c4c55495c8543554541156747 vbe rfl) (bc (vb 0x30050d700415d1a71e822a4da54901c5c8156747 vbe rfl) vc)))))))))))))
abbrev vgExt4095 : List Nat := [ve3,vf0,vhh,vjb,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := van 4095 13 vgExt4095 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf0 else if w = 258048 then vhh else if w = vev then vjb else if w = vew then 1100568592384 else if w = vex then 2266668990464 else if w = vey then 4399137296449 else if w = vez then 8798274592898 else if w = ve0 then 17596549185796 else if w = ve1 then 35193098371592 else if w = ve2 then 70386196743184 else if w = vd6 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v8 (L:=[(415272309098398,239600920,10),(71124664190358,68724196624,8),(70574917291576,137451537464,8),(36490243474188,206359757064,7),(71124665763612,549760009496,8),(36902529400842,618643587080,7),(282230894363469,755914244360,8),(12665108561920,1102771126272,8),(19379233228032,1649338746112,7),(11632923639826,2269894934544,7),(284868403527704,3298669101080,7),(79714606124210,8796106130480,8),(15465103491075,8868033724416,6),(79370995631250,8864812499984,6),(62672397721614,17592420933640,8),(299135882256390,17660905529344,6),(62672397722496,35184606978304,8),(474989034733612,52776566521896,7),(385953663287296,70372066066432,8),(352961771339776,71469329547264,6),(354064554524672,72567834542080,6),(85782313041920,74770016632832,7),(115449157124122,79165004972056,7),(124245283702528,105553317594368,7),(220452094684288,140737501471744,8),(527766521089536,246290738840576,8),(299204937254144,281475043820800,6),(292473314226176,281478197944320,6),(378232005723520,281474981430528,7),(303602866324288,286010663502080,7),(360708533388694,290339789210896,7),(301425105044736,301266190206208,7),(439873380548646,299135891144736,7),(422281195028520,281474985099304,6),(78088226471936,73668419911680,7),(290958273415330,290408517599264,7),(433249021067264,424413736468480,7),(423381501479984,423311976694832,7),(288143987191811,285944963932160,7),(321126299336715,285941910470664,7),(282780848096012,281475178037512,7),(300716634669068,299617119895560,7),(26731876475270,26456998551808,7),(341343599645517,341330714689800,9)]) (by decide +kernel) (bc (vb 0x2d0410820c31041691ac1c52062472882ee31a35b39c3dd4254664a84c950a54b58c5ef631 vgU485 rfl) (bc (vb 0x170470880d51091660540811022652832e832f10428624c28a vga rfl) (bc (vb 0x250660af0c50c81421960d72182442872c1286249243 vkz rfl) (bc (vb 0x2906e0860c50db09c1a51e6204243202241189247 vfr rfl) (bc (vb 0x250570810c21031661951d62042452862e832f vga rfl) (bc (vb 0x160460940c50da05c1a51e822926e084003002189 vfr rfl) (bc (vb 0x530820c31161651841d52052462a62e8331 vgU502 rfl) (bc (vb 0x130540970d911a15d19f1e02232682a92ea32c0430c710914828c vga rfl) (bc (vb 0x2904b0950d711b15d1a61e820126d vfr rfl) (bc (vb 0x200430540d71041631a51e822a26c041102188 vfr rfl) (bc (vb 0x1d06209c0c11021631a51e922a271 vk2 rfl) (bc (vb 0x2c0410af0d71021431941c42182682852c6 vkz rfl) (bc (vb 0x9f0e012516a1ab1ec vk3 rfl) (bc (vb 0x250af0cb1041661ac1c1103147145 vk3 rfl) (bc (vb 0xe04108710f15009a1db21c2692ac2ed32e10814514924d28a vga rfl) (bc (vb 0xe0410820cf12516d1b1 vjv rfl) (bc (vb 0x1b05c0a90ce10f15019a1c12042472ac2ed32e20214824324d28a2cb vga rfl) (bc (vb 0x180550850c30d61411ad1ee230271046189 vk2 rfl) (bc (vb 0x1905a09b0dd11f1601a11e322926a2ab2ec32d36f3b1 viz rfl) (bc (vb 0x1905d09f0e312916f1b1 vjv rfl) (bc (vb 0x1b05d0a10e312a16f1b1003041044106 vjv rfl) (bc (vb 0x130540970df1201631aa1eb22c26f00608408508118a1c91c7 vfr rfl) (bc (vb 0x1a04609c0c210411d1a91ec22e26f00508118a1c91c7 vfr rfl) (bc (vb 0x2e06f08b0db11c15d1a91ed20224608408124318a1c71c9 vfr rfl) (bc (vb 0x1706c0af0ce1111521941c12182682842c73302821482c324d28a2cb vga rfl) (bc (vb 0x2e06f0b00d011115219c1dd21e2412822c3331 vgU529 rfl) (bc (vb 0x904b09b0dd12616d1b1 vjw rfl) (bc (vb 0xd04e09f0e012a16c1b1004043 vjw rfl) (bc (vb 0x2d06f08b0d41151571ac1c12032712050c2204 vk4 rfl) (bc (vb 0x2606d0b10d911b15c1851eb2012430c6182 vdg rfl) (bc (vb 0x2f0450ec04114b1a51c62042711c2189188 vdg rfl) (bc (vb 0x2d04b0950d71211631a61ea201271 vdg rfl) (bc (vb 0x180430450d40551411a51ed230271046189 vdg rfl) (bc (vb 0x180700960c21251411b1084143 vjw rfl) (bc (vb 0x1905b09d0df1211631a91ea22b26f vk5 rfl) (bc (vb 0x180430680cc1141441a61c522c2711c11c2188 vdg rfl) (bc (vb 0x1a05b09e0e01211641aa1ec2302710020040861031891c7 vdg rfl) (bc (vb 0x1d05e08b0cc1021411a51e9230271084 vdg rfl) (bc (vb 0x504608d0ce01f0601a51ea22b271188 vdg rfl) (bc (vb 0x50430590c10da15c1a51eb22e271046189 vdg rfl) (bc (vb 0x290710810c211b15c1a51e6203244 vk4 rfl) (bc (vb 0x1505611b15c1a81e922d271005046188 vdg rfl) (bc (vb 0x270460ec10e04f1a51c520226d1c420118a vk5 rfl) (bc (vb 0x650820c312a15f1841e72052462a12e23073663883c942b46d4ae4f1 vgU558 rfl) vc)))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vcr vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vh6 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[0,8]⟩,⟨.or,[1,9]⟩,⟨.or,[4,10]⟩,⟨.or,[13,3]⟩,⟨.or,[15,11]⟩,⟨.or,[13,15]⟩,⟨.not,[12]⟩,⟨.and,[7,19]⟩,⟨.and,[14,18]⟩,⟨.and,[16,17]⟩,⟨.and,[5,6]⟩,⟨.or,[20,21]⟩,⟨.or,[24,22]⟩,⟨.or,[25,23]⟩],26⟩
end PEqualNP.Outside.V_meta_124725__k15_aux
theorem PEqualNP.Outside.V_meta_124725__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124725__k15_aux.vh6, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_124725__k15_aux.vh6], by decide, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hnot hr
  exact PEqualNP.Outside.V_meta_124725__k15_aux.lower PEqualNP.Outside.V_meta_124725__k15_aux.vgAll C hf rb hr
