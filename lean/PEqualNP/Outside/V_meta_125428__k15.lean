import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125428__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbn : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbn k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbn k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbn k (insert z av))
def vak : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vak u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vak u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vak u (insert z av0) av)
def vgw (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbg (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgw bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vp : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbg bop uop s z s' ∧ vp zs s'
variable {bop uop goal}
theorem vby {k n : ℕ} {av : Finset α} (h : vbn bop uop goal k av) (hle : k ≤ n) :
    vbn bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbi {k : ℕ} {av1 av2 : Finset α} (h : vbn bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbn bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem vbc {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vak bop uop u av0 av1) (hsub : av2 ⊆ av1) : vak bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vd4 {u m : ℕ} {av0 av : Finset α}
    (hr : vak bop uop u av0 av) (hb : vbn bop uop goal m av) :
    vbn bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbi hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcm {u : ℕ} {av0 av : Finset α} (h : vak bop uop u av0 av) :
    vak bop uop (u + 1) av0 av := Or.inl h
theorem vcz {u : ℕ} {av0 av : Finset α} (h : vak bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vak bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vc0 {u : ℕ} {av0 av : Finset α} (h : vak bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vak bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vak bop uop u av0 s) (hs : vbg bop uop s z s') :
    vak bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbc (vcz hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbc (vc0 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdl {k : ℕ} {av : Finset α} (h : vbn bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vp bop uop goal zs s := by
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
theorem vb8 {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) :
    vbn bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbi hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbi hb hsub⟩)
theorem vac {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem vb2 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := vac htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vdq (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgw bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbh : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdq bop uop ls s z s' ∧ vbh z zs s'
variable {bop uop goal}
theorem vq {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbh bop uop goal ls zs s) :
    vp bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbg bop uop s0 z1 s1) (h2 : vbg bop uop s1 z2 s2)
    (hnot : ¬ vdq bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbg bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbg bop uop s0 z2 sm ∧ vbg bop uop sm z1 s2) := by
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
def vdp : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vdp xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ vdp xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vdp xs ys) :
    vdp (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vdp ys xs := by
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
def v7 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbg bop uop s0 z sm ∧ v7 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v7 bop uop p s0 s1) (h2 : v7 bop uop q s1 s2) :
    v7 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v7 bop uop p s0 s1) (h2 : vbg bop uop s1 z s2) :
    v7 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v7 bop uop p s0 s1) (h2 : vp bop uop goal q s1) :
    vp bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v7 bop uop p s0 s) :
    vak bop uop p.length av0 s := by
  have h0 : vak bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vak bop uop u av0 s1 → v7 bop uop p s1 s2 → vak bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vp bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vp bop uop goal ys s') → ¬ vdp ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v7 bop uop pfx s0 s →
      vp bop uop goal sfx s →
      vbh bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdq bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v7 bop uop prev_rev.reverse s0 s_prev ∧ vbg bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v7 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v7 bop uop L s_cur s_prev ∧ vbg bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v7 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v7 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbg bop uop s_cur u sm ∧ v7 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vak bop uop prev_rev.reverse.length av0 s' :=
            vbc (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vp bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbn bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using vb8 htr_short
          have hb_all : vbn bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd4 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdl hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vp bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdp ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v7 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdm {k : ℕ} {av0 : Finset ℕ} (h : vbn bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbh bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdl h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vp bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vp bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vp bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vp bop uop goal xs s) ht_spec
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
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem van {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vgv {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma v3 (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma vae (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vem (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vb0 (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vz (x : ℕ) : ve x 0 = x % 64 := by rw [vb0]; simp
lemma vy (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vb0, vb0, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : ve x l < 64 := by
  rw [vb0]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : ve x l = 0 := by
  rw [vb0]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma vax (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb1 (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb7 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [vz] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vy] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vz, vz, vz, hmod]
      | succ l => rw [vy, vy, vy, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vj : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : y % 64 ≤ x % 64 := by simpa [vz] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vy] using hle (l + 1) (Nat.succ_lt_succ hl)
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
          have hhd : b % 64 ≤ a % 64 := by simpa [vz] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vy] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vz, vz, vz, hmod]
    | succ l => rw [vy, vy, vy, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vi : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vi L
def v4 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v4 K rest
lemma packedGuard_lt (L : ℕ) : vi L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold vi; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : ve (vi L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold vi
    cases l with
    | zero => rw [vz]; omega
    | succ l =>
      rw [vy]
      have hdiv : (32 + 64 * vi L) / 64 = vi L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma vah : ∀ (L x : ℕ), x < 64 ^ L →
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
      | zero => rw [vz]; exact h0
      | succ l => rw [vy]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vz] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vy] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbq (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    v4 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (v4 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v4], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v4
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vz]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vy]
        have hdiv : ((32 + K - p.2) + 64 * v4 K rest) / 64 = v4 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vaj {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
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
lemma va1 {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vv (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vgp (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma v0 (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v8 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbk {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma vay {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vcn {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vv M' av (a &&& M')) (hb : vv M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vv M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [v0] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, v0]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [v8] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vay (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vay (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vco {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vv M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vv M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbk hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vh (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma v5 (M' w : ℕ) : vh M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vh; simp
theorem vam {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vp (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vv M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vh M' w = true)).card ≤ zs.length ∧
        vbn (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vh M' target = false := by
      cases h : vh M' target
      · rfl
      · rcases (v5 M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vh M' w = true) = ∅ := by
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
    have hinv_rest : ∀ w ∈ rest, vv M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vh M' w = true)).card ≤
          (rest.filter (fun w => vh M' w = true)).card +
          (if vh M' a = true then 1 else 0) + (if vh M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vh M' w = true))
          (rest.filter (fun w => vh M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vh M' w = true)).card ≤
            (if vh M' a = true then 1 else 0) + (if vh M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vh M' w = true)).card =
          (rest.filter (fun w => vh M' w = true)).card + (if vh M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vh M' a = true → vh M' b = true → vh M' z = true := by
        intro hfa hfb
        rw [v5] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [v0]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v8]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vh M' a = true ∨ vh M' b = true ∨ vh M' z = true
      · have hz_in : vv M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (v5 M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [v0, h0]; left; simp
              · rw [v8, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [v0, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v8, h1, Nat.or_comm, vay (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (v5 M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [v0, h0]; left; simp
              · rw [v8, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [v0, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v8, h1, vay (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (v5 M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vv M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vh M' a <;> cases hfb : vh M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vh M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vh M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vh M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vcn av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vv M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vv M' (insert (z &&& M') av) (w &&& M') := by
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
      have hflat_eq : vh M' z = vh M' a := by
        rw [hzeq, Bool.eq_iff_iff, v5, v5, vbk hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vh M' w = true)).card ≤
          (rest.filter (fun w => vh M' w = true)).card + (if vh M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vh M' a = true then {a} else ∅)
          (rest.filter (fun w => vh M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vh M' w = true)).card =
          (rest.filter (fun w => vh M' w = true)).card + (if vh M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vh M' a = true
      · have hz_in : vv M' av (z &&& M') := by
          rcases (v5 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vv M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vco hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vv M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vv M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vds (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vd2 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma vaa (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vds, vd2]
lemma v9 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vds, vd2]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, vaa, vaa, vaa]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, vaa, vaa, vaa]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v9, v9, v9]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v9, v9, v9]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, vaa, vaa]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v9, v9]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vaq (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vct (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vaq M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vaq, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem ven (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vb3 (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgt (ls a b s : ℕ) : Bool :=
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
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgt ls a b s = true := by
  unfold vgt; simp only [brec]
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
def v6 (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbt (d : Bool) : v6 d [] = 0 := rfl
theorem vau (d : Bool) (w : W) (ws : List W) : v6 d (w :: ws) = (wsep d w) ||| v6 d ws := rfl
theorem vek (d : Bool) (l1 l2 : List W) : v6 d (l1 ++ l2) = v6 d l1 ||| v6 d l2 := by
  induction l1 with
  | nil => simp [vbt]
  | cons x xs ih => simp [vau, ih, Nat.or_assoc]
theorem vcs (d : Bool) (ws : List W) (r : ℕ) :
    (v6 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbt]
  | cons w ws ih => simp [vau, ih]
def vbz (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (v6 true tl) (fun suf =>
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
def vde (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbz m60 ws 0 0) true (Nat.beq (v6 false ws) m60)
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
def va7 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vd3 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va7 cell z ws = true := by
  unfold va7; simp only [brec, memW_eq]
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
theorem vjz (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vbu (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vdf (target : ℕ) (ws : List W) : vbu target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vbu]; rfl
    | cons _ _ => simp [vbu]
def vbw (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vc6 (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vjx (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vc4 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vde m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v6 false c) m60))
    chkT
def vl1 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (v6 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc4 m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc4 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc4 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vc4 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vl2 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vl1 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va7 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vl2 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgt ls a.tt b.tt tt)
def viv (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def viw (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (viv cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vl5 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v6 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc4 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vc4 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vl6 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vl5 m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va7 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vl6 cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfa ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vge (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vbu target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (viw cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (viw cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v6 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vdh (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vbu target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbw target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc6 cell target ngoal ws)
            (fun k2 _ => vge cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vce (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v6 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vde m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vf5 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vc4 m60 chkT chkS next ls pz c = (vce m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vc4 vce; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v6 false c) m60 <;> cases vde m60 c <;> simp
def vbf (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgt ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va7 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v6 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vce m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vce m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vce m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vce m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbj (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbf cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbf cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbj cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vat (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbj cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vat cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfa ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va7 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v6 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vce m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vce m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vgd (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcq cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vgd cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vef (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v6 false st0.ws) m60 then vat cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vat cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vgd cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdo {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vju (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbf cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vl2 vl1 vbf rOfW
  simp only [ven, brec, vjz, vb3, vf5]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgt ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va7 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdo, hd, Bool.and_assoc]
  · cases vgt ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va7 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdo, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      viv cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbj cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (viv cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [ven, brec, brec, ih, vju, vju]
    simp only [vbj, List.any_append]
    cases (vbf cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbf cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      viw cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vat cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (viw cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (viv cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [ven, brec, ih, bInner_eq]
    simp only [vat, List.any_append]
    cases (vbj cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcq cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vl6 vl5 vcq
  simp only [ven, brec, vjz, vb3, vf5]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfa ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va7 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdo, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vgd cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vgd, List.any_append]
    cases (vcq cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem ve5 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vge cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vbu target st0.ws || (vef cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vge vef
  simp only [ven, vb3, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v6 false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbu target s.ws) = true)
    (h2 : (L.flatMap (vef cell m60 guard (k + 2))).all
      (fun (s : St) => !vdh cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdh cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !vge cell target m60 guard (k + 2) (vdh cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [ve5]
  have hng : vbu target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vef cell m60 guard (k + 2) s).any (fun c => vdh cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vef cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va9 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v6 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vde m60 l else true)
end FastEval
section Soundness
def vdn (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdn w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdn w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdn w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdn w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vaf {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdn w.c lanes.length (fun l => vh (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ va1 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vb1]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vgc ha1 hb1
  refine ⟨h1, fun he => (v5 _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma va3 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, vaa, v9]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbr {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, vaa, v9]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbd {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, vaa, v9]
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
  · rw [v0, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨va1 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vb1]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vgc u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v0]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vaj ha.hb.1, fun l hl => ?_⟩
    rw [vax]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v0, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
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
  · rw [v8, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vaj ha.ha.1, fun l hl => ?_⟩
    rw [vax]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v8, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨va1 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vb1]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vgc u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v8]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vay (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vay (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, vaa, v9]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbk (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbk (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vax, vb1]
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
lemma vd0 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma vad {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v6 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcs, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [vbd (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [vbd (hwf w hw)] at hwr; simp [hr] at hwr
lemma var {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v6 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := vac h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcs, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vb2 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vd0 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [va3 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [va3 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vp (bopM M) (uopM M) target zs s → s.card = zs.length →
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
    have htcard := vac htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vb2 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vd0 M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vd0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vd0 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vb2 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vd0 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v6 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vae, vae]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcs, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [vbd (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [vbd (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [vbd (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbz (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, vae]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v6 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbz (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbz (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbz (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbz (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, ven, brec]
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
        rw [vae, Nat.testBit_lor, va3 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vae, Nat.testBit_lor, v3, vbr hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vae, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vae, Nat.testBit_lor, va3 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [vae, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [vae, Nat.testBit_lor, v3, vbr hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [vae, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, vae, Nat.testBit_lor, va3 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vae, Nat.testBit_lor, v3, vbr hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdg rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [vae, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vae, Nat.testBit_lor, va3 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vae, Nat.testBit_lor, v3, vbr hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdg rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vb3, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdg rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdg rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vbe {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vde (2 ^ pairs.length - 1) ws = true := by
  unfold vde; rw [brec]
  by_cases h0 : Nat.beq (v6 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := vac h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := var hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbx {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbw target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := van hnd h
    simp [vbw, vb3, ha]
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
        · rcases hz.1 with he | he <;> simp [vbw, vb3, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbw, vb3, Bool.or_eq_true, Nat.beq_eq, v3]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbw, vb3, Bool.or_eq_true, Nat.beq_eq, vae]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := van hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbw, vb3, hx, hae]
lemma vcy {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vc6 M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbx hnd h h1
    cases ws with
    | nil => simp [vbw] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc6, vbw] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbw, vb3, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc6, ven, vb3, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbw] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := vac h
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
            simp [vc6, vb3, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc6, ven, vb3, Bool.or_eq_true, Nat.beq_eq, v3, vae, vem]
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
            simp only [vc6, ven, vb3, Bool.or_eq_true, Nat.beq_eq, v3, vae]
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
def vn (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vn ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vh (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vn]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vaf hwf_w).2 l hl
    simp only [vn, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vh (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vh (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vn at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbl (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vak (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vv M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vn ws l = 32 + u + k
lemma va8 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbl avM_fn lanes k pz ws)
    (htr : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vi lanes.length = vi lanes.length := by
  rw [vah lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vv (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vam hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd4 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vby hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbf cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v6 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbf cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v6 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbj cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbj, List.mem_append, List.reverse_nil, vbt, vae, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbj, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vau, vae, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbf cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v6 d l0)) (v6 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbf cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v6 d l0)) (v6 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vat cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vat, List.mem_append, List.reverse_nil, vbt, vae, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vat, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vau, vae, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcq cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v6 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vgd cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vgd, List.mem_append, List.reverse_nil, vbt, vae, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vgd, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vau, vae, Nat.or_assoc] using hc
lemma vd5 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vn l1 l = vn l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbl avM_fn lanes (k + 1) pz ws)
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
    vbl avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := vaf hwf_a
  have hbc_bl := vaf hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vaj hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact va1 (va1 hwf_a.ha.1 hwf_b.ha.1) (vaj hwf_a.hb.1)
    · exact va1 (vaj hwf_a.ha.1) (va1 hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vax, vb1]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vax]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve8 h1 h2).1
  have hadd := vb7 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vj lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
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
        vak (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vv M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vn (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vn ws l = ve a.c l + ve b.c l + vn r l := by
      rw [vd5 hperm l]; simp only [vn, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vn (nw :: r) l = ve nw.c l + vn r l := by
      simp only [vn, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vcn av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcm hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vax, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcz hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vax, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vv (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (v5 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [v0, h0]; left; simp
            · rw [v8, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [v0, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v8, h1, Nat.or_comm, vay (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (v5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [v0, h0]; left; simp
            · rw [v8, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [v0, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v8, h1, vay (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vax] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vj lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vn (nw :: b :: r) l = ve b.c l + vn (nw :: r) l := by
      simp only [vn, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vj lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vn (nw :: a :: r) l = ve a.c l + vn (nw :: r) l := by
      simp only [vn, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vj lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vj lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vn (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vn (nw :: r) l := by
      simp only [vn, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbl avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbl avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vaf hwf_a
  have hsub0 := vj lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vak (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vv M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vn (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vn ws l = ve a.c l + vn r l := by
      rw [vd5 hperm l]; simp only [vn, List.map_cons, List.sum_cons]
    have hsum_nwr : vn (nw :: r) l = ve a.c l + vn r l := by
      simp only [vn, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vco (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcm hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vc0 hr_av ha' hz', ?_, by omega⟩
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
      have hz_in : vv (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbk (hL_sub _ hmem)]
        rcases (v5 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := vj lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vn (nw :: a :: r) l = ve a.c l + vn (nw :: r) l := by
      simp only [vn, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vf7 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbl avM_fn lanes (k + 3) pz ws)
    (hpor : vbh (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vef M (2 ^ pairs.length - 1) (vi lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbl avM_fn lanes (k + 2) c.pz c.ws ∧
        vbh (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vq hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := van hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vq htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := vac htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vah lanes.length pz hinv.1).mp (va8 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vi lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vce m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vce; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vbe hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := var hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → v6 d cws = m60) →
          ∃ c ∈ vat M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbl avM_fn lanes (k + 2) c.pz c.ws ∧
              vbh (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : va7 M z ws = true :=
          vd3 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgt ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbl avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va8 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vah lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vah lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vaf hwf_a; have hbc_bl := vaf hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vaf hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vj lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vj lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vj lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vj lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : v6 d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (v6 d l0)) (v6 d l1)) (v6 d post) = v6 d r := by
          simp [r, vek, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbf M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v6 d l0)) (v6 d l1)) r post isOr := by
          unfold vbf
          have hpor' : vgt ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [v3, vae, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, v3, vae, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va7 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [v3, vae, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v6 d l0)) (v6 d l1)) (v6 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v6 d r := by
            rw [hbase_cut, vae, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v6 d l0)) (v6 d l1)) (v6 d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| v6 d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, v3, vae, vem] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v6 d r) m60 = true := by simpa [Nat.beq_eq, vau] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v6 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vae, ← hcut, vau, vau]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v6 d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v6 d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, vae, ← hcut, vau, vau]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v6 d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vat M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vat M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vef; simp only [vjx]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v6 false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact var hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgv hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgp M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := var hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vgv hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => vad hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgp M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => vad hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va7 M z ws = true :=
        vd3 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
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
      have hcpz_gd : cpz &&& gd = gd := va8 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vah lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vah lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vaf hwf_a
          have hsa := vj lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v6 true cws = m60 := vad hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v6 true l0)) (v6 true post) = v6 true r := by
        simp [r, vek]
      have hun : ⟨z, cpz, cws⟩ ∈ vcq M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v6 true l0)) r post := by
        unfold vcq
        have hpor' : vfa ls a.tt (Nat.xor M a.tt) = true := by simpa [vem, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va7 M (Nat.xor M a.tt) ws = true := by simpa [vem, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v6 true l0)) (v6 true post)) a.s1 = wsep true nw ||| v6 true r := by
          rw [hbase_cut, vae, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v6 true r) m60 = true := by simpa [Nat.beq_eq, vau] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vgd M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vgd M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vef; simp only [vjx]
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
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbl avM_fn lanes k pz ws →
      vbh (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdh M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := van hnd hpor
    simp [vdh, vdf, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbx hnd (vq hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcy hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vq hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vge M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdh M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws = true
        have hst := ve5 M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdh M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdf, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf7 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vav (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vav tt rest
def vaw (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vaw tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdn (vav tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vav], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vav
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vz]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vav tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, v3] using he
      | succ l =>
        rw [vy]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vav tt rest) / 64 =
            vav tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdn (vaw tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vaw], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vaw
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vz]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vaw tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, v3] using he
      | succ l =>
        rw [vy]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vaw tt rest) / 64 =
            vaw tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma veg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vn ws l ∧ vn ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vn, vb0], by simp [vn]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vaf hwf_w
    have hadd := vb7 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vn rest l ∧
      ve w.c l + vn rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vf : ℕ := 13864661152
lemma vgq : vd = 2 ^ NM - 1 := by decide +kernel
lemma vag (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vgq, Nat.testBit_two_pow_sub_one]
def viu : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdz : List (List Bool) := viu.map oneRow
def vbb : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbb.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbs (M k : ℕ) : Prop := ¬ vbn (bopM M) (uopM M) (vf &&& M) k (avM M)
def vd1 (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vav w.tt lanes) && Nat.beq w.b (vaw w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vav w lanes
  let b := vaw w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va6 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va6 xs acc else va6 xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := vaq M target (List.range NM)
  let raw := (vbb.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va6 raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := vaq M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vf M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (v4 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vf p.1) 0 && !Nat.beq (Nat.land vf p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vd1 M pairs lanes) &&
  vbb.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (vbb.map (fun x => Nat.land x M)).contains w.tt)
lemma vee {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vd1 M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vd1 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, v3, vae, vem] at h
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
theorem vai (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vds, getD_map_row]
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
theorem vie {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vai, vai, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfc h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfb (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vai, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfc h)]; exact hi)
  · rw [vfb (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vai, vfb (by omega)]; rfl
lemma vgr {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vag]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma viz {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vag]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vig (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vcp {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vai, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfc h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vv vd av (beh W i))
    (g : Gate) (hg : vig g) :
    ∃ z, (vv vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [vag]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [vag]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vcp hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vcp hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vcp hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vcp hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vcp hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vcp hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vai, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vcp hl hN _ _ ?_⟩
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
      · intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vcp hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, viz (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, viz (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vcp hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vai, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfd (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfd gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfd]
  | cons g gs ih => intro W; show vfd gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vig g)
    (ht0 : vf ≠ 0) (ht1 : vf ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vv vd av (beh W i)) → ∀ o, beh (vfd gs W) o = vf →
      vbn (bopM vd) (uopM vd) vf gs.length av := by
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
    · have hinv' : ∀ i, vv vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vie hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vv vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vie hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vv vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vie hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdz.length = NM := by decide +kernel
lemma vjw : ∀ w ∈ vdz, w.length = 12 := by decide +kernel
lemma vcd : vf ≠ 0 ∧ vf ≠ vd ∧ vf &&& vd = vf := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdz i
    Nat.beq x 0 || Nat.beq x vd || (vbb.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (viu.map (fun p => (13864661152 : ℕ).testBit (6 * p.1.val + p.2.val))) = vf := by decide +kernel
def vaz (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vaz i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vaz]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vaz, if_pos h] using h
    · simp only [vaz, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vaz, if_pos h] using h.symm
    · simp only [vaz, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vaz
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vk : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vaz i j (vk xs w)
def vcr : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcr xs)
theorem va2 (xs : List (Nat × Nat)) (w k : Nat) :
    (vk xs w).testBit k = w.testBit (vcr xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vk xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcr xs).surjective k
  simpa only [va2] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vk xs (a &&& b) = vk xs a &&& vk xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va2, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vk xs (a ||| b) = vk xs a ||| vk xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va2, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vk xs (a ^^^ b) = vk xs a ^^^ vk xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va2, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vk xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [va2]
theorem vca (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbn (bopM m) (uopM m) g k s →
    vbn (bopM (vk xs m)) (uopM (vk xs m))
      (vk xs g) k (s.image (vk xs)) := by
  let f := vk xs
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
def vm (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbn (bopM M) (uopM M) (vf &&& M) k (avMA M A)
def vb9 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vb9 xs (am / 2) else vb9 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vb9 vbb am
theorem subRefuteFrom_all {M k : ℕ} (h : vbs M k) : vm M vbb k := h
theorem subRefute_of_all {M k : ℕ} (h : vm M vbb k) : vbs M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem vb4 {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : vm M A' k) : vm M A k :=
  fun hb => h' (vbi hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : vm M A' k) : vm M A k :=
  vb4 (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ vb9 L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [vb9] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [vb9] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : vbs M k) : vm M (inpA am) k :=
  vb4 (fun a ha => maskList_sub vbb am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, vbs p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, vm p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def vbm (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbh (bopM M) (uopM M) (vf &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vbm M A K []) :
    vm M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdm hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : vbm M A' K req) (h2 : vbm M A K (w :: req)) : vbm M A K req := by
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
def vdr (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vap (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vaq M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va6 raw []).map (mkW pairs lanes)
def vdd (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vaq M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vf M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (v4 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vf p.1) 0 && !Nat.beq (Nat.land vf p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vd1 M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : vk xs M = M')
    (hT : vk xs (vf &&& M) = vf &&& M')
    (hA : (avMA M A).image (vk xs) = avMA M' A')
    (h : vm M' A' k) : vm M A k := by
  intro hb
  have hb' := vca xs M (vf &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def ved (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vaq M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vf M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (v4 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vf p.1) 0 && !Nat.beq (Nat.land vf p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vdd M target ngoal m60 guard binit K lanes inpw A =
      (ved M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vd1 M (vaq M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc5 : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va6 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va6]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va6, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va6, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vcc : ∀ (xs acc : List ℕ), acc.Nodup → (va6 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va6]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va6, if_pos hc]; exact ih acc h
    · rw [va6, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vcl (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vap M target lanes A).map W.tt =
      va6 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vf6 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vd1 M pairs lanes (mkW pairs lanes y) = true := by
  have e : vd1 M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vav y lanes) (vav y lanes) && Nat.beq (vaw y lanes) (vaw y lanes) &&
      Nat.beq (Nat.lor (vav y lanes) (vaw y lanes))
        (Nat.lor (vav y lanes) (vaw y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbp {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vap M target lanes A) :
    ∃ x ∈ A, w = mkW (vaq M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vap, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vc5 _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : ved M target ngoal m60 guard binit K lanes = true) :
    vdd M target ngoal m60 guard binit K lanes (vap M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcl]; exact vcc _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbp hw
    exact vf6 (by rw [v3, v3, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vap M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcl]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc5 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbp hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : vm M A K) :
    vbm M A K req := by
  intro zs S hle hS _ hpor
  exact h (vbi (vby (vb8 (vq hpor)) hle) hS)

def vgx : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgx n (Nat.div h 4096)
abbrev vi1 (h : ℕ) : List (ℕ × ℕ) := vgx 96 h

def vl3 (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (vk xs M) M' &&
  Nat.beq (vk xs (Nat.land vf M)) (Nat.land vf M') &&
  decide ((avMA M A).image (vk xs) = avMA M' A')
theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : vl3 xs M M' A A' = true) (hs : vm M' A' k) : vm M A k := by
  unfold vl3 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, v3, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : vm M A' k) : vm M A k := subRefuteFrom_mono h hs

theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbu target s.ws) = true)
    (h2 : (L.flatMap (vef cell m60 guard (k + 2))).all
      (fun (s : St) => !vdh cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdh cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : vbm M A K req) : vbm M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem vbv : ∀ (L : List ℕ) (am : ℕ), (vb9 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vb9]
    split_ifs
    · exact (vbv xs (am / 2)).cons₂ x
    · exact (vbv xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbb.map (· &&& vd)).Nodup := by decide +kernel
def vjv (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vf Ms) 0 &&
  !Nat.beq (Nat.land vf Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va4 {Ms Ks K m : ℕ} (h : vjv Ms Ks K (inpA m) = true) (hL : vm Ms (inpA m) Ks) :
    vbm vd (inpA m) K (inpA m) := by
  unfold vjv at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vf &&& Ms ≠ 0 := fun he => by simp [v3, he] at ht0b
  have ht1 : vf &&& Ms ≠ Ms := fun he => by simp [v3, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vq hpor
  have hinv : ∀ w ∈ S, vv Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := vam (M := vd) (M' := Ms)
    (target := vf &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vh Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbb.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbv vbb m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (v5 _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vby hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vdd M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vm p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdr M req l && va9 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbh (bopM M) (uopM M) (vf &&& M) 0 zs (l.map W.tt).toFinset) :
    vbm M A K req := by
  unfold vdd at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, vem,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaq M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vct M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vf &&& p.1 := by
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
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbh (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vq hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbq K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vj lanes.length (v4 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbl (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va8 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbt] at h1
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
              rw [Nat.testBit_land, vag] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vag] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaq, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va9 m60 guard binit K l = true := by
    unfold va9
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact var hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbe hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdr M req l = true := by
    simp only [vdr, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdr M req l && va9 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vaq vd vf (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (ved vd vf (Nat.xor vd vf) m60F 0 0 K [] &&
      (((vap vd vf [] vbb).sublists.filter (va9 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vbm vd (inpA m) K (inpA m)) : vm vd vbb K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbb) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va9 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vap vd vf [] vbb).sublists.filter (va9 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbp (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [v3, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [v3, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=vm m (inpA a) k
abbrev root (a:Nat):=vbm vd (inpA a) 14 (inpA a)
def vix : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vix,root a):vbs vd 14 :=
 subRefute_of_all (coverTop (masks:=vix) (by decide +kernel) ha)
theorem refute_core (main_refute:vbs vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vig g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (13864661152 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vv vd (avM vd) (beh vdz i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdz i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdz i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vjw (Nat.le_of_not_lt h))
  have hfin : beh (vfd C.gates vdz) C.output = vf := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdz; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vby (to_buildM C.gates hF vcd.1 vcd.2.1 12 vdz (avM vd) vjw hX_len hinv C.output hfin) hs
  rw [← vcd.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vbs vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (13864661152 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125428__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125428__k15_aux
namespace PEqualNP.Outside.V_meta_125428__k15_aux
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
    · exact go _ (by rw [v0,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v8,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbk sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vp (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vp (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vp]⟩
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
def Y (j:Nat):Nat:=13864661152+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vf) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgq,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=13864661152 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=13864661152+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vw (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbn (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vdy (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbh (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem vba {M K : ℕ} {A : List ℕ} (h : vdy Q M A K []) :
    vw Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdm hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va5 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vaq M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (v4 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vd1 M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va5 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdr M req l && va9 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdh M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vdy Q M A K req := by
  unfold va5 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, vem,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaq M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vct M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbh (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vq hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbq K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vj lanes.length (v4 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbl (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va8 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbt] at h1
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
              rw [Nat.testBit_land, vag] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vag] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaq, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va9 m60 guard binit K l = true := by
    unfold va9
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact var hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbe hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdr M req l = true := by
    simp only [vdr, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdr M req l && va9 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdh M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vck (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdr M [] l && p l) = L.filter p := by
  have h : (fun l => vdr M [] l && p l) = p := by
    funext l; simp [vdr]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va5 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va9 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdh M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K := by
  refine vba (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vck]; exact hRoots
def vbo (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vaq M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (v4 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va5 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbo Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vd1 M (vaq M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcb {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbo Q M target ngoal m60 guard binit K lanes = true) :
    va5 Q M target ngoal m60 guard binit K lanes (vap M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcl]; exact vcc _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbp hw
    exact vf6 (by rw [v3, v3, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vap M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcl]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc5 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbp hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbo Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : (((vap M target lanes A).sublists.filter (va9 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdh M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K :=
  prove_submatAV (vcb hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125428__k15_aux
namespace PEqualNP.Outside.V_meta_125428__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbn (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vk (vi1 code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=vca (vi1 code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vp (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vl0 (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vh m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vl0 d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vl0,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vv m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vam sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vby hb (by omega))
lemma vas (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vq tr) hok
 have et:vf &&& vd=vf:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125428__k15_aux
namespace PEqualNP.Outside.V_meta_125428__k15_aux
abbrev vec:=Nat × Nat × List Nat
def vj1 (M T:Nat) (b:vec):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vw T b.1 b.2.2 b.2.1
def vii (M T:Nat) (b:vec):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vaq m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbo T m t (m ^^^ t) q 0 0 k [] &&
 (((vap m t [] b.2.2).sublists.filter (va9 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vdh m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vec} (h:vii M T b=true):vj1 M T b:=by
 simp only [vii,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vec) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vh b.1)).length)) &&
 words.all (fun x=>vh b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vp (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma vl4 {M T} {b:vec} (h:vj1 M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vv b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (v5 _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vh b.1)).toFinset=xs.toFinset.filter (fun w=>vh b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vh b.1))
  change (xs.filter (vh b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vam hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vby hv (by omega))
inductive va0 where
| leaf : vec → va0
| branch : Nat → va0 → va0 → va0
def vao (M T:Nat):va0 → Bool
| .leaf b => vii M T b
| .branch _ l r => vao M T l && vao M T r
def vih (x:Nat):va0 → vec
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vih x l else vih x r
lemma viy {M T} (t:va0) (x:Nat) (h:vao M T t=true):vj1 M T (vih x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vao,Bool.and_eq_true] at h
  simp only [vih];split
  · exact il h.1
  · exact ir h.2
def vj0 (t:va0) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (vih x t) k ws
lemma safePick {M T} {t:va0} (key:Nat → List W → Nat) (h:vao M T t=true):
 Safe M T (vj0 t key):=by
 intro k ws zs nd tr hl
 unfold vj0
 rw [ven]
 split
 · rfl
 · exact vl4 (viy t _ h) k ws zs nd tr hl
def packedB (rep mask p q r s lb:Nat) (k:Nat) (ws:List W):Nat:=
 stT (Nat.shiftLeft rep 39) fun hi=>
 stT (Nat.shiftLeft rep 10) fun gate=>
 Nat.land gate (List.rec (motive:=fun _=>Nat)
   (Nat.add lb (Nat.mul rep (Nat.sub 1024 k)))
   (fun w _ prev =>
    stT (Nat.land mask (Nat.mul w.tt rep)) fun v=>
    stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
    stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun allowed=>
    Nat.sub (Nat.add prev (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor flat allowed))) 34)) ws)
def vjy : va0 → List vec
 | .leaf x => [x]
 | .branch _ a b => vjy a ++ vjy b
def vgs (f: vec → Nat) (l:List vec):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:va0):Nat → List W → Nat:=
 let a:=vjy t
 let col:=fun (i:Nat)=>vgs (fun b=>b.2.2.getD i 0) a
 stT (vgs (fun _=>1) a) fun rep=>
 stT (vgs Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (vgs (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vdt (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vbu target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbw target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc6 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vge cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbl avM_fn lanes k pz ws →
      vbh (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdt f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := van hnd hpor
    simp [vdt, vdf, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbx hnd (vq hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcy hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vq hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vge M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdt f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vq hpor) hle]
        dsimp only
        have hst := ve5 M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdt f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdf, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf7 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem vcx {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va5 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdr M req l && va9 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdt f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vdy Q M A K req := by
  unfold va5 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, vem,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vaq M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vct M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbn (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vee (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbh (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vq hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbq K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vj lanes.length (v4 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbl (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va8 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbt] at h1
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
              rw [Nat.testBit_land, vag] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vag] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vaq, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va9 m60 guard binit K l = true := by
    unfold va9
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact var hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbe hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdr M req l = true := by
    simp only [vdr, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdr M req l && va9 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdt f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va5 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va9 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdt f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K := by
  refine vba (vcx (req := []) safe hchk hL ?_)
  rw [vck]; exact hRoots
theorem vg {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbo Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : (((vap M target lanes A).sublists.filter (va9 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdt f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K :=
  prove_submatAVX safe (vcb hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125428__k15_aux
namespace PEqualNP.Outside.V_meta_125428__k15_aux
section
variable {Q:Nat}
theorem prove_rootFreeExactVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbo Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hOne : (!va9 m60 guard binit K (vap M target lanes A) ||
      !vdt f M target ngoal m60 guard K 0 (Nat.sub binit (sumC (vap M target lanes A))) (vap M target lanes A)) = true) :
    vdy Q M A K A := by
  apply vcx safe (vcb hchk) hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl_filt, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl_sub, hl_cond⟩ := List.mem_filter.mp hl_filt
  have hl_s : l.Sublist (vap M target lanes A) := List.mem_sublists.mp hl_sub
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true _ _ |>.mp hl_cond
  have hsub_len : (vap M target lanes A).length ≤ l.length := by
    have hnd : ((vap M target lanes A).map W.tt).Nodup := by
      rw [vcl]; exact vcc _ _ List.nodup_nil
    have hfs : ((vap M target lanes A).map W.tt).toFinset ⊆ (l.map W.tt).toFinset := by
      intro tt htt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htt)
      obtain ⟨x, hx, hxe, _, _⟩ := vbp hw
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
      subst hxe
      simpa [mkW, v3] using List.mem_toFinset.mpr hmem
    have hc := Finset.card_le_card hfs
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
    have h2 : (l.map W.tt).toFinset.card ≤ l.length := by
      simpa [List.length_map] using List.toFinset_card_le (l.map W.tt)
    omega
  have hleq : l = vap M target lanes A := hl_s.eq_of_length (Nat.le_antisymm hl_s.length_le hsub_len)
  subst hleq
  simpa [hok] using hOne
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
 k≤((ws.map W.tt).filter (vh m)).length ∧
 (ws.map W.tt).all (fun x=>vh m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve4 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [ven,v3] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vh m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vb3,vh]
   rw [hh,allowedBeq] at h
   cases hf:vh m w.tt with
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
def vgu (t:va0) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vih x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma v2 {M T} {t:va0} (key:Nat → List W → Nat) (h:vao M T t=true):
 Safe M T (vgu t key):=by
 intro k ws zs nd tr hl
 unfold vgu
 rw [ven]
 cases Nat.beq (key k ws) 0
 · let b:=vih (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=vl4 (viy t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def vi0 (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vi0 (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vif (t:va0):Nat → List W → Nat:=
 let a:=vjy t
 let col:=fun (i:Nat)=>vgs (fun b=>b.2.2.getD i 0) a
 stT (vgs (fun _=>1) a) fun rep=>
 stT (vgs Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vgs (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
end PEqualNP.Outside.V_meta_125428__k15_aux

namespace PEqualNP.Outside.V_meta_125428__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA2 : List Nat := [15,240,3840,4369,8738,17476]
abbrev vgA3 : List Nat := [15,240,3840,4369,9284,18568]
abbrev vgA4 : List Nat := [4103,8640,19968,585,1170,2340]
abbrev vgA5 : List Nat := [4336,12032,273,546,1092,2184]
abbrev vgA6 : List Nat := [1027,2096,4288,8960,341,682]
abbrev vgA7 : List Nat := [15,240,3840,61440,69905,148548,297096]
abbrev vgA8 : List Nat := [65776,134912,323584,4369,8738,17476,34952]
abbrev vgA9 : List Nat := [32775,65984,134656,290816,4681,9362,18724]
abbrev vgNa : Nat := 1048575
abbrev vgNb : Nat := 34359738367
abbrev vgNc : Nat := 13631488
abbrev vgNd : Nat := 872415232
abbrev vgNe : Nat := 55834574848
abbrev vgNf : Nat := 4363141120
abbrev vb5 : Nat := 4363124736
abbrev vb6 : Nat := 14155776
abbrev vcf : Nat := 13893632
abbrev vcg : Nat := 34905128960
abbrev vch : Nat := 1090785280
abbrev vci : Nat := 2181570560
abbrev vcu : Nat := 8521760
abbrev vcv : Nat := 57982058496
abbrev vcw : Nat := 13107200
abbrev vc2 : Nat := 545392672
abbrev vc3 : Nat := 11272192
abbrev vc7 : Nat := 18446744073709551615
abbrev vc8 : Nat := 17043456
abbrev vc9 : Nat := 545390592
abbrev vda : Nat := 889192448
abbrev vdb : Nat := 34086912
abbrev vdi : Nat := 2883584
abbrev vdj : Nat := 23622320128
abbrev vdk : Nat := 34905131040
abbrev vdu : Nat := 68719476735
abbrev vdv : Nat := 68173824
abbrev vdw : Nat := 17039360
abbrev vdx : Nat := 4294967295
abbrev vd6 : Nat := 545390624
abbrev vd7 : Nat := 1152921504606846975
abbrev vd8 : Nat := 34904997888
abbrev vd9 : Nat := 68157440
abbrev vei : Nat := 9223372036854775807
abbrev vej : Nat := 11814044352
abbrev veo : Nat := 637534208
abbrev vep : Nat := 771751936
abbrev veq : Nat := 56908316672
abbrev ver : Nat := 68173828
abbrev ves : Nat := 4363124740
abbrev vet : Nat := 1090781184
abbrev veu : Nat := 1090781248
abbrev vev : Nat := 16515072
abbrev vew : Nat := 1056964608
abbrev vex : Nat := 67645734912
abbrev vey : Nat := 1090785345
abbrev vez : Nat := 2181570690
abbrev ve0 : Nat := 4363141380
abbrev ve1 : Nat := 8726282760
abbrev ve2 : Nat := 17452565520
abbrev ve3 : Nat := 68719476799
abbrev vff : Nat := 18014398509481983
abbrev vfg : Nat := 72057594037927935
abbrev vfh : Nat := 57811619840
abbrev vfi : Nat := 5104816128
abbrev vfj : Nat := 721420288
abbrev vfn : Nat := 2147483778
abbrev vfo : Nat := 4362092544
abbrev vfp : Nat := 11811160064
abbrev vfq : Nat := 36028797018963967
abbrev vfr : Nat := 56720621568
abbrev vfs : Nat := 385875968
abbrev vft : Nat := 53687091200
abbrev vfu : Nat := 1090519041
abbrev vfv : Nat := 788529152
abbrev vfw : Nat := 369098752
abbrev vfx : Nat := 2148016258
abbrev vfy : Nat := 545392640
abbrev vfz : Nat := 1090781185
abbrev vf0 : Nat := 2181562370
abbrev vf1 : Nat := 69810262081
abbrev vf2 : Nat := 1134416758816
abbrev vf3 : Nat := 137438957504
abbrev vf4 : Nat := 1167157362688
abbrev vgg : Nat := 4362076164
abbrev vgh : Nat := 1074004032
abbrev vgi : Nat := 809582624
abbrev vgj : Nat := 545259520
abbrev vgk : Nat := 707047424
abbrev vgl : Nat := 2181038082
abbrev vgm : Nat := 34896609312
abbrev vgn : Nat := 4296015872
abbrev vgo : Nat := 59993190400
abbrev vhh : Nat := 34896740384
abbrev vhi : Nat := 8726249984
abbrev vhj : Nat := 17452499968
abbrev vhk : Nat := 4362092548
abbrev vhl : Nat := 46182173419
abbrev vhm : Nat := 46170898432
abbrev vhn : Nat := 1074004033
abbrev vho : Nat := 2148008066
abbrev vhp : Nat := 34905128992
abbrev vhq : Nat := 57811402752
abbrev vhr : Nat := 22548578304
abbrev vhs : Nat := 24696061952
abbrev vht : Nat := 2181562368
abbrev vhu : Nat := 21474836480
abbrev vhv : Nat := 17452498944
abbrev vhw : Nat := 5138378752
abbrev vhx : Nat := 34368260128
abbrev vhy : Nat := 57996438966
abbrev vhz : Nat := 4299251872
abbrev vh0 : Nat := 34359871520
abbrev vh1 : Nat := 139620524162
abbrev vh2 : Nat := 567208379408
abbrev vh3 : Nat := 274878164992
abbrev vh4 : Nat := 550812778496
abbrev vij : Nat := 8592294048
abbrev vik : Nat := 56707203124
abbrev vil : Nat := 56720834612
abbrev vim : Nat := 5104549920
abbrev vin : Nat := 56720834560
abbrev vio : Nat := 22906490880
abbrev vip : Nat := 25088061440
abbrev viq : Nat := 23997186048
abbrev vir : Nat := 58902405120
abbrev vis : Nat := 5138112512
abbrev vit : Nat := 2148008064
abbrev vje : Nat := 13555990560
abbrev vjf : Nat := 34896740352
abbrev vjg : Nat := 56707203072
abbrev vjh : Nat := 2233928386592
abbrev vji : Nat := 17452498960
abbrev vjj : Nat := 22906404864
abbrev vjk : Nat := 23628087296
abbrev vjl : Nat := 53700406450
abbrev vjm : Nat := 34904997920
abbrev vjn : Nat := 34368129056
abbrev vjo : Nat := 279241048324
abbrev vjp : Nat := 283604189704
abbrev vjq : Nat := 549772328960
abbrev vjr : Nat := 274894422016
abbrev vj2 : Nat := 142971416741920
abbrev vko : Nat := 1125899906842623
abbrev vgFullK : Nat := 14
abbrev veh := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : veh) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vh b.1 w = true)).card)

def vc1 (d K : Nat) (A : List Nat) (L : List veh) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vab {d : Nat} {A : List Nat} {L : List veh}
    (checked : vc1 d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vc1,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vl0
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vfe {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vgFreeRoots (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vaq M T (List.range NM)).length-1
  let guard := vi L.length
  let init := v4 K L
  (((vap M T L A).sublists.filter (va9 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vgFreeTail (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vef M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vdh M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem expandV (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbu target s.ws) = true)
    (h2 : (L.flatMap (vef cell m60 guard (k + 2))).all
      (fun (s : St) => !vdt f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdt f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vge cell target m60 guard (k + 2) (vdt f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vge cell target m60 guard (k+2) (vdt f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [ve5]
  have hng : vbu target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vef cell m60 guard (k + 2) s).any (fun c => vdt f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vef cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vgb (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdt f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve7 (f : vec → Nat) (entries : List vec) : Nat :=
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
      (vi0 (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vgf (tree : va0) : Nat → List W → Nat :=
  let a := vjy tree
  let col := fun i => ve7 (fun b => b.2.2.getD i 0) a
  stT (ve7 (fun _ => 1) a) fun rep =>
  stT (ve7 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve7 (fun e => e.2.1) a) (vgPacked31 rep mask p q r s t)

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

def vr (top rep mask p q r s t lb kj : Nat) (ws : List W) : Nat :=
  stT (Nat.shiftLeft rep top) fun hi =>
    vgEarlyLoop top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 kj)))

abbrev vo := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vx {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vo) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vhf (pitch i : Nat) (d : vo) : vec :=
  vx (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vcj (pitch : Nat) (d : vo) : Nat → Nat → Nat → va0
  | 0, l, _ => .leaf (vhf pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vhf pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vcj pitch d k l mid) (vcj pitch d k mid r)

abbrev vu (pitch count height : Nat) (d : vo) :=
  vcj pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbi trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vl {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 41439725990 4865392800 [38,2432,veo,2181038210,4362076420] 8 := va (Q:=4865392800) (M:=41439725990) (A:=[38,2432,veo,2181038210,4362076420]) (K:=8) (target:=4865392800) (ngoal:=36574333190) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU1 : V 40802191782 4294967456 [38,2432,vfn,4294967556] 7 := va (Q:=4294967456) (M:=40802191782) (A:=[38,2432,vfn,4294967556]) (K:=7) (target:=4294967456) (ngoal:=36507224326) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU2 : V 47982837804 vje [44,738197504,vgg,8724152328] 7 := va (Q:=vje) (M:=47982837804) (A:=[44,738197504,vgg,8724152328]) (K:=7) (target:=vje) (ngoal:=34426847244) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU3 : V 45097159338 8589934752 [42,2688,vfn,8589935112] 7 := vb 2216732706 vgU1 rfl
set_option maxRecDepth 10000 in
lemma vgU4 : V 47982840620 vje [44,2816,738197504,4362076420,8724152840] 8 := va (Q:=vje) (M:=47982840620) (A:=[44,2816,738197504,4362076420,8724152840]) (K:=8) (target:=vje) (ngoal:=34426850060) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(47982837804,8)]) (by decide +kernel) (bc (vl rfl vgU2) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU5 : V 50163878830 13589545120 [46,2944,vep,2181038210,4362076420,8724152840] 10 := va (Q:=13589545120) (M:=50163878830) (A:=[46,2944,vep,2181038210,4362076420,8724152840]) (K:=10) (target:=13589545120) (ngoal:=36574333710) (m60:=vei) (guard:=vc2) (binit:=562702497) (lanes:=[(41439725990,9),(40802191782,8),(47982837804,8),(45097159338,8),(47982840620,9)]) (by decide +kernel) (bc (vl rfl vgU0) (bc (vl rfl vgU1) (bc (vl rfl vgU2) (bc (vl rfl vgU3) (bc (vl rfl vgU4) vc))))) (by decide +kernel)
lemma vgU6 : V 755159085 671141920 [45,184320,16781313,67125252,134250504] 7 := va (Q:=671141920) (M:=755159085) (A:=[45,184320,16781313,67125252,134250504]) (K:=7) (target:=671141920) (ngoal:=84017165) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU7 : V 57797726208 5100359680 [217088,veq,1090523136,vfo,vjf] 8 := va (Q:=5100359680) (M:=57797726208) (A:=[217088,veq,1090523136,vfo,vjf]) (K:=8) (target:=5100359680) (ngoal:=52697366528) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU9 : V vej 8592294016 [vdi,vfp,vgh,8592032256] 7 := va (Q:=8592294016) (M:=vej) (A:=[vdi,vfp,vgh,8592032256]) (K:=7) (target:=8592294016) (ngoal:=3221750336) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlv : V 53435633713 805376032 [49,822083584,52613349376,1090523137,vhh] 7 := va (Q:=805376032) (M:=53435633713) (A:=[49,822083584,52613349376,1090523137,vhh]) (K:=7) (target:=805376032) (ngoal:=52630257681) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj5 : V vjg 5100355584 [212992,vgNe,vfo,vjf] 6 := va (Q:=5100355584) (M:=vjg) (A:=[212992,vgNe,vfo,vjf]) (K:=6) (target:=5100355584) (ngoal:=51606847488) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vl7 : V 27924104832 8596226176 [6815744,8592032256,17184064512,27917287424] 7 := vb 6631815075 vgU9 rfl
set_option maxRecDepth 10000 in
lemma vgU17 : V 28360312448 9032433792 [6815744,436207616,27917287424,vhi,vhj] 8 := va (Q:=9032433792) (M:=28360312448) (A:=[6815744,436207616,27917287424,vhi,vhj]) (K:=8) (target:=9032433792) (ngoal:=19327878656) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(27924104832,8)]) (by decide +kernel) (bc (vl rfl vl7) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU19 : V 49073541165 13556043808 [45,184320,48318382080,1090523137,vhk,8724185096] 10 := va (Q:=13556043808) (M:=49073541165) (A:=[45,184320,48318382080,1090523137,vhk,8724185096]) (K:=10) (target:=13556043808) (ngoal:=35517497357) (m60:=vc7) (guard:=vjh) (binit:=2305919952994) (lanes:=[(755159085,8),(44711448617,9),(40349356032,8),(49073356845,8),(738377772,7),(47982837804,7),(49073541120,9)]) (by decide +kernel) (bc (vl rfl vgU6) (bc (vb 0x240d215e32139041c0db623706322601 vgU7 rfl) (bc (vb 0x1991de25b3133964547e4822 vgU9 rfl) (bc (vb 0x1f0810d911b14d1614224430e36dd751464 vlv rfl) (bc (vb 0xa40d215e3a13cf41c0db0e3706 vj5 rfl) (bc (vb 0xa40d215e3a241c6a3706683 vj5 rfl) (bc (vb 0x1de2522a43223963dc4db5a162065070d7a3 vgU17 rfl) vc))))))) (by decide +kernel)
lemma vgU21 : V 10383399 290848 [39,10223616,266241,532482,1064964] 7 := va (Q:=290848) (M:=10383399) (A:=[39,10223616,266241,532482,1064964]) (K:=7) (target:=290848) (ngoal:=10092551) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU22 : V 630607909 537153568 [37,9699328,620756992,17043457,ver] 7 := va (Q:=537153568) (M:=630607909) (A:=[37,9699328,620756992,17043457,ver]) (K:=7) (target:=537153568) (ngoal:=93454341) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vl8 : V 886259764 vgi [212992,vgNc,vgNd,ver,vd6] 8 := va (Q:=vgi) (M:=886259764) (A:=[212992,vgNc,vgNd,ver,vd6]) (K:=8) (target:=vgi) (ngoal:=76677140) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU27 : V 664694823 570716192 [39,10223616,654311424,17043457,34086914,ver] 10 := va (Q:=570716192) (M:=664694823) (A:=[39,10223616,654311424,17043457,34086914,ver]) (K:=10) (target:=570716192) (ngoal:=93978631) (m60:=vei) (guard:=vc2) (binit:=579475618) (lanes:=[(10383399,8),(630607909,8),(664694784,9),(587345955,8),(637689894,8)]) (by decide +kernel) (bc (vl rfl vgU21) (bc (vl rfl vgU22) (bc (vb 0x9411915a31135d39744548f09b5c315e vl8 rfl) (bc (vb 0x304432136246461b65c vgU2 rfl) (bc (vb 19199825073817180 vgU2 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vl9 : V 9177315 262304 [35,262209,524418,9175040] 7 := vb 0x20031a01e12142e44885cc vgU1 rfl
set_option maxRecDepth 10000 in
lemma vma : V vhl vij [43,vc3,vhm,vhn,vho,8592032264] 10 := va (Q:=vij) (M:=vhl) (A:=[43,vc3,vhm,vhn,vho,8592032264]) (K:=10) (target:=vij) (ngoal:=37589879371) (m60:=vfq) (guard:=133152) (binit:=141474) (lanes:=[(9177315,8),(11012778,8),(45097159338,8)]) (by decide +kernel) (bc (vl rfl vl9) (bc (vb 0x430441e12142602e45485cc vgU1 rfl) (bc (vb 0x430441e120a2202e41e2 vgU1 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmb : V 9850917 282656 [151552,266241,1064964,9699328] 7 := vb 0xa0871483163934543a251f5e0 vgU9 rfl
set_option maxRecDepth 10000 in
lemma vgU34 : V 16110060480 12887261312 [3932160,16106127360,vgh,4296016128,8592032256] 8 := va (Q:=12887261312) (M:=16110060480) (A:=[3932160,16106127360,vgh,4296016128,8592032256]) (K:=8) (target:=12887261312) (ngoal:=3222799168) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(vej,8)]) (by decide +kernel) (bc (vl rfl vgU9) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmc : V 11980845 2412576 [184320,11796480,266241,1064964,2129928] 8 := va (Q:=2412576) (M:=11980845) (A:=[184320,11796480,266241,1064964,2129928]) (K:=8) (target:=2412576) (ngoal:=9568269) (m60:=vdu) (guard:=32) (binit:=32) (lanes:=[(9850917,8)]) (by decide +kernel) (bc (vl rfl vmb) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU39 : V 48330362925 12887314464 [184320,11796480,48318382080,1074008065,4296032260,8592064520] 10 := va (Q:=12887314464) (M:=48330362925) (A:=[184320,11796480,48318382080,1074008065,4296032260,8592064520]) (K:=10) (target:=12887314464) (ngoal:=35443048461) (m60:=vc7) (guard:=vc2) (binit:=562436258) (lanes:=[(9850917,8),(11714604,8),(48330178605,9),(44034330665,9),(48318566445,9)]) (by decide +kernel) (bc (vl rfl vmb) (bc (vb 0x870ca1483933d645451f3e25e0 vgU9 rfl) (bc (vb 8109026490899597284 vgU34 rfl) (bc (vb 0x180a40d23133a23cd0c13d651f vmc rfl) (bc (vb 3679240875165492708 vmc rfl) vc))))) (by decide +kernel)
lemma vkp : V 32767 1436 [7,56,448,3584,4681,9362] 8 := va (Q:=1436) (M:=32767) (A:=[7,56,448,3584,4681,9362]) (K:=8) (target:=1436) (ngoal:=31331) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU42 : V 32767 1948 [7,56,448,3584,4681,9362] 8 := va (Q:=1948) (M:=32767) (A:=[7,56,448,3584,4681,9362]) (K:=8) (target:=1948) (ngoal:=30819) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU44 : V 65535 3192 vgA2 8 := va (Q:=3192) (M:=65535) (A:=vgA2) (K:=8) (target:=3192) (ngoal:=62343) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlw : V 65535 1736 vgA2 8 := va (Q:=1736) (M:=65535) (A:=vgA2) (K:=8) (target:=1736) (ngoal:=63799) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU48 : V vgNa 27768 [15,240,3840,61440,69905,139810,279620] 10 := va (Q:=27768) (M:=vgNa) (A:=[15,240,3840,61440,69905,139810,279620]) (K:=10) (target:=27768) (ngoal:=1020807) (m60:=0xffffffffffffffffffffffff) (guard:=vcu) (binit:=8788065) (lanes:=[(908765,9),(978670,9),(987135,9),(1048335,9)]) (by decide +kernel) (bc (vb 0x520820c31041711851c620725b2882c930a36138b3cc40d3ed48e4cf61e41f6e26244104ae6eb6d1 vkp rfl) (bc (vb 0x120410820c312d1441851c62192472882c931f34a38b3cc42b38d48e4cf3de6a16e23e44d06ae6f14db49c4d3 vgU42 rfl) (bc (vb 0x31f3613a23e440d44e48f4d042b46d4ae4f1 vgU44 rfl) (bc (vb 0x12b16e1b11d22052462872c830934a38b3cc40d3ce48f4d061f6a16e27646ad6db75c4d3 vlw rfl) vc)))) (by decide +kernel)
lemma vjs : V 2047 1676 [7,56,448,585,1170] 8 := va (Q:=1676) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1676) (ngoal:=371) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfl : V 511 371 [7,56,73,146] 7 := va (Q:=371) (M:=511) (A:=[7,56,73,146]) (K:=7) (target:=371) (ngoal:=140) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU63 : V vik 5100355616 [212992,vgNd,vgNe,vhk,vhh] 8 := va (Q:=5100355616) (M:=vik) (A:=[212992,vgNd,vgNe,vhk,vhh]) (K:=8) (target:=5100355616) (ngoal:=51606847508) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmd : V 56720621620 5104468000 [52,vgNd,vgNe,ves,vji] 8 := va (Q:=5104468000) (M:=56720621620) (A:=[52,vgNd,vgNe,ves,vji]) (K:=8) (target:=5104468000) (ngoal:=51616153620) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(55848206388,8)]) (by decide +kernel) (bc (vb 0x450821d72232d85201e12e4 vgU1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlx : V vil vim [212992,vgNc,vgNd,vgNe,4363141124,vhp] 10 := va (Q:=vim) (M:=vil) (A:=[212992,vgNc,vgNd,vgNe,4363141124,vhp]) (K:=10) (target:=vim) (ngoal:=51616284692) (m60:=vfg) (guard:=vcu) (binit:=8788065) (lanes:=[(886259764,9),(vik,9),(55848419380,9),(56720621620,9)]) (by decide +kernel) (bc (vl rfl vl8) (bc (vl rfl vgU63) (bc (vb 0x550a01241611d72052e339a41e45b1c65c3 vgU0 rfl) (bc (vb 41959018745424036 vmd rfl) vc)))) (by decide +kernel)
lemma vly : V 903303168 809848832 [217088,vcf,vc8,vdv,vc9] 8 := va (Q:=809848832) (M:=903303168) (A:=[217088,vcf,vc8,vdv,vc9]) (K:=8) (target:=809848832) (ngoal:=93454336) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkq : V vin 5104549888 [212992,vgNc,vgNe,vgNf,vcg] 7 := va (Q:=5104549888) (M:=vin) (A:=[212992,vgNc,vgNe,vgNf,vcg]) (K:=7) (target:=5104549888) (ngoal:=51616284672) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkn : V vhq 5104730112 [vcf,veq,vet,vb5,vd8] 7 := va (Q:=5104730112) (M:=vhq) (A:=[vcf,veq,vet,vb5,vd8]) (K:=7) (target:=5104730112) (ngoal:=52706672640) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU73 : V vio 4567945216 [86016,5505024,vhr,vch,vgNf] 6 := va (Q:=4567945216) (M:=vio) (A:=[86016,5505024,vhr,vch,vgNf]) (K:=6) (target:=4567945216) (ngoal:=18338545664) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkr : V 903086080 809762816 [vcf,vdw,vd9,vgj] 5 := va (Q:=809762816) (M:=903086080) (A:=[vcf,vdw,vd9,vgj]) (K:=5) (target:=809762816) (ngoal:=93323264) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlz : V 886259712 809582592 [212992,vgNc,vdv,vc9] 5 := va (Q:=809582592) (M:=886259712) (A:=[212992,vgNc,vdv,vc9]) (K:=5) (target:=809582592) (ngoal:=76677120) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU76 : V 22900985856 4563488768 [86016,vhr,1090523136,vfo] 5 := va (Q:=4563488768) (M:=22900985856) (A:=[86016,vhr,1090523136,vfo]) (K:=5) (target:=4563488768) (ngoal:=18337497088) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vks : V vjj 4567859200 [5505024,vhr,vet,vb5] 5 := va (Q:=4567859200) (M:=vjj) (A:=[5505024,vhr,vet,vb5]) (K:=5) (target:=4567859200) (ngoal:=18338545664) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkt : V 53435633664 805376000 [200704,52613349376,1090523136,vjf] 5 := va (Q:=805376000) (M:=53435633664) (A:=[200704,52613349376,1090523136,vjf]) (K:=5) (target:=805376000) (ngoal:=52630257664) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU79 : V vfr 5104467968 [vgNc,vgNe,vb5,vd8] 5 := va (Q:=5104467968) (M:=vfr) (A:=[vgNc,vgNe,vb5,vd8]) (K:=5) (target:=5104467968) (ngoal:=51616153600) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vi2 : vo := (0x20000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x4a04a00055554000069a69a00000d75d4000001a68000031c4000069a69a00000d7500001a69a0000055554000000069a0001554000000aaaa80000d34d000006baea00001450000000a28000000031c400002aa80000000900900010c3080000924000000638e2000034d3400001a68000000031c40000010c200000086100001248000000514000000,0x4000004104000000041000000020800000000680000010400000820820000004100000069a0000000054000000001a0000050000000000a800001041000000006a00001040000000028000000000c4000002080000000000900000010800008200000000006200000003400001040000000000c400000004200000002100000208000000104000000,0x204a00010410000008208200000041d400000026800002080000008269a00000104000002082000000145000000000820000410000000208200000104d0000001a6800001400000000208000000001040000082000000001001000104100000090000000041040000020820000012480000000208000000104000000004100001200000000500000000,0x800800045100000008269a00000104100000010400000310000004104100000013500000209a00000104100000000410000000000000028a28000082080000008208000000000000000000000000208000002a00000000000000001080000000000000000430c200002492400001a000000000218400000000000000000000000000000000000000000,0x804a00054000000068001a00000135d400000000000000000000068001a00000820000010410000000000000000000000000000000000a80000000d000000004104000000000000000000000000000000000000000000000000000000000000000000000062000000034000000000000000000000000000000000000000000000000000000000000000,0,0xa0000000050000000028000000014000000006000000004000000003000000001400000000a000000004000000001800000000c00000000c000000005000000003000000000c000000006000000004000000002000000000c000000008000000003000000003000000001800000000a000000005000000001800000000c000000006000000003)
def vgKey81 : Nat → List W → Nat := vx (vr 36) vi2
def vgTree81 : va0 := vu 37 30 5 vi2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK81 : vao vfh vfi vgTree81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vme : V vfh vfi [217088,vcf,veq,vch,vgNf,vcg] 10 := vg (Q:=vfi) (M:=vfh) (A:=[217088,vcf,veq,vch,vgNf,vcg]) (K:=10) (target:=vfi) (ngoal:=52706803712) (m60:=vc7) (guard:=0x820820820820820820) (binit:=0x9249249249238a2861) (lanes:=[(903303168,9),(57797726208,9),(vin,8),(vhq,8),(vio,7),(903086080,6),(886259712,6),(22900985856,6),(vjj,6),(53435633664,6),(vfr,6),(53448278016,6)]) (v2 vgKey81 vgTreeOK81) (by decide +kernel) (bc (vl rfl vly) (bc (vl rfl vgU7) (bc (vl rfl vkq) (bc (vl rfl vkn) (bc (vl rfl vgU73) (bc (vl rfl vkr) (bc (vl rfl vlz) (bc (vl rfl vgU76) (bc (vl rfl vks) (bc (vl rfl vkt) (bc (vl rfl vgU79) (bc (vb 13207958616 vkt rfl) vc)))))))))))) (by decide +kernel)
lemma vgU82 : V vip 4601507840 [94208,vfs,vhs,vch,vci,vgNf] 8 := va (Q:=4601507840) (M:=vip) (A:=[94208,vfs,vhs,vch,vci,vgNf]) (K:=8) (target:=4601507840) (ngoal:=20486553600) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU83 : V vfh vfi [217088,vda,veq,vch,vgNf,vcg] 8 := va (Q:=vfi) (M:=vfh) (A:=[217088,vda,veq,vch,vgNf,vcg]) (K:=8) (target:=vfi) (ngoal:=52706803712) (m60:=vc7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU84 : V 20724920320 306524160 [77824,318767104,20401094656,vch,vci] 6 := va (Q:=306524160) (M:=20724920320) (A:=[77824,318767104,20401094656,vch,vci]) (K:=6) (target:=306524160) (ngoal:=20418396160) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU85 : V 55629840384 843317248 [855638016,54760833024,vet,vht,vd8] 6 := va (Q:=843317248) (M:=55629840384) (A:=[855638016,54760833024,vet,vht,vd8]) (K:=6) (target:=843317248) (ngoal:=54786523136) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU86 : V 54539264000 843128832 [204800,838860800,vft,vci,vcg] 5 := va (Q:=843128832) (M:=54539264000) (A:=[204800,838860800,vft,vci,vcg]) (K:=5) (target:=843128832) (ngoal:=53696135168) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vmf : V 732868608 vgk [176128,vfj,vc8,vdb,vc9] 7 := va (Q:=vgk) (M:=732868608) (A:=[176128,vfj,vc8,vdb,vc9]) (K:=7) (target:=vgk) (ngoal:=25821184) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmg : V 869216256 843395072 [208896,vc8,vdb,vc9,855638016] 7 := vb 16396941021 vmf rfl
lemma vjt : V 46892318763 9294577696 [43,vfj,vfu,vgl,vgm] 7 := va (Q:=9294577696) (M:=46892318763) (A:=[43,vfj,vfu,vgl,vgm]) (K:=7) (target:=9294577696) (ngoal:=37597741067) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmh : V 57996435456 4299251712 [221184,2148016128,4296032256,34368258048,vcv] 7 := vb 0x150540e316135a39e41c4590600245a25df vjt rfl
lemma vmi : V 51254394880 13589544960 [vfv,1090519040,2181038080,4362076160,34896609280] 6 := va (Q:=13589544960) (M:=51254394880) (A:=[vfv,1090519040,2181038080,4362076160,34896609280]) (K:=6) (target:=13589544960) (ngoal:=37664849920) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vmj : V 255651840 170192896 [61440,251658240,vc8,vdb,vdv] 6 := va (Q:=170192896) (M:=255651840) (A:=[61440,251658240,vc8,vdb,vdv]) (K:=6) (target:=170192896) (ngoal:=85458944) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU97 : V 23991510400 4597047424 [1408,vfw,vdj,2181046400,4362092800] 6 := va (Q:=4597047424) (M:=23991510400) (A:=[1408,vfw,vdj,2181046400,4362092800]) (K:=6) (target:=4597047424) (ngoal:=19394462976) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vmk : V 23997276160 4601241600 [90112,5767168,vdj,vci,vgNf] 6 := va (Q:=4601241600) (M:=23997276160) (A:=[90112,5767168,vdj,vci,vgNf]) (K:=6) (target:=4601241600) (ngoal:=19396034560) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vku : V 889409536 805392384 [217088,16781312,67125248,537001984] 5 := va (Q:=805392384) (M:=889409536) (A:=[217088,16781312,67125248,537001984]) (K:=5) (target:=805392384) (ngoal:=84017152) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU105 : V 46170898475 8589934624 [43,1073741825,2147483650,34359738400] 5 := va (Q:=8589934624) (M:=46170898475) (A:=[43,1073741825,2147483650,34359738400]) (K:=5) (target:=8589934624) (ngoal:=37580963851) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU107 : V 187478016 170176512 [45056,184549376,vc8,vdb] 5 := va (Q:=170176512) (M:=187478016) (A:=[45056,184549376,vc8,vdb]) (K:=5) (target:=170176512) (ngoal:=17301504) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU111 : V 44711280681 9261023264 [41,687865856,vfu,vgm] 5 := va (Q:=9261023264) (M:=44711280681) (A:=[41,687865856,vfu,vgm]) (K:=5) (target:=9261023264) (ngoal:=35450257417) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkv : V 822284288 805376000 [200704,16781312,537001984] 4 := va (Q:=805376000) (M:=822284288) (A:=[200704,16781312,537001984]) (K:=4) (target:=805376000) (ngoal:=16908288) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU117 : V 21810462720 4563484672 [81920,vhu,vfo] 4 := va (Q:=4563484672) (M:=21810462720) (A:=[81920,vhu,vfo]) (K:=4) (target:=4563484672) (ngoal:=17246978048) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU119 : V 22900899840 4563402752 [vhr,1090519040,4362076160] 4 := va (Q:=4563402752) (M:=22900899840) (A:=[vhr,1090519040,4362076160]) (K:=4) (target:=4563402752) (ngoal:=18337497088) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU121 : V 55630049280 843395072 [208896,855638016,54760833024,vch,vci,vcg] 8 := va (Q:=843395072) (M:=55630049280) (A:=[208896,855638016,54760833024,vch,vci,vcg]) (K:=8) (target:=843395072) (ngoal:=54786654208) (m60:=vc7) (guard:=32) (binit:=32) (lanes:=[(869216256,8)]) (by decide +kernel) (bc (vl rfl vmg) vc) (by decide +kernel)
lemma vj4 : V 62174527488 9536012288 [14942208,956301312,vet,vhv,vd8] 7 := va (Q:=9536012288) (M:=62174527488) (A:=[14942208,956301312,vet,vhv,vd8]) (K:=7) (target:=9536012288) (ngoal:=52638515200) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh5 : va0 := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (21480079360,3,[vgn,vhu])) (.branch 80 (.leaf (vjk,4,[2148007936,vgn,vdj])) (.leaf (viq,5,[vfw,vht,vb5,vdj])))) (.branch 200 (.branch 160 (.leaf (55848206336,4,[vgn,34368126976,vgNe])) (.leaf (vfr,5,[vgNd,vb5,vd8,vgNe]))) (.branch 240 (.leaf (21480161280,4,[81920,4296032256,vhu])) (.leaf (vjk,3,[vgn,23622844416]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (57996214272,5,[2148007936,vgn,34368126976,vcv])) (.leaf (viq,4,[vfw,vb5,23656398848]))) (.branch 400 (.leaf (58902183936,6,[905969664,vht,vb5,vd8,vcv])) (.leaf (374865920,3,[34078720,vd9,vfw])))) (.branch 520 (.branch 480 (.leaf (55848206336,3,[vgn,55842963456])) (.leaf (21480079360,3,[5242880,vgn]))) (.branch 560 (.leaf (886046720,3,[vd9,vgj,873463808])) (.leaf (374865920,3,[34078720,vd9,370147328])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (21480079360,3,[17184063488,vhu])) (.branch 680 (.leaf (viq,6,[vfw,vb5,6544687104,vdj])) (.leaf (13312000,3,[204800,532480,8519680])))) (.branch 800 (.branch 760 (.leaf (13844480,3,[212992,1064960,8519680])) (.leaf (21480161280,4,[81920,5324800,4296032256]))) (.branch 840 (.leaf (vjk,4,[2148007936,19332071424,vdj])) (.leaf (viq,5,[vfw,vht,19634061312,vdj]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (374956032,4,[90112,vdb,vdv,370163712])) (.leaf (872628224,4,[212992,67125248,537001984]))) (.branch 1000 (.leaf (vfr,5,[vgNd,vb5,vd8,vgNe,55902732288])) (.leaf (vfr,6,[vgNd,vb5,39268122624,vgNe])))) (.branch 1120 (.branch 1080 (.leaf (58902183936,5,[905969664,vb5,vd8,58016137216,58084294656])) (.leaf (886259712,5,[212992,vdv,613564416,vgNd]))) (.branch 1160 (.leaf (viq,5,[vfw,vht,vb5,vdj,23690477568])) (.leaf (19332145152,3,[2148016128,19327352832,19327426560])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK124 : vao vir vis vh5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU124 : V vir vis [221184,905969664,vcv,vci,vgNf,vcg] 9 := vg (Q:=vis) (M:=vir) (A:=[221184,905969664,vcv,vci,vgNf,vcg]) (K:=9) (target:=vis) (ngoal:=53764292608) (m60:=vc7) (guard:=2080) (binit:=2145) (lanes:=[(920346624,8),(57996435456,8)]) (v2 (vif vh5) vgTreeOK124) (by decide +kernel) (bc (vb 0x3573934164584e351f36246461b65d6da vj4 rfl) (bc (vl rfl vmh) vc)) (by decide +kernel)
def vh6 : va0 := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (11714560,3,[180224,1064960,8519680])) (.leaf (698613760,4,[vdw,vgj,687865856]))) (.branch 93 (.leaf (766771200,5,[vdw,vd9,vgj,754974720])) (.leaf (187432960,4,[vdw,34078720,184549376])))) (.branch 186 (.branch 155 (.leaf (255590400,5,[vdw,34078720,vd9,251658240])) (.leaf (11182080,3,[172032,532480,8519680]))) (.branch 217 (.leaf (12247040,4,[188416,532480,1064960,8519680])) (.branch 248 (.leaf (9850880,3,[151552,1064960,8519680])) (.leaf (11980800,3,[184320,1064960,8519680])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (749731840,3,[vd9,738197504,746586112])) (.leaf (562298880,3,[vdw,553648128,562036736]))) (.branch 372 (.leaf (698613760,3,[vdw,687865856,696254464])) (.leaf (187478016,5,[17084416,vdb,184549376])))) (.branch 465 (.branch 434 (.leaf (562298880,3,[vgj,553648128])) (.leaf (11182080,3,[172032,8519680,9052160]))) (.branch 496 (.leaf (12247040,4,[188416,1064960,8519680,9052160])) (.branch 527 (.leaf (51118080,3,[34078720,50331648])) (.leaf (11714560,3,[180224,1228800,8519680]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (698613760,4,[vgj,562298880,687865856])) (.leaf (255651840,6,[17100800,vdb,vdv,251658240]))) (.branch 651 (.leaf (51130368,4,[12288,vdb,50331648])) (.leaf (221564928,5,[vc8,vdv,218103808,218157056])))) (.branch 744 (.branch 713 (.leaf (766955520,6,[17223680,85381120,vc9,754974720])) (.leaf (11714560,3,[1064960,8519680,8568832]))) (.branch 775 (.leaf (766771200,4,[3407872,vdw,vd9,754974720])) (.branch 806 (.leaf (187432960,4,[vdi,vdw,34078720])) (.leaf (630456320,4,[1310720,vdw,vd9,620756992])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (255590400,5,[3932160,vdw,34078720,vd9])) (.leaf (698613760,4,[10747904,vdw,vgj]))) (.branch 930 (.leaf (783810560,4,[3670016,34078720,vd9,vep])) (.leaf (766771200,5,[11796480,vdw,vd9,vgj])))) (.branch 1023 (.branch 992 (.leaf (732692480,4,[vdi,vdw,34078720,vfj])) (.leaf (11182080,3,[172032,696320,8519680]))) (.branch 1054 (.leaf (12247040,4,[188416,712704,1064960,8519680])) (.branch 1085 (.leaf (238551040,3,[34078720,vd9,234881024])) (.leaf (738377728,4,[180224,67125248,537001984]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK127 : vao 801042432 707063808 vh6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU127 : V 801042432 707063808 [192512,vfv,vc8,vdb,vdv,vc9] 9 := vg (Q:=707063808) (M:=801042432) (A:=[192512,vfv,vc8,vdb,vdv,vc9]) (K:=9) (target:=707063808) (ngoal:=93978624) (m60:=vff) (guard:=vcu) (binit:=9050273) (lanes:=[(732868608,8),(255651840,7),(783998976,8),(800849920,7)]) (v2 (vgf vh6) vgTreeOK127) (by decide +kernel) (bc (vl rfl vmf) (bc (vl rfl vmj) (bc (vb 0x3573933d64584e351f3e246461b65d vj4 rfl) (bc (vb 0x4a14e051f5625e461b vmi rfl) vc)))) (by decide +kernel)
def vgz : vo := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x9a6000000cf3cc000a80a800005805800002aaaa000035d75000000269a60001860000006c06db00034d3400000aaa000000d80db60006baea000000cf3cc000aaaa800005145140002cb2c000035d7500000063880000d34d0000069a69a00000c40c4001b01b6c000d34d000000a00a28000500500000b2cb00000d00d000002c02c0000004d300000b2cb0000050051400000186000016596000000269a6000500500000001861800000c300000aaa0000005005000002aaaa00001401450000a2800000002184000028a280000140140000028028a000140140000,0x82000000000cc00008008000008008000002082000000555000000020a600000600000000001b00000d000000002a00000000003600001a80000000000cc00008208000001400000008208000000d400000000188000003400000000001a000000400400000006c000034000000000002800000050000002c000000800800000040040000000130000002c00000000001400000082000000580000000020a6000400400000000001800000820000002a00000010010000000a800000000005000002800000002080000000a000000000140000000000a000100100000,0x1860000000820800028028000018018000008208000000d40000000260000001040000000800820000410400000082000000100104000020820000000410400020820000001401400008b080000010410000000208000010410000001a00000000800800001001040001041000000000a2800040040000012c100000c00c0000024024000000041000002082000004004100000018000000410400000004104000500000000001041000000c00000008200000050000000002082000000014500002080000000210000000820800000400400000200208000140000000,0x98000000082080000a8000000058000000008a88000001041000000261040000000000006c041000020d20000008a2000000d800820000820800000082080000a800000001041040000cb0c0000041040000004100000092490000008208200000c40000002002080009349000000800820000000000000208200000d000000002c0000000000820000032c30000050000000000000000006186000000260000000000000000018000000000000000208000000000000000082080000040041000000000000000000000028a0000000000000000280000000000000000,0x861840000000000000000000002a000000004104000000000000000000000006c04510003400000000000000000d808a2000492480000008a288000a80a800005000000002c000000024d6400000000000000d0000000049a4920000000000001201248000d000000000000000000000000000b000000000000000000000000000000000000b00000000000000000000000000160000000000000000000000000000000000000000000000000000000000000002aa80000000000000000000000000000000000000000000000000000000000000000000000,0xcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a000000000cc00000000000000000000000000000000035000000000000000000000000006800000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2800000001c00000000a000000005000000002800000001800000000a000000003000000003000000001800000000a000000006000000003800000001c00000000c000000006000000002800000001c000000008000000006000000003800000001000000000e000000006000000002000000000c00000000c000000004000000002000000001000000000c000000004000000001800000001800000000a000000003000000002000000000c0000000080000000030000000030000000010000000006000000003000000002800000000c000000008000000003)
def ve6 : Nat → List W → Nat := vx (vr 36) vgz
def vea : va0 := vu 37 48 6 vgz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK129 : vao vgo vhw vea = true := by decide +kernel
abbrev vgP129 : List (Nat × Nat) := [(vip,9),(vfh,9),(20724920320,7),(55629840384,7),(54539264000,6),(869216256,8),(25087967232,8),(vhq,8),(57996435456,8),(937164800,7),(391999488,7),(903303168,7),(vio,7),(391905280,6),(869007360,6),(903086080,6),(57996214272,6),(323825664,6),(viq,6),(53448278016,6),(55848419328,6),(vfr,6),(323747840,5),(834928640,5),(21480161280,5),(vjk,5),(55630049280,9),(vir,10),(937390080,10)]
abbrev vj3 := vgFreeRoots vgo vhw 11 [225280,922746880,59055800320,vch,vci,vgNf,vcg] vgP129
abbrev vgy := vgFreeTail vgo 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 11 vj3
abbrev vhg := vgb (vgu vea ve6) vgo vhw 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck129_0 : ((vgy.drop 0).take 13).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck129_1 : ((vgy.drop 13).take 8).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck129_2 : (vgy.drop 21).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved129 : vj3.all (vgb (vgu vea ve6) vgo vhw 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 11) = true := expandV (vgu vea ve6) vgo vhw 54854811648 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820 8 vj3 (by decide +kernel) (vfe (xs:=vgy) (p:=vhg) (d:=0) vgCheck129_0 (vfe (xs:=vgy) (p:=vhg) (d:=13) vgCheck129_1 vgCheck129_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU129 : V vgo vhw [225280,922746880,59055800320,vch,vci,vgNf,vcg] 11 := vg (Q:=vhw) (M:=vgo) (A:=[225280,922746880,59055800320,vch,vci,vgNf,vcg]) (K:=11) (target:=vhw) (ngoal:=54854811648) (m60:=0xfffffffffffffffffffffffff) (guard:=0x20820820820820820820820820820820820820820820) (binit:=0x218629a69a69659659659659649249238e38e59248a2) (lanes:=[(vip,9),(vfh,9),(20724920320,7),(55629840384,7),(54539264000,6),(869216256,8),(25087967232,8),(vhq,8),(57996435456,8),(937164800,7),(391999488,7),(903303168,7),(vio,7),(391905280,6),(869007360,6),(903086080,6),(57996214272,6),(323825664,6),(viq,6),(53448278016,6),(55848419328,6),(vfr,6),(323747840,5),(834928640,5),(21480161280,5),(vjk,5),(55630049280,9),(vir,10),(937390080,10)]) (v2 ve6 vgTreeOK129) (by decide +kernel) (bc (vl rfl vgU82) (bc (vl rfl vgU83) (bc (vl rfl vgU84) (bc (vl rfl vgU85) (bc (vl rfl vgU86) (bc (vl rfl vmg) (bc (vb 0x49e4d951b59d5d46537a47df vkn rfl) (bc (vb 332793262943082404 vkn rfl) (bc (vl rfl vmh) (bc (vb 0x4a14e051f5a25e461b6dd vmi rfl) (bc (vb 16396941021 vmj rfl) (bc (vb 0x1d321929531a35738840e46039d5e321b761 vgU97 rfl) (bc (vb 0x30e49a4d951b59d7a0 vmk rfl) (bc (vb 0x49e4d951b59d5d4653 vkr rfl) (bc (vb 0x31a39341745439e45941d5db vku rfl) (bc (vb 81248355210713 vkr rfl) (bc (vb 0x180550e31614df0645a2020 vgU105 rfl) (bc (vb 16396941021 vgU107 rfl) (bc (vb 331662825369491360 vks rfl) (bc (vb 0x31341745831e41d4597a4 vkt rfl) (bc (vb 0x150e316139e41c4590245a25df vgU111 rfl) (bc (vb 332793262943082404 vks rfl) (bc (vb 0x31a41745449e45941d vkv rfl) (bc (vb 0x31341745831e41d459 vkv rfl) (bc (vb 5354909 vgU117 rfl) (bc (vb 85302804338592 vgU119 rfl) (bc (vl rfl vgU121) (bc (vl rfl vgU124) (bc (vb 16396941021 vgU127 rfl) vc))))))))))))))))))))))))))))) vgSolved129
lemma vgU130 : V 54539264050 843128864 [50,204800,vcw,vft,2181570562,vhp] 8 := va (Q:=843128864) (M:=54539264050) (A:=[50,204800,vcw,vft,2181570562,vhp]) (K:=8) (target:=843128864) (ngoal:=53696135186) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi3 : V 872628276 805388320 [52,212992,67125252,537002016] 6 := va (Q:=805388320) (M:=872628276) (A:=[52,212992,67125252,537002016]) (K:=6) (target:=805388320) (ngoal:=67239956) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vf8 : V vik 5100355616 [52,212992,vgNe,vhk,vhh] 8 := va (Q:=5100355616) (M:=vik) (A:=[52,212992,vgNe,vhk,vhh]) (K:=8) (target:=5100355616) (ngoal:=51606847508) (m60:=vdu) (guard:=2080) (binit:=2145) (lanes:=[(872628276,7),(vjg,7)]) (by decide +kernel) (bc (vl rfl vi3) (bc (vl rfl vj5) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkw : V vil vim [52,212992,vgNc,vgNe,4363141124,vhp] 9 := va (Q:=vim) (M:=vil) (A:=[52,212992,vgNc,vgNe,4363141124,vhp]) (K:=9) (target:=vim) (ngoal:=51616284692) (m60:=vfg) (guard:=32) (binit:=32) (lanes:=[(vik,9)]) (by decide +kernel) (bc (vl rfl vf8) vc) (by decide +kernel)
lemma vgU138 : V 889409589 805392416 [53,vda,16781313,67125252,537002016] 7 := va (Q:=805392416) (M:=889409589) (A:=[53,vda,16781313,67125252,537002016]) (K:=7) (target:=805392416) (ngoal:=84017173) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj6 : V 852172850 843128864 [50,204800,vcw,34086914,vd6] 7 := va (Q:=843128864) (M:=852172850) (A:=[50,204800,vcw,34086914,vd6]) (K:=7) (target:=843128864) (ngoal:=9043986) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkx : V 903303168 809848832 [vcf,vc8,vdv,vc9,vda] 7 := vb 0x5b11914d15135339715d4454d539a5c215e vj6 rfl
set_option maxRecDepth 10000 in
lemma vi4 : V 903303221 809848864 [53,vcf,vda,17043457,ver,vd6] 9 := va (Q:=809848864) (M:=903303221) (A:=[53,vcf,vda,17043457,ver,vd6]) (K:=9) (target:=809848864) (ngoal:=93454357) (m60:=vc7) (guard:=vcu) (binit:=9050209) (lanes:=[(889409589,8),(886259764,8),(903303168,8),(822284337,7)]) (by decide +kernel) (bc (vl rfl vgU138) (bc (vb 0xa412316139e41d45b518 vkq rfl) (bc (vl rfl vkx) (bc (vb 0x2412316131e38d41d45b612 vj5 rfl) vc)))) (by decide +kernel)
lemma vj7 : V 886259764 vgi [52,212992,vgNc,ver,vd6] 7 := va (Q:=vgi) (M:=886259764) (A:=[52,212992,vgNc,ver,vd6]) (K:=7) (target:=vgi) (ngoal:=76677140) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU149 : V vfh vfi [vcf,vda,veq,vch,vgNf,vcg] 9 := va (Q:=vfi) (M:=vfh) (A:=[vcf,vda,veq,vch,vgNf,vcg]) (K:=9) (target:=vfi) (ngoal:=52706803712) (m60:=vc7) (guard:=vc2) (binit:=579213409) (lanes:=[(903303168,8),(vio,8),(vin,8),(57797726208,8),(vjg,7)]) (by decide +kernel) (bc (vl rfl vkx) (bc (vb 0x5f12316131a35339e41d4554d95915db vj6 rfl) (bc (vb 0xa412316139e41d45b518 vj7 rfl) (bc (vb 0xa412316131739139d44551f5d969239e386 vj7 rfl) (bc (vb 0xa412316139e41d45b vi3 rfl) vc))))) (by decide +kernel)
def vg0 : vo := (0x20000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x280280000d00d00000018e2000034034d00d00620620625005000000108108108002490090042042000d340340000000120122100084084062062062d00d3403401881881880000840858000600600000300300a00a280031c40c40c4a00a28028555015015420010810b0000c00c006206206255500000028a0000001401450000000042042000030030,0x20020000010010000000082000000000000d00000000621001000000000000108000000090002002000034000000000000012000000008400000006200000003400000001880000000840000000600000000300000a000000c400000000000002801500000000000001080000000c000200200201500000000a0000000001400000000000042000000030,0x280000000d00800000010400000040041001000200200250000000000080080080004100100420000008200200000000020020000004004002002002000514014000800800800000400400002002000001001008008200000c40000c4000a0000001500001540001001020000800800400400400410000000820000000400410000000040040000020020,0x18800000200208008004004004000000000001080000000024000000000000009240240000000000000000000000022022022000d0000000880880880000000000000000000000000000a0000000010400400420020800804100100142000000030000000000620000001040000000000000001400000000000000000000000000,0x20034800800620000000000000000000000000000000000000000000d00000000000000000000000000004004004010010400401880000000000000000000000000000000000000000002080080080a0000000010400400400000000000000000000620000620000000000000000000000000000000000000000000000,0x3400000000062040040000000000000000000000000000000000000000000000000000000000000000000620000000000000000000000000000000000000000000000000000000000000310000000000000000054000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000000003000000002000000001c00000000c0000000030000000020000000010000000006000000007000000001800000000c00000000c000000006000000003000000000c000000006000000003000000002000000001c00000000a000000007000000002000000001000000000c0000000040000000018000000010000000006000000003)
def vgKey150 : Nat → List W → Nat := vx (vr 36) vg0
def vgTree150 : va0 := vu 37 30 5 vg0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK150 : vao 57811619893 5104816160 vgTree150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU150 : V 57811619893 5104816160 [53,vcf,vda,veq,1090785281,4363141124,vhp] 11 := vg (Q:=5104816160) (M:=57811619893) (A:=[53,vcf,vda,veq,1090785281,4363141124,vhp]) (K:=11) (target:=5104816160) (ngoal:=52706803733) (m60:=0x7ffffffffffffffffffffffff) (guard:=vjh) (binit:=2303738919075) (lanes:=[(53435633713,8),(22906490901,9),(55848419380,8),(vik,9),(vil,10),(903303221,10),(vfh,10)]) (v2 vgKey150 vgTreeOK150) (by decide +kernel) (bc (vl rfl vlv) (bc (vb 0x2005f0a412316131a35339e41d4554d95915db vgU130 rfl) (bc (vb 0x9511b16139741d46348609839e0a4612783 vkn rfl) (bc (vb 0xa412316139e41d45b vf8 rfl) (bc (vb 0xa412316139e41d45b518 vkw rfl) (bc (vl rfl vi4) (bc (vl rfl vgU149) vc))))))) (by decide +kernel)
lemma vib : V vjl 4268192 [50,3200,204800,vcw,vfx,vhx] 8 := va (Q:=4268192) (M:=vjl) (A:=[50,3200,204800,vcw,vfx,vhx]) (K:=8) (target:=4268192) (ngoal:=53696138258) (m60:=vko) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU152 : V 45801802410 9294577824 [42,2688,704643072,2181038210,8724152840] 8 := va (Q:=9294577824) (M:=45801802410) (A:=[42,2688,704643072,2181038210,8724152840]) (K:=8) (target:=9294577824) (ngoal:=36507224586) (m60:=vdu) (guard:=32) (binit:=32) (lanes:=[(45097159338,8)]) (by decide +kernel) (bc (vl rfl vgU3) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj8 : V 37590141155 262304 [35,9175040,37580963840,vhn,vho] 8 := va (Q:=262304) (M:=37590141155) (A:=[35,9175040,37580963840,vhn,vho]) (K:=8) (target:=262304) (ngoal:=37589878851) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(9177315,8)]) (by decide +kernel) (bc (vl rfl vl9) vc) (by decide +kernel)
def vg1 : vo := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x6c001b01b000009809800006c06c000c000302c02cb00b3203203201901965900c80c80cb20c00030c3060001860030000030c18000018068001a01a00032032019019640645005000142c02c000000032000c800180006000048048048000049224000000912000000480004804806c00006db0600000600b00b00b2c5805965806c001b01b34000d00d1a01a0006858058000028028000a1601601600a00a28000500500000,0x4000101b000000809800000406c0000000300002c000000032000000000019000000000320000000c0000000060000000030000000018000000001a00002002000000640000000000140002c00000000200008001000040000000480000000012000000009000000004800008008000000001b000000060000000002c00000058000001b00000000000d000000006800058000000000000a0000001600000028000000500000,0x8000200200000100100000080080008000200002cb0000200200200000064000000000c80000003000000001800010000010c08000008008001a0020002003200001900000100100004040040000000200008000180000000008008040000049020000000802000000080004800000000006c00400000400000000b0000001600004000101b00000d0000001a000000800800000002800000001600000000a00000100100000,0x8001b002000008008000004004000000000004004100b2002003200001900000000c8000004000104302000082000000000000000000004000100100000000000001900064500000014240240000000320000000000000000000000000000000000000000000000000000000000000800000820000000000000b0000000058000008000200204000100102002000081001000000800800020200200200200208000000000000,0x400010010000009801000006c008000000000080082002000000000010010410008008008200000000000000000000000000000000000000000000000000000000100104004000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000c3000000000010010010408008208040001001020000800810010000400000000000000000000400400400000000000000000000,0x10010410008008008200000000000000000000000000000000000000000000000000000000100104004000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000410000000000020020020810010410000000000000000000000000000000000000000000000000000000000000000000000000000,0x2800000001400000000a000000003000000003000000001000000000c0000000060000000020000000010000000006000000003000000002000000000c00000000e0000000050000000028000000010000000006000000003000000001800000000c000000006000000003000000003800000000c00000000e000000007000000003000000001400000000e000000004000000002000000001c000000008000000003)
def vgKey158 : Nat → List W → Nat := vx (vr 36) vg1
def vgTree158 : va0 := vu 37 36 6 vg1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK158 : vao vhy vhz vgTree158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU158 : V vhy vhz [54,3456,221184,vb6,vfx,4296032516,vhx] 11 := vg (Q:=vhz) (M:=vhy) (A:=[54,3456,221184,vb6,vfx,4296032516,vhx]) (K:=11) (target:=vhz) (ngoal:=53697187094) (m60:=0x7ffffffffffffffffffffff) (guard:=vc2) (binit:=579479714) (lanes:=[(vjl,9),(23628178816,9),(23628088726,9),(55848209716,9),(55848419380,9)]) (v2 vgKey158 vgTreeOK158) (by decide +kernel) (bc (vl rfl vib) (bc (vb 0x540d515720a28c35a39c41e8228a4 vgU152 rfl) (bc (vb 0x905f0a01241571831d30142982e31e1502 vj8 rfl) (bc (vb 0x505509401815318b1e12201a42df1572e3 vj8 rfl) (bc (vb 0xa312416139d41e45b5055865c3 vmd rfl) vc))))) (by decide +kernel)
lemma vj9 : V 886263092 vgi [52,212992,vgNc,vgNd,68174084,vc2] 8 := va (Q:=vgi) (M:=886263092) (A:=[52,212992,vgNc,vgNd,68174084,vc2]) (K:=8) (target:=vgi) (ngoal:=76680468) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vky : V 32767 924 [7,56,448,3584,4681,10532] 8 := va (Q:=924) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=924) (ngoal:=31843) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg2 : vo := (0x2000040000800010000200004000080001,0x31c70638e01860001863fc70638fcff1c18e3f,0x70000e008200000601c00000e0001c00007,0x10410038001800001041241020824070000038,0x11c10208200000000002904023824380000e00,0x2104042080000000000290702383c490408209,0x2f07042090a41010824,0x8000100001800030000c00018000300006)
def vgKey167 : Nat → List W → Nat := vx (vr 18) vg2
def vgTree167 : va0 := vu 19 8 4 vg2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK167 : vao 262143 7324 vgTree167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU167 : V 262143 7324 [7,56,448,3584,28672,37449,84260] 10 := vg (Q:=7324) (M:=262143) (A:=[7,56,448,3584,28672,37449,84260]) (K:=10) (target:=7324) (ngoal:=254819) (m60:=0x1fffffffffffffffffff) (guard:=vc2) (binit:=562436193) (lanes:=[(233471,9),(258559,9),(261695,9),(262087,9),(262136,9)]) (v2 vgKey167 vgTreeOK167) (by decide +kernel) (bc (vb 0x30450060cf0510121951d721825b29d2de3213630e43c904c00b3ed031070 vj9 rfl) (bc (vb 0x20050860ce0110921941d721825b29d2de3080cb38c3e00240a31953210f13b03ed08f004 vib rfl) (bc (vb 0x1951d72182472882c930a34b38c3cd40e44f3db41d45e3e14234643ed430471 vky rfl) (bc (vb 0xc04b0880cf11d15b19809721425205100e3060050c23e40e02632152070a130a0317430f074d3c4b10 vib rfl) (bc (vb 0x240630a10de11d15b1981d72152522912cf3063452c33cc28924b24727030a3710ed3cd04e004010002 vj9 rfl) vc))))) (by decide +kernel)
lemma vgU173 : V 771943296 704700544 [2944,vep,33562752,134251008,537004032] 6 := va (Q:=704700544) (M:=771943296) (A:=[2944,vep,33562752,134251008,537004032]) (K:=6) (target:=704700544) (ngoal:=67242752) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkz : V 784001920 706797696 [2944,12058624,vep,34087040,136348160,vfy] 9 := va (Q:=706797696) (M:=784001920) (A:=[2944,12058624,vep,34087040,136348160,vfy]) (K:=9) (target:=706797696) (ngoal:=77204224) (m60:=vc7) (guard:=vcu) (binit:=8788066) (lanes:=[(771943296,7),(238609280,8),(647653760,8),(749914880,8)]) (by decide +kernel) (bc (vl rfl vgU173) (bc (vb 0x1d321f2593563a23dc4d852435e59a6a33dd vj4 rfl) (bc (vb 0x1804c0d214815a22035c3a24d951f15e6a4 vjt rfl) (bc (vb 0xc0580d215021f2593a215c52055a6a415e vjt rfl) vc)))) (by decide +kernel)
lemma vka : V 50478186543 12887261216 [47,12320768,1074003969,2148007938,4296015876,34368127008] 8 := va (Q:=12887261216) (M:=50478186543) (A:=[47,12320768,1074003969,2148007938,4296015876,34368127008]) (K:=8) (target:=12887261216) (ngoal:=37590925327) (m60:=vko) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk0 : V 25087967255 4601413632 [23,vfs,vhs,vfz,vf0,ves] 8 := va (Q:=4601413632) (M:=25087967255) (A:=[23,vfs,vhs,vfz,vf0,ves]) (K:=8) (target:=4601413632) (ngoal:=20486553623) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk1 : V 42540468672 4865654912 [10223616,654311424,41875931136,veu,4363124992,34904999936] 8 := va (Q:=4865654912) (M:=42540468672) (A:=[10223616,654311424,41875931136,veu,4363124992,34904999936]) (K:=8) (target:=4865654912) (ngoal:=37674813760) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU188 : V 65535 37448 [15,240,3840,4369,8738,18568] 7 := va (Q:=37448) (M:=65535) (A:=[15,240,3840,4369,8738,18568]) (K:=7) (target:=37448) (ngoal:=28087) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh7 : va0 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (26112,3,[8704,24576])) (.branch 62 (.leaf (3084,3,[12,2056])) (.leaf (157184,3,[24576,139776])))) (.branch 155 (.branch 124 (.leaf (265228,3,[12,264200])) (.leaf (327689,3,[9,262152]))) (.branch 186 (.leaf (208896,3,[12288,139264])) (.leaf (1360,3,[80,272]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (314380,4,[12,49152,296968])) (.leaf (52236,4,[12,34824,49152]))) (.branch 310 (.leaf (60928,4,[8704,34816,57344])) (.leaf (327693,3,[13,262152])))) (.branch 403 (.branch 372 (.leaf (3598,4,[14,514,2056])) (.leaf (331021,5,[13,3328,65793,264200]))) (.branch 434 (.leaf (227072,5,[1792,28672,69888,139776])) (.leaf (227072,6,[1792,28672,69888,209664])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (331021,6,[13,3328,65793,329993])) (.branch 527 (.leaf (227072,6,[1792,28672,139776,157184])) (.leaf (331021,6,[13,3328,264200,265228])))) (.branch 620 (.branch 589 (.leaf (331229,7,[208,221,3328,65809,264328])) (.leaf (384269,6,[13,3328,53248,69889,296968]))) (.branch 651 (.leaf (208896,3,[12288,69632])) (.leaf (209664,4,[768,12288,69888]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (208899,4,[3,12288,69633])) (.leaf (327689,3,[9,65537]))) (.branch 775 (.leaf (331021,5,[13,3328,65793,66821])) (.leaf (227072,5,[1792,28672,69888,87296])))) (.branch 868 (.branch 837 (.leaf (227072,5,[1792,69888,139776,198400])) (.leaf (384269,5,[13,3328,66821,69889]))) (.branch 899 (.leaf (524032,5,[3840,69888,139776,198400])) (.leaf (331021,5,[3328,65793,264200,331008])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK190 : vao vgNa 599064 vh7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU190 : V vgNa 599064 [15,240,3840,61440,69905,139810,297096] 10 := vg (Q:=599064) (M:=vgNa) (A:=[15,240,3840,61440,69905,139810,297096]) (K:=10) (target:=599064) (ngoal:=449511) (m60:=0xfffffffffffffffffffff) (guard:=vdk) (binit:=37069658209) (lanes:=[(751479,9),(908765,9),(987135,9),(1044735,9),(1048560,9),(1048335,8)]) (v2 (vgf vh7) vgTreeOK190) (by decide +kernel) (bc (vb 0x140a00d711314119f1cc2152432a11c53183463a43e34164441f036220a42c44730944b44e4713cfb12 vka rfl) (bc (vb 0x180450a40c60530c919f1c10d52632a12c33143573a03c241646d3c43223ca42c3471cc34b38d3b13cf1d0bc8 vka rfl) (bc (vb 0x1b0430550e111a1421941e02192412932df30c3463b03e441d4452a319734a5ed20b44834942c31844d0ce0cf0f1 vk0 rfl) (bc (vb 0x1b0550890e111e15818c1e40ad2432971853193533873df41a45436044804a2a314133042c1423b13cb34d0ce3cf4501520c6 vk1 rfl) (bc (vb 0xc0640b00c611a0e01941c221925f29331b3613953c341d46328519738a20b20830942c3ad0cd44f0d00f1 vk0 rfl) (bc (vb 0x1181601a31e42052462872c830934a38b3cc40d44e48f4d052141446c52d4b0431451512 vgU188 rfl) vc)))))) (by decide +kernel)
lemma vdc : V 851971250 843055264 [50,3200,vcw,34078850,545261600] 8 := va (Q:=843055264) (M:=851971250) (A:=[50,3200,vcw,34078850,545261600]) (K:=8) (target:=843055264) (ngoal:=8915986) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkb : V vip 4601507840 [6029312,vfs,vhs,vch,vci,17452564480] 10 := va (Q:=4601507840) (M:=vip) (A:=[6029312,vfs,vhs,vch,vci,17452564480]) (K:=10) (target:=4601507840) (ngoal:=20486553600) (m60:=vei) (guard:=133152) (binit:=137313) (lanes:=[(7635496960,9),(vio,9),(23997276160,9)]) (by decide +kernel) (bc (vb 0x601151531ce29b2d931e1da39d4c25a15df vdc rfl) (bc (vb 0x31739d4635195df761 vly rfl) (bc (vb 0x30e31739d46349a4d54db30f5e0614761 vly rfl) vc))) (by decide +kernel)
lemma vgU201 : V 46903590955 9296936992 [43,vc3,vfj,vfz,vf0,vjm] 8 := va (Q:=9296936992) (M:=46903590955) (A:=[43,vc3,vfj,vfz,vf0,vjm]) (K:=8) (target:=9296936992) (ngoal:=37606653963) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk2 : V 50163875886 13589544992 [46,vep,vgl,vgg,vgm] 8 := vb 0x5f0a40e316131a38641c44362069272274f vgU7 rfl
set_option maxRecDepth 10000 in
lemma vgU205 : V 51254394927 13589544992 [47,vfv,vfu,vgl,vgg,vgm] 9 := va (Q:=13589544992) (M:=51254394927) (A:=[47,vfv,vfu,vgl,vgg,vgm]) (K:=9) (target:=13589544992) (ngoal:=37664849935) (m60:=vff) (guard:=32) (binit:=32) (lanes:=[(50163875886,9)]) (by decide +kernel) (bc (vl rfl vk2) vc) (by decide +kernel)
def vg3 : vo := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x54000001529029000a5400000050a69000029520000014a8000000a124920004892400002448048001224000000912492000009240000005965800000e38e000016db680000b2c000000534d20000061860000030c00000038e0000000a00a00028f00f00000280280000340340000520000014ad02d000b4780780000140140000534800014ac02c000b168000005ab40b400001a01a0006ac000000b0680680000a00000028,0x400000010002900000000000050029000000400000010200000008000000004800000002400000001200000000900012000000240000000005800000000e0000005a00000002c000000014800000000060000000c00000000e0000000000a00000000f0000000028000000034000000000001480000000b400078000000014000001480000000000000b000000005a000b4000000000000680000000b0000680000000000028,0x4000000102002000080400000010041000029500000000280000000000120000002400000000048000004000000100480000001040000000160000000038000000082080000104000000020820000001800000020800000010400000002002000281001000000800800000400400000200000008002d000001001000001001000000148000148002c000002000000081001000000001a00000400000010200200000800000020,0x5400000002802800000000000000829000020000000000000000000004800000010400000408008000200000000002082000000000000000820800000410400000208200000820000000414c00000041040000000000000018600000000000000002002000000000000001001000004000000100400400010200200000000000000020800000840040001028000000a1401400000800800022400000090280280000000000000,0x2082000080000000000000000000000000000000000000000000000410400000061860000105b000000000000000414d2000000000000000000000000000000000000000000400400000000000000000000000000000000050050001428028000000000000041000001024024000910000000408008000000a00a00028000000000000000000000000000,0x105b68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20000000010000000006000000005000000001800000000c00000000a000000004000000002000000000c000000008000000003000000002800000001800000000e00000000400000000280000000100000000060000000050000000018000000014000000006000000004000000002000000001c00000000c000000003000000003000000001800000000c000000006000000003000000001400000000a000000003)
def vgKey206 : Nat → List W → Nat := vx (vr 36) vg3
def vgTree206 : va0 := vu 37 36 6 vg3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK206 : vao 51266715695 13591904288 vgTree206 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk3 : V 51266715695 13591904288 [47,12320768,vfv,vfz,vf0,ves,vjm] 11 := vg (Q:=13591904288) (M:=51266715695) (A:=[47,12320768,vfv,vfz,vf0,ves,vjm]) (K:=11) (target:=13591904288) (ngoal:=37674811407) (m60:=0xffffffffffffffffffffffff) (guard:=vdk) (binit:=36012959906) (lanes:=[(50478186543,9),(46903590955,9),(16361717760,9),(49085153280,9),(50163875886,9),(51254394927,10)]) (v2 vgKey206 vgTreeOK206) (by decide +kernel) (bc (vl rfl vka) (bc (vl rfl vgU201) (bc (vb 0x5911f1531dc2a02db4cc51855e5a1648722 vdc rfl) (bc (vb 0x5911f1531d62a42d54db2d81de5a165c722 vdc rfl) (bc (vl rfl vk2) (bc (vl rfl vgU205) vc)))))) (by decide +kernel)
lemma vgU208 : V 238609294 169926784 [14,896,3670016,234881024,34087042,68174084] 8 := va (Q:=169926784) (M:=238609294) (A:=[14,896,3670016,234881024,34087042,68174084]) (K:=8) (target:=169926784) (ngoal:=68682510) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU209 : V 715827882 706781344 [42,2688,11010048,704643072,34087042,vc2] 8 := va (Q:=706781344) (M:=715827882) (A:=[42,2688,11010048,704643072,34087042,vc2]) (K:=8) (target:=706781344) (ngoal:=9046538) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU210 : V 749914924 673234976 [44,2816,11534336,738197504,68174084,vc2] 8 := va (Q:=673234976) (M:=749914924) (A:=[44,2816,11534336,738197504,68174084,vc2]) (K:=8) (target:=673234976) (ngoal:=76679948) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU211 : V 771943342 704700576 [46,2944,vep,33562754,67125508,537004064] 8 := va (Q:=704700576) (M:=771943342) (A:=[46,2944,vep,33562754,67125508,537004064]) (K:=8) (target:=704700576) (ngoal:=67242766) (m60:=vc7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU212 : V 58902183990 5138022432 [54,vb6,vcv,vf0,ves,vjm] 8 := va (Q:=5138022432) (M:=58902183990) (A:=[54,vb6,vcv,vf0,ves,vjm]) (K:=8) (target:=5138022432) (ngoal:=53764161558) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU217 : V 23997186070 4601151488 [22,5767168,vdj,vf0,ves] 6 := va (Q:=4601151488) (M:=23997186070) (A:=[22,5767168,vdj,vf0,ves]) (K:=6) (target:=4601151488) (ngoal:=19396034582) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU219 : V 58902183936 5138022400 [vb6,vcv,vht,vb5,vd8] 6 := va (Q:=5138022400) (M:=58902183936) (A:=[vb6,vcv,vht,vb5,vd8]) (K:=6) (target:=5138022400) (ngoal:=53764161536) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk4 : V 920125494 843055136 [54,vb6,34078722,68157444,545259552] 6 := va (Q:=843055136) (M:=920125494) (A:=[54,vb6,34078722,68157444,545259552]) (K:=6) (target:=843055136) (ngoal:=77070358) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi5 : V 852176000 843128960 [3200,vcw,838860800,34087040,vfy] 6 := va (Q:=843128960) (M:=852176000) (A:=[3200,vcw,838860800,34087040,vfy]) (K:=6) (target:=843128960) (ngoal:=9047040) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU228 : V 21810462740 4563484672 [20,81920,vhu,vhk] 5 := va (Q:=4563484672) (M:=21810462740) (A:=[20,81920,vhu,vhk]) (K:=5) (target:=4563484672) (ngoal:=17246978068) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfk : V 920346624 843145216 [221184,vb6,vdb,vdv,vc9] 7 := va (Q:=843145216) (M:=920346624) (A:=[221184,vb6,vdb,vdv,vc9]) (K:=7) (target:=843145216) (ngoal:=77201408) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU233 : V 15267267456 13052674176 [896,234881024,2181038208,4362076416,8724152832] 6 := va (Q:=13052674176) (M:=15267267456) (A:=[896,234881024,2181038208,4362076416,8724152832]) (K:=6) (target:=13052674176) (ngoal:=2214593280) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU235 : V vir vis [221184,vb6,vcv,vci,vgNf,vcg] 9 := va (Q:=vis) (M:=vir) (A:=[221184,vb6,vcv,vci,vgNf,vcg]) (K:=9) (target:=vis) (ngoal:=53764292608) (m60:=vc7) (guard:=133152) (binit:=141409) (lanes:=[(920346624,8),(vin,8),(41439879168,7)]) (by decide +kernel) (bc (vl rfl vfk) (bc (vl rfl vkq) (bc (vb 0x1de22425235c39a25b3a22601e1 vgU233 rfl) vc))) (by decide +kernel)
def vg4 : vo := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x1901900034d3400024924000c80c80009009000124920002cb2c0240249000090090090090000069a0000051450001a68000db6d8000b2cb2c03403400069a680000165960006db000145145006806800059658000b2cb0001659600069a69a00036db601a69a6803403400028028a0090090001a01a6800059658001b6c000d34d0000a28a28034034000,0x10010000003400004104000080080000009000000120000002c0200209000010010080080000001a0000000050001040000034d0000028a2800400400001a00000002096000082000005000000006800001450000028a0000058000001a000000020820006800000400400008008200100100000000680000820800010400003400000028000004004000,0x1001900000d34000240000008008000010010000208200000b2c0240000000090000090000000008200000014500018600000360000002c00002002000001a6800000410400045100000514500080080000160000002c000004104000082082000041040020820803400000028000000900000002002080000825800020800010410000208208020020000,0x410400024024000c800000000000001200000004104000000000000000000000000004100000010410001a00000104100002082080340000000820800001451400069a000041041004004000010410000208200016082000410410000228b601a0000003402000028000a009008000100104000010410001144000d0000000a00000034000000,0x20820000000000000000000000000001208200008208000000000000000000000000000000000000000000000000da288000b0412c034004000690400000160000006c00001400050000000000582080000000000000000006800000003600001a410680000000000000000000000001a0000000058000001b00000d2080000a00028000000000,0x68001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000000100000002800000040000000600000010000000280000003000000060000000c0000001800000030000000600000014000000280000004000000080000001000000020000000400000008000000100000002800000040000000c00000014000000280000003000000060000000c0000002800000050000000a00000014000000280000004)
def vgKey243 : Nat → List W → Nat := vx (vr 30) vg4
def vgTree243 : va0 := vu 31 36 6 vg4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK243 : vao 920350080 843145344 vgTree243 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU243 : V 920350080 843145344 [3456,vb6,905969664,34087040,68174080,vfy] 9 := vg (Q:=843145344) (M:=920350080) (A:=[3456,vb6,905969664,34087040,68174080,vfy]) (K:=9) (target:=843145344) (ngoal:=77204736) (m60:=vc7) (guard:=vjh) (binit:=2443342125154) (lanes:=[(852176000,7),(374957440,8),(920346624,8),(886263040,7),(906194304,7),(5858688,6),(13315200,6)]) (v2 vgKey243 vgTreeOK243) (by decide +kernel) (bc (vl rfl vi5) (bc (vb 0x1cf21529b3511d735d44b4d22181de64e vfk rfl) (bc (vb 241569181924177176 vfk rfl) (bc (vb 0x4b08c11215121505b39715d4c939a5c215e vk4 rfl) (bc (vb 0x1de21829235d3974db vi5 rfl) (bc (vb 0x1cf21529b3511d735d4542181de vlz rfl) (bc (vb 0x1cd2992df35135d4634d259e5e4 vkt rfl) vc))))))) (by decide +kernel)
def vg5 : vo := (0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x5965805802aaaaa8001555500aaaaaa0140005000a28a0005800160092402400049248028000a001c71c02402402448048000000a00a000120122c02c02c5805805802cb00b001451400038e3800170170002a02a0160160160038038058058058b2cb00b0014014000b2c02c000492480008808800140140038e3800005405400a00a000014514000220220145005000a28a00001201200028028,0x58000000a800000150000002a0000005000000a00008000200000024000000480200008000001c000000024080080000008008000000120000002c00000058000000b0000014000082080001001000020020000000160000038008008008000000b000001400000002c000000480000008800000140008208000000054002002000000014000000220104004000208200000001200000028,0x1600000002082080000540000820820100004000820800040001000104004000080080280000000071c00400400448000000000a000000020020400400400058058000300300041040000823800020020002002a00200200200080080400400401041001000400400010400400041240000080080004004001041000000400400a000000000500000200200140000000a00000001001000020020,0x4104004000a28028001041000820aa00000000000a000000580000009000000000000000000000004104024000000000000000000000000000000c00c00c080080080041001001401400010410001001700000000010010010001001005800000082080080000000000820020000000000000000000000000038000000044044000000000010410000000000140005000a00a00000000000000000,0x4924804802082080001145100aa0820000000000000000000000000000000000000000000000000082080000000000000000000000000000000020020020400400400208008000000000038000000000000000000016000000000000005800005882c80080000000000b20020000000000000000000000000038038000000000000000000000000000000000000000000000000000000000000000,0x5800000002a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000000000000000000000000000000000000000000000160100100000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xe000000180000003000000060000000600000010000000200000004000000060000000c000000280000004000000060000000c0000001800000060000000e00000018000000200000005000000080000000c0000003000000040000000c0000001c000000180000005000000060000000c0000001800000060000000a0000000c0000002000000030000000a00000014000000180000003)
def vgKey245 : Nat → List W → Nat := vx (vr 30) vg5
def vgTree245 : va0 := vu 31 40 6 vg5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK245 : vao 784001966 706797728 vgTree245 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU245 : V 784001966 706797728 [46,2944,12058624,vep,34087042,68174084,vc2] 11 := vg (Q:=706797728) (M:=784001966) (A:=[46,2944,12058624,vep,34087042,68174084,vc2]) (K:=11) (target:=706797728) (ngoal:=77204238) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820) (binit:=0x8619659659249249249238e28a28a2) (lanes:=[(238609294,9),(715827882,9),(749914924,9),(771943342,9),(12250030,9),(11184810,8),(738380588,8),(738377772,7),(11717420,7),(12247086,7),(12249984,7),(715825194,7),(715827840,7),(771943296,7),(2663050,6),(671255080,6),(174762,6),(3728256,6),(783999022,10),(784001920,10)]) (v2 vgKey245 vgTreeOK245) (by decide +kernel) (bc (vl rfl vgU208) (bc (vl rfl vgU209) (bc (vl rfl vgU210) (bc (vl rfl vgU211) (bc (vb 0x640a00e310a1611c62022c335e39a3dd45b4d8514557 vgU212 rfl) (bc (vb 0x550db1611d32592df3573dd4634d855e4e4 vkn rfl) (bc (vb 0x30c521f2632e430f3d161b6dd vlv rfl) (bc (vb 0xa40e316139e3dd41c45b vj5 rfl) (bc (vb 0x490a00e310a1612c339a3dd45b4d8514557 vgU217 rfl) (bc (vb 0x600a40e316135a39e3dd45b518557 vgU219 rfl) (bc (vb 0x4908c10a14835e39a3dd45b4d8514557 vk4 rfl) (bc (vb 0x600e316135a39e3dd41c45b518557 vmk rfl) (bc (vb 40354729785053 vi5 rfl) (bc (vb 0x1de21825228a35d3973d14db6ce vi5 rfl) (bc (vb 0x550db1d32593573dd4d855e vkr rfl) (bc (vb 0x8c0e310a16139e3dd41c45b vgU228 rfl) (bc (vb 0x550db1611d32592df3573dd463 vks rfl) (bc (vb 0x1cf21525b3511d73dd45421855e vlz rfl) (bc (vb 0x600a40e316135a39e3dd41c45b518557 vgU235 rfl) (bc (vb 40354729785053 vgU243 rfl) vc)))))))))))))))))))) (by decide +kernel)
lemma vgU248 : V 53700403250 4268064 [204800,vcw,vft,2148016130,34368258080] 7 := va (Q:=4268064) (M:=53700403250) (A:=[204800,vcw,vft,2148016130,34368258080]) (K:=7) (target:=4268064) (ngoal:=53696135186) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU250 : V 57797509173 5100273696 [53,vda,vfu,vgg,17448304656] 7 := va (Q:=5100273696) (M:=57797509173) (A:=[53,vda,vfu,vgg,17448304656]) (K:=7) (target:=5100273696) (ngoal:=52697235477) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkc : V 41439723558 4865392672 [38,veo,vgl,vgg] 6 := va (Q:=4865392672) (M:=41439723558) (A:=[38,veo,vgl,vgg]) (K:=6) (target:=4865392672) (ngoal:=36574330886) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh8 : va0 := (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (2622080,3,[524416,2621440])) (.leaf (10737418880,3,[2147483776,10737418240]))) (.branch 120 (.leaf (10740040320,4,[2621440,vit,10737418240])) (.leaf (2622090,4,[10,524418,2621440])))) (.branch 240 (.branch 200 (.leaf (786624,3,[524416,786432])) (.leaf (42949673000,3,[40,34359738400]))) (.branch 280 (.leaf (11012736,4,[524416,8390656,11010048])) (.branch 320 (.leaf (11811160768,4,[1073741888,2147483776,vfp])) (.leaf (vej,6,[vdi,vit,3222012096,vfp])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (vej,6,[vdi,vgh,vit,vfp])) (.leaf (10737418890,4,[10,vfn,10737418240]))) (.branch 480 (.leaf (10740040320,5,[2621440,2622080,vit])) (.leaf (11811160768,5,[1073741888,9663676992,vfp])))) (.branch 600 (.branch 560 (.leaf (vej,6,[vdi,vgh,9666036288,vfp])) (.leaf (10737418880,3,[8589935104,10737418240]))) (.branch 640 (.leaf (2622080,3,[2097664,2621440])) (.branch 680 (.leaf (vej,6,[vdi,vgh,vit,9666036288,vfp])) (.leaf (10740040320,4,[2621440,8592032256,10737418240]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (45097159296,5,[34359740416,42949675520,45097156608])) (.leaf (2210,3,[34,2080]))) (.branch 840 (.leaf (11012736,5,[8390656,10488320,11010048])) (.leaf (36507224226,4,[34,34359740448,36507222016])))) (.branch 960 (.branch 920 (.leaf (786624,3,[262208,786432])) (.leaf (45108169344,6,[11010048,34368129024,42960161280,45097156608]))) (.branch 1000 (.leaf (10485800,3,[40,8388640])) (.branch 1040 (.leaf (10737418880,3,[640,2147483776])) (.leaf (11811160768,4,[704,1073741888,2147483776])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (2622090,5,[10,650,524418])) (.leaf (vej,5,[704,vdi,vgh,vit]))) (.branch 1200 (.leaf (10737418890,4,[10,650,vfn])) (.leaf (2622080,3,[640,524416])))) (.branch 1320 (.branch 1280 (.leaf (vej,6,[vdi,vgh,vit,11814043648])) (.leaf (2884288,5,[262208,786624,vdi]))) (.branch 1360 (.leaf (2210,3,[34,130])) (.branch 1400 (.leaf (36507224226,4,[34,vfn,36507222016])) (.leaf (8915106,4,[34,524418,8912896]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK254 : vao vhl vij vh8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk5 : V vhl vij [43,vc3,vhm,vhn,vho,vjn] 10 := vg (Q:=vij) (M:=vhl) (A:=[43,vc3,vhm,vhn,vho,vjn]) (K:=10) (target:=vij) (ngoal:=37589879371) (m60:=vfq) (guard:=vc2) (binit:=596256930) (lanes:=[(11012778,8),(45097159338,8),(11814044363,8),(46182173376,8),(vej,7)]) (v2 (vif vh8) vgTreeOK254) (by decide +kernel) (bc (vb 0x490940cc1481610582640e0546 vgU1 rfl) (bc (vb 0x4908408c14816104a0640a0162 vgU1 rfl) (bc (vb 0x200640e310a14818235341645f4d25a25c1 vgU248 rfl) (bc (vb 0xa0a010c1621a31e102411f49d4db55e5d9 vgU250 rfl) (bc (vb 0x5f0871620a01e126449a4db55e vkc rfl) vc))))) (by decide +kernel)
lemma vi6 : V 886263040 809582592 [212992,vgNc,vgNd,68174080,vfy] 6 := va (Q:=809582592) (M:=886263040) (A:=[212992,vgNc,vgNd,68174080,vfy]) (K:=6) (target:=809582592) (ngoal:=76680448) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi7 : V 4095 197 [15,240,273,546,1160] 6 := va (Q:=197) (M:=4095) (A:=[15,240,273,546,1160]) (K:=6) (target:=197) (ngoal:=3898) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU264 : V 53435433009 805306400 [49,822083584,vfu,17448304656] 4 := va (Q:=805306400) (M:=53435433009) (A:=[49,822083584,vfu,17448304656]) (K:=4) (target:=805306400) (ngoal:=52630126609) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU266 : V 872631552 805388288 [212992,vgNd,67125504,537004032] 4 := va (Q:=805388288) (M:=872631552) (A:=[212992,vgNd,67125504,537004032]) (K:=4) (target:=805388288) (ngoal:=67243264) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg6 : vo := (0x80004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001,0x1b838dc1cddc06ee007701437401ba50dd377014374ddc00ee00383943746e0e3707286e81c1c0e0e00dd077000374ddc06ee0286e8dc1c6e0e070703838dc1c1dc000dd006e83b80a1ba6ee0,0x38001c01c000e0011000034001a000d07000003401c000e0010100340000e0700000680404000e001101100003401c000e000068001c000e010100038001c01c0000d000880880001a00e0,0x38001c001c000e00017000340002200d01110040444440022001039022022022202006800808020200880170000441c000e00006801c000e000202008081c000440001100440220001a00e00,0x8808441c44402e2005700404401a2101d117004344910008800183902342e02220720440081c0404008d04400022044404880080888808220207000101044041100008800680380020222220,0x13810880891c0488007001036001b240883570143649d000e800380142746e063307284c81c000e0200d0070000344d5406aa0284c8cc0c660600000000088080000000000000000081104880,0,0x2000100008000400020001000080004000200010000800040002000100008000400028001000080004000200010000a0005000280014000a00040002000100008000400020001000080004)
def vgKey268 : Nat → List W → Nat := vx (vr 16) vg6
def vgTree268 : va0 := vu 17 36 6 vg6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK268 : vao 65535 1733 vgTree268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU268 : V 65535 1733 [15,240,3840,4369,8738,18568] 9 := vg (Q:=1733) (M:=65535) (A:=[15,240,3840,4369,8738,18568]) (K:=9) (target:=1733) (ngoal:=63802) (m60:=vd7) (guard:=vj2) (binit:=160840662263970) (lanes:=[(46967,7),(56797,7),(61166,7),(61695,7),(65295,7),(65520,7),(45175,5),(46855,5)]) (v2 vgKey268 vgTreeOK268) (by decide +kernel) (bc (vb 0xf0520910df1151581971e121b25e29d2e430934c0303cb09605948110219c1443063e224832b3f136d vi6 rfl) (bc (vb 0xf05f0910d211b15919d1de2152612972d830936d00c3cb0960e44813023e24841456c732b3f14b0 vi6 rfl) (bc (vb 0x130550970d811915b19d1de21f24f2912d232b34924c3cb3e22645436c736d80a3f1830 vi6 rfl) (bc (vb 0x21f2612a22e430934a38b3cc32b36d3b03f1 vi7 rfl) (bc (vb 0x4411f1641a21e12052482872c630934b38a3cc32b3ad3703f138e vi7 rfl) (bc (vb 0x2105f0a20e41062022412832c430a34938b3cc36b32d3b03f134d vi7 rfl) (bc (vb 0x1d05909e0d81411861d622d2612a22f132335f3b03e449b5021c349c48734932b3cc vgU264 rfl) (bc (vb 0xf0520910d811915f19c1e121b25e29d2e430934c0303cb0960554813063e224832b3f136d vgU266 rfl) vc)))))))) (by decide +kernel)
lemma vgU281 : V 460064448 442761344 [7077888,452984832,17039424,136315392,272630784] 7 := va (Q:=442761344) (M:=460064448) (A:=[7077888,452984832,17039424,136315392,272630784]) (K:=7) (target:=442761344) (ngoal:=17303104) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU282 : V 20724843712 306446464 [4980736,318767104,20401094656,veu,vhj] 7 := va (Q:=306446464) (M:=20724843712) (A:=[4980736,318767104,20401094656,veu,vhj]) (K:=7) (target:=306446464) (ngoal:=20418397248) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU283 : V 7079616 6553728 [7077888,262208,2097664,4195328] 5 := va (Q:=6553728) (M:=7079616) (A:=[7077888,262208,2097664,4195328]) (K:=5) (target:=6553728) (ngoal:=525888) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk6 : V 637689894 570449952 [38,veo,33562626,537002016] 6 := va (Q:=570449952) (M:=637689894) (A:=[38,veo,33562626,537002016]) (K:=6) (target:=570449952) (ngoal:=67239942) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk7 : V 29451093696 9032695936 [7077888,452984832,28991029248,veu,vhi,vhj] 10 := va (Q:=9032695936) (M:=29451093696) (A:=[7077888,452984832,28991029248,veu,vhi,vhj]) (K:=10) (target:=9032695936) (ngoal:=20418397760) (m60:=vc7) (guard:=vj2) (binit:=156373896800418) (lanes:=[(vej,8),(460064448,8),(20724843712,8),(7079616,6),(27924104832,8),(29444015808,8),(187433664,7),(323749056,7)]) (by decide +kernel) (bc (vl rfl vgU9) (bc (vl rfl vgU281) (bc (vl rfl vgU282) (bc (vl rfl vgU283) (bc (vl rfl vl7) (bc (vb 0x70630cb14801f1622640e065c65e71a vjt rfl) (bc (vb 0x590871531cf25b35c45455e64e vk6 rfl) (bc (vb 0x590871531cf29b35d45459e64e vk6 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk8 : V vhq 5104730112 [vcf,vda,vet,vb5,vhv] 8 := va (Q:=5104730112) (M:=vhq) (A:=[vcf,vda,vet,vb5,vhv]) (K:=8) (target:=5104730112) (ngoal:=52706672640) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(40358903808,8)]) (by decide +kernel) (bc (vb 0x5909b15e1d32152d87a0 vgU1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU294 : V 49392126894 12884902048 [46,2944,vfn,4294967556,8589935112] 8 := va (Q:=12884902048) (M:=49392126894) (A:=[46,2944,vfn,4294967556,8589935112]) (K:=8) (target:=12884902048) (ngoal:=36507224846) (m60:=vdx) (guard:=32) (binit:=32) (lanes:=[(40802191782,8)]) (by decide +kernel) (bc (vl rfl vgU1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU297 : V 56922210357 4299423776 [53,vcf,1074003969,4296015876,17184063504] 8 := va (Q:=4299423776) (M:=56922210357) (A:=[53,vcf,1074003969,4296015876,17184063504]) (K:=8) (target:=4299423776) (ngoal:=52622786581) (m60:=vdx) (guard:=32) (binit:=32) (lanes:=[(39738146853,8)]) (by decide +kernel) (bc (vb 595050894296992 vgU1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU298 : V 57811402805 5104730144 [53,vcf,vda,vfz,ves,vji] 10 := va (Q:=5104730144) (M:=57811402805) (A:=[53,vcf,vda,vfz,ves,vji]) (K:=10) (target:=5104730144) (ngoal:=52706672661) (m60:=vd7) (guard:=vcu) (binit:=8788065) (lanes:=[(56720621620,9),(vhq,9),(40358903845,9),(56922210357,9)]) (by decide +kernel) (bc (vb 79684195171604748259 vgU0 rfl) (bc (vl rfl vk8) (bc (vb 0x90550db1611d32592df5e0762 vgU294 rfl) (bc (vl rfl vgU297) vc)))) (by decide +kernel)
lemma vkd : V 53687299250 73888 [3200,204800,vft,2147491970,vh0] 7 := va (Q:=73888) (M:=53687299250) (A:=[3200,204800,vft,2147491970,vh0]) (K:=7) (target:=73888) (ngoal:=53687225362) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU304 : V vjj 4567859200 [5505024,352321536,vet,vb5,vhv] 6 := va (Q:=4567859200) (M:=vjj) (A:=[5505024,352321536,vet,vb5,vhv]) (K:=6) (target:=4567859200) (ngoal:=18338545664) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg7 : vo := (0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001,0x5960005805555405405555405400004804800005c05c00000c00c01c01c01c01801801800175c05c05805805805c00005c05555405405550005401c00001c05800005805555400001800001805555405400030c00c05550000005405400005140000005005000001401400000030c00000004804800000c00c0540540000140140000500500000,0x160000000005400000005400000004004000000c00c00000400400001c00000001800000005c00000005800000400000400005400000550000400400000400800000800005400000800000800005400000000c00000410000000400400004100000004004000000400400000000c0000000080080000080080000540000000140000000500000,0x160005800155400000150000000004800000004804800000c00000400400400800800800010400400800800800800000800150000004100004000800000804000004000550400001800000000550400400020800804100000004004000005000000005000000001400000000020800000004800000000c0000040040000040040000400400000,0x820000800410400400155405400000000000005c00000000000000800800801800000000020800804004004004000004000410400405400000001c0000000580000000410400000000000000410400400000000000540000000540000000000000000000000000000000000000000000000000000000000000400400000000000000000000000,0x4100004004104004000410400400000000000000000000000000001c00000000000000000104004005800000005c0000000410400400000000000000000000000000000540000000000000000540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x540000000410400400000000000000000000000000000000000000000000000017000000000000000000000000540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000000006000000006000000003000000006000000003000000006000000004000000006000000006000000005000000006000000004000000004000000004000000006000000003000000006000000003000000004000000004000000003000000003000000003000000003000000003000000003000000004000000003000000003)
def vgKey306 : Nat → List W → Nat := vx (vr 35) vg7
def vgTree306 : va0 := vu 36 30 5 vg7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK306 : vao 25087968704 4601413760 vgTree306 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU306 : V 25087968704 4601413760 [6029312,vfs,vhs,veu,2181562496,vhj] 10 := vg (Q:=4601413760) (M:=25087968704) (A:=[6029312,vfs,vhs,veu,2181562496,vhj]) (K:=10) (target:=4601413760) (ngoal:=20486554944) (m60:=vd7) (guard:=vcu) (binit:=9316514) (lanes:=[(7518028224,8),(23628088704,8),(25081939392,8),(vjj,7)]) (v2 vgKey306 vgTreeOK306) (by decide +kernel) (bc (vb 0x5f0871530a01e12242d51484c9 vgU1 rfl) (bc (vb 0x6308b1571e12240a02d54c9148 vgU1 rfl) (bc (vb 0x5b1091611a31d12c735a1dd4594607a4 vkd rfl) (bc (vb 19819280031 vgU304 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vke : V 13315250 4268192 [3200,204800,532610,vcu,vcw] 8 := vb 0x6009812416120b20c35a41e45b4c2586 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vk9 : V vjl 4268192 [3200,204800,vcw,vft,vfx,vhx] 9 := va (Q:=4268192) (M:=vjl) (A:=[3200,204800,vcw,vft,vfx,vhx]) (K:=9) (target:=4268192) (ngoal:=53696138258) (m60:=vko) (guard:=32) (binit:=32) (lanes:=[(13315250,9)]) (by decide +kernel) (bc (vl rfl vke) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU310 : V 14380470 4284576 [3456,221184,vb6,532610,1065220,vcu] 9 := va (Q:=4284576) (M:=14380470) (A:=[3456,221184,vb6,532610,1065220,vcu]) (K:=9) (target:=4284576) (ngoal:=10095894) (m60:=vd7) (guard:=32) (binit:=32) (lanes:=[(13315250,9)]) (by decide +kernel) (bc (vl rfl vke) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU313 : V 57996217782 4299161760 [3456,vb6,vcv,vho,4296016132,vjn] 9 := va (Q:=4299161760) (M:=57996217782) (A:=[3456,vb6,vcv,vho,4296016132,vjn]) (K:=9) (target:=4299161760) (ngoal:=53697056022) (m60:=281474976710655) (guard:=32) (binit:=32) (lanes:=[(14159286,9)]) (by decide +kernel) (bc (vb 0x50580a400c18b1d321f1d7520 vj8 rfl) vc) (by decide +kernel)
lemma vi8 : V 57982062006 4294967456 [3456,vcv,vfn,4294967556,34359740448] 6 := va (Q:=4294967456) (M:=57982062006) (A:=[3456,vcv,vfn,4294967556,34359740448]) (K:=6) (target:=4294967456) (ngoal:=53687094550) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkf : V 41439725952 4865392768 [2432,veo,2181038208,4362076416] 6 := va (Q:=4865392768) (M:=41439725952) (A:=[2432,veo,2181038208,4362076416]) (K:=6) (target:=4865392768) (ngoal:=36574333184) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkg : V 57982283190 4295057568 [3456,221184,vcv,2147491970,4294983940,vh0] 9 := va (Q:=4295057568) (M:=57982283190) (A:=[3456,221184,vcv,2147491970,4294983940,vh0]) (K:=9) (target:=4295057568) (ngoal:=53687225622) (m60:=vd7) (guard:=vc2) (binit:=579475617) (lanes:=[(53687299250,8),(57982062006,7),(55834791220,8),(208050,7),(55834787892,7)]) (by decide +kernel) (bc (vl rfl vkd) (bc (vl rfl vi8) (bc (vb 77381167667179569999 vkd rfl) (bc (vb 0x6012416120b20c35a41e45b vkf rfl) (bc (vb 0xa01241611c62052e339a41e45b vkf rfl) vc))))) (by decide +kernel)
def vh9 : va0 := (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (196656,3,[131104,196608])) (.leaf (12582960,3,[8388640,12582912]))) (.branch 120 (.leaf (13844532,6,[212992,1064964,8519712,vgNc])) (.leaf (12779568,4,[196608,8519712,12582912])))) (.branch 240 (.branch 200 (.leaf (13312050,6,[204800,532482,8519712,vcw])) (.leaf (13107250,4,[524290,8388640,vcw]))) (.branch 280 (.leaf (13631540,4,[1048580,8388640,vgNc])) (.branch 320 (.leaf (199728,4,[3072,133152,196608])) (.leaf (13847860,6,[212992,1068292,vcu,vgNc])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (51539804208,4,[196608,34359869472,51539607552])) (.leaf (55834787892,6,[212992,4294983684,34359869472,vgNe]))) (.branch 480 (.leaf (208050,6,[3200,8322,133152,204800])) (.leaf (196656,3,[65552,196608])))) (.branch 600 (.branch 560 (.leaf (12582960,3,[4194320,12582912])) (.leaf (12779568,4,[196608,4259856,12582912]))) (.branch 640 (.leaf (13631540,5,[1048580,5242900,vgNc])) (.branch 680 (.leaf (13844532,6,[212992,1064964,5324820,vgNc])) (.leaf (13107250,5,[524290,4718610,vcw]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (13312050,6,[204800,532482,4792338,vcw])) (.leaf (199728,4,[3072,66576,196608]))) (.branch 840 (.leaf (12586032,4,[3072,4195344,12582912])) (.leaf (12782640,5,[3072,196608,4260880,12582912])))) (.branch 960 (.branch 920 (.leaf (13634868,5,[1051908,5244180,vgNc])) (.leaf (13847860,6,[212992,1068292,5326100,vgNc]))) (.branch 1000 (.leaf (13844532,6,[212992,1064964,5324820,8519712,vgNc])) (.branch 1040 (.leaf (147492,3,[131104,147456])) (.leaf (149796,4,[2304,133152,147456])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (9584676,4,[147456,8519712,9437184])) (.leaf (9586980,5,[2304,147456,vcu,9437184]))) (.branch 1200 (.leaf (147492,3,[16388,147456])) (.leaf (139298,3,[8194,139264])))) (.branch 1320 (.branch 1280 (.leaf (21480079360,3,[vgn,vhu])) (.leaf (vjk,3,[vgn,23622844416]))) (.branch 1360 (.leaf (12779568,5,[196608,196656,8519712])) (.branch 1400 (.leaf (139298,3,[131104,139264])) (.leaf (2210,3,[130,2176]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK320 : vao vhy vhz vh9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vla : V vhy vhz [3456,221184,vb6,vcv,vfx,4296032516,vhx] 11 := vg (Q:=vhz) (M:=vhy) (A:=[3456,221184,vb6,vcv,vfx,4296032516,vhx]) (K:=11) (target:=vhz) (ngoal:=53697187094) (m60:=0x7ffffffffffffffffffffff) (guard:=vdk) (binit:=35995916386) (lanes:=[(13315250,9),(vjl,10),(55848422708,10),(57996435510,10),(57996217782,10),(57982283190,10)]) (v2 (vif vh9) vgTreeOK320) (by decide +kernel) (bc (vl rfl vke) (bc (vl rfl vk9) (bc (vb 0x431e12202a32e434f4d5 vk9 rfl) (bc (vb 0x431e12202a32e434f4d5 vgU310 rfl) (bc (vl rfl vgU313) (bc (vl rfl vkg) vc)))))) (by decide +kernel)
lemma vlb : V 65535 711 vgA3 8 := va (Q:=711) (M:=65535) (A:=vgA3) (K:=8) (target:=711) (ngoal:=64824) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkh : V 65535 709 vgA3 8 := va (Q:=709) (M:=65535) (A:=vgA3) (K:=8) (target:=709) (ngoal:=64826) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU328 : V vgNa 11351 vgA7 10 := va (Q:=11351) (M:=vgNa) (A:=vgA7) (K:=10) (target:=11351) (ngoal:=1037224) (m60:=0xffffffffffffffffffffffff) (guard:=vcu) (binit:=8788065) (lanes:=[(900027,9),(978670,9),(1048335,9),(1048560,9)]) (by decide +kernel) (bc (vb 0xe05108f0d210814b1a110c20224515d2463140170b13d82200ef4a432351e0073d360968a6956b078162b78d799783 vib rfl) (bc (vb 0x310490880c711314c0cb08a05b0860c50843183433823c143044e44d4cf52159945c59e4df4517225a44d54ee7178ab8924ef4e34d0 vkp rfl) (bc (vb 0x1131551971d82052462872c830934a38b3cc40d44e40f4d045b41d4de61f4614234e462b46f4304f1611 vlb rfl) (bc (vb 0x2b0700910d21011421831c42052462872c830934a38b3cc38d3ce48f4d051b59d5de61f5215a35e461352f5955f16176184d9 vkh rfl) vc)))) (by decide +kernel)
lemma vgU341 : V 187478731 170176640 [11,704,45056,vdi,17043521,136348168] 8 := va (Q:=170176640) (M:=187478731) (A:=[11,704,45056,vdi,17043521,136348168]) (K:=8) (target:=170176640) (ngoal:=17302091) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU343 : V 732868608 vgk [176128,vc3,vc8,136347648,vc9] 7 := va (Q:=vgk) (M:=732868608) (A:=[176128,vc3,vc8,136347648,vc9]) (K:=7) (target:=vgk) (ngoal:=25821184) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlc : V 187478720 170176640 [704,45056,vdi,17043520,136348160] 7 := vb 0x1981de25231635c4d9 vgU343 rfl
set_option maxRecDepth 10000 in
lemma vgU347 : V 23997277568 4601241728 [1408,5767168,vfw,vdj,2181570688,4363141376] 9 := va (Q:=4601241728) (M:=23997277568) (A:=[1408,5767168,vfw,vdj,2181570688,4363141376]) (K:=9) (target:=4601241728) (ngoal:=19396035840) (m60:=vfg) (guard:=32) (binit:=32) (lanes:=[(23628178816,9)]) (by decide +kernel) (bc (vb 0x491231611c62852e035e39a41d4d8514 vdc rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU350 : V 920346678 843145248 [54,221184,vb6,34086914,ver,vd6] 9 := va (Q:=843145248) (M:=920346678) (A:=[54,221184,vb6,34086914,ver,vd6]) (K:=9) (target:=843145248) (ngoal:=77201430) (m60:=vc7) (guard:=vcu) (binit:=9050209) (lanes:=[(852172850,8),(886259764,8),(920346624,8),(872628276,7)]) (by decide +kernel) (bc (vl rfl vj6) (bc (vl rfl vj7) (bc (vl rfl vfk) (bc (vl rfl vi3) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU355 : V 732871360 707047552 [2752,176128,vc3,17043520,136348160,vfy] 9 := va (Q:=707047552) (M:=732871360) (A:=[2752,176128,vc3,17043520,136348160,vfy]) (K:=9) (target:=707047552) (ngoal:=25823808) (m60:=vei) (guard:=vcu) (binit:=8788065) (lanes:=[(187478720,8),(596523200,8),(715827840,8),(721599168,8)]) (by decide +kernel) (bc (vl rfl vlc) (bc (vb 0x1951d72d830f3514a14e32e461b65d vkq rfl) (bc (vb 0x1de2522d835a3963ce41c25425b50c5883dd vfk rfl) (bc (vb 0x1951d72542d830f3513ce61b65d6da vfk rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU356 : V 732871403 707047584 [43,2752,176128,vc3,17043521,136348168,vc2] 11 := va (Q:=707047584) (M:=732871403) (A:=[43,2752,176128,vc3,17043521,136348168,vc2]) (K:=11) (target:=707047584) (ngoal:=25823819) (m60:=0xfffffffffffffffffffffffff) (guard:=vj2) (binit:=147439273785506) (lanes:=[(187478731,9),(715655850,9),(187478720,8),(596520995,9),(715827882,10),(596523235,10),(721599211,10),(732871360,10)]) (by decide +kernel) (bc (vl rfl vgU341) (bc (vb 0x450c21d725428a2d854865d6da vdc rfl) (bc (vl rfl vlc) (bc (vb 0x304530f3514a14e35e461b65d vf8 rfl) (bc (vb 0x630e01611d721825428a2d535d39e3da41045b5486ce vgU347 rfl) (bc (vb 0x30451951d72d830f3514a14e32e461b65d vkw rfl) (bc (vb 0x30450c21951d72542d830f3513ce61b65d6da vgU350 rfl) (bc (vl rfl vgU355) vc)))))))) (by decide +kernel)
lemma vki : V 65535 3241 vgA3 8 := va (Q:=3241) (M:=65535) (A:=vgA3) (K:=8) (target:=3241) (ngoal:=62294) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi9 : V vgNa 51858 vgA7 10 := va (Q:=51858) (M:=vgNa) (A:=vgA7) (K:=10) (target:=51858) (ngoal:=996717) (m60:=0x7ffffffffffffffffffffff) (guard:=vdk) (binit:=35995916385) (lanes:=[(900027,9),(978670,9),(987135,9),(1044735,9),(1048335,9),(1048560,9)]) (by decide +kernel) (bc (vb 0x4305e0c21041951c520724929b2c830a34c3a13cb40d46d48e4cf41956b41265f3e26e449a7ee4f13d66e03d13d46d0 vkp rfl) (bc (vb 0x190430410c211314c18a1cb21b1891c71483153463843c542d44d3ce4cf45e56b4d265f3e26e44da4e17ee4f13d66d43d13e0 vkp rfl) (bc (vb 0x200408110a14c1891cb1861083153603933d640e44d4d045f4db61c6614e262475a46b42d76e4f1614451759 vlw rfl) (bc (vb 0x904a08c0cb1011421841c311d15a1a01dc3053463883c740d44f48e4d05135555965d46176186a34644227ab62f8304316a145f451b12b596ad vkh rfl) (bc (vb 0x440821131541951d62052482862c730934c38a3cb40d44e40f45c41b61f66142246475a62b7ed76e431460611759 vlw rfl) (bc (vb 0x1b05c09f0e01011421831c42052462872c830934a38b3cc40d44e48f4d051355461565642146262b66d42e471611652 vki rfl) vc)))))) (by decide +kernel)
lemma vgU377 : V 255 225 [7,56,18,100] 5 := va (Q:=225) (M:=255) (A:=[7,56,18,100]) (K:=5) (target:=225) (ngoal:=30) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vf9 : V 2047 1953 [7,56,448,146,804] 8 := va (Q:=1953) (M:=2047) (A:=[7,56,448,146,804]) (K:=8) (target:=1953) (ngoal:=94) (m60:=1073741823) (guard:=2080) (binit:=2210) (lanes:=[(1599,6),(1901,6)]) (by decide +kernel) (bc (vb 0x1a01e122224728826e2b1 vgU377 rfl) (bc (vb 0x1e0490920d911514d19b1e104f25129d15606226e08a4c41a02b1008 vku rfl) vc)) (by decide +kernel)
lemma vkj : V 637692326 570450080 [38,2432,veo,33562754,537004064] 8 := va (Q:=570450080) (M:=637692326) (A:=[38,2432,veo,33562754,537004064]) (K:=8) (target:=570450080) (ngoal:=67242246) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vld : V 647651366 570449952 [38,9961472,veo,34086914,vd6] 7 := va (Q:=570449952) (M:=647651366) (A:=[38,9961472,veo,34086914,vd6]) (K:=7) (target:=570449952) (ngoal:=77201414) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU393 : V 11998593728 8760066176 [vdi,184549376,vfp,veu,vhi] 8 := va (Q:=8760066176) (M:=11998593728) (A:=[vdi,184549376,vfp,veu,vhi]) (K:=8) (target:=8760066176) (ngoal:=3238527552) (m60:=vdu) (guard:=32) (binit:=32) (lanes:=[(vej,8)]) (by decide +kernel) (bc (vl rfl vgU9) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU394 : V 51266718656 13591904384 [12320768,vfv,50465865728,veu,4363124992,vhi,34904999936] 11 := va (Q:=13591904384) (M:=51266718656) (A:=[12320768,vfv,50465865728,veu,4363124992,vhi,34904999936]) (K:=11) (target:=13591904384) (ngoal:=37674814272) (m60:=0xffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=622497548494055650) (lanes:=[(42540468672,9),(vej,8),(732695232,9),(50163878784,9),(15036056448,8),(255591360,8),(783813504,8),(16357786560,8),(46892321472,8),(11998593728,9)]) (by decide +kernel) (bc (vl rfl vk1) (bc (vl rfl vgU9) (bc (vb 0x590871531cf21825b2c935c1d64541de64e vkj rfl) (bc (vb 0x4a0a41611cf20305b2c935c1e246064e748 vkj rfl) (bc (vb 110701119370556770 vgU9 rfl) (bc (vb 0x590871531cf21525b35c44a4d221855e64e vld rfl) (bc (vb 0x150580d41561e221f2642e061b65c65e vjt rfl) (bc (vb 0x4a0891611951cf05b35c4604d95df64e762 vld rfl) (bc (vb 0x704a0cc14801f1620640e065c65e vjt rfl) (bc (vl rfl vgU393) vc)))))))))) (by decide +kernel)
lemma vgU398 : V vin 5104549888 [212992,vgNc,vgNd,vgNf,17452564480] 7 := va (Q:=5104549888) (M:=vin) (A:=[212992,vgNc,vgNd,vgNf,17452564480]) (K:=7) (target:=5104549888) (ngoal:=51616284672) (m60:=vdu) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU401 : V 38168309795 570437664 [143360,587202560,37580963840,2181046274,vhh] 6 := va (Q:=570437664) (M:=38168309795) (A:=[143360,587202560,37580963840,2181046274,vhh]) (K:=6) (target:=570437664) (ngoal:=37597872131) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vle : V 391906752 306446464 [6029312,vfs,17039424,34078848,272630784] 6 := va (Q:=306446464) (M:=391906752) (A:=[6029312,vfs,17039424,34078848,272630784]) (K:=6) (target:=306446464) (ngoal:=85460288) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlf : V 46892318763 9294577696 [vfj,vhm,vgl,8724152328,vgm] 6 := va (Q:=9294577696) (M:=46892318763) (A:=[vfj,vhm,vgl,8724152328,vgm]) (K:=6) (target:=9294577696) (ngoal:=37597741067) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU407 : V vjg 5100355584 [212992,vgNd,vfo,17448370176] 5 := va (Q:=5100355584) (M:=vjg) (A:=[212992,vgNd,vfo,17448370176]) (K:=5) (target:=5100355584) (ngoal:=51606847488) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg8 : vo := (0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x10c20430a38c08e3534814d2aeb02b014d205200b2c02c053481480003003000140140000c00c0534814d20030030d4d205348b2c02c0560015d6aeb02b0158005758b2c02c047180000028000a11000451008400210108004228a00a000000451000c00c00000114400a00a010c20000030c0000,0x420000000000230148000002b000000520000002402401040040000000300010010000040040000000520000000c0520000002c00000000005602b000001000041002c000001180000020000800000011000000210100004000a0000000000110008008000000044002002000420000000c0000,0x4200108084086111480452082002000520520002c000041001000002002000140000000c0000014800000000030c4100114820800800400010408200200400011582080080041000000280000010000410080002001080000082002000000410000c00000000010400a00001040000002080000,0x10400410008c00004100104028a00a00410010002080080414810000000000000000000000000010400410002002090400410082002001000041022b008010000410082c0200410000000000000110000000000000000000000280000000000000000000000000000000000000000000000000000,0x10c200000208008252000000820020010400400082002005200000000000000000000000000000410010400000000148000000b080080400010408200200158000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2080082000000000ac0000000000000000000000000000000000000000000000000000520000000000000000000000000000056000000ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2800000070000000c0000001c000000280000005000000080000000c0000001800000030000000c000000140000003000000050000000c0000001c000000300000005000000080000000c0000002000000030000000600000010000000180000003000000060000000c000000180000003)
def vgKey410 : Nat → List W → Nat := vx (vr 30) vg8
def vgTree410 : va0 := vu 31 30 5 vg8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK410 : vao 732695275 707002528 vgTree410 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU410 : V 732695275 707002528 [43,vc3,vfj,34078850,136315400,545261600] 10 := vg (Q:=707002528) (M:=732695275) (A:=[43,vc3,vfj,34078850,136315400,545261600]) (K:=10) (target:=707002528) (ngoal:=25692747) (m60:=vei) (guard:=vj2) (binit:=147647613515938) (lanes:=[(9177315,8),(732695232,8),(596379840,7),(187433675,7),(698616425,7),(721423083,7),(187433664,6),(596379875,9)]) (v2 vgKey410 vgTreeOK410) (by decide +kernel) (bc (vb 0xc0490941481a4161058020486 vgU1 rfl) (bc (vb 0x1a41de2522d839641c4a14db50c58862365d vgU398 rfl) (bc (vb 0x1a41de2184a14db620 vkf rfl) (bc (vb 0x1f0640e014818124231335645465e6da vgU401 rfl) (bc (vb 0x70d91530091c625b2842d54d855a59e6dd vle rfl) (bc (vb 0x1f0640e01621811c62422c465e6da vlf rfl) (bc (vb 0x1a41e126339a41c45949e4db55d vgU407 rfl) (bc (vb 0x1f0591531a41de2d81614db50c58806365d vk8 rfl) vc)))))))) (by decide +kernel)
lemma vgU414 : V 53448278065 809762848 [49,12845056,822083584,vfz,vji] 7 := va (Q:=809762848) (M:=53448278065) (A:=[49,12845056,822083584,vfz,vji]) (K:=7) (target:=809762848) (ngoal:=52638515217) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU416 : V 23628178838 4299251840 [1408,90112,5767168,vdj,vfx,4296032516] 7 := va (Q:=4299251840) (M:=23628178838) (A:=[1408,90112,5767168,vdj,vfx,4296032516]) (K:=7) (target:=4299251840) (ngoal:=19328926998) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU418 : V 65535 1047 [15,240,3840,4642,9284,18568] 7 := va (Q:=1047) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=7) (target:=1047) (ngoal:=64488) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU420 : V 65535 1185 [15,240,3840,4642,9284,18568] 7 := va (Q:=1185) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=7) (target:=1185) (ngoal:=64350) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU423 : V 44034165353 8592293920 [41,10747904,44023414784,vhn,vjn] 6 := va (Q:=8592293920) (M:=44034165353) (A:=[41,10747904,44023414784,vhn,vjn]) (K:=6) (target:=8592293920) (ngoal:=35441871433) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg9 : vo := (0x200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0xe1ffe37077183bb81ddc06eee0255501bbb8142eec01fe000dd0005d800264060ee01033000585801dc0006600090912828003fc001ba007070003b80141400a0a00077000484802ec00132000330,0x1e000070000380001c0000e0000500003800002c001e0000d000058000240000e000030001010001c00006000808000280008800088000070001100001400808000220000048008800110000220,0x1fe000770003b801c0000e0000500003b80002c000440004400011000220000ee000330004040008800044000900028280011000110002020003a00101000a00000440004040022000120000300,0x2044417022081110088800ee000550003800002c0000880008800044000000020440102200058000110000000000001202000220001a000404000000000000000000070000000002c000000000000,0x41e8824044103a2011100244402444009110040888011000000000000000000408800000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000,0x81110000000000001dc004888000000122201022200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xe00005000028000180000c00005000030000180000a000040000200000c0000a000040000200001000006000030000200001400008000040000180000c0000600004000018000100000600003)
def vgKey425 : Nat → List W → Nat := vx (vr 20) vg9
def vgTree425 : va0 := vu 21 30 5 vg9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK425 : vao vgNa 18967 vgTree425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU425 : V vgNa 18967 [15,240,3840,61440,74274,148548,297096] 10 := vg (Q:=18967) (M:=vgNa) (A:=[15,240,3840,61440,74274,148548,297096]) (K:=10) (target:=18967) (ngoal:=1029608) (m60:=0x7ffffffffffffffffffffff) (guard:=vj2) (binit:=156373896276065) (lanes:=[(974301,9),(987135,9),(854971,8),(751479,8),(1044735,8),(1048560,8),(751472,7),(921053,7)]) (v2 vgKey425 vgTreeOK425) (by decide +kernel) (bc (vb 0x1104f08e0d21171551941d820525a2822c630b0ad3083cc02c0e04a41a33c721332160969f7706810db3033f16100cd759 vib rfl) (bc (vb 0x200310a14b1891cc1861073153603933d840e44d4d045d4de61f6616a345a4e462b4304516946b162daef612 vlb rfl) (bc (vb 0x1e05d08f0d91061951c121825729b2d33303600a13f142346d2df4e425a2080c904e0cc0d242c4d0314 vgU414 rfl) (bc (vb 0x1104e08f0d21171541951d820b2482de3230600a13e40020c34b014515325a61b7817ac0ed31f171 vgU416 rfl) (bc (vb 0x21925a29b2de30934a38b3cc40d44e48f4d041f4604a14e442c46d4b04f1 vgU418 rfl) (bc (vb 0x2c06d0b00d21011421831c42052462872c830934a38b3cc40d3ce48f4d051b5de61f6605215e46136545f1658 vgU420 rfl) (bc (vb 0xd04e08f0d210610c1a41d82022482a011e0030213d540b0e34b04c53c725a61b62c7814190ed4b1 vi8 rfl) (bc (vb 0x1604e0930d812215419f1e420425a2812c63150603a13d242c3c708c08a32d28d2086090b168b7703db38310f610745 vgU423 rfl) vc)))))))) (by decide +kernel)
lemma vgU460 : V 32767 2680 [4111,12032,273,546,1092,2184] 8 := va (Q:=2680) (M:=32767) (A:=[4111,12032,273,546,1092,2184]) (K:=8) (target:=2680) (ngoal:=30087) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU463 : V 65535 3164 vgA4 8 := va (Q:=3164) (M:=65535) (A:=vgA4) (K:=8) (target:=3164) (ngoal:=62371) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU467 : V 65535 1144 vgA4 8 := va (Q:=1144) (M:=65535) (A:=vgA4) (K:=8) (target:=1144) (ngoal:=64391) (m60:=vfq) (guard:=2080) (binit:=2145) (lanes:=[(61432,7),(63195,7)]) (by decide +kernel) (bc (vb 0xd111d15718f1db21525229e2d832534918c3cb0cd2594874c836815315467116910e3da vi6 rfl) (bc (vb 0x20060960c310700f1011c52132442882d530a3493cc35c4de3eb5d462d6706b15da9189d9a1b3e83e53e9 vi7 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU469 : V vgNa 41336 [65551,134912,323584,4369,8738,17476,34952] 10 := va (Q:=41336) (M:=vgNa) (A:=[65551,134912,323584,4369,8738,17476,34952]) (K:=10) (target:=41336) (ngoal:=1007239) (m60:=0x7ffffffffffffffffffffff) (guard:=vcu) (binit:=8788065) (lanes:=[(913663,9),(983024,9),(1031099,9),(1013623,9)]) (by decide +kernel) (bc (vb 0x2132542952d830934a38b3cc40d46840e40f41b3de625669431611659 vgU460 rfl) (bc (vb 0x940da11115d1971c520f25b2952c331235e2183c61e530948c48b4b11933292473ce1cd9c8 vj9 rfl) (bc (vb 0x920c31041451a91c62072482952c930a34b39b3cc40d40e48f4d041a5de6284255f1614618 vgU463 rfl) (bc (vb 0xe91041451861d22072482892d830a34b38c3de40d40e48f4d051a49b6285254f1511614 vgU467 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU473 : V 4095 436 [259,524,1216,85,170] 8 := va (Q:=436) (M:=4095) (A:=[259,524,1216,85,170]) (K:=8) (target:=436) (ngoal:=3659) (m60:=vgNb) (guard:=2080) (binit:=2145) (lanes:=[(2879,7),(3571,7)]) (by decide +kernel) (bc (vb 0x1b04305a0c211e1941d62212602a82e43451c400a0262252f1 vkc rfl) (bc (vb 0x305b0080ca10611e18201a2210e62a02e43453ce4c75540160042a82252f1 vkc rfl) vc)) (by decide +kernel)
lemma vgU478 : V 255 99 [76,48,21,42] 6 := va (Q:=99) (M:=255) (A:=[76,48,21,42]) (K:=6) (target:=99) (ngoal:=156) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU480 : V 818085936 809566240 [196608,12582912,805306368,vd6] 5 := va (Q:=809566240) (M:=818085936) (A:=[196608,12582912,805306368,vd6]) (K:=5) (target:=809566240) (ngoal:=8519696) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU482 : V 2047 679 [568,448,73,146,292] 8 := va (Q:=679) (M:=2047) (A:=[568,448,73,146,292]) (K:=8) (target:=679) (ngoal:=1368) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1755,7),(1599,6)]) (by decide +kernel) (bc (vb 0x910c310415d1851c622324728825925b25f2a12692b1 vgU478 rfl) (bc (vb 0x1105709d0d211815e19f1e12232462853013823030d929b2b132924d vgU480 rfl) vc)) (by decide +kernel)
lemma vgU488 : V 732868608 vgk [176128,vc3,vc8,vdb,vc9] 7 := va (Q:=vgk) (M:=732868608) (A:=[176128,vc3,vc8,vdb,vc9]) (K:=7) (target:=vgk) (ngoal:=25821184) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlg : V 46903767040 9296982016 [176128,vc3,vhm,vch,vci,vcg] 9 := va (Q:=9296982016) (M:=46903767040) (A:=[176128,vc3,vhm,vch,vci,vcg]) (K:=9) (target:=9296982016) (ngoal:=37606785024) (m60:=vei) (guard:=2080) (binit:=2145) (lanes:=[(732868608,8),(46892494848,8)]) (by decide +kernel) (bc (vl rfl vgU488) (bc (vb 0x30f3d14e051f5a25e461b6dd vfk rfl) vc)) (by decide +kernel)
lemma vlh : V 32767 1729 vgA5 8 := va (Q:=1729) (M:=32767) (A:=vgA5) (K:=8) (target:=1729) (ngoal:=31038) (m60:=vko) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vli : V 65535 1735 vgA2 8 := va (Q:=1735) (M:=65535) (A:=vgA2) (K:=8) (target:=1735) (ngoal:=63800) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlj : V 32767 3313 vgA5 7 := va (Q:=3313) (M:=32767) (A:=vgA5) (K:=7) (target:=3313) (ngoal:=29454) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vha : vo := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x2a82a8c1ddcba1ba5d0dd3d5551f7740eeee079990399981fbb80f55407333300282814014dba1a009990181999dc1c0121203003183bb974374cee0e6dd0d2e0661682a8f99986cc0c2f0771682a8b819876666333030c3bb86155430666,0x20220008880808801011011110044400222001110008880088800444001111000808040040220200090000180044040020201001000888040440220201101020220080880888804404010110080880808804444022020011100111000444,0x88288011101011004044044440111000444008880011100111001110002222002800140000880800111008088088080120003000002220101100660605505040440202202018020c00020220402802018010060113010022202014010060,0x228000401c0201a00808810500022200088802090010180022200414002030000000000000132120090001800015414000000000008038040340088080880808060040280418004c808080701282209811022622230000403804144420622,0x22808881c009a000100d02500008340040e00490002180008380094000313310000000000041a000000000000081c0000000000001039113422040e0020d00260001280009911000000270440000000000046000000000838880000000000,0xc1998b81984d0003d5501340008e00000000000001380000000043000000000000009a000000000000011c0000000000000000000000008e0004d000000000000000000000000000000000000000000000000000000000000000000,0x20000180000c00006000028000140000a000040000200001400008000060000180000c0000e000040000200001c0000600003000030000180000e000070000180000c00008000030000200000c0000600004000018000100000600003)
def vgKey506 : Nat → List W → Nat := vx (vr 20) vha
def vgTree506 : va0 := vu 21 36 6 vha
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK506 : vao vgNa 27889 vgTree506 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU506 : V vgNa 27889 vgA8 10 := vg (Q:=27889) (M:=vgNa) (A:=vgA8) (K:=10) (target:=27889) (ngoal:=1020686) (m60:=0x7ffffffffffffffffffffffff) (guard:=vjh) (binit:=2442268121185) (lanes:=[(982799,9),(1013623,9),(1031099,9),(1039837,9),(724991,8),(913663,8),(722807,7)]) (v2 vgKey506 vgTreeOK506) (by decide +kernel) (bc (vb 0x12a1711901d12052462872c830934a38b38c3a744d48e4cf5215625a37e85145555967d27d3 vlh rfl) (bc (vb 0x804c0840a210714b10301120524914105730634a3823e330f44d48e4d05315525646146a06ed79569681949b81c49f9ab9e1a539a89aab67 vli rfl) (bc (vb 0x604a0a00c210800c1b110420529130734b3ae3c334f44d48e4d05a262165c69f66d6a34eb59a9939d2a574e8 vki rfl) (bc (vb 0x805f08408c10715610300b20625500210a3053573813c940f44e48d4d04b14d24e46206946ed42361181985b81c9ab9e1a539aab67 vli rfl) (bc (vb 0x3203613a23e340d44e4aa4cf4274684f1 vlj rfl) (bc (vb 0x430441471482202632a12e230934b38c3ca40d46a48e4cf4274a84f1492 vlj rfl) (bc (vb 0x608408b11e01a19c1d12242600a22d73153613963e31d945f4aa4c130338a1e74cf19010e4684cd4c8214231 vlf rfl) vc))))))) (by decide +kernel)
lemma vgU509 : V 65535 11980 vgA4 8 := va (Q:=11980) (M:=65535) (A:=vgA4) (K:=8) (target:=11980) (ngoal:=53555) (m60:=vc7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU512 : V 65535 7833 [4152,8640,19968,585,1170,2340] 8 := va (Q:=7833) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=8) (target:=7833) (ngoal:=57702) (m60:=vc7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU514 : V 32767 2838 vgA6 7 := va (Q:=2838) (M:=32767) (A:=vgA6) (K:=7) (target:=2838) (ngoal:=29929) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlk : V 32767 2898 vgA6 7 := va (Q:=2898) (M:=32767) (A:=vgA6) (K:=7) (target:=2898) (ngoal:=29869) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU518 : V 57982283190 4295057568 [54,3456,221184,2147491970,4294983940,vh0] 7 := va (Q:=4295057568) (M:=57982283190) (A:=[54,3456,221184,2147491970,4294983940,vh0]) (K:=7) (target:=4295057568) (ngoal:=53687225622) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhb : vo := (0x200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0xa82006ec36376031380d8cd860636183b6d80606d8d24124f03f009049ad86c0a05a00a2d33f1c0000b4edb605e1b6000a28005b440c3000a2d0036c0140b400c36006182a0800018600145a0002d,0x82000a416052030100900482001208012480002480241201009008008048240000a00005009040000140492004124000028000140041000005000600000140000600410020800008200000a00005,0x2020024c24126020280584984020600024900006d892002020120090002904c020120020901208000024203000a0960008200049000c3000a24002480100900041200600220000018000104800024,0x46000230001180008c00043000080c0020018c240004024000000818000a00000a000241000000049a40101800000000000040c00000000030001400000c0000000000000000000140000000,0x612081060004060000000080070000010c0000000000000107000000008c00046000000000000000000000000000000000000000000000000000000000000000000,0x230000000000000047000000000000000000000000238000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000030000180000c00006000050000300001400008000060000180001400008000040000300000c0000c000060000180000c00008000030000200001000008000030000180000c0000800003)
def vgKey521 : Nat → List W → Nat := vx (vr 20) vhb
def vgTree521 : va0 := vu 21 30 5 vhb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK521 : vao vgNa 95436 vgTree521 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU521 : V vgNa 95436 vgA9 10 := vg (Q:=95436) (M:=vgNa) (A:=vgA9) (K:=10) (target:=95436) (ngoal:=953139) (m60:=0x7ffffffffffffffffffffffff) (guard:=vjh) (binit:=2442268383329) (lanes:=[(913919,9),(982591,9),(1015800,9),(1039213,8),(1043894,8),(757759,8),(691775,7)]) (v2 vgKey521 vgTreeOK521) (by decide +kernel) (bc (vb 0x2542962d830a34b38c3cd40e46848f41c49e6654274a9671 vgU509 rfl) (bc (vb 0x50490810c608a0c21ad1f10d20872c330834c3843cd42738e48f4d051856161466b6a26db76e79679e9139dfa1aa25a28 vki rfl) (bc (vb 0x1a0680920c11021431841c52062472882c930a34b38c3e540d38e48f4d055c5de4275545e9498 vgU512 rfl) (bc (vb 0x670820c311e1441851d02062472962c830935c38a2cb40c44d48e4cf4256684944b1412a13 vgU514 rfl) (bc (vb 0x120410820d81031441a91c52062542872c831a34938a3cb40c40d48e56549e4286d64b16e76d13d3 vlk rfl) (bc (vb 0x30060e112002418f1ce21224928831a29c19e3c524b4a94e35685c42472505d64f1018901914 vgU518 rfl) (bc (vb 0x240600a10c61020c318e1d021224c28824931a19c39e2a342724b4a94c55685d45c45d626500a vi8 rfl) vc))))))) (by decide +kernel)
lemma vll : V 906194358 838951072 [54,221184,905969664,33562754,67125508,537004064] 8 := va (Q:=838951072) (M:=906194358) (A:=[54,221184,905969664,33562754,67125508,537004064]) (K:=8) (target:=838951072) (ngoal:=67243286) (m60:=vc7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlm : V 32767 10872 vgA6 7 := va (Q:=10872) (M:=32767) (A:=vgA6) (K:=7) (target:=10872) (ngoal:=21895) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vln : V 55834791220 4295049248 [52,3328,212992,4294983940,vh0] 6 := va (Q:=4295049248) (M:=55834791220) (A:=[52,3328,212992,4294983940,vh0]) (K:=6) (target:=4295049248) (ngoal:=51539741972) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU536 : V vfr 5104467968 [vgNd,vgNe,vb5,vhv] 5 := va (Q:=5104467968) (M:=vfr) (A:=[vgNd,vgNe,vb5,vhv]) (K:=5) (target:=5104467968) (ngoal:=51616153600) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhc : vo := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x31b0c001860aa2d05516830904154500aa280612000061b00d8600036c1810401b000006180186c0061b0301b001b600006c00618,0x9040010400209001048009040041000208001200000030018000000c00104003000000180000c0020b000030003000000c00208,0x12080018000824004120208000104000820041000004120048200024810100009000004100184800600020120009200004800600,0x218000000002028045000309000405008a00000000006000000000000000000000000000000000000000030000018000000000000,0x31b00000000aa29055160000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x280000c0000a000050000200001000008000030000200000c00006000030000180000c0000600003000020000100000600003)
def vgKey538 : Nat → List W → Nat := vx (vr 20) vhc
def vgTree538 : va0 := vu 21 20 5 vhc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK538 : vao vgNa 352980 vgTree538 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU538 : V vgNa 352980 vgA9 10 := vg (Q:=352980) (M:=vgNa) (A:=vgA9) (K:=10) (target:=352980) (ngoal:=695595) (m60:=0x7ffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=10289474131597409) (lanes:=[(1039213,9),(913919,9),(1015800,9),(1029851,8),(1043894,8),(691775,7),(757174,7),(964123,7),(623030,6)]) (v2 vgKey538 vgTreeOK538) (by decide +kernel) (bc (vb 0x510cd11d14e1841f020629421a3893c23c544b48844f5d26315e56993e976d8138a88d88d089e8e189b vky rfl) (bc (vb 0x30060c910800c18f10e0d225329401831b11a19e3c50e825d6043e531926918d vll rfl) (bc (vb 0x540930cc10814919e11a15b2462820c33123e541d3050d160432825926718d269 vll rfl) (bc (vb 0xa90c31041671851c62122472882d830934a39e3cb40c48e4cf41361466863191091165991a vlm rfl) (bc (vb 0x180480870e710414315e04a0692822c13123463853cd40e3cb48c4cf61466843191061165991a vlm rfl) (bc (vb 0x200640a10c210610318d1ce21224828c28919925a39e3e34274a94c55d41842715d33e59d89ca vi8 rfl) (bc (vb 0x430460c71210640cd1cf2122532890d935a1de3c52694e35c23651ce3c84f19d4 vln rfl) (bc (vb 0xc0490930e412114118d1ce0592462832581921cf1de3cb4271853d14e32540446681da18827104791092990a vln rfl) (bc (vb 0x630a10c71171550cd1dd21b2532942f10d935a3a73e441e46826929814c10828334521240f2863e5 vgU536 rfl) vc))))))))) (by decide +kernel)
lemma vgU542 : V 255 172 [76,48,21,42] 6 := va (Q:=172) (M:=255) (A:=[76,48,21,42]) (K:=6) (target:=172) (ngoal:=83) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU544 : V 604129572 536887328 [36,2304,603979776,537004064] 5 := va (Q:=536887328) (M:=604129572) (A:=[36,2304,603979776,537004064]) (K:=5) (target:=536887328) (ngoal:=67242244) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlo : V 2047 1432 [568,448,73,146,292] 8 := va (Q:=1432) (M:=2047) (A:=[568,448,73,146,292]) (K:=8) (target:=1432) (ngoal:=615) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1755,7),(1599,6)]) (by decide +kernel) (bc (vb 0x8c0c31041581851c621e24728825325625929c2682b1 vgU542 rfl) (bc (vb 0x305b0090c611e0cc1991dc01625228f0c72b12684840055d35c104a vgU544 rfl) vc)) (by decide +kernel)
lemma vlp : V 32767 1656 vgA5 7 := va (Q:=1656) (M:=32767) (A:=vgA5) (K:=7) (target:=1656) (ngoal:=31111) (m60:=vff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlq : V 65535 1692 [4152,8640,19968,585,1170,2340] 7 := va (Q:=1692) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=7) (target:=1692) (ngoal:=63843) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU557 : V 4095 114 [7,56,448,658,1316] 6 := va (Q:=114) (M:=4095) (A:=[7,56,448,658,1316]) (K:=6) (target:=114) (ngoal:=3981) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhd : vo := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x6060383b8613325c0cc2f0771783b800132000cc00555002828ddc1c5e0ee0505502802820154000cc000550242641201200099,0x4040003800022204044010110080880011000088000500020200880804044000500200200011000044000440002400200200011,0x60000808801110080880404401011000120000c00044400280011010080880404402800000154000c0000500040441200000090,0x20220412004c00008070020220000000000000500000000154140a0aa050000000002014000000000000240000000000000,0x38110613205c0c02702204038000000000000000000000041c00100e0000000000000000000000000000000000000000000,0x1380000000000000000000000009c0004e000000000000000000000000000000000000000000000,0x18000180000a000050000300001800006000030000200000c0000e000070000200000c0000800003000018000100000600003)
def vgKey559 : Nat → List W → Nat := vx (vr 20) vhd
def vgTree559 : va0 := vu 21 20 5 vhd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK559 : vao vgNa 13944 vgTree559 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU559 : V vgNa 13944 vgA8 10 := vg (Q:=13944) (M:=vgNa) (A:=vgA8) (K:=10) (target:=13944) (ngoal:=1034631) (m60:=0xffffffffffffffffffffffff) (guard:=vjh) (binit:=2442268387425) (lanes:=[(982799,9),(1039837,9),(724991,8),(913663,8),(1031099,8),(1044206,8),(723899,7)]) (v2 vgKey559 vgTreeOK559) (by decide +kernel) (bc (vb 0x20030041311501911d22062472882c530a34b38c32734d48e4cf5215625945e37e452856a5d7496 vlh rfl) (bc (vb 0x60580820ca1070311031cb2050d61c12c93083623843cc40e44d48f4d051f4a15a34e469773075b5124ab42f7534d599d9dea51a67 vkh rfl) (bc (vb 0x3213623a33e440d44e4aa4cf4274684f1 vlp rfl) (bc (vb 0x20031061072232612a22e430a34b3893cc40d46a48e4cf4274a84f1492 vlp rfl) (bc (vb 0xb10c31041451911c62072482972c930a34b3a33cc3cd44e48f4d051856146252456746849252a555496 vlq rfl) (bc (vb 0x310810c31111451841c622324b3173483873c934d44f48e4d05185614a25245674a84d252a555496 vlq rfl) (bc (vb 0x4409d04710214515120324628f2c931e3622923d84aa4cc52456f5b03f14d031680d8958979a19e3 vgU557 rfl) vc))))))) (by decide +kernel)
lemma vgU569 : V vgNa 2191 vgA1 7 := va (Q:=2191) (M:=vgNa) (A:=vgA1) (K:=7) (target:=2191) (ngoal:=1046384) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vel : V 65535 303 vgA0 6 := va (Q:=303) (M:=65535) (A:=vgA0) (K:=6) (target:=303) (ngoal:=65232) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vja : V 65535 188 vgA0 6 := va (Q:=188) (M:=65535) (A:=vgA0) (K:=6) (target:=188) (ngoal:=65347) (m60:=vfq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkk : V 4095 30 [67,140,304,533,1066] 4 := va (Q:=30) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=30) (ngoal:=4065) (m60:=vdx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU586 : V 65535 431 vgA0 6 := va (Q:=431) (M:=65535) (A:=vgA0) (K:=6) (target:=431) (ngoal:=65104) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vga : V vgNa 2479 vgA1 8 := va (Q:=2479) (M:=vgNa) (A:=vgA1) (K:=8) (target:=2479) (ngoal:=1046096) (m60:=0xffffffffffffffffffffffff) (guard:=vcu) (binit:=8788065) (lanes:=[(1012223,7),(1031743,7),(1040327,7),(1044472,7)]) (by decide +kernel) (bc (vb 0x25f2a02e230a34b38c3ea40d44e48f4d04274684a942b46c4ae4f1 vgU586 rfl) (bc (vb 0x1991da21c2472882c930a34b3a93cc40d44e48f4d041f4604e24274684ea42b46c4ae4f1 vel rfl) (bc (vb 0x20da11915c1851c42062482872c930a36938b3cc40e44d48f4d049f4604e24a74684ea4ab46c42e4f1491 vel rfl) (bc (vb 0x2c06e0b10c31091822412872c432734f3cd40a44c48b4d05536206626e47567a562966a6d47ab6da9df6306de9d19d26d96e8 vja rfl) vc)))) (by decide +kernel)
def vhe : vo := (0x4000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001,0x35dc1c070777035dc1c07077702dc1dccac0c02982a809609902c02ec0d0d0d0383b800b60bb036b4340ecee0026a42409609902b2a800a60aa032b0300cccc00,0x88080001110008808000111000404408c000010280002009000002c00000d000038000200b00080340040e00008024002009001028000200a00080300040c00,0x11010000222001101000022200101104240c00880a801409100002c0000d0000038000040b00023400008e00002240000409000228000040a00023000008c000,0x4001c010007004001c010007004001c8080802002200800880040044010101008088001001100404040202200040404010011008088002002201010100404400,0x141c1c0300770105c0402047400881c80000000000000000000080088040404010110002002201010100404400202020080088020220008008802020200808800,0x21c404040744025c01c050707025c01c0000000000000000000200220080808020220008008802020200808800000000000000000000000000000000000000000,0x1400000500000140000050000014000003000000c000003000001000000400000100000040000010000004000000c000003000000c000003000000c000003)
def vgKey598 : Nat → List W → Nat := vx (vr 25) vhe
def vgTree598 : va0 := vu 26 20 5 vhe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK598 : vao 33554431 51871 vgTree598 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU598 : V 33554431 51871 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vg (Q:=51871) (M:=33554431) (A:=[65551,131312,265984,585728,1052945,2105890,4211780,8423560]) (K:=10) (target:=51871) (ngoal:=33502560) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=0x20820820820820820820820820820) (binit:=0x218618618659658e38e38e38e38e2) (lanes:=[(25130871,8),(29077691,7),(29211403,7),(29277104,7),(30871005,7),(31317261,7),(31382992,7),(31919854,7),(32235758,7),(32435936,7),(20382515,5),(22761557,5),(23946758,5),(29342651,9),(31448541,9),(32501486,9),(32968703,9),(33288447,9),(33423119,9)]) (v2 vgKey598 vgTreeOK598) (by decide +kernel) (bc (vb 0xea1041451861d62072482892dc30a34b38c3e240d44e48f4d05115125935ee61465f6a05a16676a85a962d66b6ac5b165969a697 vgU569 rfl) (bc (vb 0xae0c31041451951c621925a29b2dc3073483a13c940a44b4a94cc54e5ad5cf4274684ea7ab7ec5f1853854856858 vel rfl) (bc (vb 0x20ae0c311a1591951dc20524429b2c63083473a13c940a46948b4cc54d5ad5cf4d04e74a856a7ab7ec5f18534d1852854858 vel rfl) (bc (vb 0x2c06e0b00f11031491951c61c224829b2c53013473a13c442744f48e4cd48a54c5ad5cb6106655e96ea75679a7df45e8598d47eb9d25dc5d38e2 vja rfl) (bc (vb 0x6e0820c31041551851c620725a2882c931935b3a13dc40a44b48c4e944d56d58e5cf4504275a846a7ab7ec5f1853592596858 vel rfl) (bc (vb 0x202e0810c312115b1951dc20825a2872c93053593843c640a46948c4cb4ce56d58d5cf4d04274e84aa7ab7ec5b18534d2856857 vel rfl) (bc (vb 0x2c06e0b00f11031541891c61812612872c430235b3883c542744f48d44e50a56d58c5cb6106654696ea75679a7d951e85f8d586b9d29dc9d38605e28d79d8 vja rfl) (bc (vb 0x2e0410820c311a1471481491592442852c631b3553a13dc40a44c48b4e936d54d58e5cf4504a756846a7ab7ec5f1853851552858 vel rfl) (bc (vb 0x2e0810c312114814915925a29b2dc3153453843c640a44c4a94cb32d54e58d5cf4274e846a7ab7ec5718534d2854856 vel rfl) (bc (vb 0x2c06e0b00f11131411c42192432892c631f3423883c542744d3cf4ce52b54a58c5cb5d06656a96ea76145a7d48558db4688dc8d68605a2b17b188ed vja rfl) (bc (vb 0x404304f0101021411951d620624529b2ce31f2e026121a4084474894e744b40a5ad5ec60c4ae4706f174d62441c854928851912a22a53aa55e9a58 vkk rfl) (bc (vb 0x404e0101021541811d621925a29b2cf3061202c51a14084474a730950b42c58a5ed30c5ae5306f174d79e7a445c855928491912a22a53aa5a695d7a6b vkk rfl) (bc (vb 0xd0440501131541951d62192422812cf29f3462c52614084682c73492eb40b58a5ed34c66e6b06f174e41e7e459c85b927911a22a5aae95d7a58 vkk rfl) (bc (vb 0xa90c31041451951c620724829b2c930a34b3a13cc40d44e48f4d04d15525ad5d361465f5606e26675685ea6ee66b56c6315d66595da6d8 vga rfl) (bc (vb 0x690820c31041551851c620a22130735b3883c940d44e4904cf4d156d5925d361465f5a06e26675a85ea6ee66b5ac6315d665959a5d76d8 vga rfl) (bc (vb 0x290410820c312114a18b1cc2151441851c631b3473883c940d45048e4cf46d5515925d361465f5606e26675685ea6ee66b56c6315d66595da6d8 vga rfl) (bc (vb 0x604908c0c310400700a1c104531535b3a13e94134514ed30e54f5905cd61465f5e06e26675e856a6ee66b5ec5b16595da5d76d8 vga rfl) (bc (vb 0x604c0890c310400a1c11151e129b06930534b3883c241345146d4d230e55058f5cd61465f5e06e26675e85aa6ee66b5ec5715966595da5d76d8 vga rfl) (bc (vb 0xc0460890c312105b1951e90ca28730b3453883c241346d4d231054e58f5cd61465f5e06e26675e856a6ee66b5ec5b16595da5d76d8 vga rfl) vc))))))))))))))))))) (by decide +kernel)
lemma vgU600 : V 511 120 [67,12,176,21,298] 6 := va (Q:=120) (M:=511) (A:=[67,12,176,21,298]) (K:=6) (target:=120) (ngoal:=391) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU602 : V 255 88 [67,12,176,21,42] 5 := va (Q:=88) (M:=255) (A:=[67,12,176,21,42]) (K:=5) (target:=88) (ngoal:=167) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU604 : V 4095 752 [519,56,1472,73,2194,292] 8 := va (Q:=752) (M:=4095) (A:=[519,56,1472,73,2194,292]) (K:=8) (target:=752) (ngoal:=3343) (m60:=vgNb) (guard:=2080) (binit:=2209) (lanes:=[(3803,7),(1901,6)]) (by decide +kernel) (bc (vb 0xa10c31041571851c62232472882c95162a22652aa2ee vgU600 rfl) (bc (vb 0x570820c31161441851e22062472882ee5212552232652aa vgU602 rfl) vc)) (by decide +kernel)
lemma vgU607 : V 65535 1500 vgA0 7 := va (Q:=1500) (M:=65535) (A:=vgA0) (K:=7) (target:=1500) (ngoal:=64035) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU609 : V 65535 699 vgA0 7 := va (Q:=699) (M:=65535) (A:=vgA0) (K:=7) (target:=699) (ngoal:=64836) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def via : va0 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (247488,3,[16576,34304,66112,132224])) (.branch 62 (.leaf (348485,3,[4101,16704,65601,262404])) (.leaf (414086,3,[4102,16768,131202,262404])))) (.branch 155 (.branch 124 (.leaf (479687,4,[4103,16832,65601,131202,262404])) (.leaf (445824,3,[16768,35840,132224,264448]))) (.branch 186 (.leaf (511936,4,[16832,36352,66112,132224,264448])) (.leaf (449926,4,[4102,16768,35840,132226,264452]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (56710,4,[1154,2308,4102,16768,35840])) (.leaf (445824,3,[16768,132224,298240]))) (.branch 310 (.leaf (511936,4,[16832,66112,132224,298752])) (.leaf (414086,3,[16768,135302,262404])))) (.branch 403 (.branch 372 (.leaf (54979,3,[577,5251,16576,34304])) (.leaf (247488,3,[16576,99904,132224]))) (.branch 434 (.leaf (422326,6,[8240,16768,135318,262436])) (.leaf (255704,4,[8216,16576,99912,132240])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (454064,6,[8240,16768,132240,298272])) (.branch 527 (.leaf (251587,3,[4099,16576,99905,132226])) (.leaf (54979,3,[1154,4099,16576,34369])))) (.branch 620 (.branch 589 (.leaf (356717,6,[4101,8232,16704,73833,262436])) (.leaf (54979,3,[1154,16576,34369]))) (.branch 651 (.leaf (251587,3,[16576,99905,132226])) (.leaf (259803,4,[4099,8216,16576,99913,132242]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (63195,4,[1170,4099,8216,16576,34377])) (.leaf (24864,3,[288,8224]))) (.branch 775 (.leaf (356717,5,[16704,69709,262436,270636])) (.leaf (29037,5,[292,4173,8492,16704])))) (.branch 868 (.branch 837 (.leaf (24864,3,[288,16640])) (.leaf (24936,4,[72,288,16704]))) (.branch 899 (.leaf (25008,4,[144,288,16768])) (.leaf (12324,3,[36,8224])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK612 : vao vgNa 9692 via = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU612 : V vgNa 9692 vgA1 9 := vg (Q:=9692) (M:=vgNa) (A:=vgA1) (K:=9) (target:=9692) (ngoal:=1038883) (m60:=0xffffffffffffffffffffffff) (guard:=vcu) (binit:=9050209) (lanes:=[(982454,8),(1012223,8),(1044472,8),(881005,7)]) (v2 (vgf via) vgTreeOK612) (by decide +kernel) (bc (vb 0x120410820e919a1c91ca1e02872c830b34c38e3cd42c4844cf5625e43d66d875c4ee3e57703e83ea4b14de4d3 vlk rfl) (bc (vb 0x2602a22e430a34b38c3ea40d44e48f4d04254674a942c46e4b04f1 vgU607 rfl) (bc (vb 0x3105a09e0c11021431841c52062472882c932534a38b3cc40d44e48f4d04a06e24e44a76e94ea42c4ae6f04dc4924d3 vgU609 rfl) (bc (vb 0x1904409305a11015419d1dc2172602a22e430734838b12a41b46e0951490b015e00202542c36730e1713a900d443446 vle rfl) vc)))) (by decide +kernel)
lemma vjb : V 4095 979 [7,568,1472,73,2194,292] 8 := va (Q:=979) (M:=4095) (A:=[7,568,1472,73,2194,292]) (K:=8) (target:=979) (ngoal:=3116) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vic : V 8191 2508 [7,56,960,1097,2194,4388] 8 := va (Q:=2508) (M:=8191) (A:=[7,56,960,1097,2194,4388]) (K:=8) (target:=2508) (ngoal:=5683) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU619 : V 16383 3340 [519,1080,2496,73,146,4388] 8 := va (Q:=3340) (M:=16383) (A:=[519,1080,2496,73,146,4388]) (K:=8) (target:=3340) (ngoal:=13043) (m60:=35184372088831) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU622 : V 511 212 [71,184,9,18,36] 6 := va (Q:=212) (M:=511) (A:=[71,184,9,18,36]) (K:=6) (target:=212) (ngoal:=299) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU624 : V 1023 454 [67,140,304,21,42] 6 := va (Q:=454) (M:=1023) (A:=[67,140,304,21,42]) (K:=6) (target:=454) (ngoal:=569) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlr : V 8191 3604 [519,1080,2496,73,146,292] 8 := va (Q:=3604) (M:=8191) (A:=[519,1080,2496,73,146,292]) (K:=8) (target:=3604) (ngoal:=4587) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5695,7),(8118,7)]) (by decide +kernel) (bc (vb 0x1a01e32242472882ea3092652a8331 vgU622 rfl) (bc (vb 0x240410820d41031441a01c52062472882c930a2d85a32d73252e82aa3312cb vgU624 rfl) vc)) (by decide +kernel)
lemma vkl : V 127 52 [19,12,5,42] 6 := va (Q:=52) (M:=127) (A:=[19,12,5,42]) (K:=6) (target:=52) (ngoal:=75) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU632 : V 16383 3036 [7,568,1472,2121,4242,8484] 8 := va (Q:=3036) (M:=16383) (A:=[7,568,1472,2121,4242,8484]) (K:=8) (target:=3036) (ngoal:=13347) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjc : V 1023 902 [67,12,176,277,554] 7 := va (Q:=902) (M:=1023) (A:=[67,12,176,277,554]) (K:=7) (target:=902) (ngoal:=121) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfm : V 255 106 [19,44,69,138] 6 := va (Q:=106) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=106) (ngoal:=149) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjd : V 1023 236 [7,56,73,146,292] 7 := va (Q:=236) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=236) (ngoal:=787) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU644 : V 8191 3996 [7,568,1472,73,2194,292] 8 := va (Q:=3996) (M:=8191) (A:=[7,568,1472,73,2194,292]) (K:=8) (target:=3996) (ngoal:=4195) (m60:=1099511627775) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU646 : V 8191 3788 [7,56,960,1097,2194,292] 8 := va (Q:=3788) (M:=8191) (A:=[7,56,960,1097,2194,292]) (K:=8) (target:=3788) (ngoal:=4403) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU651 : V 32767 13040 [7,568,1472,2121,4242,8484] 8 := va (Q:=13040) (M:=32767) (A:=[7,568,1472,2121,4242,8484]) (K:=8) (target:=13040) (ngoal:=19727) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vls : V 1023 437 [71,56,137,274,548] 7 := va (Q:=437) (M:=1023) (A:=[71,56,137,274,548]) (K:=7) (target:=437) (ngoal:=586) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlt : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlu : V 1023 563 [7,56,73,146,292] 7 := va (Q:=563) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=563) (ngoal:=460) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma veb : V 1023 882 [3,76,176,277,42] 7 := va (Q:=882) (M:=1023) (A:=[3,76,176,277,42]) (K:=7) (target:=882) (ngoal:=141) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU677 : V 1023 568 [3,76,176,277,42] 7 := va (Q:=568) (M:=1023) (A:=[3,76,176,277,42]) (K:=7) (target:=568) (ngoal:=455) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU684 : V 65535 65108 vgA0 7 := va (Q:=65108) (M:=65535) (A:=vgA0) (K:=7) (target:=65108) (ngoal:=427) (m60:=vd7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkm : V 65535 65044 vgA0 7 := va (Q:=65044) (M:=65535) (A:=vgA0) (K:=7) (target:=65044) (ngoal:=491) (m60:=vei) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU690 : V vgNa 1044564 vgA1 9 := va (Q:=1044564) (M:=vgNa) (A:=vgA1) (K:=9) (target:=1044564) (ngoal:=4011) (m60:=0x7ffffffffffffffffffffffff) (guard:=vcu) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x25f2a02e430a34b38c3ea40d44e48f4d04254664a842b46c4b04f1 vgU684 rfl) (bc (vb 0x1931d42182472882c930a34b3a83cc40d44e40f4504647a57e646a7ab7ec4304717917d2 vkm rfl) (bc (vb 0x20d41131581851c42062482872c930a36838b3cc40e44d4504647a57e646a7ab7ec4304717917d2 vkm rfl) (bc (vb 0x140580930c21031411851c62042482892c732834a38b3cc40e44f3cd4104647a57e646a7ab7ec4304717917d2 vkm rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := va4 (Ms:=50163878830) (Ks:=10) (by decide +kernel) (vl rfl vgU5)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := va4 (Ms:=49073541165) (Ks:=10) (by decide +kernel) (vl rfl vgU19)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := va4 (Ms:=732695275) (Ks:=10) (by decide +kernel) (vb 0x31894a14e05625e461b vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := va4 (Ms:=664694823) (Ks:=10) (by decide +kernel) (vl rfl vgU27)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := va4 (Ms:=vhl) (Ks:=10) (by decide +kernel) (vl rfl vma)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := va4 (Ms:=48330362925) (Ks:=10) (by decide +kernel) (vl rfl vgU39)
abbrev vgExt2047 : List Nat := [63,4032,258048,vev,vew,vex,vf1,vh1,vjo,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vas 2047 6 vgExt2047 (fun w : Nat => if w = vey then vf1 else if w = vez then vh1 else if w = ve0 then vjo else if w = ve1 then 558482096648 else if w = ve2 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3141449994285,13556043808,10),(2582349086757,73014444064,7),(2405190860835,137439215648,7),(2611340118438,274877907104,7),(2405768888355,206728855584,7),(2886218025642,549755814048,7),(687205780138,687196864672,8),(2405191004160,2199023529984,7),(2405769031680,2268313169920,7),(2542630490112,2199023538176,7),(2818186579968,2268413857792,7),(3024395354112,2474572300288,7)]) (by decide +kernel) (bc (vb 0x620820c311f1441a41ed21925b29c2de3053613863c742b4484ae4f19119929d3a54 vgU48 rfl) (bc (vb 0x30411e521f2ea7e78088cc vgU1 rfl) (bc (vb 0x20031d32142d87e58268ea vgU1 rfl) (bc (vb 33932081386 vgU1 rfl) (bc (vb 0x304461b65c8258668ea vgU2 rfl) (bc (vb 37190602424748266 vgU1 rfl) (bc (vb 0x1604108c0c212c1431941c42182452ae94a9cb vjs rfl) (bc (vb 0x1981ea2523163624df4e57e6 vgU9 rfl) (bc (vb 0xd04e0920d911a15e1ab1ec231907948a49 vfl rfl) (bc (vb 0x1981ea2523163a24e551f7e7 vgU9 rfl) (bc (vb 0xd04e0920d911a15e1ab1ec23105011c9079c8a49 vfl rfl) (bc (vb 0xd04e0920d911a15e1ab1ec23100f0500db11c9879c8a49 vfl rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := va4 (Ms:=vil) (Ks:=10) (by decide +kernel) (vb 0xa412316139e41d45b518 vlx rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := va4 (Ms:=vfh) (Ks:=10) (by decide +kernel) (vl rfl vme)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := va4 (Ms:=vgo) (Ks:=11) (by decide +kernel) (vl rfl vgU129)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := va4 (Ms:=57811619893) (Ks:=11) (by decide +kernel) (vl rfl vgU150)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := va4 (Ms:=vhy) (Ks:=11) (by decide +kernel) (vb 0x431e12202a32e434f4d5 vgU158 rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := va4 (Ms:=vil) (Ks:=10) (by decide +kernel) (vl rfl vlx)
abbrev vgExt3071 : List Nat := [63,4032,258048,vev,vew,vex,vf1,vh1,vjo,558482096648,vf2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vas 3071 6 vgExt3071 (fun w : Nat => if w = vey then vf1 else if w = vez then vh1 else if w = ve0 then vjo else if w = ve1 then 558482096648 else if w = vdk then vf2 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3630133624884,vim,10),(3435986944050,137443147808,7),(2611345884544,274882101376,7),(3629260996608,1103810789376,7),(1430237741108,1378688696352,8),(3505549163712,2199862194304,9),(3505548954816,2268581593216,8),(3768847961526,2340761370784,10),(3630119780404,2479001436192,8),(3629247578164,3302829932576,8)]) (by decide +kernel) (bc (vb 0x310700810e41021431951d721825b29d2de3213633843ed405446990a11a52 vgU167 rfl) (bc (vb 0x4909410c1481570587e98268ea vgU1 rfl) (bc (vb 0x5409515728c7e68278ea vgU1 rfl) (bc (vb 0x550981571e922a2e37e78088c9 vgU1 rfl) (bc (vb 0x160630850d50860841941d721824c2ae26c1a40820211c320120898ba0a vjs rfl) (bc (vb 0x18c1de22525929219830835a3aa3dd40e29452954d41c6a6 vkz rfl) (bc (vb 0x1a41e12a32df32539a42a4696126a671174d vgU7 rfl) (bc (vb 0x180410820f11031441971c52062552872c83203613a33e442c46d4b04c9951992a13a54 vgU190 rfl) (bc (vb 0xa41231613a742a46969271174f vf8 rfl) (bc (vb 28579112809 vf8 rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := va4 (Ms:=32723437440) (Ks:=10) (by decide +kernel) (vb 0x1e122426329f32239a41c4604964d54d849760a69270d748 vme rfl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := va4 (Ms:=49085337600) (Ks:=10) (by decide +kernel) (vb 0x31736239d3d14634d851954d4df65e6cf6617e4 vkb rfl)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := va4 (Ms:=51266715695) (Ks:=11) (by decide +kernel) (vb 0x34a14e051f5625e461b vk3 rfl)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := va4 (Ms:=784001966) (Ks:=11) (by decide +kernel) (vl rfl vgU245)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := va4 (Ms:=vhl) (Ks:=10) (by decide +kernel) (vl rfl vk5)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := va4 (Ms:=vhl) (Ks:=10) (by decide +kernel) (vb 8091856517320247268 vk5 rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,vev,vew,vex,vf1,vh1,vjo,vh2,vf2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vas 3583 6 vgExt3583 (fun w : Nat => if w = vey then vf1 else if w = vez then vh1 else if w = ve0 then vjo else if w = ve2 then vh2 else if w = vdk then vf2 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3691217420288,13558349824,9),(3411277774889,77309411360,7),(3435984846890,137441050656,7),(2611343786880,274880004224,7),(3435984849536,1099513725056,7),(1236961594026,1236952678560,8),(3505414912704,2199727943808,9),(3691205623808,2281298722816,8),(2696169652224,2349349470208,8),(3642899038208,2474574610432,8),(3642899038253,2543294087200,9),(3435974011562,3298534924448,8)]) (by decide +kernel) (bc (vb 0x130550960d811915b19c1de21f2612a22e432b36d3b03f190d98ea0fa50 vgU268 rfl) (bc (vb 0x906a09f0cc1481627e98258c2 vgU1 rfl) (bc (vb 0x490940cc1481560587e98268ea vgU1 rfl) (bc (vb 0x5409515624c7e68278ea vgU1 rfl) (bc (vb 0x5409815620a20c7e68298ea vgU1 rfl) (bc (vb 0x1604508c0c606c1942182492ae08708200324194ba0a vjs rfl) (bc (vb 0x18c1de22525219830835a3aa3ce25425952954d3dc6a6 vkz rfl) (bc (vb 0x5b1271611e22a92e44d95a55df65c72a748 vdc rfl) (bc (vb 0x5f1251531e12a72d54d855e5a64e066272a vdc rfl) (bc (vb 0x591251531d62a92d54db2d81de5a765c72a vdc rfl) (bc (vb 0xc53253a742a4695576dd vi4 rfl) (bc (vb 0x430c51e12632e434f3d16a672a769 vf8 rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := va4 (Ms:=58888252800) (Ks:=10) (by decide +kernel) (vb 0x1a41e22202492a32df35c39a41d45949e4db54f591808 vk7 rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := va4 (Ms:=42540625920) (Ks:=10) (by decide +kernel) (vb 0x5f0920d914f1d32182542d531a35c15e09b0e03220a4161 vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := va4 (Ms:=57811402805) (Ks:=10) (by decide +kernel) (vb 0x9f11915352459e6a3 vgU298 rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := va4 (Ms:=vip) (Ks:=10) (by decide +kernel) (vl rfl vkb)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := va4 (Ms:=25087968704) (Ks:=10) (by decide +kernel) (vl rfl vgU306)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := va4 (Ms:=vhy) (Ks:=11) (by decide +kernel) (vb 0x8520b3914e05235a15e4 vla rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,vev,vew,vex,vf1,vh1,vjp,vh2,vf2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vas 3839 6 vgExt3839 (fun w : Nat => if w = vey then vf1 else if w = vez then vh1 else if w = ve1 then vjp else if w = ve2 then vh2 else if w = vdk then vf2 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3974821793792,vfi,10),(3406982807589,73014444064,7),(2412699713536,141734182912,7),(2909840344448,554050781312,7),(710822856064,691493929088,8),(3476776028544,1103806595200,7),(3406982959104,1172526092288,7),(3436611373440,2199593681024,7),(3849176743936,2199832756224,7),(3436611526656,3299105333248,7),(3849163325440,3299340271616,7)]) (by decide +kernel) (bc (vb 0x1f0630ab0ef1301551971d821925b29d2de3013613823e44034444854f19119d2a13a54 vgU328 rfl) (bc (vb 0x906a08c14816509f7e98068c2 vgU1 rfl) (bc (vb 0x5f0a51661d32142d57c38068ea vgU1 rfl) (bc (vb 0x660a316820c2897c28068ea vgU1 rfl) (bc (vb 0x1606008c0e312c1611941c420626e28509850901700809504194a9cb9e6 vjs rfl) (bc (vb 0x660aa16920c7c28068c3 vgU1 rfl) (bc (vb 0xaa0d216931c3a269f7658c3 vgU2 rfl) (bc (vb 0x1891d325b2df1ea4e655a7627e9 vgU9 rfl) (bc (vb 0x1951ea25b4974e855d5df7627e9 vgU9 rfl) (bc (vb 0xd04e0920d911a15e1ab1ec23100f04500608409b948a07a49 vfl rfl) (bc (vb 0xd04e0920d911a15e1ab1ec23100f05d00640508409b9c8a07a49 vfl rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := va4 (Ms:=50163878830) (Ks:=10) (by decide +kernel) (vb 87660610308773636068 vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := va4 (Ms:=732871403) (Ks:=11) (by decide +kernel) (vl rfl vgU356)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := va4 (Ms:=732695275) (Ks:=10) (by decide +kernel) (vb 0x904c0870ca1484a14e45625e061b65e vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := va4 (Ms:=16110121920) (Ks:=10) (by decide +kernel) (vb 0x19f1e122026334f3d14d5557607648689722 vkb rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := va4 (Ms:=29451093696) (Ks:=10) (by decide +kernel) (vl rfl vk7)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := va4 (Ms:=596523235) (Ks:=10) (by decide +kernel) (vb 0x30451951d72d830f3514a14e32e461b65d vlx rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,vev,vew,vex,vf1,141802094852,vjp,vh2,vf2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vas 3967 6 vgExt3967 (fun w : Nat => if w = vey then vf1 else if w = ve0 then 141802094852 else if w = ve1 then vjp else if w = ve2 then vh2 else if w = vdk then vf2 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(2696421311424,13055033472,10),(3367254362339,68719476896,7),(2405183521216,137439215744,7),(3573412793002,274877907104,7),(2909840344448,554050781312,7),(3848303807616,1099515822208,7),(2817817314496,618777280640,7),(2554434682880,2207615549440,7),(2542808072192,2267912863744,7),(2488937218944,2486788161664,8)]) (by decide +kernel) (bc (vb 0x150560990da12e1711811c220324429b2dc31f3603a13e242b46d4854c6911952993a54 vi9 rfl) (bc (vb 0x904c0871487e98258ea vgU1 rfl) (bc (vb 0x470951531c62032d47e58268ea vgU1 rfl) (bc (vb 0x4c08a0c91487e98278ea vgU1 rfl) (bc (vb 0x6308b1681c62022e67cc8088ea vgU1 rfl) (bc (vb 0x4b0941571c62182c37e88298ea vgU1 rfl) (bc (vb 0x870cb14861b65e6dd8258688ea vgU2 rfl) (bc (vb 0x1a51ea2674a24ca7c7 vgU9 rfl) (bc (vb 0xd04e0920d911a15e1ab1ec2310130560941066c5907988a49 vfl rfl) (bc (vb 0x210620ae0d41151561a01c12022432b198aa4b vf9 rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := va4 (Ms:=42540466215) (Ks:=10) (by decide +kernel) (vb 0x2405f0a00d91621831e125b2d54864c12c255e5c4653254 vma rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := va4 (Ms:=42540625920) (Ks:=10) (by decide +kernel) (vb 0x550980d41531cd2192522df1de35c39a25b2243a22601e1 vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := va4 (Ms:=46903593707) (Ks:=11) (by decide +kernel) (vb 0x90550db1611d32592df55a5e0762 vgU394 rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := va4 (Ms:=42540628416) (Ks:=11) (by decide +kernel) (vb 0x704c0890d214802015a09432235c3964a109b5c362415e019 vk3 rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := va4 (Ms:=732695275) (Ks:=10) (by decide +kernel) (vl rfl vgU410)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := va4 (Ms:=41886317031) (Ks:=11) (by decide +kernel) (vb 1434532251793315 vla rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vev,vew,vex,70901047426,141802094852,vjp,vh2,vf2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vas 4031 6 vgExt4031 (fun w : Nat => if w = vez then 70901047426 else if w = ve0 then 141802094852 else if w = ve1 then vjp else if w = ve2 then vh2 else if w = vdk then vf2 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3547233939456,4865683456,10),(3367263535139,68719738912,7),(2405300961280,137472770048,7),(3475711983616,1103806857216,7),(3367263678464,1168231378944,7),(3367841564864,2199593681024,7),(2268339112128,2268313419904,8),(3367841705984,3299105320960,7)]) (by decide +kernel) (bc (vb 0x1f0600a10ed1301711951d821925a29b2de3013423833e442c4444854c6911952a13a54 vgU425 rfl) (bc (vb 0xc0490941481530587e98258ea vgU1 rfl) (bc (vb 0x540951531da21b2d97e58268ea vgU1 rfl) (bc (vb 0x550981531e922a2df7e68088c9 vgU1 rfl) (bc (vb 0x980d216932235c4a14db7658ea vgU2 rfl) (bc (vb 0x1d32592df1ea4e555a7627e9 vgU9 rfl) (bc (vb 0x210620ae0d41151561841c62182602b12c54811831d320260764974825990aa4b vf9 rfl) (bc (vb 0xd04e0920d911a15e1ab1ec231006045084908a07a49 vfl rfl) vc)))))))))
abbrev vgExt4063 : List Nat := [ve3,vf3,vh3,vjq,1100568592384,vey,vez,ve0,ve1,ve2,vdk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vas 4063 6 vgExt4063 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf3 else if w = 258048 then vh3 else if w = vev then vjq else if w = vew then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3554857192366,13589545120,10),(2838978625556,73018638336,7),(2443836393764,141733920800,7),(2892662047104,554050781312,7),(2830386593804,631362289664,7),(3853744603136,1103806857216,7),(3455603180672,2199325245568,7),(3446879027840,2345219915904,7),(3355255504896,3303639351296,8)]) (by decide +kernel) (bc (vb 0x1504d0810c912e1451991cf0c324b25b2c705f3601e13e242b46d4b14e40dc55e2da2d024424c5480564c6911952a13a54a69 vi9 rfl) (bc (vb 0x551091651d72e37e88068ea vgU1 rfl) (bc (vb 0x6a0821481662032c97e58068cc vgU1 rfl) (bc (vb 0x540951682022e67cc8068ea vgU1 rfl) (bc (vb 100576406067906794 vgU2 rfl) (bc (vb 0x5509b1691d32192df7e88068ea vgU1 rfl) (bc (vb 0x1a31e226629f49d4e955a7ca1ea vgU9 rfl) (bc (vb 0xd04e0920d911a15e1ab1c12312441ec05c0a0102162947a08a49 vfl rfl) (bc (vb 0x210620ae0d41151561a01d721825b2b10e410215e2052437091a3a0aa4b vf9 rfl) vc))))))))))
abbrev vgExt4079 : List Nat := [ve3,vf3,vh3,vjq,vf4,vey,vez,ve0,ve1,ve2,vdk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vas 4079 6 vgExt4079 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf3 else if w = 258048 then vh3 else if w = vev then vjq else if w = vex then vf4 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(4165709230080,4865683456,10),(4163527659520,279710027776,9),(3854835384320,554084335616,7),(3609400053760,1100048502784,7),(3610490576896,1374959968256,7),(3023742193664,2199023538176,7),(2514250518528,2478733021184,8),(3023708106752,2748812898304,7)]) (by decide +kernel) (bc (vb 0x150560990da12e1711981de22426d29b2dc30834c3903a242b4444854c900d05f18108644a28e2a018280f4c39939d1a12a54 vi9 rfl) (bc (vb 0x5909b12a15e1d32152a82d830e4277a08a9 vkg rfl) (bc (vb 0x6909415a1e82152db7c28088ea vgU1 rfl) (bc (vb 0x520aa15e1cd21f2d97e78298c3 vgU1 rfl) (bc (vb 0xaa0d215a35c15e6a08298678c3 vgU2 rfl) (bc (vb 0x19b1ea2593163933a24e751f7e8 vgU9 rfl) (bc (vb 0x210620ae0d41151561a01de2242522b13063892430d911f6871c104f98aa4b vf9 rfl) (bc (vb 0xd04e0920d911a15e1ab1ec2310020050944810844869889c7a49 vfl rfl) vc)))))))))
abbrev vgExt4087 : List Nat := [ve3,vf3,vh3,vh4,vf4,vey,vez,ve0,ve1,ve2,vdk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vas 4087 6 vgExt4087 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf3 else if w = 258048 then vh3 else if w = vew then vh4 else if w = vex then vf4 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(2955806510323,843317408,10),(2817549664259,68753293312,7),(2405190338657,137439215648,7),(3853744603136,554051043328,7),(2817651900425,618611867648,7),(3402696491041,1099511889952,7),(2886797363328,2199593681024,7),(2886388417152,2336632078464,7),(2749375449280,2749349757056,8)]) (by decide +kernel) (bc (vb 0x4d0990da1091451831cf15526e2c705f3601e13e242b46d4824ce15c55e58a5c62c42d05dd5cc5484964d84b14d79119529d3a54a68 vi9 rfl) (bc (vb 0x30491531da0592d47e88258ea vgU1 rfl) (bc (vb 0x20871481532182c97e58268ea vgU1 rfl) (bc (vb 0x5f0991531e821b2d57e98088ea vgU1 rfl) (bc (vb 0x31654a156261b7688ea vgU2 rfl) (bc (vb 0x209f14815322a2d87e58298c9 vgU1 rfl) (bc (vb 0x1981e22682df49e4ca55a7e61ea vgU9 rfl) (bc (vb 0xd04e0920d911a15e1ab1c12312441ec05c0945461029479c8a49 vfl rfl) (bc (vb 0x210620ae0d41151561822202592b12c54810c715e5c42436496589caa4b vf9 rfl) vc))))))))))
abbrev vgExt4091 : List Nat := [ve3,vf3,vjr,vh4,vf4,vey,vez,ve0,ve1,ve2,vdk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vas 4091 6 vgExt4091 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf3 else if w = vev then vjr else if w = vew then vh4 else if w = vex then vf4 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3093041147943,570716192,10),(2680062255754,68721614976,8),(2405181710726,206158454912,7),(2542629691426,274877915168,7),(2542623301642,343599521792,7),(2771680055296,554319302656,8),(3960631099432,2208284311584,8),(2818069110818,2268313165856,7),(4128622530560,2753074319360,8),(3093007061029,3024194129952,9),(3093024104486,3092946903072,9),(3730183890048,3298539151488,8),(4126440960000,3298568712192,8),(4161346088960,3573983490048,9),(3161317495616,2886354653184,9)]) (by decide +kernel) (bc (vb 0xda11914419b1e82292712952d83053463873de4254484894ca992993a54 vgU469 rfl) (bc (vb 0x260410960c210e1501941c32252442a82f198ba4c vgU473 rfl) (bc (vb 0x441651dc21b3623a17668ea vgU2 rfl) (bc (vb 0x9414814e2182d27e58278ea vgU1 rfl) (bc (vb 0x431653613e24db55c7678ea vgU2 rfl) (bc (vb 0xd04f0910d911b15d19f1e12232692b19caa4b vgU482 rfl) (bc (vb 0x440a51e22292e43503aa65c6a8 vkj rfl) (bc (vb 0xd04409205911a1411ab1ec23115e34604e9079c8a49 vfl rfl) (bc (vb 0x551271531e12a92df31e39a4db5a85d972a vdc rfl) (bc (vb 20152697124648 vi4 rfl) (bc (vb 0x5409815330f35a31e3e845906052456509f45b6ea867 vlg rfl) (bc (vb 0x671261691c62822e335e41a4cc5885e072a vdc rfl) (bc (vb 0x601271531ce2a82d931e1da4c25a95df72a vdc rfl) (bc (vb 0x140a412815a31735d3a942a44501951f3275c115e6a0 vi4 rfl) (bc (vb 0x19822425231636a3a24e751f6146686a06ce766 vlg rfl) vc))))))))))))))))
abbrev vgExt4093 : List Nat := [ve3,137439211520,vjr,vh4,vf4,vey,vez,ve0,ve1,ve2,vdk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vas 4093 6 vgExt4093 (fun w : Nat => if w = 63 then ve3 else if w = 258048 then 137439211520 else if w = vev then vjr else if w = vew then vh4 else if w = vex then vf4 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3743071987584,12891316352,10),(2542623261322,68721574016,7),(3230531234474,138145734816,10),(2542629554338,274877907104,7),(3373696811398,73014444160,7),(3230411929827,687765467296,10),(3403761584290,1099511627936,7),(1381907562944,1378684764288,8),(2474599778880,2199696703488,8),(3312496935744,2211910516736,8)]) (by decide +kernel) (bc (vb 0x270710950d61211621a31c12022432842d73203453863c74084684aa4c9951952a13a14 vgU506 rfl) (bc (vb 0x430540c91561c624c7e78258ea vgU1 rfl) (bc (vb 0x250410980c213114319c1c42282452962c631a34739e3c84274494a94ca951952953a54 vgU521 rfl) (bc (vb 0x941482187e58278ea vgU1 rfl) (bc (vb 0x430491651c604c0697c28088ea vgU1 rfl) (bc (vb 0x980d911a1431841c52282692b12c630734839e3e542744948a4cb951952953a54 vgU538 rfl) (bc (vb 0xa514822a7c38298c9 vgU1 rfl) (bc (vb 0x1605508c0e012c1531861c325f2ae1d41841c10471e124598aa0b vjs rfl) (bc (vb 0x1906808c0d31161581811dc21e2422b198aa4b vlo rfl) (bc (vb 0x1906808c0d31161581831dc2012422b119e0c950710815f0d51220e1269a4b vlo rfl) vc)))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vjr,vh4,vf4,vey,vez,ve0,ve1,ve2,vdk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vas 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = vev then vjr else if w = vew then vh4 else if w = vex then vf4 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3775292227644,12891308064,10),(3405909068068,73014444064,7),(2680068913379,137439228064,9),(2542629554338,274877907104,7),(343608396458,343599480992,8),(3608854921249,1099511889952,7),(2405181710726,2199023280256,7),(2611340914691,2199023529984,7),(2336462354659,2336462221472,8)]) (by decide +kernel) (bc (vb 0x230640810c21031441a71e82152562972d83213623853c64074484aa4f1951952a13a14 vgU559 rfl) (bc (vb 0x6a08c1e57e98088c2 vgU1 rfl) (bc (vb 0x312a1892a530f4264a14e05e48a7 vkg rfl) (bc (vb 87664855139257317610 vgU1 rfl) (bc (vb 0x1604608c0c912c0431941c41d82472ae04124504890a98b vjs rfl) (bc (vb 0xc0580aa1d321f7e78298c3 vgU1 rfl) (bc (vb 0x4a0871e221f3563934e67e51ea vgU9 rfl) (bc (vb 0xa0471ea3163533624df4e67e7 vgU9 rfl) (bc (vb 0x40470ae01411514104520c2522b120230634924332136054d36294aa4b vf9 rfl) vc))))))))))
abbrev vgExt4095 : List Nat := [ve3,vf3,vh3,vjq,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vas 4095 13 vgExt4095 (fun w : Nat => if w = 63 then ve3 else if w = 4032 then vf3 else if w = 258048 then vh3 else if w = vev then vjq else if w = vew then 1100568592384 else if w = vex then 2266668990464 else if w = vey then 4399137296449 else if w = vez then 8798274592898 else if w = ve0 then 17596549185796 else if w = ve1 then 35193098371592 else if w = ve2 then 70386196743184 else if w = vdk then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(351585204760576,13055094784,10),(37482186932252,81610670080,8),(469880864415786,284172525600,9),(36834355355648,550462595072,8),(71743491624960,1099784605696,8),(39046842941440,1112533106688,8),(423931082440741,1649804574752,8),(37960420687872,2208022396928,8),(284346175455282,2817502740512,8),(40159443943424,4407045652480,8),(286977987444736,5501853106176,6),(31068721541120,8800388280320,8),(186093047816234,9071675613216,8),(15950436630528,11549167321088,7),(61847532790656,17592188199040,8),(299204604855040,17729627095040,6),(27625330311552,18691731226752,6),(448601381666854,26388849492000,7),(185818169739946,35185076732064,8),(55125905244928,35334695944192,6),(318034426368041,36559432749088,8),(325730319903402,44255343059104,8),(435407191801891,13194709958688,7),(15533823754432,15393163051136,7),(77533827825664,72567771889664,6),(407949348438044,106665915449344,8),(221002689154176,140738331410560,8),(160842230415360,141016661245952,6),(422800885022720,141291539136512,6),(168225916739584,158330244849664,7),(435406613917696,149533581651968,7),(84112963272704,13194445979648,7),(510229230075904,211110527582208,7),(312261304123847,30786325840000,8),(299363515580416,281479271759872,6),(352393766371328,281475249602560,6),(435407191945216,281475547148288,7),(146304319619105,5498095009824,6),(426679818256419,285942313123872,7),(295356311797952,290820825809024,6),(326020233691136,290833712545792,7),(300441637507072,300166674665472,7),(301416513012480,299217488707584,7),(291920916512802,290821395972128,7),(301347793534988,299148769230848,7),(282781217196194,281475547136160,7),(301828829872140,281487863709696,7),(288640345571328,288072319369216,7),(159498509484068,18692234543136,6),(442059509153792,424415783370752,7),(158948159275044,158879430230048,7),(431145997199744,422349904044160,7),(438399132240099,438361542361248,9),(145960177373184,141012366528512,6),(25294221344768,23094039412736,7)]) (by decide +kernel) (bc (vb 0x1f0600a10e212916a1ab1ec23125a29b2dc3013423833c44274684854c65075485ad5ee609 vgU598 rfl) (bc (vb 0x160550810c21031571a11e22232652aa2ee vgU604 rfl) (bc (vb 0x270410ae0c212a14319a1dc21e2602a22e43253443a93c542c4464b04f1 vgU612 rfl) (bc (vb 0xe0500920d411615819a1dc21e2682a92ee vjb rfl) (bc (vb 0xe0500920d411615819a1dc21e2682a92ee3070133890574080950d911d15b98b2672ef vjb rfl) (bc (vb 0x1c0550ae0db12916119a1d321e2592ac2df3301c40415472451c22222c62c39cb24ca4d vic rfl) (bc (vb 0x580820d31151431991db21e2652a82e9330371 vgU619 rfl) (bc (vb 0xe0500920d411615819a1dc21e2682a92ee01d0620994890e310858715f10224b26a vjb rfl) (bc (vb 0x170410980d41021431a01e32242652a82ea331 vlr rfl) (bc (vb 0xe0500920d411615819a1dc21e2682a92ee01d0570a34850d948815f19322224c2ab28a vjb rfl) (bc (vb 0x150580a10e41281701b101b059784129a86 vkl rfl) (bc (vb 0x1c05f0ae0e012916119a1d321e2542ac2d53073483893442452c633000e0412c398aa8ba8cb0d vic rfl) (bc (vb 0x300410920c211014319a1dc21e2672a92ec32e344 vgU632 rfl) (bc (vb 0x2606a0930d411f1601951e122b26c0820c61841011851c31a818a1c91c7 vjc rfl) (bc (vb 0x1c0540ae0d512915619a1c42052462ac2de3303473883c90413822432d098a2e7b0cb0d vic rfl) (bc (vb 0x150580a10e41281701b1202241244543945b06 vkl rfl) (bc (vb 0x1b0690890de1251701ad1c20816441261c6ac8 vfm rfl) (bc (vb 0x1e0410820da11b1431ac1ed230271 vjd rfl) (bc (vb 0x1c0410ae0c212914319a1c421e2452ac2c6330 vic rfl) (bc (vb 0x1b0690890de1251611ad1f00812430e214212610716ea48 vfm rfl) (bc (vb 0x710920c21101431991dc21e2672a92ee304 vgU644 rfl) (bc (vb 0x100410ae0c212714318e1c42122452ac2c6331 vgU646 rfl) (bc (vb 0x209e0da11b1431ac1ed230271605a88 vjd rfl) (bc (vb 0x2606a0930d411f1601811c222b26c vjc rfl) (bc (vb 0x1b06909f0de1251531ad1f014258402308112b9c816fa47 vfm rfl) (bc (vb 0x1c05b0810c210315d1a11e22232692aa2ed32e36f3b1 vgU651 rfl) (bc (vb 0x1c0540ae0d812915719a1c421e26c2862c53300412831c21dd1c92ca2cb2ef2cd vic rfl) (bc (vb 0x1b0690a40de1251611ad1f038444301214212a986188 vfm rfl) (bc (vb 0x150580a10e41281701b1 vkl rfl) (bc (vb 0x130540970d911a15d1a81eb22c26f34638544401e05b08f1a91f020ab09 vls rfl) (bc (vb 0x1e0540980da11b1531ac1ed230271306344445303041302a891eb vjd rfl) (bc (vb 0x130540970d911a15d1a81eb22c26f vls rfl) (bc (vb 0x1e0630a40da11b1611ac1ed23027138640444500f0030411af1c9 vjd rfl) (bc (vb 0x440870541201530821c52082652a82ea3311435095a35d751852426b2ac2ed vlr rfl) (bc (vb 0xf0510a10e312716d1b1 vlt rfl) (bc (vb 0xf0510a10e312716d1b101705360470312816f vlt rfl) (bc (vb 0xd04e0920d911a15e1ab1ec230271 vlu rfl) (bc (vb 0x6909b0de1251421ad1f0603a87 vfm rfl) (bc (vb 0x30410540d811a1451a81e922c27105e0d91429091ab1f0 veb rfl) (bc (vb 0x871261483934284546ab73176c vi3 rfl) (bc (vb 0x1e0550940d811a1611a81e922c2710415450e00621421891ee veb rfl) (bc (vb 0x1e0550940d811a1531a81e922c27130638530209b3010d99881a722d veb rfl) (bc (vb 0x1e0550940d811a1561a81e920324422c0411422711211629471ea22d veb rfl) (bc (vb 0x1e0410940d811a1421a81e922c271 veb rfl) (bc (vb 0x1e05511a1561a81e922c2710411421211629071ea22d veb rfl) (bc (vb 0xd04409205911a1411ab1c62302712c31de36c04e1c2907949a08 vlu rfl) (bc (vb 0x150560810c21211621a81ea22d271 vgU677 rfl) (bc (vb 0x1e0590940d811a15d1a81e922c27148509f5860e30415821881aaa89 veb rfl) (bc (vb 0x1b0690810de1251421ad1f0 vfm rfl) (bc (vb 0x1e0630940d811a1511a81e922c2713863824440a412100f1b01eda49 veb rfl) (bc (vb 0x2606a0810d411f1421931e022b26c38344418f5055c61d89079c822d270 vjc rfl) (bc (vb 0x1e06c0940d811a14f1a81c52012712c33463424441e920e9491b01e6 veb rfl) (bc (vb 0xa40f01311431841c521825f2a02c63253663a83ea42b46c4874c8 vgU690 rfl) (bc (vb 0x1b0690980de1251531ad1f0304443142441128986a881ab vfm rfl) (bc (vb 0x2606a0930d411f1601991e122b26c0d51856861811c21a918826d vjc rfl) vc))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vbs vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vid : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[3,6]⟩,⟨.or,[4,7]⟩,⟨.or,[5,8]⟩,⟨.or,[1,11]⟩,⟨.or,[13,0]⟩,⟨.or,[12,10]⟩,⟨.or,[15,0]⟩,⟨.or,[12,14]⟩,⟨.and,[13,19]⟩,⟨.or,[18,20]⟩,⟨.and,[14,17]⟩,⟨.or,[21,22]⟩,⟨.not,[23]⟩,⟨.and,[16,15]⟩,⟨.or,[24,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125428__k15_aux
theorem PEqualNP.Outside.V_meta_125428__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13864661152 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13864661152 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125428__k15_aux.vid, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125428__k15_aux.vid], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125428__k15_aux.lower PEqualNP.Outside.V_meta_125428__k15_aux.vgAll C hf rb hr
