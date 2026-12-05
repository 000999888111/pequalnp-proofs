import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125396__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbp : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbp k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbp k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbp k (insert z av))
def van : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => van u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, van u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, van u (insert z av0) av)
def vg8 (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbi (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vg8 bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vo : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbi bop uop s z s' ∧ vo zs s'
variable {bop uop goal}
theorem vb2 {k n : ℕ} {av : Finset α} (h : vbp bop uop goal k av) (hle : k ≤ n) :
    vbp bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbk {k : ℕ} {av1 av2 : Finset α} (h : vbp bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbp bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem vbe {u : ℕ} {av0 av1 av2 : Finset α}
    (h : van bop uop u av0 av1) (hsub : av2 ⊆ av1) : van bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vd7 {u m : ℕ} {av0 av : Finset α}
    (hr : van bop uop u av0 av) (hb : vbp bop uop goal m av) :
    vbp bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbk hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcl {u : ℕ} {av0 av : Finset α} (h : van bop uop u av0 av) :
    van bop uop (u + 1) av0 av := Or.inl h
theorem vc0 {u : ℕ} {av0 av : Finset α} (h : van bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    van bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vc1 {u : ℕ} {av0 av : Finset α} (h : van bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    van bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : van bop uop u av0 s) (hs : vbi bop uop s z s') :
    van bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbe (vc0 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbe (vc1 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdn {k : ℕ} {av : Finset α} (h : vbp bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vo bop uop goal zs s := by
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
theorem vcb {zs : List α} {s : Finset α} (h : vo bop uop goal zs s) :
    vbp bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbk hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbk hb hsub⟩)
theorem vac {zs : List α} {s : Finset α} (h : vo bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : vo bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem vb7 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vo bop uop goal zs s) (hc : s.card = zs.length + 1) :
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
def vds (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vg8 bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbj : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vds bop uop ls s z s' ∧ vbj z zs s'
variable {bop uop goal}
theorem vp {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbj bop uop goal ls zs s) :
    vo bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbi bop uop s0 z1 s1) (h2 : vbi bop uop s1 z2 s2)
    (hnot : ¬ vds bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbi bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbi bop uop s0 z2 sm ∧ vbi bop uop sm z1 s2) := by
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
def vdr : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vdr xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ vdr xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vdr xs ys) :
    vdr (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vdr ys xs := by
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
def v4 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbi bop uop s0 z sm ∧ v4 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v4 bop uop p s0 s1) (h2 : v4 bop uop q s1 s2) :
    v4 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v4 bop uop p s0 s1) (h2 : vbi bop uop s1 z s2) :
    v4 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v4 bop uop p s0 s1) (h2 : vo bop uop goal q s1) :
    vo bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v4 bop uop p s0 s) :
    van bop uop p.length av0 s := by
  have h0 : van bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      van bop uop u av0 s1 → v4 bop uop p s1 s2 → van bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vo bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vo bop uop goal ys s') → ¬ vdr ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v4 bop uop pfx s0 s →
      vo bop uop goal sfx s →
      vbj bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vds bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v4 bop uop prev_rev.reverse s0 s_prev ∧ vbi bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v4 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v4 bop uop L s_cur s_prev ∧ vbi bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v4 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v4 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbi bop uop s_cur u sm ∧ v4 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : van bop uop prev_rev.reverse.length av0 s' :=
            vbe (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vo bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbp bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using vcb htr_short
          have hb_all : vbp bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd7 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdn hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vo bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdr ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v4 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdo {k : ℕ} {av0 : Finset ℕ} (h : vbp bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbj bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdn h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vo bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vo bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vo bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vo bop uop goal xs s) ht_spec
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
theorem vap {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vg7 {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vz (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma vag (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma ves (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vb4 (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vw (x : ℕ) : ve x 0 = x % 64 := by rw [vb4]; simp
lemma vv (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vb4, vb4, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : ve x l < 64 := by
  rw [vb4]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : ve x l = 0 := by
  rw [vb4]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma vay (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb6 (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vca : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [vw] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vv] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vw, vw, vw, hmod]
      | succ l => rw [vv, vv, vv, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vk : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : y % 64 ≤ x % 64 := by simpa [vw] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vv] using hle (l + 1) (Nat.succ_lt_succ hl)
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
          have hhd : b % 64 ≤ a % 64 := by simpa [vw] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vv] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vw, vw, vw, hmod]
    | succ l => rw [vv, vv, vv, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vh : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vh L
def v0 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v0 K rest
lemma packedGuard_lt (L : ℕ) : vh L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold vh; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : ve (vh L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold vh
    cases l with
    | zero => rw [vw]; omega
    | succ l =>
      rw [vv]
      have hdiv : (32 + 64 * vh L) / 64 = vh L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma vaj : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vh L = vh L ↔ ∀ l < L, 32 ≤ ve x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vh]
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
    unfold vh
    have hm : (32 + 64 * vh L) % 64 = 32 := by omega
    have hd : (32 + 64 * vh L) / 64 = vh L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vw]; exact h0
      | succ l => rw [vv]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vw] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vv] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbs (K : ℕ) (lanes : List (ℕ × ℕ))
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
      | zero => rw [vw]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vv]
        have hdiv : ((32 + K - p.2) + 64 * v0 K rest) / 64 = v0 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vam {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vgp {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma vfo {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
def vr (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vg2 (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vx (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v5 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbm {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma vaz {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vcm {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vr M' av (a &&& M')) (hb : vr M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vr M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vx] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vx]; simpa [Nat.and_self] using hb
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
        · rw [ha1, Nat.or_comm, vaz (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vaz (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcn {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vr M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vr M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbm hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vg (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma v2 (M' w : ℕ) : vg M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vg; simp
theorem vao {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vo (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vr M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vg M' w = true)).card ≤ zs.length ∧
        vbp (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vg M' target = false := by
      cases h : vg M' target
      · rfl
      · rcases (v2 M' target).mp h with h0 | h1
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
    have hinv_rest : ∀ w ∈ rest, vr M' av (w &&& M') := fun w hw =>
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
        rw [v2] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vx]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v5]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vg M' a = true ∨ vg M' b = true ∨ vg M' z = true
      · have hz_in : vr M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (v2 M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h0]; left; simp
              · rw [v5, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v5, h1, Nat.or_comm, vaz (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (v2 M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h0]; left; simp
              · rw [v5, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v5, h1, vaz (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (v2 M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vr M' av (w &&& M') := fun w hw =>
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
        rcases vcm av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vr M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vr M' (insert (z &&& M') av) (w &&& M') := by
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
        rw [hzeq, Bool.eq_iff_iff, v2, v2, vbm hsub]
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
      · have hz_in : vr M' av (z &&& M') := by
          rcases (v2 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vr M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vcn hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vr M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vr M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vdu (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vd5 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v8 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdu, vd5]
lemma v7 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdu, vd5]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v8, v8, v8]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v8, v8, v8]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v7, v7, v7]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v7, v7, v7]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v8, v8]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v7, v7]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def var (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcx (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ var M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [var, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem vet (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vb8 (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vg6 (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vfr (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vg6 ls a b s = true := by
  unfold vg6; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vfr ls a s = true := by
  unfold vfr; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def v3 (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbv (d : Bool) : v3 d [] = 0 := rfl
theorem vav (d : Bool) (w : W) (ws : List W) : v3 d (w :: ws) = (wsep d w) ||| v3 d ws := rfl
theorem veq (d : Bool) (l1 l2 : List W) : v3 d (l1 ++ l2) = v3 d l1 ||| v3 d l2 := by
  induction l1 with
  | nil => simp [vbv]
  | cons x xs ih => simp [vav, ih, Nat.or_assoc]
theorem vcw (d : Bool) (ws : List W) (r : ℕ) :
    (v3 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbv]
  | cons w ws ih => simp [vav, ih]
def vb3 (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (v3 true tl) (fun suf =>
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
def vdf (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vb3 m60 ws 0 0) true (Nat.beq (v3 false ws) m60)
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
def va9 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vd6 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va9 cell z ws = true := by
  unfold va9; simp only [brec, memW_eq]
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
theorem vj2 (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vbx (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vdg (target : ℕ) (ws : List W) : vbx target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vbx]; rfl
    | cons _ _ => simp [vbx]
def vbz (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vc9 (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vj0 (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vc7 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vdf m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v3 false c) m60))
    chkT
def vl2 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (v3 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc7 m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc7 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc7 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vc7 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vl3 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vl2 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va9 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vl3 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vg6 ls a.tt b.tt tt)
def vi3 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vi4 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vi3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vl6 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v3 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc7 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vc7 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vl7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vl6 m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va9 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vl7 cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfr ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgr (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vbx target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vi4 cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vi4 cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v3 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vdi (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vbx target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbz target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc9 cell target ngoal ws)
            (fun k2 _ => vgr cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vch (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v3 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vdf m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vgl (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vc7 m60 chkT chkS next ls pz c = (vch m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vc7 vch; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v3 false c) m60 <;> cases vdf m60 c <;> simp
def vbh (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vg6 ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va9 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v3 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vch m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vch m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vch m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vch m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbl (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbh cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbh cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbl cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vau (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbl cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vau cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcu (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfr ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va9 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v3 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vch m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vch m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vgq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcu cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vgq cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vei (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v3 false st0.ws) m60 then vau cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vau cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vgq cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdq {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vjx (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbh cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vl3 vl2 vbh rOfW
  simp only [vet, brec, vj2, vb8, vgl]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vg6 ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va9 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
  · cases vg6 ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va9 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vi3 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbl cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vi3 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vet, brec, brec, ih, vjx, vjx]
    simp only [vbl, List.any_append]
    cases (vbh cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbh cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vi4 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vau cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vi4 cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vi3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vet, brec, ih, bInner_eq]
    simp only [vau, List.any_append]
    cases (vbl cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcu cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vl7 vl6 vcu
  simp only [vet, brec, vj2, vb8, vgl]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfr ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va9 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdq, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vgq cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vgq, List.any_append]
    cases (vcu cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vfj (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgr cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vbx target st0.ws || (vei cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgr vei
  simp only [vet, vb8, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v3 false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbx target s.ws) = true)
    (h2 : (L.flatMap (vei cell m60 guard (k + 2))).all
      (fun (s : St) => !vdi cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdi cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !vgr cell target m60 guard (k + 2) (vdi cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [vfj]
  have hng : vbx target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vei cell m60 guard (k + 2) s).any (fun c => vdi cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vei cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def vbb (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v3 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vdf m60 l else true)
end FastEval
section Soundness
def vdp (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdp w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdp w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdp w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdp w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vah {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdp w.c lanes.length (fun l => vg (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ va1 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vb6]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vgp ha1 hb1
  refine ⟨h1, fun he => (v2 _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma va3 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v8, v7]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbt {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v8, v7]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbf {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v8, v7]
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
  · rw [vx, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨va1 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vb6]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vgp u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vx]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vam ha.hb.1, fun l hl => ?_⟩
    rw [vay]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vfo u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vx, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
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
  · refine ⟨vam ha.ha.1, fun l hl => ?_⟩
    rw [vay]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vfo u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v5, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨va1 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vb6]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vgp u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v5]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vaz (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vaz (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v8, v7]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbm (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbm (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vay, vb6]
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
lemma vd3 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
    (h : vo (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v3 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcw, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [vbf (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [vbf (hwf w hw)] at hwr; simp [hr] at hwr
lemma vas {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vo (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v3 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := vac h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcw, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vb7 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vd3 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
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
    ∀ (zs : List ℕ) (s : Finset ℕ), vo (bopM M) (uopM M) target zs s → s.card = zs.length →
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
        obtain ⟨w, hw, hd⟩ := vb7 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vd3 M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vd3 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vd3 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vb7 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vd3 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdh {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v3 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vag, vag]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcw, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [vbf (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [vbf (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [vbf (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vb3 (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, vag]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v3 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vb3 (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vb3 (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vb3 (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vb3 (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vet, brec]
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
        rw [vag, Nat.testBit_lor, va3 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vag, Nat.testBit_lor, vz, vbt hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vag, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vag, Nat.testBit_lor, va3 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [vag, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [vag, Nat.testBit_lor, vz, vbt hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [vag, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, vag, Nat.testBit_lor, va3 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vag, Nat.testBit_lor, vz, vbt hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdh rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [vag, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vag, Nat.testBit_lor, va3 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vag, Nat.testBit_lor, vz, vbt hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdh rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vb8, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdh rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdh rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vbg {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vo (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vdf (2 ^ pairs.length - 1) ws = true := by
  unfold vdf; rw [brec]
  by_cases h0 : Nat.beq (v3 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := vac h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vas hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vb0 {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vo (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbz target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vap hnd h
    simp [vbz, vb8, ha]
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
        · rcases hz.1 with he | he <;> simp [vbz, vb8, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbz, vb8, Bool.or_eq_true, Nat.beq_eq, vz]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbz, vb8, Bool.or_eq_true, Nat.beq_eq, vag]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vap hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbz, vb8, hx, hae]
lemma vcz {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vo (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vc9 M target (M ^^^ target) ws = true := by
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
  · have hr1 := vb0 hnd h h1
    cases ws with
    | nil => simp [vbz] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc9, vbz] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbz, vb8, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc9, vet, vb8, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbz] at hr1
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
            simp [vc9, vb8, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc9, vet, vb8, Bool.or_eq_true, Nat.beq_eq, vz, vag, ves]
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
            simp only [vc9, vet, vb8, Bool.or_eq_true, Nat.beq_eq, vz, vag]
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
    vn ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vn]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vah hwf_w).2 l hl
    simp only [vn, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vg (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vg (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vn at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbn (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      van (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vr M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vn ws l = 32 + u + k
lemma vba {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbn avM_fn lanes k pz ws)
    (htr : vo (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vh lanes.length = vh lanes.length := by
  rw [vaj lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vr (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vao hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd7 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb2 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v3 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v3 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbl cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbl, List.mem_append, List.reverse_nil, vbv, vag, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbl, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vav, vag, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v3 d l0)) (v3 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v3 d l0)) (v3 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vau cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vau, List.mem_append, List.reverse_nil, vbv, vag, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vau, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vav, vag, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcu cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v3 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vgq cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vgq, List.mem_append, List.reverse_nil, vbv, vag, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vgq, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vav, vag, Nat.or_assoc] using hc
lemma vd8 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vn l1 l = vn l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbn avM_fn lanes (k + 1) pz ws)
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
    vbn avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := vah hwf_a
  have hbc_bl := vah hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vam hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact va1 (va1 hwf_a.ha.1 hwf_b.ha.1) (vam hwf_a.hb.1)
    · exact va1 (vam hwf_a.ha.1) (va1 hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vay, vb6]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vay]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (vfo h1 h2).1
  have hadd := vca lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vk lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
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
        van (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vr M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vn (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vn ws l = ve a.c l + ve b.c l + vn r l := by
      rw [vd8 hperm l]; simp only [vn, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vn (nw :: r) l = ve nw.c l + vn r l := by
      simp only [vn, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vcm av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcl hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vay, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vc0 hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vay, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vr (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (v2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h0]; left; simp
            · rw [v5, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v5, h1, Nat.or_comm, vaz (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (v2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h0]; left; simp
            · rw [v5, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v5, h1, vaz (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vay] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vk lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vn (nw :: b :: r) l = ve b.c l + vn (nw :: r) l := by
      simp only [vn, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vk lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vn (nw :: a :: r) l = ve a.c l + vn (nw :: r) l := by
      simp only [vn, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vk lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vk lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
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
    (hinv : vbn avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbn avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vah hwf_a
  have hsub0 := vk lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        van (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vr M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vn (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vn ws l = ve a.c l + vn r l := by
      rw [vd8 hperm l]; simp only [vn, List.map_cons, List.sum_cons]
    have hsum_nwr : vn (nw :: r) l = ve a.c l + vn r l := by
      simp only [vn, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vcn (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcl hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vc1 hr_av ha' hz', ?_, by omega⟩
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
      have hz_in : vr (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbm (hL_sub _ hmem)]
        rcases (v2 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := vk lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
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
lemma vgn {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbn avM_fn lanes (k + 3) pz ws)
    (hpor : vbj (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vei M (2 ^ pairs.length - 1) (vh lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbn avM_fn lanes (k + 2) c.pz c.ws ∧
        vbj (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vp hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vap hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vp htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := vac htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vaj lanes.length pz hinv.1).mp (vba hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vh lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vch m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vch; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vbg hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vas hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → v3 d cws = m60) →
          ∃ c ∈ vau M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbn avM_fn lanes (k + 2) c.pz c.ws ∧
              vbj (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : va9 M z ws = true :=
          vd6 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vg6 ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbn avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := vba hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vaj lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vaj lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vah hwf_a; have hbc_bl := vah hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vah hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vk lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vk lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vk lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vk lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : v3 d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (v3 d l0)) (v3 d l1)) (v3 d post) = v3 d r := by
          simp [r, veq, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbh M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v3 d l0)) (v3 d l1)) r post isOr := by
          unfold vbh
          have hpor' : vg6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vz, vag, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vz, vag, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va9 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vz, vag, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v3 d l0)) (v3 d l1)) (v3 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v3 d r := by
            rw [hbase_cut, vag, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v3 d l0)) (v3 d l1)) (v3 d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| v3 d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vz, vag, ves] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v3 d r) m60 = true := by simpa [Nat.beq_eq, vav] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v3 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vag, ← hcut, vav, vav]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v3 d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v3 d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, vag, ← hcut, vav, vav]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v3 d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vau M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vau M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vei; simp only [vj0]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v3 false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vas hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vg7 hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vg2 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vas hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vg7 hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => vad hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vg2 M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => vad hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va9 M z ws = true :=
        vd6 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vfr ls a.tt z = true := porOk1_of ls a.tt z (by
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
      have hcpz_gd : cpz &&& gd = gd := vba hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vaj lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vaj lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vah hwf_a
          have hsa := vk lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v3 true cws = m60 := vad hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v3 true l0)) (v3 true post) = v3 true r := by
        simp [r, veq]
      have hun : ⟨z, cpz, cws⟩ ∈ vcu M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v3 true l0)) r post := by
        unfold vcu
        have hpor' : vfr ls a.tt (Nat.xor M a.tt) = true := by simpa [ves, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va9 M (Nat.xor M a.tt) ws = true := by simpa [ves, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v3 true l0)) (v3 true post)) a.s1 = wsep true nw ||| v3 true r := by
          rw [hbase_cut, vag, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v3 true r) m60 = true := by simpa [Nat.beq_eq, vav] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vgq M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vgq M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vei; simp only [vj0]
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
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbn avM_fn lanes k pz ws →
      vbj (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdi M target (M ^^^ target) (2 ^ pairs.length - 1) (vh lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vap hnd hpor
    simp [vdi, vdg, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vb0 hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcz hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgr M target (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)
          (vdi M target (M ^^^ target) (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)) ls pz ws = true
        have hst := vfj M target (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)
          (vdi M target (M ^^^ target) (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdg, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vgn hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vaw (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vaw tt rest
def vax (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vax tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (vaw tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vaw], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vaw
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vw]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vaw tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vz] using he
      | succ l =>
        rw [vv]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vaw tt rest) / 64 =
            vaw tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (vax tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vax], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vax
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vw]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vax tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vz] using he
      | succ l =>
        rw [vv]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vax tt rest) / 64 =
            vax tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vej {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vn ws l ∧ vn ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vn, vb4], by simp [vn]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vah hwf_w
    have hadd := vca lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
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
def vf : ℕ := 11266432053
lemma vg3 : vd = 2 ^ NM - 1 := by decide +kernel
lemma vai (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vg3, Nat.testBit_two_pow_sub_one]
def vi2 : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vd2 : List (List Bool) := vi2.map oneRow
def vbd : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbd.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbu (M k : ℕ) : Prop := ¬ vbp (bopM M) (uopM M) (vf &&& M) k (avM M)
def vd4 (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vaw w.tt lanes) && Nat.beq w.b (vax w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vaw w lanes
  let b := vax w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va8 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va8 xs acc else va8 xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := var M target (List.range NM)
  let raw := (vbd.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va8 raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := var M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vf M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vh lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vf p.1) 0 && !Nat.beq (Nat.land vf p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vd4 M pairs lanes) &&
  vbd.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (vbd.map (fun x => Nat.land x M)).contains w.tt)
lemma veh {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vd4 M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vd4 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vz, vag, ves] at h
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
theorem vak (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vdu, getD_map_row]
theorem vft {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vfs {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem vfp (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vif {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vak, vak, vfp]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vft h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfs (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vak, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vft h)]; exact hi)
  · rw [vfs (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vak, vfs (by omega)]; rfl
lemma vg4 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vai]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vi7 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vai]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vih (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vct {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vak, vfp]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vft h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vr vd av (beh W i))
    (g : Gate) (hg : vih g) :
    ∃ z, (vr vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [vai]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [vai]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vct hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vct hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vct hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vct hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vct hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vct hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vak, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vct hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vg4 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vg4 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vct hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vi7 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vi7 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vct hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vak, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfu (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfu gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfu]
  | cons g gs ih => intro W; show vfu gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vih g)
    (ht0 : vf ≠ 0) (ht1 : vf ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vr vd av (beh W i)) → ∀ o, beh (vfu gs W) o = vf →
      vbp (bopM vd) (uopM vd) vf gs.length av := by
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
    · have hinv' : ∀ i, vr vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vif hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vr vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vif hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vr vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vif hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vd2.length = NM := by decide +kernel
lemma vjz : ∀ w ∈ vd2, w.length = 12 := by decide +kernel
lemma vcg : vf ≠ 0 ∧ vf ≠ vd ∧ vf &&& vd = vf := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vd2 i
    Nat.beq x 0 || Nat.beq x vd || (vbd.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vi2.map (fun p => (11266432053 : ℕ).testBit (6 * p.1.val + p.2.val))) = vf := by decide +kernel
def va0 (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (va0 i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [va0]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [va0, if_pos h] using h
    · simp only [va0, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [va0, if_pos h] using h.symm
    · simp only [va0, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold va0
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vl : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => va0 i j (vl xs w)
def vcv : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcv xs)
theorem va2 (xs : List (Nat × Nat)) (w k : Nat) :
    (vl xs w).testBit k = w.testBit (vcv xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vl xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcv xs).surjective k
  simpa only [va2] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a &&& b) = vl xs a &&& vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va2, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a ||| b) = vl xs a ||| vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va2, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a ^^^ b) = vl xs a ^^^ vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va2, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vl xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [va2]
theorem vcd (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbp (bopM m) (uopM m) g k s →
    vbp (bopM (vl xs m)) (uopM (vl xs m))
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
def vm (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbp (bopM M) (uopM M) (vf &&& M) k (avMA M A)
def vcc : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vcc xs (am / 2) else vcc xs (am / 2)
def inpA (am : ℕ) : List ℕ := vcc vbd am
theorem subRefuteFrom_all {M k : ℕ} (h : vbu M k) : vm M vbd k := h
theorem subRefute_of_all {M k : ℕ} (h : vm M vbd k) : vbu M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem vb9 {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : vm M A' k) : vm M A k :=
  fun hb => h' (vbk hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : vm M A' k) : vm M A k :=
  vb9 (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ vcc L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [vcc] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [vcc] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : vbu M k) : vm M (inpA am) k :=
  vb9 (fun a ha => maskList_sub vbd am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, vbu p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, vm p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def vbo (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbj (bopM M) (uopM M) (vf &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vbo M A K []) :
    vm M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : vbo M A' K req) (h2 : vbo M A K (w :: req)) : vbo M A K req := by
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
def vdt (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vaq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := var M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va8 raw []).map (mkW pairs lanes)
def vde (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := var M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vf M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vh lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vf p.1) 0 && !Nat.beq (Nat.land vf p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vd4 M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : vl xs M = M')
    (hT : vl xs (vf &&& M) = vf &&& M')
    (hA : (avMA M A).image (vl xs) = avMA M' A')
    (h : vm M' A' k) : vm M A k := by
  intro hb
  have hb' := vcd xs M (vf &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def veg (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := var M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vf M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vh lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vf p.1) 0 && !Nat.beq (Nat.land vf p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vde M target ngoal m60 guard binit K lanes inpw A =
      (veg M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vd4 M (var M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc8 : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va8 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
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
theorem vcf : ∀ (xs acc : List ℕ), acc.Nodup → (va8 xs acc).Nodup := by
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
theorem vck (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vaq M target lanes A).map W.tt =
      va8 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vgm {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vd4 M pairs lanes (mkW pairs lanes y) = true := by
  have e : vd4 M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vaw y lanes) (vaw y lanes) && Nat.beq (vax y lanes) (vax y lanes) &&
      Nat.beq (Nat.lor (vaw y lanes) (vax y lanes))
        (Nat.lor (vaw y lanes) (vax y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbr {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vaq M target lanes A) :
    ∃ x ∈ A, w = mkW (var M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vaq, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vc8 _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : veg M target ngoal m60 guard binit K lanes = true) :
    vde M target ngoal m60 guard binit K lanes (vaq M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vck]; exact vcf _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbr hw
    exact vgm (by rw [vz, vz, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vaq M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vck]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc8 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbr hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : vm M A K) :
    vbo M A K req := by
  intro zs S hle hS _ hpor
  exact h (vbk (vb2 (vcb (vp hpor)) hle) hS)

def vg9 : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vg9 n (Nat.div h 4096)
abbrev vi9 (h : ℕ) : List (ℕ × ℕ) := vg9 96 h

def vl4 (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (vl xs M) M' &&
  Nat.beq (vl xs (Nat.land vf M)) (Nat.land vf M') &&
  decide ((avMA M A).image (vl xs) = avMA M' A')
theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : vl4 xs M M' A A' = true) (hs : vm M' A' k) : vm M A k := by
  unfold vl4 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, vz, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : vm M A' k) : vm M A k := subRefuteFrom_mono h hs

theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbx target s.ws) = true)
    (h2 : (L.flatMap (vei cell m60 guard (k + 2))).all
      (fun (s : St) => !vdi cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdi cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : vbo M A K req) : vbo M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem vby : ∀ (L : List ℕ) (am : ℕ), (vcc L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vcc]
    split_ifs
    · exact (vby xs (am / 2)).cons₂ x
    · exact (vby xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbd.map (· &&& vd)).Nodup := by decide +kernel
def vjy (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vf Ms) 0 &&
  !Nat.beq (Nat.land vf Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va5 {Ms Ks K m : ℕ} (h : vjy Ms Ks K (inpA m) = true) (hL : vm Ms (inpA m) Ks) :
    vbo vd (inpA m) K (inpA m) := by
  unfold vjy at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vf &&& Ms ≠ 0 := fun he => by simp [vz, he] at ht0b
  have ht1 : vf &&& Ms ≠ Ms := fun he => by simp [vz, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vp hpor
  have hinv : ∀ w ∈ S, vr Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := vao (M := vd) (M' := Ms)
    (target := vf &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vg Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbd.map (· &&& vd)) :=
      (List.filter_sublist.trans (vby vbd m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (v2 _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vb2 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vde M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vm p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdt M req l && vbb m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbj (bopM M) (uopM M) (vf &&& M) 0 zs (l.map W.tt).toFinset) :
    vbo M A K req := by
  unfold vde at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vz, ves,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := var M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcx M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    veh (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbj (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbs K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vej hwf_l (by omega)
  have hsub_bi := vk lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbn (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact vba (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbv] at h1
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
              rw [Nat.testBit_land, vai] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vai] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, var, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbb m60 guard binit K l = true := by
    unfold vbb
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vz]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vas hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbg hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdt M req l = true := by
    simp only [vdt, List.all_eq_true, vz, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdt M req l && vbb m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (var vd vf (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (veg vd vf (Nat.xor vd vf) m60F 0 0 K [] &&
      (((vaq vd vf [] vbd).sublists.filter (vbb m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vbo vd (inpA m) K (inpA m)) : vm vd vbd K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbd) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : vbb m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vaq vd vf [] vbd).sublists.filter (vbb m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbr (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vz, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vz, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=vm m (inpA a) k
abbrev root (a:Nat):=vbo vd (inpA a) 14 (inpA a)
def vi5 : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vi5,root a):vbu vd 14 :=
 subRefute_of_all (coverTop (masks:=vi5) (by decide +kernel) ha)
theorem refute_core (main_refute:vbu vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vih g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11266432053 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vr vd (avM vd) (beh vd2 i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vd2 i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vd2 i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vjz (Nat.le_of_not_lt h))
  have hfin : beh (vfu C.gates vd2) C.output = vf := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vd2; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb2 (to_buildM C.gates hF vcg.1 vcg.2.1 12 vd2 (avM vd) vjz hX_len hinv C.output hfin) hs
  rw [← vcg.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vbu vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (11266432053 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125396__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vg8 (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vg8 (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vg8 (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vx,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v5,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbm sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vo (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vo (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vo]⟩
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
def Y (j:Nat):Nat:=11266432053+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vf) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vg3,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=11266432053 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=11266432053+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vu (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbp (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vd1 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbj (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem vbc {M K : ℕ} {A : List ℕ} (h : vd1 Q M A K []) :
    vu Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va6 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := var M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vh lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vd4 M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va6 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdt M req l && vbb m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vd1 Q M A K req := by
  unfold va6 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vz, ves,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := var M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcx M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    veh (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbj (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbs K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vej hwf_l (by omega)
  have hsub_bi := vk lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbn (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact vba (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbv] at h1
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
              rw [Nat.testBit_land, vai] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vai] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, var, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbb m60 guard binit K l = true := by
    unfold vbb
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vz]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vas hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbg hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdt M req l = true := by
    simp only [vdt, List.all_eq_true, vz, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdt M req l && vbb m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdi M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcj (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdt M [] l && p l) = L.filter p := by
  have h : (fun l => vdt M [] l && p l) = p := by
    funext l; simp [vdt]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va6 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine vbc (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcj]; exact hRoots
def vbq (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := var M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vh lanes.length) &&
  Nat.beq binit (v0 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va6 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbq Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vd4 M (var M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vce {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbq Q M target ngoal m60 guard binit K lanes = true) :
    va6 Q M target ngoal m60 guard binit K lanes (vaq M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vck]; exact vcf _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbr hw
    exact vgm (by rw [vz, vz, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vaq M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vck]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc8 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbr hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbq Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vaq M target lanes A).sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdi M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAV (vce hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbp (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vl (vi9 code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=vcd (vi9 code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vo (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vl1 (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vg m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vl1 d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vl1,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vr m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vao sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb2 hb (by omega))
lemma vat (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 have et:vf &&& vd=vf:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
abbrev vef:=Nat × Nat × List Nat
def vj4 (M T:Nat) (b:vef):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vu T b.1 b.2.2 b.2.1
def vij (M T:Nat) (b:vef):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(var m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbq T m t (m ^^^ t) q 0 0 k [] &&
 (((vaq m t [] b.2.2).sublists.filter (vbb q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vdi m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vef} (h:vij M T b=true):vj4 M T b:=by
 simp only [vij,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vef) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vg b.1)).length)) &&
 words.all (fun x=>vg b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vo (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma vl5 {M T} {b:vef} (h:vj4 M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vr b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (v2 _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vg b.1)).toFinset=xs.toFinset.filter (fun w=>vg b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vg b.1))
  change (xs.filter (vg b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vao hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb2 hv (by omega))
inductive va7 where
| leaf : vef → va7
| branch : Nat → va7 → va7 → va7
def va4 (M T:Nat):va7 → Bool
| .leaf b => vij M T b
| .branch _ l r => va4 M T l && va4 M T r
def vii (x:Nat):va7 → vef
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vii x l else vii x r
lemma vi6 {M T} (t:va7) (x:Nat) (h:va4 M T t=true):vj4 M T (vii x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [va4,Bool.and_eq_true] at h
  simp only [vii];split
  · exact il h.1
  · exact ir h.2
def vj3 (t:va7) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (vii x t) k ws
lemma safePick {M T} {t:va7} (key:Nat → List W → Nat) (h:va4 M T t=true):
 Safe M T (vj3 t key):=by
 intro k ws zs nd tr hl
 unfold vj3
 rw [vet]
 split
 · rfl
 · exact vl5 (vi6 t _ h) k ws zs nd tr hl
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
def vj1 : va7 → List vef
 | .leaf x => [x]
 | .branch _ a b => vj1 a ++ vj1 b
def vg5 (f: vef → Nat) (l:List vef):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:va7):Nat → List W → Nat:=
 let a:=vj1 t
 let col:=fun (i:Nat)=>vg5 (fun b=>b.2.2.getD i 0) a
 stT (vg5 (fun _=>1) a) fun rep=>
 stT (vg5 Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (vg5 (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vdv (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vbx target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbz target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc9 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgr cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbn avM_fn lanes k pz ws →
      vbj (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdv f M target (M ^^^ target) (2 ^ pairs.length - 1) (vh lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vap hnd hpor
    simp [vdv, vdg, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vb0 hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcz hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgr M target (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)
          (vdv f M target (M ^^^ target) (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vp hpor) hle]
        dsimp only
        have hst := vfj M target (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)
          (vdv f M target (M ^^^ target) (2 ^ pairs.length - 1) (vh lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vdg, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vgn hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem vcy {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va6 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdt M req l && vbb m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdv f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vd1 Q M A K req := by
  unfold va6 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vz, ves,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := var M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcx M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    veh (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbj (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbs K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vej hwf_l (by omega)
  have hsub_bi := vk lanes.length (v0 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbn (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact vba (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbv] at h1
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
              rw [Nat.testBit_land, vai] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vai] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, var, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbb m60 guard binit K l = true := by
    unfold vbb
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vz]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vas hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbg hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdt M req l = true := by
    simp only [vdt, List.all_eq_true, vz, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdt M req l && vbb m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdv f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va6 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdv f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine vbc (vcy (req := []) safe hchk hL ?_)
  rw [vcj]; exact hRoots
theorem vj {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbq Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vaq M target lanes A).sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdv f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAVX safe (vce hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125396__k15_aux
namespace PEqualNP.Outside.V_meta_125396__k15_aux
section
variable {Q:Nat}
theorem prove_rootFreeExactVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbq Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hOne : (!vbb m60 guard binit K (vaq M target lanes A) ||
      !vdv f M target ngoal m60 guard K 0 (Nat.sub binit (sumC (vaq M target lanes A))) (vaq M target lanes A)) = true) :
    vd1 Q M A K A := by
  apply vcy safe (vce hchk) hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl_filt, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl_sub, hl_cond⟩ := List.mem_filter.mp hl_filt
  have hl_s : l.Sublist (vaq M target lanes A) := List.mem_sublists.mp hl_sub
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true _ _ |>.mp hl_cond
  have hsub_len : (vaq M target lanes A).length ≤ l.length := by
    have hnd : ((vaq M target lanes A).map W.tt).Nodup := by
      rw [vck]; exact vcf _ _ List.nodup_nil
    have hfs : ((vaq M target lanes A).map W.tt).toFinset ⊆ (l.map W.tt).toFinset := by
      intro tt htt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htt)
      obtain ⟨x, hx, hxe, _, _⟩ := vbr hw
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
      subst hxe
      simpa [mkW, vz] using List.mem_toFinset.mpr hmem
    have hc := Finset.card_le_card hfs
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
    have h2 : (l.map W.tt).toFinset.card ≤ l.length := by
      simpa [List.length_map] using List.toFinset_card_le (l.map W.tt)
    omega
  have hleq : l = vaq M target lanes A := hl_s.eq_of_length (Nat.le_antisymm hl_s.length_le hsub_len)
  subst hleq
  simpa [hok] using hOne
end
def vfi (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vfi x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vfi x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vfi x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vg m)).length ∧
 (ws.map W.tt).all (fun x=>vg m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vfi x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vet,vz] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vg m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vb8,vg]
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
def vda (t:va7) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vii x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma v9 {M T} {t:va7} (key:Nat → List W → Nat) (h:va4 M T t=true):
 Safe M T (vda t key):=by
 intro k ws zs nd tr hl
 unfold vda
 rw [vet]
 cases Nat.beq (key k ws) 0
 · let b:=vii (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=vl5 (vi6 t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def vi8 (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vi8 (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vfq (t:va7):Nat → List W → Nat:=
 let a:=vj1 t
 let col:=fun (i:Nat)=>vg5 (fun b=>b.2.2.getD i 0) a
 stT (vg5 (fun _=>1) a) fun rep=>
 stT (vg5 Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vg5 (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
end PEqualNP.Outside.V_meta_125396__k15_aux

namespace PEqualNP.Outside.V_meta_125396__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [4111,8432,20224,33041,66082,132164,264328]
abbrev vgA2 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA3 : List Nat := [271,752,1041,2082,4164,8328]
abbrev vgA4 : List Nat := [15,240,3840,4369,9284,18568]
abbrev vgA5 : List Nat := [15,240,3840,61440,69905,148548,297096]
abbrev vgA6 : List Nat := [65551,131312,265984,585728,1052945,2105890,4211780,8423560]
abbrev vgN7 : Nat := 1048575
abbrev vgN8 : Nat := 10746334260
abbrev vgN9 : Nat := 34359738367
abbrev vgNa : Nat := 126359589
abbrev vgNb : Nat := 2148016256
abbrev vgNc : Nat := 9223372036854775807
abbrev vgNd : Nat := 654311424
abbrev vgNe : Nat := 2148008064
abbrev vgNf : Nat := 34905131040
abbrev vcq : Nat := 14942208
abbrev vcr : Nat := 34368129024
abbrev vc3 : Nat := 1074008128
abbrev vc4 : Nat := 2148008066
abbrev vc5 : Nat := 8521760
abbrev vc6 : Nat := 17184064528
abbrev vdd : Nat := 17184064512
abbrev vdj : Nat := 8592032264
abbrev vdk : Nat := 34086914
abbrev vdl : Nat := 4294967295
abbrev vdm : Nat := 637534208
abbrev vdx : Nat := 8592032256
abbrev vdy : Nat := 620756992
abbrev vdz : Nat := 10223616
abbrev vd0 : Nat := 34368129056
abbrev vd9 : Nat := 1152921504606846975
abbrev vea : Nat := 68719476735
abbrev vem : Nat := 587202560
abbrev ven : Nat := 630607872
abbrev veo : Nat := 2148007938
abbrev vep : Nat := 536872992
abbrev veu : Nat := 8592065024
abbrev vev : Nat := 11272192
abbrev vew : Nat := 545392672
abbrev vex : Nat := 17039425
abbrev vey : Nat := 34078722
abbrev vez : Nat := 17043456
abbrev ve0 : Nat := 1073741823
abbrev ve1 : Nat := 60129542144
abbrev ve2 : Nat := 34368260096
abbrev ve3 : Nat := 1073745920
abbrev ve4 : Nat := 27917287424
abbrev ve5 : Nat := 545259520
abbrev ve6 : Nat := 545390624
abbrev ve7 : Nat := 545261600
abbrev ve8 : Nat := 545390592
abbrev ve9 : Nat := 16515072
abbrev vfa : Nat := 1056964608
abbrev vfb : Nat := 67645734912
abbrev vfc : Nat := 1090785345
abbrev vfd : Nat := 2181570690
abbrev vfe : Nat := 4363141380
abbrev vff : Nat := 8726282760
abbrev vfg : Nat := 17452565520
abbrev vfh : Nat := 68719476799
abbrev vfv : Nat := 17043457
abbrev vfw : Nat := 14680064
abbrev vfx : Nat := 1074008064
abbrev vfy : Nat := 1073745921
abbrev vfz : Nat := 12058624
abbrev vf0 : Nat := 34896611328
abbrev vf4 : Nat := 10746333184
abbrev vf5 : Nat := 1074008065
abbrev vf6 : Nat := 46170898432
abbrev vf7 : Nat := 8726249984
abbrev vf8 : Nat := 8598326272
abbrev vf9 : Nat := 60144225792
abbrev vga : Nat := 2181038082
abbrev vgb : Nat := 536870944
abbrev vgc : Nat := 2148016128
abbrev vgd : Nat := 771751936
abbrev vge : Nat := 57996217782
abbrev vgf : Nat := 2156399668
abbrev vgg : Nat := 2156398592
abbrev vgh : Nat := 69810262081
abbrev vgi : Nat := 1134416758816
abbrev vgj : Nat := 137438957504
abbrev vgk : Nat := 1167157362688
abbrev vgs : Nat := 18446744073709551615
abbrev vgt : Nat := 62277025792
abbrev vgu : Nat := 8592031752
abbrev vgv : Nat := 26843545600
abbrev vgw : Nat := 34359740416
abbrev vgx : Nat := 9663713280
abbrev vgy : Nat := 28991029248
abbrev vgz : Nat := 57982058496
abbrev vg0 : Nat := 66588250046
abbrev vg1 : Nat := 664697319
abbrev vho : Nat := 2181562370
abbrev vhp : Nat := 53687091200
abbrev vhq : Nat := 17184063504
abbrev vhr : Nat := 63265308730
abbrev vhs : Nat := 8592064520
abbrev vht : Nat := 1074004032
abbrev vhu : Nat := 17184130048
abbrev vhv : Nat := 61203283968
abbrev vhw : Nat := 44023414784
abbrev vhx : Nat := 8724152328
abbrev vhy : Nat := 2148016130
abbrev vhz : Nat := 10746335265
abbrev vh0 : Nat := 4294983684
abbrev vh1 : Nat := 139620524162
abbrev vh2 : Nat := 567208379408
abbrev vh3 : Nat := 274878164992
abbrev vh4 : Nat := 550812778496
abbrev vik : Nat := 46182349504
abbrev vil : Nat := 10746337280
abbrev vim : Nat := 11182538800
abbrev vin : Nat := 2181038208
abbrev vio : Nat := 72057594037927935
abbrev vip : Nat := 25769803776
abbrev viq : Nat := 9663676416
abbrev vir : Nat := 36028797018963967
abbrev vis : Nat := 8592064512
abbrev vit : Nat := 46182346795
abbrev viu : Nat := 13958643712
abbrev viv : Nat := 66588249984
abbrev viw : Nat := 10746334208
abbrev vix : Nat := 41439725952
abbrev viy : Nat := 50175937454
abbrev viz : Nat := 10981214244
abbrev vi0 : Nat := 2156399616
abbrev vjj : Nat := 44023585344
abbrev vjk : Nat := 61218229824
abbrev vjl : Nat := 25769805312
abbrev vjm : Nat := 17179870208
abbrev vjn : Nat := 34368258048
abbrev vjo : Nat := 10737943572
abbrev vjp : Nat := 15036056462
abbrev vjq : Nat := 10737942544
abbrev vjr : Nat := 13958696973
abbrev vjs : Nat := 18014398509481983
abbrev vjt : Nat := 279241048324
abbrev vju : Nat := 283604189704
abbrev vjv : Nat := 549772328960
abbrev vjw : Nat := 274894422016
abbrev vkq : Nat := 281474976710655
abbrev vkr : Nat := 1125899906842623
abbrev vgFullK : Nat := 14
abbrev vek := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vek) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vg b.1 w = true)).card)

def vc2 (d K : Nat) (A : List Nat) (L : List vek) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vaa {d : Nat} {A : List Nat} {L : List vek}
    (checked : vc2 d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vc2,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vl1
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vab {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vdw (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(var M T (List.range NM)).length-1
  let guard := vh L.length
  let init := v0 K L
  (((vaq M T L A).sublists.filter (vbb q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vel (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vei M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vdi M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vig (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vbx target s.ws) = true)
    (h2 : (L.flatMap (vei cell m60 guard (k + 2))).all
      (fun (s : St) => !vdv f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdv f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgr cell target m60 guard (k + 2) (vdv f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgr cell target m60 guard (k+2) (vdv f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vfj]
  have hng : vbx target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vei cell m60 guard (k + 2) s).any (fun c => vdv f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vei cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vb5 (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdv f M T (M^^^T) bits guard K s.ls s.pz s.ws
def vfn (f : vef → Nat) (entries : List vef) : Nat :=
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
      (vi8 (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vja (tree : va7) : Nat → List W → Nat :=
  let a := vj1 tree
  let col := fun i => vfn (fun b => b.2.2.getD i 0) a
  stT (vfn (fun _ => 1) a) fun rep =>
  stT (vfn Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (vfn (fun e => e.2.1) a) (vgPacked31 rep mask p q r s t)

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

def v6 (top rep mask p q r s t lb kj : Nat) (ws : List W) : Nat :=
  stT (Nat.shiftLeft rep top) fun hi =>
    vgEarlyLoop top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 kj)))

abbrev vy := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vaf {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vy) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vhm (pitch i : Nat) (d : vy) : vef :=
  vaf (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vci (pitch : Nat) (d : vy) : Nat → Nat → Nat → va7
  | 0, l, _ => .leaf (vhm pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vhm pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vci pitch d k l mid) (vci pitch d k mid r)

abbrev vae (pitch count height : Nat) (d : vy) :=
  vci pitch d height 0 count

lemma vj8 {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbk trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vq {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vj8 (of_decide_eq_true h) p
lemma vi (Q m t : Nat) {k : Nat} {a b : List Nat}
    (h : V m t b k) (s : decide (avMA m a ⊆ avMA m b) = true)
    (e : t = Q &&& m := by decide +kernel) : V m (Q &&& m) a k :=
  e ▸ vj8 (of_decide_eq_true s) h
lemma vgU0 : V 37581109440 2147489792 [2240,143360,1073745984,2147491968] 7 := va (Q:=2147489792) (M:=37581109440) (A:=[2240,143360,1073745984,2147491968]) (K:=7) (target:=2147489792) (ngoal:=35433619648) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU1 : V vjj 8589940736 [2624,167936,1073745984,8589967872] 7 := vb 7687440354 vgU0 rfl
lemma vgU2 : V 45108169344 vf4 [2688,11010048,vgNe,vdx] 7 := va (Q:=vf4) (M:=45108169344) (A:=[2688,11010048,vgNe,vdx]) (K:=7) (target:=vf4) (ngoal:=34361836160) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU3 : V 45108341376 vf4 [2688,172032,11010048,vgNb,veu] 8 := va (Q:=vf4) (M:=45108341376) (A:=[2688,172032,11010048,vgNb,veu]) (K:=8) (target:=vf4) (ngoal:=34362008192) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(45108169344,8)]) (by decide +kernel) (bc (vq rfl vgU2) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU5 : V 37590284480 2156402688 [2240,143360,9175040,vc3,vgNb] 8 := va (Q:=2156402688) (M:=37590284480) (A:=[2240,143360,9175040,vc3,vgNb]) (K:=8) (target:=2156402688) (ngoal:=35433881792) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(37581109440,8)]) (by decide +kernel) (bc (vq rfl vgU0) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU7 : V vik vil [2752,176128,vev,vc3,vgNb,veu] 10 := va (Q:=vil) (M:=vik) (A:=[2752,176128,vev,vc3,vgNb,veu]) (K:=10) (target:=vil) (ngoal:=35436012224) (m60:=vd9) (guard:=vew) (binit:=562436258) (lanes:=[(37581109440,8),(vjj,8),(45108341376,9),(46182173376,9),(46182346752,9)]) (by decide +kernel) (bc (vq rfl vgU0) (bc (vq rfl vgU1) (bc (vq rfl vgU3) (bc (vb 0x1901d62e235345f5e0 vgU3 rfl) (bc (vb 0x1901d62e235345f5e0 vgU5 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU8 : V 587204835 50333729 [35,2240,16777281,33554562] 7 := vb 0x1405615818818a620662764 vgU2 rfl
set_option maxRecDepth 10000 in
lemma vl8 : V 45108169386 10746333216 [42,2688,11010048,vc4,vdj] 8 := va (Q:=10746333216) (M:=45108169386) (A:=[42,2688,11010048,vc4,vdj]) (K:=8) (target:=10746333216) (ngoal:=34361836170) (m60:=vea) (guard:=32) (binit:=32) (lanes:=[(45108169344,8)]) (by decide +kernel) (bc (vq rfl vgU2) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU13 : V 596379875 59246625 [35,2240,9175040,vex,34078850] 8 := va (Q:=59246625) (M:=596379875) (A:=[35,2240,9175040,vex,34078850]) (K:=8) (target:=59246625) (ngoal:=537133250) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(587204835,8)]) (by decide +kernel) (bc (vq rfl vgU8) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU15 : V 732695275 193464353 [43,2752,vev,vex,34078850,136315400] 10 := va (Q:=193464353) (M:=732695275) (A:=[43,2752,vev,vex,34078850,136315400]) (K:=10) (target:=193464353) (ngoal:=539230922) (m60:=vgs) (guard:=vew) (binit:=562436258) (lanes:=[(587204835,8),(596379840,8),(698616425,9),(715655850,9),(732692523,9)]) (by decide +kernel) (bc (vq rfl vgU8) (bc (vb 110981843836602212 vgU2 rfl) (bc (vb 0x140470d61581d32442c66206e2764 vl8 rfl) (bc (vb 27387635556 vl8 rfl) (bc (vb 95748522118841484762 vgU13 rfl) vc))))) (by decide +kernel)
lemma vgU16 : V 45812809770 10914103328 [42,704643072,45097156608,vho,8726249480] 7 := va (Q:=10914103328) (M:=45812809770) (A:=[42,704643072,45097156608,vho,8726249480]) (K:=7) (target:=10914103328) (ngoal:=34898706442) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vl9 : V 596520995 59248673 [35,143360,vem,vfv,vdk] 8 := va (Q:=59248673) (M:=596520995) (A:=[35,143360,vem,vfv,vdk]) (K:=8) (target:=59248673) (ngoal:=537272322) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vbw : V 596377635 59244577 [35,vem,17039361,vey] 7 := va (Q:=59244577) (M:=596377635) (A:=[35,vem,17039361,vey]) (K:=7) (target:=59244577) (ngoal:=537133058) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vma : V 851968050 310902832 [50,vey,272629776,838860800] 7 := vb 88700445 vbw rfl
lemma vb1 : V ven 92278784 [151552,vdy,vez,68173824] 7 := va (Q:=92278784) (M:=ven) (A:=[151552,vdy,vez,68173824]) (K:=7) (target:=92278784) (ngoal:=538329088) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmb : V 630607909 92278821 [37,151552,vdy,vfv,68173828] 8 := va (Q:=92278821) (M:=630607909) (A:=[37,151552,vdy,vfv,68173828]) (K:=8) (target:=92278821) (ngoal:=538329088) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(ven,8)]) (by decide +kernel) (bc (vq rfl vb1) vc) (by decide +kernel)
lemma vgU25 : V 53700198450 2156396592 [50,vhp,veo,vhq] 6 := va (Q:=2156396592) (M:=53700198450) (A:=[50,vhp,veo,vhq]) (K:=6) (target:=2156396592) (ngoal:=51543801858) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vmc : V 9318435 8917025 [35,143360,266241,532482] 6 := va (Q:=8917025) (M:=9318435) (A:=[35,143360,266241,532482]) (K:=6) (target:=8917025) (ngoal:=401410) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vks : V 62292230202 10746331184 [58,vgt,veo,vgu,vhq] 8 := va (Q:=10746331184) (M:=62292230202) (A:=[58,vgt,veo,vgu,vhq]) (K:=8) (target:=10746331184) (ngoal:=51545899018) (m60:=vea) (guard:=2080) (binit:=2145) (lanes:=[(53700198450,7),(45108166698,7)]) (by decide +kernel) (bc (vq rfl vgU25) (bc (vb 36951495370703463588 vmc rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkg : V vhr vim [58,973078528,vgt,vho,8726249480,17452498960] 10 := va (Q:=vim) (M:=vhr) (A:=[58,973078528,vgt,vho,8726249480,17452498960]) (K:=10) (target:=vim) (ngoal:=52082769930) (m60:=vgNc) (guard:=vgNf) (binit:=35996182626) (lanes:=[(45812809770,8),(988282938,9),(851968050,8),(61083746304,8),(63265308672,9),(62292230202,9)]) (by decide +kernel) (bc (vq rfl vgU16) (bc (vb 0x50ce01a15431c45649749e61d vl9 rfl) (bc (vq rfl vma) (bc (vb 0x3223a346449651761c69d vb1 rfl) (bc (vb 0x1a0a015431d3a345749652449e61c6a2 vmb rfl) (bc (vq rfl vks) vc)))))) (by decide +kernel)
lemma vlu : V 44034330665 8598327329 [41,167936,10747904,vf5,vhs] 8 := va (Q:=8598327329) (M:=44034330665) (A:=[41,167936,10747904,vf5,vhs]) (K:=8) (target:=8598327329) (ngoal:=35436003336) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU32 : V 44034333248 8598329344 [2624,167936,10747904,vc3,veu] 8 := va (Q:=8598329344) (M:=44034333248) (A:=[2624,167936,10747904,vc3,veu]) (K:=8) (target:=8598329344) (ngoal:=35436003904) (m60:=vdl) (guard:=32) (binit:=32) (lanes:=[(vjj,8)]) (by decide +kernel) (bc (vq rfl vgU1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlv : V 5059776 529408 [1216,266304,532608,4980736] 7 := vb 0x18828c32035f42445748e4cd vgU0 rfl
set_option maxRecDepth 10000 in
lemma vlw : V 20406154432 2148013056 [1216,4980736,20401094656,vc3,vgNb] 8 := va (Q:=2148013056) (M:=20406154432) (A:=[1216,4980736,20401094656,vc3,vgNb]) (K:=8) (target:=2148013056) (ngoal:=18258141376) (m60:=vdl) (guard:=32) (binit:=32) (lanes:=[(5059776,8)]) (by decide +kernel) (bc (vq rfl vlv) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU37 : V 13581504 8920064 [3264,13369344,266304,532608,8521728] 8 := va (Q:=8920064) (M:=13581504) (A:=[3264,13369344,266304,532608,8521728]) (K:=8) (target:=8920064) (ngoal:=4661440) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(5059776,8)]) (by decide +kernel) (bc (vq rfl vlv) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkt : V vik vil [2752,vev,vf6,vc3,vgNb,veu] 10 := va (Q:=vil) (M:=vik) (A:=[2752,vev,vf6,vc3,vgNb,veu]) (K:=10) (target:=vil) (ngoal:=35436012224) (m60:=vd9) (guard:=vc5) (binit:=8788065) (lanes:=[(37590284480,9),(44034333248,9),(46171077312,9),(46182346752,9)]) (by decide +kernel) (bc (vb 0x140c814c1960d315832235f3ce4647cd vlu rfl) (bc (vb 110956270475166870 vgU32 rfl) (bc (vb 0x1d325f28c28d3573e34121ca4e23647d4 vlw rfl) (bc (vb 0x19f1d62a02e23523ce4104874cc5a45cb vgU37 rfl) vc)))) (by decide +kernel)
lemma vgU40 : V 46182173376 vf4 [vev,vf6,vht,vgNe,vdx] 7 := va (Q:=vf4) (M:=46182173376) (A:=[vev,vf6,vht,vgNe,vdx]) (K:=7) (target:=vf4) (ngoal:=35435840192) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmd : V 38168168640 2197817344 [vem,1090519104,vin,37580963840] 7 := vb 0x1951d32d832039f46461b659 vb1 rfl
lemma vme : V 664537536 126355456 [vdz,vgNd,17039424,34078848,68157696] 7 := va (Q:=126355456) (M:=664537536) (A:=[vdz,vgNd,17039424,34078848,68157696]) (K:=7) (target:=126355456) (ngoal:=538182080) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vku : V 596520960 59248640 [143360,vem,vez,34086912] 6 := va (Q:=59248640) (M:=596520960) (A:=[143360,vem,vez,34086912]) (K:=6) (target:=59248640) (ngoal:=537272320) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmf : V 46903593664 10930882560 [vev,721420288,vf6,1090781248,2181562496,vf7] 10 := va (Q:=10930882560) (M:=46903593664) (A:=[vev,721420288,vf6,1090781248,2181562496,vf7]) (K:=10) (target:=10930882560) (ngoal:=35972711104) (m60:=vgs) (guard:=vgNf) (binit:=38177220770) (lanes:=[(46182173376,8),(38168168640,8),(44711283264,8),(732695232,8),(715655808,7),(45108169344,7)]) (by decide +kernel) (bc (vq rfl vgU40) (bc (vq rfl vmd) (bc (vb 0x1952532d832239f46461b61c vb1 rfl) (bc (vb 8763041436 vme rfl) (bc (vb 0x1de2522d831c3564884da2d460c vku rfl) (bc (vb 0x1de2522d83223564a44da2d4620 vku rfl) vc)))))) (by decide +kernel)
lemma vlx : V 38177484800 2206732288 [143360,vem,37580963840,1090785280,2181570560] 8 := va (Q:=2206732288) (M:=38177484800) (A:=[143360,vem,37580963840,1090785280,2181570560]) (K:=8) (target:=2206732288) (ngoal:=35970752512) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkv : V 54539059250 2458386480 [50,838860800,vhp,vho,17452498960] 8 := va (Q:=2458386480) (M:=54539059250) (A:=[50,838860800,vhp,vho,17452498960]) (K:=8) (target:=2458386480) (ngoal:=52080672770) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(851968050,8)]) (by decide +kernel) (bc (vq rfl vma) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vly : V 38177484835 2206732321 [35,143360,vem,37580963840,1090785281,2181570562] 10 := va (Q:=2206732321) (M:=38177484835) (A:=[35,143360,vem,37580963840,1090785281,2181570562]) (K:=10) (target:=2206732321) (ngoal:=35970752514) (m60:=vio) (guard:=vc5) (binit:=8788065) (lanes:=[(596520995,9),(38177484800,9),(38177341475,9),(37590282275,9)]) (by decide +kernel) (bc (vq rfl vl9) (bc (vq rfl vlx) (bc (vb 363317024675 vkv rfl) (bc (vb 0x200ce1011543224564a45937a3 vks rfl) vc)))) (by decide +kernel)
lemma vkw : V 11448363 8917025 [43,176128,266241,532482,8519712] 7 := va (Q:=8917025) (M:=11448363) (A:=[43,176128,266241,532482,8519712]) (K:=7) (target:=8917025) (ngoal:=2531338) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkx : V 65535 1964 [15,240,3840,4369,8738,17476] 9 := va (Q:=1964) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=1964) (ngoal:=63571) (m60:=vgNc) (guard:=2080) (binit:=2145) (lanes:=[(48059,8),(56797,8)]) (by decide +kernel) (bc (vb 0xe08b0d41121971d820d24109d2d32102443af21611e2c524c23119a60918a1aca99 vkw rfl) (bc (vb 0x120480860d810e08c18219420d25a28109321012c38421628708523159d39760938376fa9939e vkw rfl) vc)) (by decide +kernel)
lemma vid : V 2047 1676 [7,56,448,585,1170] 8 := va (Q:=1676) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1676) (ngoal:=371) (m60:=ve0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlz : V 60144455168 vf8 [229376,vfw,ve1,vhu,ve2] 7 := va (Q:=vf8) (M:=60144455168) (A:=[229376,vfw,ve1,vhu,ve2]) (K:=7) (target:=vf8) (ngoal:=51546128896) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU71 : V vjk vf8 [vcq,vhv,vht,vdd,vcr] 7 := va (Q:=vf8) (M:=vjk) (A:=[vcq,vhv,vht,vdd,vcr]) (K:=7) (target:=vf8) (ngoal:=52619903552) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU72 : V 15179328 8395776 [233472,vcq,266304,4260864,8521728] 6 := va (Q:=8395776) (M:=15179328) (A:=[233472,vcq,266304,4260864,8521728]) (K:=6) (target:=8395776) (ngoal:=6783552) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmg : V 26843649600 8589939712 [102400,1073745984,17179935744,vgv] 7 := vb 0x19f1e32642a02e23513d2 vgU0 rfl
set_option maxRecDepth 10000 in
lemma vmh : V vjj 8589940736 [167936,1073745984,34359871488,vhw] 7 := vb 0x19f1ca1e42e03503522e2 vgU0 rfl
lemma vi1 : V 44034162729 8598323233 [41,10747904,1074003969,vgu] 6 := va (Q:=8598323233) (M:=44034162729) (A:=[41,10747904,1074003969,vgu]) (K:=6) (target:=8598323233) (ngoal:=35435839496) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vjb : va7 := (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (42949675520,3,[vgw,42949672960])) (.leaf (vjl,3,[vjm,vip]))) (.branch 120 (.leaf (60129545728,4,[vjm,vgw,ve1])) (.leaf (42960158720,3,[34368126976,42949672960])))) (.branch 240 (.branch 200 (.leaf (44023417408,4,[1073741888,vgw,vhw])) (.leaf (42949839360,4,[163840,34359871488,42949672960]))) (.branch 280 (.leaf (70720,3,[4160,69632])) (.branch 320 (.leaf (25776096768,4,[6291456,vdd,vip])) (.leaf (vf9,6,[vdd,vcr,ve1,60144222208])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (26843547200,4,[1073741888,vjm,vgv])) (.leaf (25769903616,4,[98304,17179935744,vip]))) (.branch 480 (.leaf (vf9,6,[vfw,vdd,vcr,ve1])) (.leaf (vjl,3,[1536,vjm])))) (.branch 600 (.branch 560 (.leaf (25776096768,5,[6291456,6292992,vdd])) (.leaf (42949675520,3,[2560,vgw]))) (.branch 640 (.leaf (vf9,6,[vfw,14683648,vdd,vcr])) (.branch 680 (.leaf (vf9,6,[vfw,14683648,vdd,vcr,ve1])) (.leaf (42960158720,3,[10485760,34368126976]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (60129545728,4,[3584,vjm,vgw])) (.leaf (60144222208,4,[vfw,17184063488,34368126976]))) (.branch 840 (.leaf (42949839360,5,[163840,166400,34359871488])) (.leaf (25769903616,5,[98304,99840,17179935744])))) (.branch 960 (.branch 920 (.leaf (vgx,3,[36864,ve3])) (.leaf (60129775104,6,[229376,232960,17179935744,34359871488]))) (.branch 1000 (.leaf (137280,3,[4160,135168])) (.branch 1040 (.leaf (vf9,6,[vfw,17194550272,vcr,ve1])) (.leaf (60129545728,5,[vjm,vjl,ve1])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (vf9,6,[vfw,vcr,51552193536,ve1])) (.leaf (vjl,3,[8589935104,vip]))) (.branch 1200 (.leaf (26843547200,5,[1073741888,9663676992,vgv])) (.leaf (25776096768,4,[6291456,vdx,vip])))) (.branch 1320 (.branch 1280 (.leaf (vgx,3,[ve3,viq])) (.leaf (60129545728,5,[vgw,42949675520,ve1]))) (.branch 1360 (.leaf (26843648000,4,[ve3,17179934720,vgv])) (.branch 1400 (.leaf (44023417408,5,[1073741888,9663676992,vhw])) (.leaf (44023582720,4,[ve3,34359869440,vhw]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK77 : va4 61218463296 8598330368 vjb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU77 : V 61218463296 8598330368 [233472,vcq,vhv,vc3,vhu,ve2] 10 := vj (Q:=8598330368) (M:=61218463296) (A:=[233472,vcq,vhv,vc3,vhu,ve2]) (K:=10) (target:=8598330368) (ngoal:=52620132928) (m60:=vir) (guard:=vgNf) (binit:=38160447650) (lanes:=[(60144455168,8),(vjk,8),(15179328,7),(26843649600,8),(vjj,8),(vf9,7)]) (v9 (vfq vjb) vgTreeOK77) (by decide +kernel) (bc (vq rfl vlz) (bc (vq rfl vgU71) (bc (vq rfl vgU72) (bc (vq rfl vmg) (bc (vq rfl vmh) (bc (vb 0xb0ca14c0e401849755f563 vi1 rfl) vc)))))) (by decide +kernel)
lemma vgU79 : V 28360312448 11174151168 [1664,6815744,ve4,2181562496,vf7] 8 := va (Q:=11174151168) (M:=28360312448) (A:=[1664,6815744,ve4,2181562496,vf7]) (K:=8) (target:=11174151168) (ngoal:=17186161280) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU82 : V 988282938 445120560 [58,15204352,vey,136314888,545259552] 8 := va (Q:=445120560) (M:=988282938) (A:=[58,15204352,vey,136314888,545259552]) (K:=8) (target:=445120560) (ngoal:=543162378) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(851968050,8)]) (by decide +kernel) (bc (vb 0x50064974da49e5d95dd vbw rfl) vc) (by decide +kernel)
def vjc : va7 := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (19629342738,4,[18,vga,19327352832])) (.branch 80 (.leaf (19629342738,5,[18,vga,19327352850])) (.leaf (26172456984,5,[24,vhx,25769803800])))) (.branch 200 (.branch 160 (.leaf (838860850,4,[50,33554434,vgb])) (.leaf (817889280,3,[12582912,ve5]))) (.branch 240 (.leaf (19327352850,3,[18,2147483650])) (.leaf (851968000,4,[13107200,34078720,ve5]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (28353495066,6,[26,vga,vhx,27917287450])) (.leaf (26172456984,4,[24,vhx,vip]))) (.branch 400 (.leaf (25769803800,3,[24,8589934600])) (.leaf (27917287450,4,[26,2147483650,8589934600])))) (.branch 520 (.branch 480 (.leaf (28353495066,5,[26,vga,vhx,ve4])) (.leaf (54525952050,5,[50,vga,54223962144]))) (.branch 560 (.leaf (4718610,3,[18,524290])) (.leaf (6815770,4,[26,524290,2097160])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (61069066296,5,[56,vhx,60666413088])) (.branch 680 (.leaf (4718610,3,[524290,4718592])) (.leaf (54525952050,6,[50,vga,34896609312,vhp])))) (.branch 800 (.branch 760 (.leaf (63250104378,6,[58,vga,vhx,62813896736])) (.leaf (306708498,4,[18,4718592,vey]))) (.branch 840 (.leaf (443023386,5,[26,6815744,vey,136314888])) (.leaf (817889280,3,[12582912,272629760]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (851968000,4,[13107200,34078720,306708480])) (.leaf (306708498,5,[18,4718610,vey]))) (.branch 1000 (.leaf (54525952050,5,[50,vga,34896609330,vhp])) (.leaf (61069066296,5,[56,vhx,34896609336,ve1])))) (.branch 1120 (.branch 1080 (.leaf (817889280,3,[ve5,805306368])) (.leaf (63250104378,6,[58,vga,vhx,34896609338,vgt]))) (.branch 1160 (.leaf (851968000,4,[34078720,ve5,838860800])) (.leaf (54525952050,4,[50,301989906,vga])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK85 : va4 vhr vim vjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vmi : V vhr vim [58,15204352,vgt,vho,8726249480,34904997920] 10 := vj (Q:=vim) (M:=vhr) (A:=[58,15204352,vgt,vho,8726249480,34904997920]) (K:=10) (target:=vim) (ngoal:=52082769930) (m60:=vgNc) (guard:=vc5) (binit:=8788065) (lanes:=[(28360310810,9),(988282938,9),(54539059250,9),(61083746360,9)]) (v9 (vfq vjc) vgTreeOK85) (by decide +kernel) (bc (vb 1208787211 vgU79 rfl) (bc (vq rfl vgU82) (bc (vb 73831817620084900 vkv rfl) (bc (vb 0x5e0c211416011d5445965e26c61185a4897 vks rfl) vc)))) (by decide +kernel)
lemma vgU86 : V 31146235741 8589939733 [29,1856,118784,31138512896,1074008129,4296032516,8592065032] 9 := va (Q:=8589939733) (M:=31146235741) (A:=[29,1856,118784,31138512896,1074008129,4296032516,8592065032]) (K:=9) (target:=8589939733) (ngoal:=22556296008) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU87 : V 7989150 525332 [30,1920,122880,532610,1065220,2130440] 8 := va (Q:=525332) (M:=7989150) (A:=[30,1920,122880,532610,1065220,2130440]) (K:=8) (target:=525332) (ngoal:=7463818) (m60:=vkq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU88 : V 6030807 525333 [23,1472,262209,524418,1048836] 7 := va (Q:=525333) (M:=6030807) (A:=[23,1472,262209,524418,1048836]) (K:=7) (target:=525333) (ngoal:=5505474) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vmj : V 63366475776 10746335232 [241664,63350767616,vfx,vgc,vis,vjn] 8 := va (Q:=10746335232) (M:=63366475776) (A:=[241664,63350767616,vfx,vgc,vis,vjn]) (K:=8) (target:=10746335232) (ngoal:=52620140544) (m60:=vkr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU91 : V 32220120990 vjo [30,1920,32212254720,vc4,vdj,vc6] 8 := va (Q:=vjo) (M:=32220120990) (A:=[30,1920,32212254720,vc4,vdj,vc6]) (K:=8) (target:=vjo) (ngoal:=21482177418) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vky : V 7190208 529408 [1728,7077888,266304,532608,2130432] 8 := va (Q:=529408) (M:=7190208) (A:=[1728,7077888,266304,532608,2130432]) (K:=8) (target:=529408) (ngoal:=6660800) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(5059776,8)]) (by decide +kernel) (bc (vq rfl vlv) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vmk : V vjp 10737942532 [14,896,3670016,vc4,vdj] 7 := vb 0x640a20e31d22102512832e02614d8516517 vlz rfl
lemma vl0 : V 52626398272 8395776 [3136,12845056,52613349376,vc3,ve2] 7 := va (Q:=8395776) (M:=52626398272) (A:=[3136,12845056,52613349376,vc3,ve2]) (K:=7) (target:=8395776) (ngoal:=52618002496) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkz : V 46171074603 10737422369 [43,176128,vfy,2147491842,8589967368] 7 := va (Q:=10737422369) (M:=46171074603) (A:=[43,176128,vfy,2147491842,8589967368]) (K:=7) (target:=10737422369) (ngoal:=35433652234) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjd : V 32220120990 vjo [30,1920,7864320,vc4,vdj,vc6] 9 := va (Q:=vjo) (M:=32220120990) (A:=[30,1920,7864320,vc4,vdj,vc6]) (K:=9) (target:=vjo) (ngoal:=21482177418) (m60:=vd9) (guard:=vc5) (binit:=9050209) (lanes:=[(vjp,8),(30072112924,8),(32212256670,8),(15036055566,7)]) (by decide +kernel) (bc (vq rfl vmk) (bc (vb 0x8b0c710c21725309832242145546355f224 vl0 rfl) (bc (vb 0x50861ce21225028d7a3824 vkz rfl) (bc (vb 0x140440a205616048251f5c3824 vi1 rfl) vc)))) (by decide +kernel)
def vhb : vy := (0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001,0x2c02cb0002c02c000b00001554000001d7400004c04d30006db6c00000114400000196400005805960006db6c00004804920005805960004804800004c04d30005c05c000058059664065964000068001a0005805960004c04c00004d34d30004d301300058058000048001268068001a0004804800004d30130005805966406596400c00c00030c00000030000c30030000c30000001800060000c0003000480012,0xb00000000000b0000010400000010400000000130000006c00000010400000010400000000160000006c00000000120000000160000004800000000130000005c000000001600000064000000001a0000000160000004c00000004d300000001300000058000000001200000001a000000480000000013000000016000000640000000003000000003000000003000003000000000006000000003000000012,0x800820000800800020000041000000041000000004c000001b00000001100000001920000008008200001b0000000800820000005800004004000000004c0000040040000000580000019000000200008000000580000040040000013000000013000000100100000400010080080002000080080000013000000000580000019640080080002080000002000003000000082000000080002000080002000080002,0x28028a00028028000a00001500000001d2000000800820000c30c0000000000000000000000100104000082080000480012000080082000000000000040041000100100000080082040041040000600018000100104000440440000041041000041001000500500000000000200200008000000000000041001000080082040041040000000000000000000000082002000000000000000000000000000000000000,0x2c00000002c00000000000000000000000000000c00c300028a28000000000000000000000058001600028a280000000000000080582000000000000440451000540540000180186200208200000000000000500514000000000000082082000082002000000000000000000680000000000000000000082002000100104200208200000000000000000000000000000000000000000000000000000000000000000,0x2cb2c00000000000001001040000000000000000000000000000000000006400006400000000000000000000000000000000824c2000451011000000000000000000000000000000000000000000000000000000640000000000000000000000000000000000000000000000000000000000000000000000,0x5000000005000000004000000004000000006000000007000000003000000003000000006000000007000000005000000006000000003000000006000000006000000006000000007000000005000000006000000005000000007000000006000000005000000003000000006000000003000000006000000006000000007000000003000000003000000004000000003000000003000000003000000003)
def vgKey106 : Nat → List W → Nat := vaf (v6 35) vhb
def vgTree106 : va7 := vae 36 36 6 vhb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK106 : va4 33294251999 10737947669 vgTree106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU106 : V 33294251999 10737947669 [31,1984,126976,33285996544,1074008129,2148016258,4296032516,8592065032] 12 := vj (Q:=10737947669) (M:=33294251999) (A:=[31,1984,126976,33285996544,1074008129,2148016258,4296032516,8592065032]) (K:=12) (target:=10737947669) (ngoal:=22556304330) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=622216074591357154) (lanes:=[(31146235741,10),(7989150,9),(6030807,8),(26850203225,9),(28998217755,9),(5059776,8),(6124992,9),(7190208,9),(28998108891,10),(32220120990,10)]) (v9 vgKey106 vgTreeOK106) (by decide +kernel) (bc (vq rfl vgU86) (bc (vq rfl vgU87) (bc (vq rfl vgU88) (bc (vb 0x200ce1141a42522983224164a3 vmj rfl) (bc (vb 0x50811ce21125028d4975137a381f vgU91 rfl) (bc (vb 183593310362666404 vgU0 rfl) (bc (vb 0x18820a3143533963d5417 vky rfl) (bc (vb 110392356099679255 vky rfl) (bc (vb 0x140810c81201962072a24955a1797 vjd rfl) (bc (vb 0x940c81202162a25a1 vjd rfl) vc)))))))))) (by decide +kernel)
def vh5 : va7 := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (20401173696,6,[1216,1073745984,2147491968,20401094656])) (.branch 80 (.leaf (27924211328,6,[1664,vgNb,8596783616,ve4])) (.leaf (27924104832,6,[1664,vgNe,8596750848,ve4])))) (.branch 200 (.branch 160 (.leaf (28998217728,6,[vfx,vgc,8597045248,vgy])) (.leaf (11814088704,6,[vfx,vgc,8592850944,11811160064]))) (.branch 240 (.leaf (19327353984,3,[1152,2147483776])) (.leaf (3221237760,3,[ve3,3221225472]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (798720,3,[266240,786432])) (.leaf (vjl,3,[1536,8589935104]))) (.branch 400 (.leaf (27917289088,4,[1664,2147483776,8589935104])) (.leaf (3222024192,4,[786432,vfx,3221225472])))) (.branch 520 (.branch 480 (.leaf (20401172480,4,[ve3,3221237760,20401094656])) (.leaf (vgx,3,[ve3,viq]))) (.branch 560 (.leaf (4719744,3,[1152,524416])) (.leaf (27924211328,6,[1664,6815744,vgNb,veu,ve4])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (28998217728,6,[7077888,vfx,vgc,vis,vgy])) (.branch 680 (.leaf (9666072576,4,[2359296,vfx,viq])) (.leaf (6817408,4,[1664,524416,2097664])))) (.branch 800 (.branch 760 (.leaf (27924211328,7,[1664,6817408,vgNb,veu,ve4])) (.leaf (26843648000,4,[ve3,vgx,vgv]))) (.branch 840 (.leaf (4793472,4,[1152,532608,4719744])) (.leaf (28991139840,5,[ve3,2147491840,vgx,vgy]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (19332146304,5,[1152,4719744,vgNb,19327352832])) (.leaf (vgx,3,[8589967360,viq]))) (.branch 1000 (.leaf (4719744,3,[524416,4718592])) (.leaf (3221237760,3,[2147491840,3221225472])))) (.branch 1120 (.branch 1080 (.leaf (798720,3,[532480,786432])) (.leaf (3222024192,4,[786432,vgc,3221225472]))) (.branch 1160 (.leaf (19327353984,3,[2147483776,19327352832])) (.leaf (vjl,3,[8589935104,vip])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK109 : va4 28998219456 10737947648 vh5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk0 : V 28998219456 10737947648 [1728,7077888,vgy,vc3,vgNb,veu] 10 := vj (Q:=10737947648) (M:=28998219456) (A:=[1728,7077888,vgy,vc3,vgNb,veu]) (K:=10) (target:=10737947648) (ngoal:=18260271808) (m60:=vir) (guard:=vc5) (binit:=8788065) (lanes:=[(7190208,9),(20406154432,9),(26850203200,9),(28991141568,9)]) (v9 (vfq vh5) vgTreeOK109) (by decide +kernel) (bc (vq rfl vky) (bc (vq rfl vlw) (bc (vb 0x1df25328d3633d74e2 vky rfl) (bc (vb 0x1d325f28d3573e31ca4e23507d4 vlw rfl) vc)))) (by decide +kernel)
lemma vgU112 : V 32767 1910 [7,56,448,3584,4681,10532] 8 := va (Q:=1910) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=1910) (ngoal:=30857) (m60:=vio) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU114 : V 783999022 243793956 [46,vfz,vgd,vdk,136347656,ve6] 8 := va (Q:=243793956) (M:=783999022) (A:=[46,vfz,vgd,vdk,136347656,ve6]) (K:=8) (target:=243793956) (ngoal:=540205066) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj9 : V 852176000 310905856 [3200,13107200,838860800,34087040,545392640] 7 := va (Q:=310905856) (M:=852176000) (A:=[3200,13107200,838860800,34087040,545392640]) (K:=7) (target:=310905856) (ngoal:=541270144) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhc : vy := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x387f80c1ddcbbba070ff03777017434000aaa105551803b943774dddc05d00d370700c1ddc00eee30777070771b83b81c1c06e0e000282833000dc1dc6e0e0055001bbb8000ee05ddd006806803740bbba06eee0387ff83300000aa05dd0d,0x8088001c0001a00000f0000700003400022a005000800b803400001c00000d0007000001c0000e0000700007000038001c0000e0000808030000001c000e0044000003800022000d000080080044001a00000e0000078220000022000d00,0x80f804045c1a0001011007000034000002a2101150803884047401c000d00007000001c00000e00007000070000380040402202000280022000001c00e00005000038000004400d0000400400220001ba000e000007803000000a000d000,0x107900405c42222020f201171004404000a0010151100110407441c00011001240400404440020000100010110880881010048080000000000001c00022020000000bb88000e000d0d0068000034001a0000e00008088800000000000d00d,0x20440080888223a040880244401642400000000000000001022205c44059009350500405c40022210111040441202201c1004e080000000000004404448080000001222000000011110000000000002222022220107910000000000011101,0xb33a070fb0000000000000000000000000000000009110000000000000808880044420222070441382200000000000000000000009011000000000000000000000048880000000000009110048880204440000000000048808,0x28000140000c00005000028000140000800004000020000180000c00005000028000140000a000050000280001400008000040000180000c0000a00004000018000180000800007000020000100000e000060000380000c0000600007)
def vgKey118 : Nat → List W → Nat := vaf (v6 20) vhc
def vgTree118 : va7 := vae 21 36 6 vhc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK118 : va4 vgN7 31182 vgTree118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU118 : V vgN7 31182 [15,240,3840,61440,69905,139810,297096] 10 := vj (Q:=31182) (M:=vgN7) (A:=[15,240,3840,61440,69905,139810,297096]) (K:=10) (target:=31182) (ngoal:=1017393) (m60:=0xfffffffffffffffffffffffff) (guard:=133152) (binit:=141409) (lanes:=[(908765,9),(1048560,9),(908557,8)]) (v9 vgKey118 vgTreeOK118) (by decide +kernel) (bc (vb 0x5e0820c31041581851c62072552882c930a35b38b3cc40d46d48e4cf41a59459d42c4b05b1 vgU112 rfl) (bc (vb 0x804b0850cc08214418300621425619501831a35c39b3de40e45049220f18a19722c41d4314ad2114b0 vgU114 rfl) (bc (vb 0x804304b0cc1021491850060142551970d831a35b39d3de40e46d4920110c10ec0f14b0 vj9 rfl) vc))) (by decide +kernel)
lemma vcs : V 37590282275 2156400673 [35,143360,9175040,vf5,vhy] 8 := va (Q:=2156400673) (M:=37590282275) (A:=[35,143360,9175040,vf5,vhy]) (K:=8) (target:=2156400673) (ngoal:=35433881602) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU132 : V 46892321472 10921969664 [721420288,vf6,1090519104,vin,8724152832] 8 := va (Q:=10921969664) (M:=46892321472) (A:=[721420288,vf6,1090519104,vin,8724152832]) (K:=8) (target:=10921969664) (ngoal:=35970351808) (m60:=vea) (guard:=32) (binit:=32) (lanes:=[(38168168640,8)]) (by decide +kernel) (bc (vq rfl vmd) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU135 : V 654473664 117446656 [159744,vgNd,16781376,33562752,67125504] 8 := va (Q:=117446656) (M:=654473664) (A:=[159744,vgNd,16781376,33562752,67125504]) (K:=8) (target:=117446656) (ngoal:=537027008) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(587348160,8)]) (by decide +kernel) (bc (vb 113466657266267739 vb1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU138 : V 27924209690 vjq [106496,6815744,ve4,vhy,vhs] 8 := va (Q:=vjq) (M:=27924209690) (A:=[106496,6815744,ve4,vhy,vhs]) (K:=8) (target:=vjq) (ngoal:=17186267146) (m60:=vdl) (guard:=32) (binit:=32) (lanes:=[(27924103194,8)]) (by decide +kernel) (bc (vb 0x530d51183143964576206a2763 vb1 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU140 : V 61218229881 8598326321 [57,3648,vcq,1074004033,vc6,vd0] 10 := va (Q:=8598326321) (M:=61218229881) (A:=[57,3648,vcq,1074004033,vc6,vd0]) (K:=10) (target:=8598326321) (ngoal:=52619903560) (m60:=vgNc) (guard:=vew) (binit:=562436258) (lanes:=[(26843547225,8),(44023417449,8),(60144225848,9),(61218226233,9),(vjk,9)]) (by decide +kernel) (bc (vb 0x1b0de11918f25228d4a351f5e2 vb1 rfl) (bc (vb 0x1b0de15918f2522cd4a451f5e2 vb1 rfl) (bc (vb 0xc812015a1962a22dc59f5d92cb763764 vgU132 rfl) (bc (vb 0x1a0de11b1591a41df2232e2318353397456 vgU135 rfl) (bc (vb 0x4a0e411818e2942e03d341f544596122897 vgU138 rfl) vc))))) (by decide +kernel)
lemma vk1 : V 956305017 419433521 [57,3648,16777281,268436496,vep] 7 := va (Q:=419433521) (M:=956305017) (A:=[57,3648,16777281,268436496,vep]) (K:=7) (target:=419433521) (ngoal:=536871496) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vje : V 596520995 59248673 [35,9175040,vem,vdk,ve6] 8 := va (Q:=59248673) (M:=596520995) (A:=[35,9175040,vem,vdk,ve6]) (K:=8) (target:=59248673) (ngoal:=537272322) (m60:=vgN9) (guard:=2080) (binit:=2145) (lanes:=[(9318435,7),(596520960,7)]) (by decide +kernel) (bc (vb 0x1404e15a31805205e00d019 vku rfl) (bc (vb 13291087065 vku rfl) vc)) (by decide +kernel)
lemma vgU149 : V 62159585337 9009365041 [57,956301312,1090519041,17448304656,34896609312] 7 := va (Q:=9009365041) (M:=62159585337) (A:=[57,956301312,1090519041,17448304656,34896609312]) (K:=7) (target:=9009365041) (ngoal:=53150220296) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU151 : V 971247225 427822129 [57,3648,vcq,vex,272630800,ve7] 9 := va (Q:=427822129) (M:=971247225) (A:=[57,3648,vcq,vex,272630800,ve7]) (K:=9) (target:=427822129) (ngoal:=543425096) (m60:=vgNc) (guard:=133152) (binit:=137313) (lanes:=[(956305017,8),(698616425,8),(954207800,8)]) (by decide +kernel) (bc (vq rfl vk1) (bc (vb 0x140c815a1932162472d92555db2d82dc vme rfl) (bc (vb 0x180df11914126329d2c556459e6e229c584 vgU149 rfl) vc))) (by decide +kernel)
def vh6 : va7 := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (671088680,3,[40,vgb])) (.leaf (570425378,3,[34,vgb]))) (.branch 93 (.leaf (671091200,3,[2560,536872960])) (.leaf (687868521,6,[41,2624,vep,553650273])))) (.branch 186 (.branch 155 (.leaf (570427520,3,[2176,536872960])) (.leaf (687868521,6,[41,2624,16777281,vep]))) (.branch 217 (.leaf (570427554,4,[34,2176,vep])) (.branch 248 (.leaf (939524152,4,[56,268435472,vgb])) (.leaf (671091240,4,[40,2560,vep])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (687865897,4,[41,16777217,vgb])) (.leaf (939527680,4,[3584,268436480,536872960]))) (.branch 372 (.leaf (956305017,7,[57,3648,268436496,vep,553650273])) (.leaf (687868521,6,[41,2624,16777281,150995529,vep])))) (.branch 465 (.branch 434 (.leaf (570427520,3,[2176,33554560])) (.leaf (570425378,3,[34,33554434]))) (.branch 496 (.leaf (570427554,4,[34,2176,33554562])) (.branch 527 (.leaf (817889280,3,[12582912,ve5])) (.leaf (817889328,4,[48,12582912,545259552]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (817892352,4,[3072,12582912,545261568])) (.leaf (817892400,5,[48,3072,12582912,ve7]))) (.branch 651 (.leaf (939527680,4,[3584,134218240,536872960])) (.leaf (939524152,4,[56,134217736,vgb])))) (.branch 744 (.branch 713 (.leaf (939527736,5,[56,3584,134218248,vep])) (.leaf (956301369,5,[57,16777217,150994953,vgb]))) (.branch 775 (.leaf (553650240,3,[2112,536872960])) (.branch 806 (.leaf (553650273,4,[33,2112,vep])) (.leaf (562298880,3,[8650752,ve5])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (562298913,4,[33,8650752,545259552])) (.leaf (562300992,4,[2112,8650752,545261568]))) (.branch 930 (.leaf (562301025,5,[33,2112,8650752,ve7])) (.leaf (954207744,6,[3584,vfw,545261568,819989504])))) (.branch 1023 (.branch 992 (.leaf (954207744,6,[vfw,14683648,545261568,817892352])) (.leaf (687868521,6,[2624,16777281,16777321,vep]))) (.branch 1054 (.leaf (954204216,6,[56,vfw,545259552,819986480])) (.branch 1085 (.leaf (698613801,6,[10747904,27525121,27525161,545259552])) (.leaf (553650240,3,[2112,16777280]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK152 : va4 1005326075 461900849 vh6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU152 : V 1005326075 461900849 [59,3776,15466496,vex,34078850,272630800,ve7] 11 := vj (Q:=461900849) (M:=1005326075) (A:=[59,3776,15466496,vex,34078850,272630800,ve7]) (K:=11) (target:=461900849) (ngoal:=543425226) (m60:=0x7ffffffffffffffffffffffff) (guard:=vew) (binit:=562702499) (lanes:=[(956305017,8),(732692523,9),(988282938,9),(988286592,9),(971247225,10)]) (v9 (vja vh6) vgTreeOK152) (by decide +kernel) (bc (vq rfl vk1) (bc (vb 0x605e0d201831c3564824da014601 vje rfl) (bc (vb 0x50ce01a15431c45649749e61d vje rfl) (bc (vb 0xb04814c24e01a15431c45649749e61d vje rfl) (bc (vq rfl vgU151) vc))))) (by decide +kernel)
def vhd : vy := (0x20000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x580596000a00a00000540555000000030c00c0001800060000c3000000575815a2022880891011000442c02cb00016016580028028000015015540002c02cb00b16016580028028a00005805960002400090001200000048000b0002d400000050000aeb02b0004308000000b2c0000010c2000a00a28000500500000000030c00c0001800060000c3000,0x16000200200000000015000000000000c00000000600000300000001580000000000880000000440002c0000000005800000280000000005400000000000b00000580000000a0000080082000040001000020000000800000002d00000004000000002b000010800000002c000000042000000028000400400000000000000c000000006000003000,0x492000a00000000040041000000000c0000001000040000820000000208008000088001001000040040041000020020800200200000000145000004004100102002080000028a0000100104000240000000120000000000010000540000000000002b0000000208000000104000001040000800820000500000000000000c000000080002000041000,0x800820000000000001401450000000208008000000000000000000000041001200208008110000000008008200016004100000000000010010400000800820020400410002002080000580000000000000000000000000000030000c000000000000041001000000000000030c000000000000a000000000000000000000104004000000000000000000,0x540000000000000000000000000000000000000041001022000000000000000002c000000000000000000000000000000000002c00000001600000000000000000580016000000000000000000000000000000000000000000008200200000000000000000000000000000000000000000000000000000000000000000000000000,0x410015800000000000000000000000000000000000000000000000000000002c000b0000000000000000000000000000000000000000000000000000000000000000000000082002000000000000000000000000000000000000000000000000000000000000000000000000000,0x800000000300000000300000000100000000060000000030000000038000000014000000008000000006000000002000000000c00000000a000000007000000002800000001400000000c000000003000000001800000001000000000600000000700000000180000000100000000060000000040000000018000000010000000006000000003)
def vgKey156 : Nat → List W → Nat := vaf (v6 36) vhd
def vgTree156 : va7 := vae 37 30 5 vhd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK156 : va4 vit vhz vgTree156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU156 : V vit vhz [43,176128,vf6,vf5,vhy,34368258080] 10 := vj (Q:=vhz) (M:=vit) (A:=[43,176128,vf6,vf5,vhy,34368258080]) (K:=10) (target:=vhz) (ngoal:=35436011530) (m60:=vgNc) (guard:=vc5) (binit:=8792162) (lanes:=[(11448363,8),(46182170667,9),(44034330624,8),(46182346752,9)]) (v9 vgKey156 vgTreeOK156) (by decide +kernel) (bc (vq rfl vkw) (bc (vb 0xd0530df1411623444560524d80644c67d4 vcs rfl) (bc (vb 0x1931d62e235035219f1e45e0 vgU0 rfl) (bc (vb 0x1901d62e235319f4473524d81e44cc7d4 vgU5 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU161 : V 62159822400 9009372160 [233472,956301312,vhv,1090523200,17448371200,34896742400] 10 := va (Q:=9009372160) (M:=62159822400) (A:=[233472,956301312,vhv,1090523200,17448371200,34896742400]) (K:=10) (target:=9009372160) (ngoal:=53150450240) (m60:=vgNc) (guard:=vew) (binit:=562702497) (lanes:=[(44711451200,9),(26843649600,8),(vjj,8),(61069069824,8),(61069299200,9)]) (by decide +kernel) (bc (vb 0x190de15c19f2642e23d248754a5cc vlu rfl) (bc (vq rfl vmg) (bc (vq rfl vmh) (bc (vb 0x1e32642a02e24dd55e5dc vgU2 rfl) (bc (vb 0x1e32642a02e23513d24dd55e5dc vgU3 rfl) vc))))) (by decide +kernel)
lemma vgU164 : V 13372659 8916017 [51,3264,262209,524418,8390688] 7 := va (Q:=8916017) (M:=13372659) (A:=[51,3264,262209,524418,8390688]) (K:=7) (target:=8916017) (ngoal:=4456642) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU166 : V 44034165353 8598325281 [41,2624,10747904,1074004033,vdj] 7 := va (Q:=8598325281) (M:=44034165353) (A:=[41,2624,10747904,1074004033,vdj]) (K:=7) (target:=8598325281) (ngoal:=35435840072) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh7 : va7 := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (42949673000,3,[34359738400,42949672960])) (.branch 80 (.leaf (12884901900,3,[4294967300,12884901888])) (.leaf (9663676425,3,[1073741825,viq])))) (.branch 200 (.branch 160 (.leaf (42949836840,4,[163840,34359869472,42949672960])) (.leaf (12884951052,4,[49152,vh0,12884901888]))) (.branch 240 (.leaf (671088680,3,[vgb,671088640])) (.leaf (vgx,3,[ve3,viq]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (47244640300,4,[4294967300,34359738400,47244640256])) (.leaf (44023582761,6,[167936,vfy,34359869472,vhw]))) (.branch 400 (.leaf (44023414825,4,[1073741825,34359738400,vhw])) (.leaf (671252520,4,[163840,537002016,671088640])))) (.branch 520 (.branch 480 (.leaf (vjr,6,[vfy,vh0,viu,13958696960])) (.leaf (vjr,6,[53248,53261,vfy,vh0,viu]))) (.branch 560 (.leaf (12884951052,5,[49152,49164,vh0])) (.leaf (42949836840,5,[163840,163880,34359869472])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (vgx,3,[36864,ve3])) (.branch 680 (.leaf (671252520,5,[163840,163880,537002016])) (.leaf (13958696960,4,[53248,ve3,4294983680])))) (.branch 800 (.branch 760 (.leaf (12884901900,3,[12,4294967300])) (.leaf (12884951052,4,[49164,vh0,12884951040]))) (.branch 840 (.leaf (vjr,6,[53248,53261,vfy,vh0])) (.leaf (42949673000,3,[40,34359738400]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (vjr,6,[53248,vfy,5368729605,viu])) (.leaf (47244820524,6,[180224,180268,vh0,34359869472]))) (.branch 1000 (.leaf (13958643725,5,[4294967300,12884901900,viu])) (.leaf (vgx,3,[8589967360,viq])))) (.branch 1120 (.branch 1080 (.leaf (13958643725,5,[1073741825,9663676425,viu])) (.leaf (620908581,4,[151552,537002016,620773380]))) (.branch 1160 (.leaf (vjr,6,[53248,vh0,12884951052,viu])) (.leaf (13958696960,4,[4294983680,12884951040,viu])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK169 : va4 49073541165 8808042533 vh7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU169 : V 49073541165 8808042533 [184320,754974720,48318382080,1090523137,4362092548,34896740384] 10 := vj (Q:=8808042533) (M:=49073541165) (A:=[184320,754974720,48318382080,1090523137,4362092548,34896740384]) (K:=10) (target:=8808042533) (ngoal:=40265498632) (m60:=vgs) (guard:=vew) (binit:=596256930) (lanes:=[(44711280681,8),(47982837804,8),(14176800781,8),(48318566445,8),(vjr,7)]) (v9 (vfq vh7) vgTreeOK169) (by decide +kernel) (bc (vb 0x200e41621df2442c64d955e5dc vgU2 rfl) (bc (vb 0xa00e41621e12442c64db55e5dc vgU2 rfl) (bc (vb 0x505f08b0d700d15918f1e12db3d34e25dc vgU164 rfl) (bc (vb 0x608c0e401818f2613013df453550544 vgU166 rfl) (bc (vb 0x60980e400d3933df5613c4 vi1 rfl) vc))))) (by decide +kernel)
lemma vjf : V viv viw [3968,16252928,vgNe,vdx,vdd,vcr] 8 := va (Q:=viw) (M:=viv) (A:=[3968,16252928,vgNe,vdx,vdd,vcr]) (K:=8) (target:=viw) (ngoal:=55841915776) (m60:=vjs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk2 : V 32767 758 [7,56,448,3584,5266,10532] 8 := va (Q:=758) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=758) (ngoal:=32009) (m60:=vio) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU174 : V 65535 637 vgA4 8 := va (Q:=637) (M:=65535) (A:=vgA4) (K:=8) (target:=637) (ngoal:=64898) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vka : V 65535 636 vgA4 8 := va (Q:=636) (M:=65535) (A:=vgA4) (K:=8) (target:=636) (ngoal:=64899) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU178 : V vgN7 10189 vgA5 10 := va (Q:=10189) (M:=vgN7) (A:=vgA5) (K:=10) (target:=10189) (ngoal:=1038386) (m60:=0x7ffffffffffffffffffffffff) (guard:=vc5) (binit:=8788065) (lanes:=[(900027,9),(978670,9),(1048335,9),(1048560,9)]) (by decide +kernel) (bc (vb 0x180640850cc0971631861cb2142601dd0c83163623843ca41546f4894a142b31f0876306c23833dc4b1613 vjf rfl) (bc (vb 0x220410820c311c1441851c62192472882c931f34a38b3cc42b44d48e4cf3de4a37243dd46f4f04b14d3 vk2 rfl) (bc (vb 0x11d1621a31e42052462872c830934a38b3cc40d44e48f4d061f41942b46f4b04f1 vgU174 rfl) (bc (vb 0x1d0640990dc1011421831c42052462872c830934a38b3cc40d44e48f4d049f4e24234ab4ef4304714914d2 vka rfl) vc)))) (by decide +kernel)
lemma vgU188 : V 15270937486 10972823556 [14,896,3670016,234881024,2181562498,8726249992] 8 := va (Q:=10972823556) (M:=15270937486) (A:=[14,896,3670016,234881024,2181562498,8726249992]) (K:=8) (target:=10972823556) (ngoal:=4298113930) (m60:=vio) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU193 : V 44722028585 8749318177 [41,687865856,vhw,1090781185,34904997920] 7 := va (Q:=8749318177) (M:=44722028585) (A:=[41,687865856,vhw,1090781185,34904997920]) (K:=7) (target:=8749318177) (ngoal:=35972710408) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU195 : V 664697280 126359552 [2496,vdz,vgNd,17043520,34087040,68174080] 9 := va (Q:=126359552) (M:=664697280) (A:=[2496,vdz,vgNd,17043520,34087040,68174080]) (K:=9) (target:=126359552) (ngoal:=538337728) (m60:=vgNc) (guard:=2080) (binit:=2145) (lanes:=[(10385856,8),(596523200,8)]) (by decide +kernel) (bc (vb 0x1a31d72112552942cb32235639044a4a42d8 vlz rfl) (bc (vb 0x1a0ce1541a41df2e23180d34560de15931c vgU193 rfl) vc)) (by decide +kernel)
lemma vkb : V 869216256 327684096 [13369344,855638016,vez,34086912,ve8] 6 := va (Q:=327684096) (M:=869216256) (A:=[13369344,855638016,vez,34086912,ve8]) (K:=6) (target:=327684096) (ngoal:=541532160) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU200 : V 28998107163 10737942545 [27,vgy,1074003969,veo,vhq] 6 := va (Q:=10737942545) (M:=28998107163) (A:=[27,vgy,1074003969,veo,vhq]) (K:=6) (target:=10737942545) (ngoal:=18260164618) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh8 : va7 := (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (47994372096,5,[11534336,738197504,8726249472,34904997888])) (.leaf (47982840576,5,[2816,738197504,8724152832,vf0]))) (.branch 120 (.leaf (603982080,3,[2304,536872960])) (.leaf (42949675520,3,[2560,vgw])))) (.branch 240 (.branch 200 (.leaf (671091200,3,[2560,536872960])) (.leaf (42960158720,3,[10485760,34368126976]))) (.branch 280 (.leaf (681574400,3,[10485760,ve5])) (.branch 320 (.leaf (vix,5,[2432,vdm,vin,vf0])) (.leaf (613416960,3,[9437184,ve5])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (50175934464,6,[vfz,2919759872,8726249472,34904997888])) (.leaf (42960161280,4,[2560,10485760,vcr]))) (.branch 480 (.leaf (39258687744,4,[2304,603982080,vf0])) (.leaf (36507224192,3,[2176,vgw])))) (.branch 600 (.branch 560 (.leaf (40802191744,4,[2432,vgw,36507224192])) (.leaf (36516137088,4,[2176,8912896,vcr]))) (.branch 640 (.leaf (570427520,3,[2176,536872960])) (.branch 680 (.leaf (47982840576,5,[2816,8724152832,vf0,35097937920])) (.leaf (47994372096,5,[11534336,738197504,8735686656,34904997888]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (37077649536,3,[2176,vf0])) (.leaf (47982840576,5,[2816,738197504,8724155136,vf0]))) (.branch 840 (.leaf (47994372096,5,[11534336,8726249472,34904997888,35106324480])) (.leaf (vix,5,[2432,vin,vf0,34997274624])))) (.branch 960 (.branch 920 (.leaf (42960158720,3,[10485760,8592031744])) (.leaf (vix,4,[2432,vf0,37144758400]))) (.branch 1000 (.leaf (vix,5,[2432,vdm,2181040512,vf0])) (.branch 1040 (.leaf (47994372096,4,[11534336,9330229248,34904997888])) (.leaf (vix,4,[2432,2785017984,vf0])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (36507224192,3,[2176,2147483776])) (.leaf (47982840576,4,[2816,9328132608,vf0]))) (.branch 1200 (.leaf (15036056448,4,[3670016,3670912,vgNe,vdx])) (.leaf (15036056448,4,[3670912,vgNe,8593605120])))) (.branch 1320 (.branch 1280 (.leaf (47982840576,5,[2816,738197504,8724152832,13086229248])) (.leaf (47994372096,5,[11534336,738197504,8726249472,13089374208]))) (.branch 1360 (.leaf (vix,5,[2432,vdm,vin,6543114624])) (.branch 1400 (.leaf (vix,6,[2432,vdm,vin,37077649536])) (.leaf (36516137088,4,[2176,8912896,vgNe]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK202 : va4 50175937408 10981214208 vh8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU202 : V 50175937408 10981214208 [2944,vfz,vgd,2181562496,vf7,34904999936] 9 := vj (Q:=10981214208) (M:=50175937408) (A:=[2944,vfz,vgd,2181562496,vf7,34904999936]) (K:=9) (target:=10981214208) (ngoal:=39194723200) (m60:=vgs) (guard:=133152) (binit:=141473) (lanes:=[(49404185472,8),(41449687424,7),(47994374912,7)]) (v9 (vfq vh8) vgTreeOK202) (by decide +kernel) (bc (vb 0x200610d51621d221024e2cd4a44c65425c1 vkw rfl) (bc (vb 0x1de2122d831b3554214884da5a42d460c720 vkb rfl) (bc (vb 0xc05e0e411821325f4db5175636e0816 vgU200 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU203 : V viy viz [46,2944,vfz,vgd,2181562498,8726249992,34904999968] 11 := va (Q:=viz) (M:=viy) (A:=[46,2944,vfz,vgd,2181562498,8726249992,34904999968]) (K:=11) (target:=viz) (ngoal:=39194723210) (m60:=0xfffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2303772469410) (lanes:=[(15270937486,9),(41439725990,9),(47982840620,9),(47994372140,9),(vjp,8),(49404185518,10),(50175937408,10)]) (by decide +kernel) (bc (vq rfl vgU188) (bc (vb 0x30061ce2122cd49e4da5db7a17a4 vcs rfl) (bc (vb 0x304400621224e2cd49e4dc5db7a17e27a4 vcs rfl) (bc (vb 0x304400631b35645549e4dc5cd7a17e27a4 vcs rfl) (bc (vq rfl vmk) (bc (vb 0x5308d0c71591d520f2492db3564611ce5da5e02e2764 vgU195 rfl) (bc (vq rfl vgU202) vc))))))) (by decide +kernel)
lemma vgU205 : V viv viw [3968,66571993088,vgNe,vdx,vdd,vcr] 8 := va (Q:=viw) (M:=viv) (A:=[3968,66571993088,vgNe,vdx,vdd,vcr]) (K:=8) (target:=viw) (ngoal:=55841915776) (m60:=vjs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU206 : V vge vgf [54,3456,vgz,vc4,vc6,vd0] 8 := va (Q:=vgf) (M:=vge) (A:=[54,3456,vgz,vc4,vc6,vd0]) (K:=8) (target:=vgf) (ngoal:=55839818114) (m60:=vgs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU207 : V 64440241980 8598326324 [60,3840,64424509440,vdj,vc6,vd0] 7 := va (Q:=8598326324) (M:=64440241980) (A:=[60,3840,64424509440,vdj,vc6,vd0]) (K:=7) (target:=8598326324) (ngoal:=55841915656) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk3 : V 15732540 8391732 [60,3840,2097672,4195344,8390688] 4 := va (Q:=8391732) (M:=15732540) (A:=[60,3840,2097672,4195344,8390688]) (K:=4) (target:=8391732) (ngoal:=7340808) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk4 : V vjk vf8 [3648,vcq,vht,vdx,vcr] 7 := va (Q:=vf8) (M:=vjk) (A:=[3648,vcq,vht,vdx,vcr]) (K:=7) (target:=vf8) (ngoal:=52619903552) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU212 : V 620910949 83892261 [37,2368,vdy,16781377,67125508] 7 := va (Q:=83892261) (M:=620910949) (A:=[37,2368,vdy,16781377,67125508]) (K:=7) (target:=83892261) (ngoal:=537018688) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgo : V 37581107235 2147487777 [35,143360,vfy,2147491842] 6 := va (Q:=2147487777) (M:=37581107235) (A:=[35,143360,vfy,2147491842]) (K:=6) (target:=2147487777) (ngoal:=35433619458) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU218 : V 27269531200 9009366016 [1600,6553600,419430400,1090781248,vf7] 6 := va (Q:=9009366016) (M:=27269531200) (A:=[1600,6553600,419430400,1090781248,vf7]) (K:=6) (target:=9009366016) (ngoal:=18260165184) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkc : V 637692326 100665380 [38,2432,vdm,33562754,537004064] 6 := va (Q:=100665380) (M:=637692326) (A:=[38,2432,vdm,33562754,537004064]) (K:=6) (target:=100665380) (ngoal:=537026946) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU223 : V 36516276352 vgg [2176,139264,8912896,vgNb] 5 := va (Q:=vgg) (M:=36516276352) (A:=[2176,139264,8912896,vgNb]) (K:=5) (target:=vgg) (ngoal:=34359877760) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU225 : V 6657600 5120 [1600,6553600,266304,2130432] 5 := va (Q:=5120) (M:=6657600) (A:=[1600,6553600,266304,2130432]) (K:=5) (target:=5120) (ngoal:=6652480) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU227 : V 318846144 318772224 [1216,318767104,16781376,33562752] 5 := va (Q:=318772224) (M:=318846144) (A:=[1216,318767104,16781376,33562752]) (K:=5) (target:=318772224) (ngoal:=73920) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkd : V 27924103194 vjq [26,ve4,veo,vgu,vhq] 5 := va (Q:=vjq) (M:=27924103194) (A:=[26,ve4,veo,vgu,vhq]) (K:=5) (target:=vjq) (ngoal:=17186160650) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU232 : V 37590138915 2156396577 [35,9175040,1074003969,veo] 5 := va (Q:=2156396577) (M:=37590138915) (A:=[35,9175040,1074003969,veo]) (K:=5) (target:=2156396577) (ngoal:=35433742338) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjg : V 37590282240 2156400640 [143360,9175040,vfx,vgc] 5 := va (Q:=2156400640) (M:=37590282240) (A:=[143360,9175040,vfx,vgc]) (K:=5) (target:=2156400640) (ngoal:=35433881600) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU237 : V 36507363456 2147485696 [2176,139264,2147491968] 4 := va (Q:=2147485696) (M:=36507363456) (A:=[2176,139264,2147491968]) (K:=4) (target:=2147485696) (ngoal:=34359877760) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU239 : V 36516137088 vgg [2176,8912896,vgNe] 4 := va (Q:=vgg) (M:=36516137088) (A:=[2176,8912896,vgNe]) (K:=4) (target:=vgg) (ngoal:=34359738496) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk5 : V 8785953 8392737 [33,135168,8650752,266241] 4 := va (Q:=8392737) (M:=8785953) (A:=[33,135168,8650752,266241]) (K:=4) (target:=8392737) (ngoal:=393216) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU244 : V 839068800 301992960 [3200,838860800,33562752,537004032] 4 := va (Q:=301992960) (M:=839068800) (A:=[3200,838860800,33562752,537004032]) (K:=4) (target:=301992960) (ngoal:=537075840) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU247 : V 36507224192 2147485696 [2176,2147483776] 3 := va (Q:=2147485696) (M:=36507224192) (A:=[2176,2147483776]) (K:=3) (target:=2147485696) (ngoal:=34359738496) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU249 : V 137280 6144 [2112,135168,4160] 3 := va (Q:=6144) (M:=137280) (A:=[2112,135168,4160]) (K:=3) (target:=6144) (ngoal:=131136) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU252 : V 62174531136 9017756672 [3648,vcq,956301312,1090781248,vf7,34904999936] 9 := va (Q:=9017756672) (M:=62174531136) (A:=[3648,vcq,956301312,1090781248,vf7,34904999936]) (K:=9) (target:=9017756672) (ngoal:=53156774464) (m60:=vgNc) (guard:=32) (binit:=32) (lanes:=[(61083749888,9)]) (by decide +kernel) (bc (vb 0xc04a14b31d35645749e4dc5cd7a37e27a4 vcs rfl) vc) (by decide +kernel)
def vhe : vy := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x2c02cb2602600098000b00b2c00078079e1c01c00073c03c03c00001b01b6c0005805961c01c00070000600618d00d00d0000058059658058059600016016580009009000001800066c06c06c00e00e0003830000000c5805805960000c00c30c00000031b01b01b000005805960001c00070e00e0003870070001cb00b0002c440440451000160165930130004c0005805965005000002202200089101101100d80d80d8038000000e1201201200c000000304800004800c00000030001201248600000018b00b0002c2400000090001601600000900024000480480,0xb000000009800000002c00000001e0000000070000003c00000001b000000000160000000070000000618000000d0000000058000000001600000016000000009000000800020000006c002002000081000000040000000160000000c00800000020000001b00000000016000000007000000003800000001c00000002c000000011000000005800000004c0000000161001000000000000088000001100000000d8000000000e0000001200000000030000000480000000003000000004800000001800000002c0000000090000001600000000024000000480,0x400412002000080000000b0000008008204004000108008008000001001040000005800001c00000000200208100100100000080082100100584000020020800080080000018000004004004008008000203000000000000005800000400410c00000000100100100000000580000100004080080002010010000480080002000000044000000016001001000040000005805000000000200200008100100100080080080100000004020020020040000001008000008004000000100000012004000000102002000080400000010000200200000100004000080080,0x2002082402400090000100104000200788100100004180180180000080086c000080082040040001000060060050050050000008009640040041000010010400000000000000000002002002000e000000000000000000001801860000c00c000000000010010010000000800820001800060c00c00030400400010a00a0002804004004100002002091011000440000800820000000002200000001100000000400400400000000000000000000000000000000000000000000000000002002080000000008008000200000000000001201200000000000000000000,0x2c0000260000000000080082000040041e1c0000000200200200000100106c0001801801001000040000000000d0000000000040041658000000000016016000000000000000000004004004000e000000380000000000800800820000000000000000001b008008000001801860000000000e00000000700000000b000000004400000000001001041300000000000400410000000000000000000000000000088088088000000000000000000000000000000000000000000000000000000000000000000b0000002c0000000000000000000000000000000000000,0xb00b000000000001c01c00003c000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000006c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014014500000000000000000000000000000000000000000000000d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2800000001800000000c000000007000000003000000001800000000c000000005000000003000000001000000000a000000005000000003000000001c000000006000000003000000003000000001c000000006000000006000000002800000000c00000000c000000006000000002800000001c00000000c000000007000000002800000001800000000c0000000060000000018000000010000000008000000007000000001800000000c00000000600000000300000000180000000100000000060000000070000000018000000010000000006000000003)
def vfk : Nat → List W → Nat := vaf (v6 36) vhe
def veb : va7 := vae 37 48 6 vhe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK254 : va4 vg0 vgN8 veb = true := by decide +kernel
abbrev vgP254 : List (Nat × Nat) := [(viv,9),(vge,9),(64440241980,8),(15732540,5),(49404182574,9),(7866270,8),(14159286,8),(vjp,8),(5768598,7),(15036055566,7),(12061614,7),(49404185472,7),(57996217728,7),(12058670,6),(3670926,6),(9963942,6),(27924104832,6),(30064772892,6),(40812150822,6),(47256174636,6),(vf9,6),(1573254,5),(9961510,5),(13110400,5),(45108166656,5),(40812153216,5),(55848209716,5),(1572870,4),(4719744,4),(49404185518,10)]
abbrev vj5 := vdw vg0 vgN8 11 [62,3968,66571993088,vc4,vdj,vc6,vd0] vgP254
abbrev vdb := vel vg0 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 11 vj5
abbrev vdc := vb5 (vda veb vfk) vg0 vgN8 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck254_0 : ((vdb.drop 0).take 4).all vdc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck254_1 : ((vdb.drop 4).take 6).all vdc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck254_2 : ((vdb.drop 10).take 4).all vdc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck254_3 : ((vdb.drop 14).take 7).all vdc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck254_4 : ((vdb.drop 21).take 7).all vdc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck254_5 : (vdb.drop 28).all vdc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved254 : vj5.all (vb5 (vda veb vfk) vg0 vgN8 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 11) = true := vig (vda veb vfk) vg0 vgN8 55841915786 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 8 vj5 (by decide +kernel) (vab (xs:=vdb) (p:=vdc) (d:=0) vgCheck254_0 (vab (xs:=vdb) (p:=vdc) (d:=4) vgCheck254_1 (vab (xs:=vdb) (p:=vdc) (d:=10) vgCheck254_2 (vab (xs:=vdb) (p:=vdc) (d:=14) vgCheck254_3 (vab (xs:=vdb) (p:=vdc) (d:=21) vgCheck254_4 vgCheck254_5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU254 : V vg0 vgN8 [62,3968,66571993088,vc4,vdj,vc6,vd0] 11 := vj (Q:=vgN8) (M:=vg0) (A:=[62,3968,66571993088,vc4,vdj,vc6,vd0]) (K:=11) (target:=vgN8) (ngoal:=55841915786) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820820820) (binit:=0x8679e69a69a69a59659659659649249248e38e29a38a2) (lanes:=[(viv,9),(vge,9),(64440241980,8),(15732540,5),(49404182574,9),(7866270,8),(14159286,8),(vjp,8),(5768598,7),(15036055566,7),(12061614,7),(49404185472,7),(57996217728,7),(12058670,6),(3670926,6),(9963942,6),(27924104832,6),(30064772892,6),(40812150822,6),(47256174636,6),(vf9,6),(1573254,5),(9961510,5),(13110400,5),(45108166656,5),(40812153216,5),(55848209716,5),(1572870,4),(4719744,4),(49404185518,10)]) (v9 vfk vgTreeOK254) (by decide +kernel) (bc (vi vgN8 viv viw vgU205 rfl) (bc (vi vgN8 vge vgf vgU206 rfl) (bc (vi vgN8 64440241980 8598326324 vgU207 rfl) (bc (vi vgN8 15732540 8391732 vk3 rfl) (bc (vi vgN8 49404182574 10746331172 (b:=[46,veo,vgu,34368127008,49392123904]) (vb 0x30200ce1543224564954a47a1 vcs rfl) rfl) (bc (vi vgN8 7866270 525332 (b:=[30,1920,524418,2097672,4195344]) (vb 0x4a08b0c710c1d62170530984e25231df224 vk4 rfl) rfl) (bc (vi vgN8 14159286 8916020 (b:=[54,3456,524418,4195344,8390688]) (vb 0x1804708d1191411c91cf29b2c32d445559e vgU212 rfl) rfl) (bc (vi vgN8 vjp 10737942532 (b:=[14,896,vc4,vdj,15032385536]) (vb 0x4a0a20d618821f0532942e05230d75c3824 vk4 rfl) rfl) (bc (vi vgN8 5768598 525332 (b:=[22,1408,524418,4195344]) (vb 0x50861ce21228d4e052459f vgo rfl) rfl) (bc (vi vgN8 15036055566 10737942532 (b:=[14,veo,vgu,15032385536]) (vb 0x30200ce1543224565247a1 vgo rfl) rfl) (bc (vi vgN8 12061614 8914980 (b:=[46,2944,524418,2097672,8390688]) (vb 0x4a0a20d615c18821f0532942d95230d75dd vgU218 rfl) rfl) (bc (vi vgN8 49404185472 vf4 (b:=[2944,vgNe,vdx,vcr,49392123904]) (vb 0x4a0941601c220e2da2163954615db2e2764 vkc rfl) rfl) (bc (vi vgN8 57996217728 vi0 (b:=[3456,vgNe,vdd,vcr,vgz]) (vb 0x6409814b1de21214c3613952174db6601e3 vkc rfl) rfl) (bc (vi vgN8 12058670 8912932 (b:=[46,524290,2097160,8388640]) (vb 0x480a00ce1542c6456524 vgU223 rfl) rfl) (bc (vi vgN8 3670926 524292 (b:=[14,896,524418,2097672]) (vb 0x4708b0ca1d32170d63143c4415 vgU225 rfl) rfl) (bc (vi vgN8 9963942 8914980 (b:=[38,2432,524418,8390688]) (vb 0x4708d15920e2942da4155dd vgU227 rfl) rfl) (bc (vi vgN8 27924104832 10737943552 (b:=[1664,vgNe,vdx,vdd,ve4]) (vb 1208787211 vkd rfl) rfl) (bc (vi vgN8 30064772892 8589935636 (b:=[28,1792,8589935112,17179870224,30064771072]) (vb 0x4a0940c21202162a25a110b vkd rfl) rfl) (bc (vi vgN8 40812150822 2156396580 (b:=[38,veo,34368127008,40802189312]) (vb 3467795097381914529 vgU232 rfl) rfl) (bc (vi vgN8 47256174636 8598323236 (b:=[44,vgu,34368127008,47244640256]) (vb 0x980d315432235546136455f0a0 vjg rfl) rfl) (bc (vi vgN8 vf9 vf8 (b:=[3584,vdx,vdd,vcr,ve1]) (vb 0x640ca10b0e31222e04d8557 vkd rfl) rfl) (bc (vi vgN8 1573254 524292 (b:=[6,384,524418]) (vb 83049760197448697124 vgU237 rfl) rfl) (bc (vi vgN8 9961510 8912932 (b:=[38,524290,8388640]) (vb 20277199146607908 vgU239 rfl) rfl) (bc (vi vgN8 13110400 8915968 (b:=[3200,524416,4195328,8390656]) (vb 13930791650319495512 vk5 rfl) rfl) (bc (vi vgN8 45108166656 10746331136 (b:=[2148007936,8592031744,34368126976,45097156608]) (vb 9030577336706212 vk5 rfl) rfl) (bc (vi vgN8 40812153216 vgg (b:=[2432,vgNe,vcr,40802189312]) (vb 0x20e2942da4154615dd2e0764 vgU244 rfl) rfl) (bc (vi vgN8 55848209716 8391732 (b:=[52,3328,vc6,vd0,55834574848]) (vb 0x980e410c217263561 vk3 rfl) rfl) (bc (vi vgN8 1572870 524292 (b:=[6,524290]) (vb 4950156248356 vgU247 rfl) rfl) (bc (vi vgN8 4719744 525312 (b:=[1152,524416,4195328]) (vb 26948993369175 vgU249 rfl) rfl) (bc (vi vgN8 49404185518 10746333220 (b:=[46,2944,vc4,vdj,vd0,49392123904]) (vb 0x4a0a20d615c18821f0532942d95230d75dd2e05c3761764 vgU252 rfl) rfl) vc)))))))))))))))))))))))))))))) vgSolved254
lemma vgU255 : V 10385895 8919077 [39,2496,vdz,266305,532610,vc5] 8 := va (Q:=8919077) (M:=10385895) (A:=[39,2496,vdz,266305,532610,vc5]) (K:=8) (target:=8919077) (ngoal:=1466818) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU256 : V 654473703 117446693 [39,2496,vgNd,16781377,33562754,537004064] 8 := va (Q:=117446693) (M:=654473703) (A:=[39,2496,vgNd,16781377,33562754,537004064]) (K:=8) (target:=117446693) (ngoal:=537027010) (m60:=vgs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk6 : V 664697280 126359552 [2496,vdz,vgNd,17043520,34087040,545392640] 8 := va (Q:=126359552) (M:=664697280) (A:=[2496,vdz,vgNd,17043520,34087040,545392640]) (K:=8) (target:=126359552) (ngoal:=538337728) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU258 : V 119304647 117968901 [7,448,1835008,117440512,17043521,34087042] 7 := va (Q:=117968901) (M:=119304647) (A:=[7,448,1835008,117440512,17043521,34087042]) (K:=7) (target:=117968901) (ngoal:=1335746) (m60:=vio) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk7 : V 10119590 8914980 [38,2432,9961472,532610,vc5] 6 := va (Q:=8914980) (M:=10119590) (A:=[38,2432,9961472,532610,vc5]) (K:=6) (target:=8914980) (ngoal:=1204610) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU260 : V 162279 6181 [39,2496,4161,8322,133152] 5 := va (Q:=6181) (M:=162279) (A:=[39,2496,4161,8322,133152]) (K:=5) (target:=6181) (ngoal:=156098) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU261 : V 654471207 117444645 [39,vgNd,16781313,33562626,537002016] 5 := va (Q:=117444645) (M:=654471207) (A:=[39,vgNd,16781313,33562626,537002016]) (K:=5) (target:=117444645) (ngoal:=537026562) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk8 : V 1863687 528389 [7,28672,266241,532482,1064964] 6 := va (Q:=528389) (M:=1863687) (A:=[7,28672,266241,532482,1064964]) (K:=6) (target:=528389) (ngoal:=1335298) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU264 : V 28998108864 10737943552 [1728,vgy,vht,vgNe,vdd] 6 := va (Q:=10737943552) (M:=28998108864) (A:=[1728,vgy,vht,vgNe,vdd]) (K:=6) (target:=10737943552) (ngoal:=18260165312) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vke : V 119304199 117968901 [7,1835008,117440512,vfv,vdk] 6 := va (Q:=117968901) (M:=119304199) (A:=[7,1835008,117440512,vfv,vdk]) (K:=6) (target:=117968901) (ngoal:=1335298) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma via : V 53700406400 vi0 [3200,13107200,vhp,vgNb,ve2] 6 := va (Q:=vi0) (M:=53700406400) (A:=[3200,13107200,vhp,vgNb,ve2]) (K:=6) (target:=vi0) (ngoal:=51544006784) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU272 : V 102260742 101187588 [6,24576,100663296,vdk,68173828] 5 := va (Q:=101187588) (M:=102260742) (A:=[6,24576,100663296,vdk,68173828]) (K:=5) (target:=101187588) (ngoal:=1073154) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkf : V 51118083 50855937 [3,50331648,17039361,vey] 4 := va (Q:=50855937) (M:=51118083) (A:=[3,50331648,17039361,vey]) (K:=4) (target:=50855937) (ngoal:=262146) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU279 : V 145600 6144 [2240,143360,4160,8320] 4 := va (Q:=6144) (M:=145600) (A:=[2240,143360,4160,8320]) (K:=4) (target:=6144) (ngoal:=139456) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU282 : V 3221237763 2147487745 [3,12288,vfy,2147491842] 4 := va (Q:=2147487745) (M:=3221237763) (A:=[3,12288,vfy,2147491842]) (K:=4) (target:=2147487745) (ngoal:=1073750018) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk9 : V 647651366 109576228 [38,9961472,vdk,ve6,vdm] 7 := vb 83049496183644976797 vj9 rfl
def vhf : vy := (0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x13013013260269a64d34d3009809809934d3000260000264c04d34c9800009930134c0009a60260134c04c9809809934d3000269a60004c04c04c1861801934d34c026026026492480009809a69934d3013001800064c04d34c9240000134d34c00018000648049200924000012000480269a6026,0x1300000026000013000000009804c0000000000260000004c0800000800004c0000000260000004c000000981041000009800000000004c0000001800004c00000002641040000000000980000013000800020000004c0240000004c0000000000064004100082000001000040000980000,0x10010010000098001300000800800810410000020000020400410480000080100104000082002001040040800800824c200002082000040040040060000004c000002002002480000000800a60804c001300180000000013008200000010414c0000800024800000090000001200000002082002,0x100100102002082041041000880880892492000200000200400534c9800000110114400018600601040040880880890410000041040000800800800618018104104004004004492000008008208010410010000000004004104000000010410400000000004800120000000000000000002082026,0x13000013220228a24924920098000001300000000000000400410400000000130000000098000001308008980800813000000208200004c04004008208009041040020020020000000009800000104100100000000040041040000000013000000000000000000000000000000000000020820020,0x260000004c000000000000000000000000000004c000000000000000000000000000000000000000000000000000026000000000000000000000130000002600000000000000000000013000000000000004c000000000000000000000000000000000000000000000000000026000000,0x2800000060000000c000000140000002800000040000000c000000100000002800000050000000800000014000000200000004000000080000001400000030000000400000008000000180000003800000030000000c0000000c000000300000003000000080000000c000000180000007)
def vgKey286 : Nat → List W → Nat := vaf (v6 30) vhf
def vgTree286 : va7 := vae 31 30 5 vhf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK286 : va4 647653798 109578276 vgTree286 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vla : V 647653798 109578276 [38,2432,9961472,vdm,34087042,vew] 9 := vj (Q:=109578276) (M:=647653798) (A:=[38,2432,9961472,vdm,34087042,vew]) (K:=9) (target:=109578276) (ngoal:=538075522) (m60:=vio) (guard:=2080) (binit:=2146) (lanes:=[(10119590,7),(647651366,8)]) (v9 vgKey286 vgTreeOK286) (by decide +kernel) (bc (vq rfl vk7) (bc (vq rfl vk9) vc)) (by decide +kernel)
def vh9 : va7 := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (ven,5,[9699328,vez,ve8,vdy])) (.leaf (1572870,3,[524290,1572864]))) (.branch 93 (.leaf (613416960,3,[9437184,ve5])) (.leaf (786435,3,[524290,786432])))) (.branch 186 (.branch 155 (.leaf (798720,3,[532480,786432])) (.leaf (562298880,3,[8650752,ve5]))) (.branch 217 (.leaf (647651366,7,[9961472,9961510,vdk,ve6,vdm])) (.branch 248 (.leaf (8785920,3,[8519680,8650752])) (.leaf (630607909,6,[9699328,17043493,ve6,vdy])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (9961510,4,[524290,8388640,9961472])) (.leaf (ven,5,[9699328,26480640,ve8,vdy]))) (.branch 372 (.leaf (1863687,6,[7,266241,532482,1835015])) (.leaf (1863687,5,[7,266241,532482,1835008])))) (.branch 465 (.branch 434 (.leaf (613416960,3,[ve5,603979776])) (.leaf (ven,6,[vez,ve8,vdy,630456320]))) (.branch 496 (.leaf (637534246,4,[33554434,vgb,vdm])) (.branch 527 (.leaf (1863687,5,[7,532482,1835008,1839105])) (.leaf (637534246,4,[38,33554434,vgb]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (1863687,5,[266241,532482,532487,1835008])) (.leaf (ven,4,[9699328,ve8,621023232]))) (.branch 651 (.leaf (647495680,4,[34078720,ve5,vdm])) (.leaf (10117158,5,[38,155686,532482,8519712])))) (.branch 744 (.branch 713 (.leaf (1863687,5,[7,28679,266241,532482])) (.leaf (647651366,7,[38,9961472,vdk,102260742,vdm]))) (.branch 775 (.leaf (ven,4,[9584640,9699328,ve8])) (.branch 806 (.leaf (1863687,5,[7,266241,1331205,1835008])) (.leaf (637689894,4,[38,33562626,537002016,vdm])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (ven,5,[vez,ve8,vdy,620908544])) (.leaf (8785920,3,[266240,8650752]))) (.branch 930 (.leaf (654471207,5,[39,16781313,33562626,537002016,vgNd])) (.leaf (798720,3,[266240,786432])))) (.branch 1023 (.branch 992 (.leaf (1863687,4,[266247,532482,1835008])) (.leaf (10383399,6,[39,266241,8519712,9850917,vdz]))) (.branch 1054 (.leaf (647651328,4,[9961472,34086912,67125248,ve8,vdm])) (.branch 1085 (.leaf (102260742,5,[6,1572864,1597446,vdk])) (.leaf (ven,5,[9699328,vez,ve8,629276672]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK288 : va4 664694823 126357541 vh9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU288 : V 664694823 126357541 [39,vdz,vgNd,vfv,vdk,ve6] 9 := vj (Q:=126357541) (M:=664694823) (A:=[39,vdz,vgNd,vfv,vdk,ve6]) (K:=9) (target:=126357541) (ngoal:=538337282) (m60:=vgNc) (guard:=133152) (binit:=141410) (lanes:=[(119304199,7),(647651366,8),(10383399,7)]) (v9 (vja vh9) vgTreeOK288) (by decide +kernel) (bc (vq rfl vke) (bc (vq rfl vk9) (bc (vb 0x1905e09d15a3523914d8517 vkb rfl) vc))) (by decide +kernel)
def vhg : vy := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x4a04b2ca9a6980992812ca0260269a648049248980980992000480001c70074a04b2809809a69804f3ce0269a6980013ce04e0071c01d2812ca025025940010c30800071c71c0430800071c70070038e00e0008610130134d325025940013cf380940965000471c60260000264b2ca04a9e79e7013813ce0260000264a04b2ca0279c09c00c0003001c70074f3ce000924000012000480008610004b2ca000924000000061800269a602600180006006000180010c2025025940,0x12800260000000004a0020020a6000012000800809800004800004100100001280000000980020820009800000000004e0000001c00004a000000940000010800000001c0020800000000070000000e0000210000000130000094000082080000025000020820020000020128000002700000080082000000026000012800000009c000000300000007013800008200000100004000082000002082000024000000041000009800000010000400200008000042001001040,0x2002082082080990010400020029820000124880080081000040000082002020032800800a60800414e0020829800008200200208008080082000024900000820800000071c0420000001c0000001040040000410000004c00100104000105380000965000041460200000200208204a0410410010014e002000002020020ca00104004004000100041001041040009000000120000000084000041040000820000000060000009800260018000000600000001040020020800,0x400410400a608009201248020020820400410408808808800000000008200740041000800820800410400208208000010400400618019001040020020800010800000010410400000000208200200380000000000010010410050051400104100004004100041040026000000410400400820a701001040020000020400410400020800800000000008200206186000000000000000000000000004a000000000000000000000020820020000000000000000000000025000000,0x4a0000008208008128000002600000048000000980000000000000001c00004a0000008808a68804e0000229a29800038e00e007000012810400000000000000000000208208000000007041001003820020000000110114512500000001380000800820000460000000000004a000000820820013800000000000004a000000020800800000000001c000741040000000000000000000000000004b280000000000000000000208200200000000000000000000000025000940,0x4a00004a980000000000000000000000000000000000000000000000000000000000009800000004f14e0260000000138000000000000000000000000000000000000070000000000000000000000000000000000013000000000000000000000000000000000000000000000000000009c000000000000000000000000000000270009c0000000000000004e0000000000000000000000000000000000000000000000000000260000000000000000000000000000000000000,0xc0000001c0000003000000060000000a000000140000001800000050000000a000000180000003000000060000000e00000018000000280000004000000080000001c0000001800000060000000a0000000c0000003800000050000000c000000180000003000000040000000c000000200000003000000040000000c00000020000000180000007000000100000000c0000001800000030000000e0000000c000000180000008000000060000000c000000180000007)
def vfl : Nat → List W → Nat := vaf (v6 30) vhg
def vec : va7 := vae 31 48 6 vhg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK289 : va4 vg1 vgNa vec = true := by decide +kernel
abbrev vgP289 : List (Nat × Nat) := [(10385895,9),(654473703,9),(664697280,9),(119304647,8),(10119590,7),(637692326,7),(162279,6),(654471207,6),(9320640,7),(1864135,7),(620910949,7),(630607909,7),(647653760,7),(664694784,7),(51130560,6),(1863687,6),(620910912,6),(ven,6),(137313,5),(798912,5),(8785953,5),(8788032,5),(9961510,5),(647653798,10),(664694823,10)]
abbrev vj6 := vdw vg1 vgNa 11 [39,2496,vdz,vgNd,17043521,34087042,vew] vgP289
abbrev vco := vel vg1 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820 11 vj6
abbrev vcp := vb5 (vda vec vfl) vg1 vgNa 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_0 : ((vco.drop 0).take 7).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_1 : ((vco.drop 7).take 2).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_2 : ((vco.drop 9).take 4).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_3 : ((vco.drop 13).take 2).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_4 : ((vco.drop 15).take 6).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_5 : ((vco.drop 21).take 16).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck289_6 : (vco.drop 37).all vcp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved289 : vj6.all (vb5 (vda vec vfl) vg1 vgNa 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820 11) = true := vig (vda vec vfl) vg1 vgNa 538337730 0xfffffffffffffffffffffffff 0x20820820820820820820820820820820820820 8 vj6 (by decide +kernel) (vab (xs:=vco) (p:=vcp) (d:=0) vgCheck289_0 (vab (xs:=vco) (p:=vcp) (d:=7) vgCheck289_1 (vab (xs:=vco) (p:=vcp) (d:=9) vgCheck289_2 (vab (xs:=vco) (p:=vcp) (d:=13) vgCheck289_3 (vab (xs:=vco) (p:=vcp) (d:=15) vgCheck289_4 (vab (xs:=vco) (p:=vcp) (d:=21) vgCheck289_5 vgCheck289_6))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU289 : V vg1 vgNa [39,2496,vdz,vgNd,17043521,34087042,vew] 11 := vj (Q:=vgNa) (M:=vg1) (A:=[39,2496,vdz,vgNd,17043521,34087042,vew]) (K:=11) (target:=vgNa) (ngoal:=538337730) (m60:=0xfffffffffffffffffffffffff) (guard:=0x20820820820820820820820820820820820820) (binit:=0x218669a69a69659659249249249659248e28a2) (lanes:=[(10385895,9),(654473703,9),(664697280,9),(119304647,8),(10119590,7),(637692326,7),(162279,6),(654471207,6),(9320640,7),(1864135,7),(620910949,7),(630607909,7),(647653760,7),(664694784,7),(51130560,6),(1863687,6),(620910912,6),(ven,6),(137313,5),(798912,5),(8785953,5),(8788032,5),(9961510,5),(647653798,10),(664694823,10)]) (v9 vfl vgTreeOK289) (by decide +kernel) (bc (vi vgNa 10385895 8919077 vgU255 rfl) (bc (vi vgNa 654473703 117446693 vgU256 rfl) (bc (vi vgNa 664697280 126359552 vk6 rfl) (bc (vi vgNa 119304647 117968901 vgU258 rfl) (bc (vi vgNa 10119590 8914980 vk7 rfl) (bc (vi vgNa 637692326 100665380 vkc rfl) (bc (vi vgNa 162279 6181 vgU260 rfl) (bc (vi vgNa 654471207 117444645 vgU261 rfl) (bc (vi vgNa 9320640 8919040 (b:=[2240,266304,532608,8521728,9175040]) (vb 0x1805208c18e1cf08d094195053 vk8 rfl) rfl) (bc (vi vgNa 1864135 528389 (b:=[7,448,266305,532610,1835008]) (vb 0x2004809419f04721324e283322396223517 vgU264 rfl) rfl) (bc (vi vgNa 620910949 83892261 (b:=[37,2368,16781377,537004064,vdy]) (vb 0x1905e09b15a1932152d4352 vke rfl) rfl) (bc (vi vgNa 630607909 92278821 (b:=[37,9699328,vfv,ve6,vdy]) (vb 28849506920309269720 vke rfl) rfl) (bc (vi vgNa 647653760 109578240 (b:=[2432,9961472,34087040,545392640,vdm]) (vb 0x1e422329b2e03523914d851764c748 via rfl) rfl) (bc (vi vgNa 664694784 126357504 (b:=[vdz,vez,34086912,ve8,vgNd]) (vb 15322936989 vkb rfl) rfl) (bc (vi vgNa 51130560 50860032 (b:=[192,786432,17043520,34087040,50331648]) (vb 0x5308d18e1cf09419561a61b vgU272 rfl) rfl) (bc (vi vgNa 1863687 528389 (b:=[7,266241,532482,1835008]) (vb 0x1405309832035f3a445504e00d vjg rfl) rfl) (bc (vi vgNa 620910912 83892224 (b:=[2368,16781376,537004032,vdy]) (vb 0x18e2122cd2e03a421f49e4d95db vjg rfl) rfl) (bc (vi vgNa ven 92278784 (b:=[9699328,vez,ve8,vdy]) (vb 0x32035e3a445f48e4d95125cd698 vjg rfl) rfl) (bc (vi vgNa 137313 6177 (b:=[33,2112,4161,133152]) (vb 29995967563175117907 vkf rfl) rfl) (bc (vi vgNa 798912 528384 (b:=[192,266304,532608,786432]) (vb 0x18818e2d430c192193 vgU279 rfl) rfl) (bc (vi vgNa 8785953 8392737 (b:=[33,266241,8519712,8650752]) (vb 29999063789308556737 vkf rfl) rfl) (bc (vi vgNa 8788032 8394752 (b:=[2112,266304,8521728,8650752]) (vb 13855097768492004813 vgU282 rfl) rfl) (bc (vi vgNa 9961510 8912932 (b:=[38,524290,8388640,9961472]) (vb 845805129389529 vkf rfl) rfl) (bc (vi vgNa 647653798 109578276 vla rfl) (bc (vi vgNa 664694823 126357541 vgU288 rfl) vc))))))))))))))))))))))))) vgSolved289
lemma vgU290 : V 783813550 243796004 [46,vfz,vgd,34078850,136315400,ve7] 8 := va (Q:=243796004) (M:=783813550) (A:=[46,vfz,vgd,34078850,136315400,ve7]) (K:=8) (target:=243796004) (ngoal:=540017546) (m60:=vgs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU294 : V 13372659 8916017 [51,3264,262209,524418,4195344,8390688] 7 := va (Q:=8916017) (M:=13372659) (A:=[51,3264,262209,524418,4195344,8390688]) (K:=7) (target:=8916017) (ngoal:=4456642) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU297 : V 698781737 159387681 [41,167936,687865856,vfv,ve6] 7 := va (Q:=159387681) (M:=698781737) (A:=[41,167936,687865856,vfv,ve6]) (K:=7) (target:=159387681) (ngoal:=539394056) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlb : V vge vgf [54,3456,14155776,vc4,vc6,vd0] 9 := va (Q:=vgf) (M:=vge) (A:=[54,3456,14155776,vc4,vc6,vd0]) (K:=9) (target:=vgf) (ngoal:=55839818114) (m60:=vgs) (guard:=133152) (binit:=141473) (lanes:=[(40812153254,8),(23622321558,7),(40802191782,7)]) (by decide +kernel) (bc (vb 0x2005e09c0d51591d22102cd4a44c65615c1 vgU297 rfl) (bc (vb 0x50861ce21228d7a3824 vgo rfl) (bc (vb 0x30061ce2122cd7a17a4 vgo rfl) vc))) (by decide +kernel)
def vhh : vy := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x1800000060600000019658001658b00000b2c1c01c01c7061860061804920000038e00038e0c30000c30c30000c3070070071c38038038e4d30004d3009800009805800005800038000e01600059626980026000580016580260009a6596000580000060001870070001c38038038e5805800162c02c000b130000134c38038000e5960005800e00e00e3800070001cbae000b800000c00032600002699600001658b00000b2c1c01c01c70c00000c3030000030c028a000000001c01c70e00e00e380492000009800009a65800005960e00000038600000018180000006,0x60000000018058000000800000820000000007000000001800120000000000000e000000003000000003000070000000000000e00000001300080000080100000100000800020040001040098000000000000058000000026016000000000020000800000001c00000000e000000016080080002010000010400000000e016000000000000003800000001c0ae000080000000003000000009840000041000000002c00000000708000008201000001040208000000000000070000e000000410000000000000260000000160200000008400000010080000002,0x100000004020000000845800041080000082c0001c01c7000060000004100000008200008204100004108200008201001001040800800820000004d3008000008004000004000020000801000041000980026000000016580000009a6016000580000060000000070000000038000010010000420020000b100000104c080080002104000100020020020800010000422e00020000004000102000002090000010582000002080400400410c0000000030000000002800000000004004102002002080480000008000008204000004100800000020600000000180000000,0x458000458a00000a2804004004102082002080000000002080002080c00000000c0000000040040041020020020801300000000980000000580000000003800000160000000208000200010000410002000082104000100000000000000070001c00038038e4004000102c00000001300000000200200008410000400080080082000040001082000080000000000020000020816000000008000008201001c01040c0000003030000000c0000000000001c010408008008200000000008800008a25000005140e00000000000000000000000000,0x1040001040b0000000010010010406000000000000000003800000000c30000000c3000000070000000038000000004100004100000000000000000000000000000160000162080002000040001040020000820410000400000000000010010000408008008258000000000000000000000000003800000005800000000e00000000000000000b800000000000000002600000000000000000b000000001c000000000000000000000000000000000000000000000e000000000000000009800000005800000000000000000000000000000000000,0x16000000000000000001c01c0000061800000000000000038e000000000000000000000000070070070038000038e41000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040001020020020800000000000000000000000000003803800000000000000e00e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000380000000000000000000000000000000000000000000000000000000,0x1800000000c00000000e0000000060000000030000000018000000006000000006000000002800000001400000000c0000000060000000038000000010000000008000000004000000003000000001c00000000c000000006000000003800000000c00000000c0000000060000000028000000010000000008000000006000000003000000001800000000800000000700000000180000000140000000080000000050000000030000000010000000008000000003000000002000000001c0000000060000000070000000038000000010000000006000000003)
def vgKey303 : Nat → List W → Nat := vaf (v6 36) vhh
def vgTree303 : va7 := vae 37 48 6 vhh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK303 : va4 viy viz vgTree303 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU303 : V viy viz [46,vfz,vgd,49392123904,2181562498,8726249992,34904999968] 11 := vj (Q:=viz) (M:=viy) (A:=[46,vfz,vgd,49392123904,2181562498,8726249992,34904999968]) (K:=11) (target:=viz) (ngoal:=39194723210) (m60:=0xfffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2306993694882) (lanes:=[(783813550,9),(41439725990,9),(47982840620,9),(49404185518,9),(15270936590,8),(15036055566,7),(50175937408,10)]) (v9 vgKey303 vgTreeOK303) (by decide +kernel) (bc (vq rfl vgU290) (bc (vb 0x1a0530981541df2242e030c34946105e15b vcs rfl) (bc (vb 0x1c05e0980d315422425f2e032234946115b vcs rfl) (bc (vb 0x5308d0c71591d520f2492db3564611ce5da5e02e2764 vk6 rfl) (bc (vb 0x30140c812015a1962a22dc4955a15db vgU294 rfl) (bc (vb 36935160613643576481 vk8 rfl) (bc (vb 0x5e09b11c15a1e42212632a22e04d8557 vlb rfl) vc))))))) (by decide +kernel)
lemma vgU310 : V 37590141155 2156398625 [35,2240,9175040,1074004033,vc4] 8 := va (Q:=2156398625) (M:=37590141155) (A:=[35,2240,9175040,1074004033,vc4]) (K:=8) (target:=2156398625) (ngoal:=35433742530) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU313 : V 255 202 [7,56,73,36] 5 := va (Q:=202) (M:=255) (A:=[7,56,73,36]) (K:=5) (target:=202) (ngoal:=53) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU315 : V 10223655 8912933 [39,262145,524290,1048580] 5 := va (Q:=8912933) (M:=10223655) (A:=[39,262145,524290,1048580]) (K:=5) (target:=8912933) (ngoal:=1310722) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vib : V 2047 1866 [7,56,448,585,292] 8 := va (Q:=1866) (M:=2047) (A:=[7,56,448,585,292]) (K:=8) (target:=1866) (ngoal:=181) (m60:=ve0) (guard:=2080) (binit:=2210) (lanes:=[(1599,6),(1755,6)]) (by decide +kernel) (bc (vb 0x1a01e122224728826c2b1 vgU313 rfl) (bc (vb 0x20140840811131561831d52222462981211a01c526c2b1 vgU315 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU325 : V 664535079 126353445 [39,vgNd,17039361,vey,68157444] 8 := va (Q:=126353445) (M:=664535079) (A:=[39,vgNd,17039361,vey,68157444]) (K:=8) (target:=126353445) (ngoal:=538181634) (m60:=vdl) (guard:=32) (binit:=32) (lanes:=[(596377635,8)]) (by decide +kernel) (bc (vq rfl vbw) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU329 : V 869010675 327683121 [51,3264,855638016,vex,272630800,ve7] 10 := va (Q:=327683121) (M:=869010675) (A:=[51,3264,855638016,vex,272630800,ve7]) (K:=10) (target:=327683121) (ngoal:=541327554) (m60:=vd9) (guard:=vgNf) (binit:=35995916450) (lanes:=[(4981971,8),(596377635,8),(13372659,9),(851971250,9),(596379875,9),(869010624,9)]) (by decide +kernel) (bc (vb 0x1b05e11918f1d228d4954d8497 vb1 rfl) (bc (vb 1719565395160 vbw rfl) (bc (vb 0xd05308c11914118f1d529b15444215859e vmb rfl) (bc (vb 0x1d05308c1191411d529b0574d805e4c6654 vgU325 rfl) (bc (vb 0x1d05e11915a1a31e42e04974d8 vkv rfl) (bc (vb 0x4810c14b1a305715d4a44d805e4c6620654 vkv rfl) vc)))))) (by decide +kernel)
lemma vgU332 : V 57982062006 2147486772 [3456,vgz,4294967556,17179870224,34359740448] 7 := va (Q:=2147486772) (M:=57982062006) (A:=[3456,vgz,4294967556,17179870224,34359740448]) (K:=7) (target:=2147486772) (ngoal:=55834575234) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU335 : V 27262977625 9009366033 [25,1600,419430400,1090519105,8724152840] 7 := va (Q:=9009366033) (M:=27262977625) (A:=[25,1600,419430400,1090519105,8724152840]) (K:=7) (target:=9009366033) (ngoal:=18253611592) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU339 : V vge vgf [3456,14155776,vgz,4296016132,vc6,vd0] 10 := va (Q:=vgf) (M:=vge) (A:=[3456,14155776,vgz,4296016132,vc6,vd0]) (K:=10) (target:=vgf) (ngoal:=55839818114) (m60:=vgs) (guard:=vgNf) (binit:=38177220770) (lanes:=[(57982062006,8),(40812150822,8),(53700198450,8),(14159286,8),(5768598,7),(23622321558,7)]) (by decide +kernel) (bc (vq rfl vgU332) (bc (vb 0x640a21601c22612c64d8516 vgU2 rfl) (bc (vb 0x641221601c22632c64d8557 vgU2 rfl) (bc (vb 0x306300b0d715d1891df2552d94e25dc vgU335 rfl) (bc (vb 0xb0640980d71061df2134e2516 vi1 rfl) (bc (vb 0xb0640980e31061df2135617e2 vi1 rfl) vc)))))) (by decide +kernel)
lemma vgU340 : V 32767 1445 [7,56,448,3584,4681,10532] 8 := va (Q:=1445) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=1445) (ngoal:=31322) (m60:=vjs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU343 : V 65535 2765 vgA4 8 := va (Q:=2765) (M:=65535) (A:=vgA4) (K:=8) (target:=2765) (ngoal:=62770) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU345 : V 65535 685 vgA4 8 := va (Q:=685) (M:=65535) (A:=vgA4) (K:=8) (target:=685) (ngoal:=64850) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU347 : V vgN7 10957 vgA5 10 := va (Q:=10957) (M:=vgN7) (A:=vgA5) (K:=10) (target:=10957) (ngoal:=1037618) (m60:=0xffffffffffffffffffffffff) (guard:=vc5) (binit:=8788065) (lanes:=[(900027,9),(978670,9),(987135,9),(1048335,9)]) (by decide +kernel) (bc (vb 0x940c31041451a01c62072482972c930a34b3a33cc40d46f48e40f4a45d37ab3f04315d0791 vgU340 rfl) (bc (vb 0x220410c211c1441861c52132472892c831f34a38c3cb42b44e3cd4cf5a45e37187573ef7f0460731750752 vk2 rfl) (bc (vb 0x31f3603a33e440d44e48f4d042b46f4b04f1 vgU343 rfl) (bc (vb 0x1171581a31e42052462872c830934a38b3cc40d44e48f4d04134547ab7ef4304717917d2 vgU345 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU362 : V vit vhz [43,176128,vev,vf5,vhy,vhs] 10 := va (Q:=vhz) (M:=vit) (A:=[43,176128,vev,vf5,vhy,vhs]) (K:=10) (target:=vhz) (ngoal:=35436011530) (m60:=vgNc) (guard:=vgNf) (binit:=36012959841) (lanes:=[(37590282275,9),(44034330665,9),(46171074603,8),(44034330624,8),(45108166698,8),(45108338730,9)]) (by decide +kernel) (bc (vq rfl vcs) (bc (vq rfl vlu) (bc (vq rfl vkz) (bc (vb 113466725985748962 vgU0 rfl) (bc (vb 1208787276 vgU2 rfl) (bc (vb 1208787276 vgU3 rfl) vc)))))) (by decide +kernel)
lemma vgU364 : V 62174760960 9017757696 [vcq,956301312,vhv,8726282240,17452564480,34905128960] 8 := va (Q:=9017757696) (M:=62174760960) (A:=[vcq,956301312,vhv,8726282240,17452564480,34905128960]) (K:=8) (target:=9017757696) (ngoal:=53157003264) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlc : V 55616679936 2466254848 [855638016,54760833024,2181046272,17448370176,34896740352] 7 := va (Q:=2466254848) (M:=55616679936) (A:=[855638016,54760833024,2181046272,17448370176,34896740352]) (K:=7) (target:=2466254848) (ngoal:=53150425088) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU366 : V 460173312 453513216 [7077888,452984832,34086912,136347648,272695296] 6 := va (Q:=453513216) (M:=460173312) (A:=[7077888,452984832,34086912,136347648,272695296]) (K:=6) (target:=453513216) (ngoal:=6660096) (m60:=vea) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU372 : V 15708160 8916992 [15466496,532480,2129920,4259840,8519680] 6 := va (Q:=8916992) (M:=15708160) (A:=[15466496,532480,2129920,4259840,8519680]) (K:=6) (target:=8916992) (ngoal:=6791168) (m60:=2097151) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhi : vy := (0x20000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x1cf20720008c08e300032c80c800092402400048001200064001900046047180029029a40019e6066000a40029000120004800230238c000580596000ac0aeb000638e388001b01b6c0000638e2000e79039000124924800008e38c000186006000240249000000061800030000c0014d2052000a40029000000430800230238c000492012000240009000,0x410010000000041000104004000002400000008000200040001000000001180000000a40000660000000000290000000048000002300000100104000080082000000620000020020800000188000003900000000012000000023000000060000000002400000000410000200008000052000000200008000000410000000030c000012000000200008000,0x1cc00400000008c0000320000000010400400048000000060001800000046000000029000001040040002000080001000040000200208000400590000200ac80000188000000801b20000041040000208008000004800000000820800010400400020020800000006000003000000004100100008000200000004200000002300000410010000240000000,0x1cf204000008008200032c800000090000000000000000064000000004004100008008200019c00400008000200000000000002302080000580000000ac08200006304100001a01b68000061860000e6002000010410400000820800001800000002400000000000000000000000001040040000a400000000000000000200208000480000000000000000,0x1cf20600008c082000032c808000000000000000000000000000000040041000020020800019e00600000000000000000000002302388000580594000ac0aea0006386180001b00000000062000000e70030000120000000008c00000000000000000000000000000000000000000014800000000000000000000000002302080000000000000000000000,0,0xa0000000050000000028000000010000000006000000005000000003000000001800000000c000000004000000001800000001400000000a000000005000000003000000001800000000c0000000060000000028000000018000000008000000004000000001800000000c00000000a0000000040000000018000000018000000008000000003)
def vgKey374 : Nat → List W → Nat := vaf (v6 36) vhi
def vgTree374 : va7 := vae 37 30 5 vhi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK374 : va4 64356331520 11199320064 vgTree374 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU374 : V 64356331520 11199320064 [15466496,989855744,63350767616,2181570560,8726282240,17452564480,34905128960] 11 := vj (Q:=11199320064) (M:=64356331520) (A:=[15466496,989855744,63350767616,2181570560,8726282240,17452564480,34905128960]) (K:=11) (target:=11199320064) (ngoal:=53157011456) (m60:=0x7ffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=10289474131609826) (lanes:=[(62174760960,9),(55616679936,8),(460173312,7),(732868608,9),(869216256,9),(11814088704,8),(37590282240,8),(62159818752,8),(63351009280,7)]) (v9 vgKey374 vgTreeOK374) (by decide +kernel) (bc (vq rfl vgU364) (bc (vq rfl vlc) (bc (vq rfl vgU366) (bc (vb 0x31835e3e44d955f6e0 vlx rfl) (bc (vb 0x31835e4244d959f720 vlx rfl) (bc (vb 0x3183533963d544e4cd6206a275f vb1 rfl) (bc (vb 0x3183533a445535e4d945f31b320 vb1 rfl) (bc (vb 14233749474 vlc rfl) (bc (vb 0x3d241049f4e05635a45e2 vgU372 rfl) vc))))))))) (by decide +kernel)
lemma vkh : V 65535 2588 [15,240,3840,4642,9284,18568] 8 := va (Q:=2588) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=8) (target:=2588) (ngoal:=62947) (m60:=vir) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU383 : V 27269633600 9009370112 [1600,102400,419430400,vgv,1090785344,8726282752] 7 := va (Q:=9009370112) (M:=27269633600) (A:=[1600,102400,419430400,vgv,1090785344,8726282752]) (K:=7) (target:=9009370112) (ngoal:=18260263488) (m60:=vjs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU385 : V vgN7 31260 [15,240,3840,61440,74274,148548,297096] 10 := va (Q:=31260) (M:=vgN7) (A:=[15,240,3840,61440,74274,148548,297096]) (K:=10) (target:=31260) (ngoal:=1017315) (m60:=0xffffffffffffffffffffffff) (guard:=vgNf) (binit:=37069658209) (lanes:=[(900027,9),(974301,9),(987135,9),(1044735,9),(1048560,9),(751479,8)]) (by decide +kernel) (bc (vb 0x2305709a0cb1221561911ca2241d80de32035439d3c819546f4893611ac14e0433c4605046319071007442 vjf rfl) (bc (vb 0x2405e0980cc12214e1961ca2231dd2970cb32015a3943c842c4554893a146f1910c36053cf050319071007442 vjf rfl) (bc (vb 0x31935a39d3de40d44e48f4d042c46f4b04f1 vkh rfl) (bc (vb 0x210a14918b1cc1531141971d83063453873c840d44e40f45042346465c7307717af86b86c85d7a2 vka rfl) (bc (vb 0x1705e0940d810a14b1891cc1821031411c43063473853c840e44d48f4904634a465c73043179186b46f49286c85d4a249f vka rfl) (bc (vb 0x1105008d0cc10b14a1d222316211f0d809d35c39905e0161d31f04d702c4c338564635a4cf0484f135422f202 vgU383 rfl) vc)))))) (by decide +kernel)
lemma vgU399 : V 57996438912 vi0 [221184,14155776,vgz,vgNb,vhu,ve2] 8 := va (Q:=vi0) (M:=57996438912) (A:=[221184,14155776,vgz,vgNb,vhu,ve2]) (K:=8) (target:=vi0) (ngoal:=55840039296) (m60:=vir) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU401 : V vgN7 27161 [65551,131312,265984,4369,8738,17476,34952] 10 := va (Q:=27161) (M:=vgN7) (A:=[65551,131312,265984,4369,8738,17476,34952]) (K:=10) (target:=27161) (ngoal:=1021414) (m60:=0x7ffffffffffffffffffffff) (guard:=vc5) (binit:=8788065) (lanes:=[(917263,9),(983024,9),(1039837,9),(1044206,9)]) (by decide +kernel) (bc (vb 0xb04808a0cc10d14e1900522170940160d81231603a21a44090674950a14a84130c67850c30f1911 vjf rfl) (bc (vb 0x8408610d08e1921d021f2602a42e21130943981d64251911230971cb0b138c2052432281c71e7 vmj rfl) (bc (vb 0xc05208810a17118608220b1222070033093603853c140f3cd48e4d055159f5ef5ac4975709169989d39e7 vkh rfl) (bc (vb 0x640a30e010d1521911ce2132582972d411f1cc38b3c81a114f2153c93e85621562460c31a5267047050242271 vgU399 rfl) vc)))) (by decide +kernel)
lemma vld : V 62292467712 10746331136 [237568,vgt,vgc,vis,vjn] 6 := va (Q:=10746331136) (M:=62292467712) (A:=[237568,vgt,vgc,vis,vjn]) (K:=6) (target:=10746331136) (ngoal:=51546136576) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU416 : V 40812308864 vgg [2432,155648,40802189312,vgNb,ve2] 6 := va (Q:=vgg) (M:=40812308864) (A:=[2432,155648,40802189312,vgNb,ve2]) (K:=6) (target:=vgg) (ngoal:=38655910272) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhj : vy := (0x2000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001,0x786c7db63db695b0cfb6c56c301249f6d80d866b6803619edb4786c7db61d1686814145a0a0538db1c5b41b005fc706c302d141b600a2d38db1c5b4140a0d80,0x8240492012480904092402410020812480006024800018092408240492010480804000a00050049001240300048200030001400600005009200490000a0180,0x200c0924049201208124804820024040180180092000600401410480924051682814005002010092004900900090400c0005000300002808030413410080900,0x606c1006080290300200c100300000a4d00482414002410a4b0200c10060802840140412000008030401400000b450482024101240082420c91050000000000,0x6824418020a01430c726c50c300001060000006168000010500606c30361014000000000000020c010500000010070000000000000000000000000000000000,0x79b63cb68000083000000000000000000000000000000000000418000000000000000000000000000000041c00000000000000000000000000000000000,0xa0005000280014000c000500018001400080004000200014000800060002800100008000300018000c000600070002000100008000400018000c00060003)
def vgKey418 : Nat → List W → Nat := vaf (v6 16) vhj
def vgTree418 : va7 := vae 17 30 5 vhj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK418 : va4 65535 1862 vgTree418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU418 : V 65535 1862 [4103,8248,16832,585,1170,2340] 9 := vj (Q:=1862) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=9) (target:=1862) (ngoal:=63673) (m60:=vd9) (guard:=vc5) (binit:=9054369) (lanes:=[(57287,8),(48703,7),(61432,7),(63195,7)]) (v9 vgKey418 vgTreeOK418) (by decide +kernel) (bc (vb 0x805a0940e510f16818c01e21824b25d19730e3271123d13f110108750209508a6831060cd vj9 rfl) (bc (vb 0x240600a20d210e15019b1d521a2582942d63231113a81571270c12872de1712490430463250c2104385 vld rfl) (bc (vb 0x20030060ce1120101a01e42222542982d63250d13a30170e71012475082de13128964a68b3a8385 vld rfl) (bc (vb 0x804c0860ce1120a71a002421b25429805e3090cf0e13d51012473c22a564a30b3c30e81313c43c5 vgU416 rfl) vc)))) (by decide +kernel)
lemma vgU420 : V 255 116 [67,12,21,42] 6 := va (Q:=116) (M:=255) (A:=[67,12,21,42]) (K:=6) (target:=116) (ngoal:=139) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU422 : V 255 118 [67,12,21,42] 5 := va (Q:=118) (M:=255) (A:=[67,12,21,42]) (K:=5) (target:=118) (ngoal:=137) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vle : V 2047 972 [519,56,73,146,292] 8 := va (Q:=972) (M:=2047) (A:=[519,56,73,146,292]) (K:=8) (target:=972) (ngoal:=1075) (m60:=ve0) (guard:=2080) (binit:=2209) (lanes:=[(1755,7),(1901,6)]) (by decide +kernel) (bc (vb 0x9a0c31041571851c621d2472884d629c2652b1 vgU420 rfl) (bc (vb 0x570820c31161441851dc2062472884da25421d2652b1 vgU422 rfl) vc)) (by decide +kernel)
lemma vlf : V 956305017 419433521 [57,3648,16777281,134218248,vep] 7 := va (Q:=419433521) (M:=956305017) (A:=[57,3648,16777281,134218248,vep]) (K:=7) (target:=419433521) (ngoal:=536871496) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlg : V 4095 3822 [519,1080,73,146,292] 7 := va (Q:=3822) (M:=4095) (A:=[519,1080,73,146,292]) (K:=7) (target:=3822) (ngoal:=273) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU437 : V 4095 3962 [259,524,1072,85,170] 6 := va (Q:=3962) (M:=4095) (A:=[259,524,1072,85,170]) (K:=6) (target:=3962) (ngoal:=133) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU439 : V 65535 63334 [4103,8248,16832,585,1170,2340] 9 := va (Q:=63334) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=9) (target:=63334) (ngoal:=2201) (m60:=vir) (guard:=vc5) (binit:=9050209) (lanes:=[(48703,8),(57287,8),(61432,8),(64365,7)]) (by decide +kernel) (bc (vb 0x404108604a10708c1141d521805c29909e30534b3a83dd3091c232535b6483663f1 vlf rfl) (bc (vb 0xdb11e1711841c52062472882c930a36638b3cc4da5145d55e532839838d vlg rfl) (bc (vb 0x20030180c710a14c0c11c420611929c21e32534b3853dd4c84e839a3896a635b3f1394 vlf rfl) (bc (vb 0x5e0820c31251441851d520624729b2c830934a38b3cc4da3f15d45e63a831834d vgU437 rfl) vc)))) (by decide +kernel)
lemma vki : V 61218459648 8598327296 [233472,vcq,vfx,vis,vjn] 6 := va (Q:=8598327296) (M:=61218459648) (A:=[233472,vcq,vfx,vis,vjn]) (K:=6) (target:=8598327296) (ngoal:=52620132352) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlh : V 61218459705 8598327345 [57,233472,vcq,vf5,vhs,34368258080] 9 := va (Q:=8598327345) (M:=61218459705) (A:=[57,233472,vcq,vf5,vhs,34368258080]) (K:=9) (target:=8598327345) (ngoal:=52620132360) (m60:=vd9) (guard:=vew) (binit:=579475554) (lanes:=[(61218459648,7),(26850201625,8),(60144451640,8),(26843648025,7),(60144222264,7)]) (by decide +kernel) (bc (vq rfl vki) (bc (vb 0xc0c710b3183d34174563e445f423322 vl0 rfl) (bc (vb 0xc710b14c3223df423464496 vl0 rfl) (bc (vb 78472467048770185380 vgo rfl) (bc (vb 0x50440063183564577a37e27a4 vgo rfl) vc))))) (by decide +kernel)
lemma vgU458 : V 32767 1697 [4336,12032,273,546,1092,2184] 8 := va (Q:=1697) (M:=32767) (A:=[4336,12032,273,546,1092,2184]) (K:=8) (target:=1697) (ngoal:=31070) (m60:=vkr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU461 : V 65535 3208 [4103,8640,19968,585,1170,2340] 7 := va (Q:=3208) (M:=65535) (A:=[4103,8640,19968,585,1170,2340]) (K:=7) (target:=3208) (ngoal:=62327) (m60:=vkq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU463 : V 24702186944 2148013056 [94208,6029312,24696061952,vc3,vgNb,vhu] 7 := va (Q:=2148013056) (M:=24702186944) (A:=[94208,6029312,24696061952,vc3,vgNb,vhu]) (K:=7) (target:=2148013056) (ngoal:=22554173888) (m60:=vkq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU465 : V 4095 396 [7,56,448,658,1316] 6 := va (Q:=396) (M:=4095) (A:=[7,56,448,658,1316]) (K:=6) (target:=396) (ngoal:=3699) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhk : vy := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x5dd99ddc06177603030004cc840264013200009902828000ccc0a0a00999904cc80242640666003030001980026640132000099,0x8880444000222010100000480004400220000090202000000c0202000009004800000240060002020001100000240110000009,0x11580ccc00111003000000888002640120000011028000008880a00000900044400202200444003000001800022200120000088,0x444011100204560000000480040024000000000000000000c000000008888048000240000600000000000000024000000000000,0x580081c004160000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000,0x11c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x300001c0000c00003000020000100000600003000018000100000600005000020000100000800003000018000100000600003)
def vgKey469 : Nat → List W → Nat := vaf (v6 20) vhk
def vgTree469 : va7 := vae 21 20 5 vhk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK469 : va4 vgN7 27160 vgTree469 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU469 : V vgN7 27160 [65551,134912,323584,4369,8738,17476,34952] 10 := vj (Q:=27160) (M:=vgN7) (A:=[65551,134912,323584,4369,8738,17476,34952]) (K:=10) (target:=27160) (ngoal:=1021415) (m60:=0xfffffffffffffffffffff) (guard:=2233928386592) (binit:=2443358906465) (lanes:=[(983024,9),(1031099,9),(1013623,8),(1039837,8),(723899,7),(897211,7),(905437,7)]) (v9 vgKey469 vgTreeOK469) (by decide +kernel) (bc (vb 0x160580a00e41011421831c42052462872c830934a38b3cc42644d48e4cf4624927937b13e83ea3df vgU458 rfl) (bc (vb 0x60940ca1b11c92963073433a23cb40d44f48e4904a05a47ac4af47059195f9d2a53 vkh rfl) (bc (vb 0xe21041451861d22072482892d830a34b38c3e440d40e48f4d05604a67a857142a4d34d1794796 vgU461 rfl) (bc (vb 0x170520930d410b16422324c11f26031135838d3ce39506108f0c90a656201000424606856a00a0960b1 vgU463 rfl) (bc (vb 0x50ac0c80041411901472062432962c931f3603a22e440a44b4aa4cc4705cd5ce5d24d39519d49d8 vgU465 rfl) (bc (vb 0x1605308a0d812215f18e1e420809428731028d3a02924172a80510a300b0661453860b120106a202 vki rfl) (bc (vb 0x160480930d812214e19f06420a21428731016038d3924173a809122300b0a600500f2310410aa089 vki rfl) vc))))))) (by decide +kernel)
lemma vgU476 : V 255 180 [12,112,21,42] 6 := va (Q:=180) (M:=255) (A:=[12,112,21,42]) (K:=6) (target:=180) (ngoal:=75) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU478 : V 255 156 [12,112,21,42] 5 := va (Q:=156) (M:=255) (A:=[12,112,21,42]) (K:=5) (target:=156) (ngoal:=99) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU480 : V 2047 1256 [56,960,73,146,292] 8 := va (Q:=1256) (M:=2047) (A:=[56,960,73,146,292]) (K:=8) (target:=1256) (ngoal:=791) (m60:=ve0) (guard:=2080) (binit:=2209) (lanes:=[(1755,7),(1901,6)]) (by decide +kernel) (bc (vb 0x920c31041581851c62242472882542562602a226a2b1 vgU476 rfl) (bc (vb 0x500820c31161441851e220624728821221421826022426a2b1 vgU478 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU498 : V 26843649625 8589939729 [1600,102400,vgv,1073745985,17179935760] 8 := va (Q:=8589939729) (M:=26843649625) (A:=[1600,102400,vgv,1073745985,17179935760]) (K:=8) (target:=8589939729) (ngoal:=18253709896) (m60:=vgN9) (guard:=2080) (binit:=2145) (lanes:=[(26843547225,7),(26843648025,7)]) (by decide +kernel) (bc (vb 0x180e410619325f28154a884 vi1 rfl) (bc (vb 0x60e411800d3df4135633c4 vi1 rfl) vc)) (by decide +kernel)
lemma vli : V 834931825 293604401 [49,3136,12845056,vex,ve7] 7 := va (Q:=293604401) (M:=834931825) (A:=[49,3136,12845056,vex,ve7]) (K:=7) (target:=293604401) (ngoal:=541327424) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU509 : V 65535 46325 [4152,8640,19968,585,1170,2340] 9 := va (Q:=46325) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=9) (target:=46325) (ngoal:=19210) (m60:=vd9) (guard:=vc5) (binit:=9050209) (lanes:=[(45567,8),(63195,8),(64950,8),(54811,7)]) (by decide +kernel) (bc (vb 0x70490880c110314210625f2a02e430a34b3aa3cc49449561a61b3253683f132934d vlg rfl) (bc (vb 0x1905e09a0c710c1600c11c620225329812430b3453973dd2444e93aa30325f3083f1328354 vli rfl) (bc (vb 0x2005e0990e41061011941cc20725f2981d330534b3973dd1c42283aa3433426483f134932934d vli rfl) (bc (vb 0x140530a80c21011711991da21e24e28d2e42862693923d83aa3c378a7cb3e0 vmc rfl) vc)))) (by decide +kernel)
lemma vic : V vgN7 3979 vgA1 7 := va (Q:=3979) (M:=vgN7) (A:=vgA1) (K:=7) (target:=3979) (ngoal:=1044596) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlj : V vgN7 1931 vgA1 7 := va (Q:=1931) (M:=vgN7) (A:=vgA1) (K:=7) (target:=1931) (ngoal:=1046644) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU517 : V vgN7 463 vgA1 7 := va (Q:=463) (M:=vgN7) (A:=vgA1) (K:=7) (target:=463) (ngoal:=1048112) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU519 : V vgN7 1999 vgA1 7 := va (Q:=1999) (M:=vgN7) (A:=vgA1) (K:=7) (target:=1999) (ngoal:=1046576) (m60:=0x7ffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkj : V vgN7 1637 vgA2 7 := va (Q:=1637) (M:=vgN7) (A:=vgA2) (K:=7) (target:=1637) (ngoal:=1046938) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlk : V vgN7 3685 vgA2 7 := va (Q:=3685) (M:=vgN7) (A:=vgA2) (K:=7) (target:=3685) (ngoal:=1044890) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf1 : V 65535 421 vgA0 6 := va (Q:=421) (M:=65535) (A:=vgA0) (K:=6) (target:=421) (ngoal:=65114) (m60:=vir) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma ver : V 65535 249 vgA0 6 := va (Q:=249) (M:=65535) (A:=vgA0) (K:=6) (target:=249) (ngoal:=65286) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjh : V 65535 229 vgA0 6 := va (Q:=229) (M:=65535) (A:=vgA0) (K:=6) (target:=229) (ngoal:=65306) (m60:=vir) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vll : V 65535 247 vgA0 6 := va (Q:=247) (M:=65535) (A:=vgA0) (K:=6) (target:=247) (ngoal:=65288) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlm : V 32767 251 vgA3 5 := va (Q:=251) (M:=32767) (A:=vgA3) (K:=5) (target:=251) (ngoal:=32516) (m60:=vio) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkk : V 32767 248 vgA3 5 := va (Q:=248) (M:=32767) (A:=vgA3) (K:=5) (target:=248) (ngoal:=32519) (m60:=vkr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU543 : V 32767 207 vgA3 5 := va (Q:=207) (M:=32767) (A:=vgA3) (K:=5) (target:=207) (ngoal:=32560) (m60:=vjs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU547 : V 32767 124 vgA3 5 := va (Q:=124) (M:=32767) (A:=vgA3) (K:=5) (target:=124) (ngoal:=32643) (m60:=vkr) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkl : V 32767 125 vgA3 5 := va (Q:=125) (M:=32767) (A:=vgA3) (K:=5) (target:=125) (ngoal:=32642) (m60:=vjs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU552 : V 65535 487 vgA0 5 := va (Q:=487) (M:=65535) (A:=vgA0) (K:=5) (target:=487) (ngoal:=65048) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU554 : V 65535 246 vgA0 5 := va (Q:=246) (M:=65535) (A:=vgA0) (K:=5) (target:=246) (ngoal:=65289) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkm : V vgN7 1997 vgA1 8 := va (Q:=1997) (M:=vgN7) (A:=vgA1) (K:=8) (target:=1997) (ngoal:=1046578) (m60:=0xffffffffffffffffffffffff) (guard:=vc5) (binit:=9050209) (lanes:=[(784247,7),(916411,7),(982493,7),(1040143,6)]) (by decide +kernel) (bc (vb 0x80490870dd10214314116a2462842de30c34a38b3ce40f44d4b04d05605a86236596d641746245492c96e426a2f465ab146ba12 ver rfl) (bc (vb 0xa50c31041451a61c620724829d2c930a34b38c3cd40e46f48f4d061e6d94294eb4ae4304f1491 vjh rfl) (bc (vb 0x590820c31041651851c620725c2882c930a34b38c3cd42e44e48f4d049e4e672949d46b4ef4b04714d2 vll rfl) (bc (vb 0x11d1691ab1ee2052462872c830936638a3cb40c44d48e4cf62545946f4b04f1 vkl rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vln : V 24999687 28931 [65543,263936,552960,1052929,2105858,4211716] 6 := vb 0x70480890dc1201630280690812422832d13043453863db46648a4cb50d54e58f5ed61065966e51672251471771a92a99352752ca955ef731 ver rfl
set_option maxRecDepth 10000 in
lemma vlo : V 28773307 395 [65547,131248,264960,1048849,2097698,8390792] 6 := vb 0x90460930c31070441251c12452b12c231935b39c3dd40f44d2ce4e950c54b5ae5ca45052c4705e89529989ad4eb4d54e74d6ba6 vf1 rfl
set_option maxRecDepth 10000 in
lemma vgU573 : V 33554431 61835 vgA6 9 := va (Q:=61835) (M:=33554431) (A:=vgA6) (K:=9) (target:=61835) (ngoal:=33492596) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9722056338446433) (lanes:=[(31448541,8),(33288447,8),(33423119,8),(24999687,7),(28773307,7),(29277104,7),(31183069,7),(31317261,7),(32235758,7)]) (by decide +kernel) (bc (vb 0x590820c310416b1851c62072672882c930a35b38b3cc40d44e48f4d051156d5925d35a66e57296dd5ae52f6f15d5 vlk rfl) (bc (vb 0x2252692ab2ed30934a38b3cc40d44e4a74cf5105515925d36146a66db71c55d56e5ef5b1615616617 vic rfl) (bc (vb 0x404112916d1ab1e52082452872c630c34938b3ca40d46748e4cf5135505925d16146a66db71c51d52e5af5716155d6617618 vic rfl) (bc (vq rfl vln) (bc (vq rfl vlo) (bc (vb 0x260680930d41071441251c12082452b12c230934639c3c342f44d3ce3cf50c54b5ae5ca6106ac6117305db99852da2ba15a16729 vf1 rfl) (bc (vb 0x80570890c71021630c30ec26f2b12d130535b3863c444a4a74cb50e56d30f5cd61065952e6d67227dc7145da92a9529e6a955eb5e8 ver rfl) (bc (vb 0x70570890c81201630280e908126f2832c230435b3863c540c46648a4cb50d56d40f5ce6106595ee6d672265471c41a92a99342752ca957115f1718 ver rfl) (bc (vb 0x140480890c71201420c31410ec26f2b12d13193453863c444a4a738b52b54e58f5cd5d065b66e6d672271789a92a9529e65ed5e35e8 ver rfl) vc))))))))) (by decide +kernel)
lemma vgU575 : V vgN7 1639 vgA2 7 := va (Q:=1639) (M:=vgN7) (A:=vgA2) (K:=7) (target:=1639) (ngoal:=1046936) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU583 : V vgN7 1816 vgA1 6 := va (Q:=1816) (M:=vgN7) (A:=vgA1) (K:=6) (target:=1816) (ngoal:=1046759) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU585 : V 33554431 29067 vgA6 9 := va (Q:=29067) (M:=33554431) (A:=vgA6) (K:=9) (target:=29067) (ngoal:=33525364) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=622211605660833889) (lanes:=[(29342651,8),(31448541,8),(33288447,8),(24999687,7),(28773307,7),(29211403,7),(31183069,7),(31317261,7),(32235758,7),(33488880,7)]) (by decide +kernel) (bc (vb 0xa50c31041451991c62072482a92c930a34b39c3cc40d44e48f4d05115525ae5d36a65ed75b52b7677705715d6758 vgU575 rfl) (bc (vb 0x5e0820c310416e1851c62072672882c930a35b38b3cc40d44e48f4d051156d5925d36145a66d992b5a95305b19155d7918 vkj rfl) (bc (vb 0x2252692ab2ee30934a38b3cc40d44e4a74cf5105515925d36146a66db75c56d5f05b1615617 vlj rfl) (bc (vq rfl vln) (bc (vq rfl vlo) (bc (vb 0x404509a0060600231a81ea2012422b12c33073483973c940b46648a4cc50d54e3ad5cf6106ae76949985b49e91146299352752c565a955ef5f0 ver rfl) (bc (vb 0x690820c310415e1851c622b2702b12d230735b3883c940a2cb4a74cc50d56d58e5cf6105ae6e55e66d15dc514615 vjh rfl) (bc (vb 0x90680870c81311580a50eb0062702842c530335b3813c240c46748b4ca50f56d58d50e61052c6d476659175275362975576e757 vf1 rfl) (bc (vb 0x290410820c311e1441851c622b2702b12d231b3473883c940a2cb4a74cc52d54d58e5cf61056e6e55a66d159c5d4615616617618 vjh rfl) (bc (vb 0x2b05b09e0e91011421831c42052462872c830934a38b3cc42544d48e4cf5105515925d36145e76e661c56d62e5f0531595617 vgU583 rfl) vc)))))))))) (by decide +kernel)
def vhl : vy := (0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x6e35a0005c2940017cb5ac0039ad6806f35ad019dce41936a0d836654190648a82208995064191f8f78002d40b02c6e35a0009502409178b5800271290006eb5a0699dce419313800303258003006b1806189c0018166002d628c0052805c812909a481200d26000c4a640048898011889300129,0x4340000082800000805800000210800201a00001000190020003600400064008000880100019010f00000040002c043400000100009010b000002120000008000680100019002000300040003000108020010001800200016004000280008021008480000020000c00400048008000880100009,0x80420001008400010b0000001084000434000004064000200080204001004080020081000401020108000400100408042000100040102010800040210000434000008c800010080010021800000021004008c0000024002c2008005000040108012081200106000002240000090011081200121,0x2211a00044214000201084000884680080421001008401040010042000802082022080840640804021000080020082010800084024080402100021109000080420081008401211800201008001000800060804000804000084080001080080009080401000402000408040008800010808000108,0x402100000000000044212c00100d00021108d0080420081080d81041019040000000010004010080420002100b0204221a00000000001088580000000000201080208446408000000002010002004300001008001010000210200004200100120000000000804000840200040000000000000000,0x10084200021a00004021080108cc0102000802000000000000000000000000108878000000000000000000000000000000000000000004221a0410084010000000000000000000000000000000000000000000000000448000000000000000000000000000000000000000000,0x2000000030000000c000000180000003000000060000000a000000100000001800000040000000a00000010000000200000003000000080000000c000000300000006000000060000000c000000180000003000000080000000c000000200000003000000060000000c000000180000003)
def vfm : Nat → List W → Nat := vaf (v6 30) vhl
def ved : va7 := vae 31 30 5 vhl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK587 : va4 ve0 493339 ved = true := by decide +kernel
abbrev vgP587 : List (Nat × Nat) := [(800555503,8),(802667535,8),(935035639,8),(997224315,8),(1002275707,8),(1004399643,8),(1005449056,8),(1038021661,8),(1039071136,8),(728771947,7),(736472416,7),(766935469,7),(862998131,7),(901415605,7),(968655673,7),(970777625,7),(798457871,6),(799506912,6),(801618944,6),(993002363,6),(995126299,6),(1000177691,6),(1001227104,6),(1033797661,6),(1050607646,6),(733315435,6),(867795571,6),(972875577,9),(1035895741,9),(1052705758,9),(804765167,10),(939253495,10)]
abbrev vj7 := vdw ve0 493339 11 [1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656] vgP587
abbrev vha := vel ve0 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 11 vj7
abbrev vhn := vb5 (vda ved vfm) ve0 493339 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck587_0 : ((vha.drop 0).take 8).all vhn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck587_1 : ((vha.drop 8).take 11).all vhn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck587_2 : (vha.drop 19).all vhn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved587 : vj7.all (vb5 (vda ved vfm) ve0 493339 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 11) = true := vig (vda ved vfm) ve0 493339 1073248484 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 8 vj7 (by decide +kernel) (vab (xs:=vha) (p:=vhn) (d:=0) vgCheck587_0 (vab (xs:=vha) (p:=vhn) (d:=8) vgCheck587_1 vgCheck587_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU587 : V ve0 493339 [1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656] 11 := vj (Q:=493339) (M:=ve0) (A:=[1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656]) (K:=11) (target:=493339) (ngoal:=1073248484) (m60:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820820820820) (binit:=0x8618a28a59659659659659659249249249238e38e38e38e3) (lanes:=[(800555503,8),(802667535,8),(935035639,8),(997224315,8),(1002275707,8),(1004399643,8),(1005449056,8),(1038021661,8),(1039071136,8),(728771947,7),(736472416,7),(766935469,7),(862998131,7),(901415605,7),(968655673,7),(970777625,7),(798457871,6),(799506912,6),(801618944,6),(993002363,6),(995126299,6),(1000177691,6),(1001227104,6),(1033797661,6),(1050607646,6),(733315435,6),(867795571,6),(972875577,9),(1035895741,9),(1052705758,9),(804765167,10),(939253495,10)]) (v9 vfm vgTreeOK587) (by decide +kernel) (bc (vi 493339 800555503 491787 (b:=[1048591,2097632,8880128,16810017,33620034,67240068,134480136]) (vb 0x1191451861c720825d2a52e932b36d3ae3c940a44b48c4de50d54e5a75cf6516926d36706959566d895a6e6b9c vic rfl) rfl) (bc (vi 493339 802667535 492555 (b:=[1048591,4209664,8880128,16811009,33622018,67244036,134488072]) (vb 0x40411191691ad1eb22525d2882c53073463ae3cc40944b48a4de50d56758e5cf3d36506926d16706d59569579586dab9c vic rfl) rfl) (bc (vi 493339 935035639 229907 (b:=[1048599,2097888,9142272,16810017,33620034,67240068,268960272]) (vb 0xdb1041451861c721c2482a52e932b36d3ae3c940a44b49d4cc50d54e5a75cf61065165262f75465595675865995a766 vlj rfl) rfl) (bc (vi 493339 997224315 1819 (b:=[1048603,2098016,4221952,16778273,33556546,134226184,268452368]) (vb 0xa50c31041451861e72072482892ca32b34b38c3d941b45c49d4de50d54e58f5e965166e55595696d95a vgU517 rfl) rfl) (bc (vi 493339 1002275707 361243 (b:=[1048603,2098016,9273344,16810017,33620034,134480136,268960272]) (vb 0x990c31041451861db2072482a52e932b36d3af3c940a45c48b4cc50d54e5a75cf65166e71375471595675895a vgU519 rfl) rfl) (bc (vi 493339 1004399643 361499 (b:=[1048603,4221952,9273344,16811009,33622018,134488072,268976144]) (vb 0xc04909e0ca10b1691ad1ee0650dd10800532b3463873c44014594824c350f56758e5cd4536506b06d165265595695795895b6e6b9c vic rfl) rfl) (bc (vi 493339 1005449056 362240 (b:=[2098016,4221952,9273344,16811040,33622080,134488320,268976640]) (vb 0x1d05e0ab0d911c14c1891ee1832462483273423853ca40745b4814c452f5535925d14d064f5ad64d54e554915956657a18a25 vkj rfl) rfl) (bc (vi 493339 1038021661 427033 (b:=[1048605,4224000,9338880,16811009,67244036,134488072,268976144]) (vb 0xa05908408110715e12b1ee21c09d2e73053423883cc41b4464834c95115705925d335066d50e4cd5cf594915956917a18a26ba9 vlk rfl) rfl) (bc (vi 493339 1039071136 427776 (b:=[2098080,4224000,9338880,16811040,67244160,134488320,268976640]) (vb 0x1d05e0ab0d911c14c1ae1c91c32462673083423853ca41b4474814c452f5535925d14d066d5cf5cd54e554915956957a18a25 vkj rfl) rfl) (bc (vi 493339 728771947 1291 (b:=[1048587,2097504,4205568,16778273,33556546,134226184]) (vb 0x90460930c31140470441e52682882c53313423923d941b39c35d2de50f54d58e5e93cc64b42e50a5af65595699766d5e6a91ae7aacab0a98 vf1 rfl) rfl) (bc (vi 493339 736472416 361728 (b:=[2097504,4205568,8749056,16811040,33622080,134488320]) (vb 0x260680930d411d1471441e520125b2882c53313423923c940639c41e52f54d58e5cf60c64b26e5ca6294106554169979ada91ae7ada5ec5f0 vf1 rfl) rfl) (bc (vi 493339 766935469 426249 (b:=[1048589,2097568,8814592,16810017,67240068,134480136]) (vb 0x80570890c711d1420e300326a2ac2ef3313513923c535b3864844de50c54a3a75cb60e66d60f6cd3f04d07dc85449a915960628626a18565a96a2b499a22a13 ver rfl) rfl) (bc (vi 493339 862998131 1555 (b:=[1048595,2097760,4213760,16778273,33556546,268452368]) (vb 0x90460930d41030470441e50262412882c53313513823d935b45c2dd39e50f54d58e5e93cc64b5ae46f3ca5106556569979ed5e8a92ae75daab0a98 vf1 rfl) rfl) (bc (vi 493339 901415605 164369 (b:=[1048597,2097824,9076736,16810017,67240068,268960272]) (vb 0x690820e510314419e1c52262462ab2f03313513923c735b38849d4c950a54b5a75cc60d66d6ef48f4d64984d9 vjh rfl) rfl) (bc (vi 493339 968655673 295705 (b:=[1048601,2097952,9207808,16810017,134480136,268960272]) (vb 0x690990c210314419e1e52052462ab2f03313513923c735b39c4884c950a54b5a75cc4cd66d36e38e70f49595649872f vll rfl) rfl) (bc (vi 493339 970777625 295961 (b:=[1048601,4219904,9207808,16811009,134488072,268976144]) (vb 0x405709a0050060201a31e822926a2812ef3313423833c741b45c4884c950b56634a5cc60d3ad43044e70f75051985d9155519924a74d84a5a96aeb854ad3 ver rfl) rfl) (bc (vi 493339 798457871 491531 (b:=[1048591,8880128,16809985,33619970,67239940,134479880]) (vb 0x11b15c1a51e922b26d2ae2f13103513923053463874884de5095665a75ca60b64c7304cf4d54984d949a4ef4dd4d3 vlm rfl) rfl) (bc (vi 493339 799506912 491776 (b:=[2097632,8880128,16810016,33620032,67240064,134480128]) (vb 0x1c0690ab0d911b1411821c320426d2ae2f13103513923053463874884de5255495a75ca54b64c7304cf9564d84a64da4af49d vkk rfl) rfl) (bc (vi 493339 801618944 492544 (b:=[4209664,8880128,16811008,33622016,67244032,134488064]) (vb 0x1c0690ab0d911b1711901d122e26d2842c13023433921881853864874de5255675895ca28e64b48c48d7304cf95695749866649a4af49d vkk rfl) rfl) (bc (vi 493339 993002363 795 (b:=[1048603,2098016,16777249,33554498,134217992,268435984]) (vb 0xa50c31041451861e62072482af2f131035139231935b39c49d4de50954a5a75e930b64c36e38d48e4cfb1a4b04ed vgU543 rfl) rfl) (bc (vi 493339 995126299 1051 (b:=[1048603,4221952,16778241,33556482,134225928,268451856]) (vb 0x80450ab0c60470f105101222e26d2842c13103423833293592db49c4de50a5675895e564b2f048c70d4cf5d59569577184e671a4ef4dd vkk rfl) rfl) (bc (vi 493339 1000177691 360475 (b:=[1048603,9273344,16809985,33619970,134479880,268959760]) (vb 0x504609e0c800705c0250e922b26d2ae2f131035139230134239b4844c350a5665a75c960b64c3b070d4cf71549849971a4af49d4d3 vlm rfl) rfl) (bc (vi 493339 1001227104 361216 (b:=[2098016,9273344,16810016,33620032,134480128,268960256]) (vb 0x1d06b0ae0d911c1411821e62032442af2f131035139230534639b4874c85255495a75ca5cb64c3ad74f4d6a184a975a4f049e4d3 vgU547 rfl) rfl) (bc (vi 493339 1033797661 426009 (b:=[1048605,9338880,16809985,67239940,134479880,268959760]) (vb 0x590820c310415d1a51e922b26e2af2f131035139230535b3864874c85095665a75ca30b66d34c6cd38e74f4954d849c4f049e4d3 vkl rfl) rfl) (bc (vi 493339 1050607646 458778 (b:=[1048606,9371648,33619970,67239940,134479880,268959760]) (vb 0x190410820c310415d1a51e922b26e2af2f131035139231b3453864874c85095665a75ca36d64b30c6cd38e74f4954d849c75a4f04d3 vkl rfl) rfl) (bc (vi 493339 733315435 360715 (b:=[1048587,2097504,8749056,16810017,33620034,134480136]) (vb 0x990c31261441851e52062692ab2ef3313513923c734839c4894de50a54b5a75cc48d64e6ae7304d06554d66584ddb1a6ad4d3 vgU552 rfl) rfl) (bc (vi 493339 867795571 98835 (b:=[1048595,2097760,9011200,16810017,33620034,268960272]) (vb 0x200509c0e500814118415e2292472ae2f03313513923c334639b4994c950e54d5a75cf48a64b5ed3eb70c5104959564d84a64da4ef4dd4d3 vgU554 rfl) rfl) (bc (vi 493339 972875577 296729 (b:=[1048601,2097952,4219904,9207808,16811041,134488328,268976656]) (vb 0xb05d0ae0c310714c1191ef20424800a16932b3423863c941b4654814c55125535915d04cf66d5a76cd754956758766 vkm rfl) rfl) (bc (vi 493339 1035895741 426777 (b:=[1048605,2098080,9338880,16810017,67240068,134480136,268960272]) (vb 0x5d0820c31041451991c62072482a52e932b36e3af3c941b44a48b4cc50d54e5a75cf66d6d26d37546d5956758 vkm rfl) rfl) (bc (vi 493339 1052705758 459546 (b:=[1048606,2098112,9371648,33620034,67240068,134480136,268960272]) (vb 0x1d0410820c31041591851c62072482a52e932b36e3af3db40944a48b4cc50d54e5a75cf46d6506516d265375465595675865c vkm rfl) rfl) (bc (vi 493339 804765167 492811 (b:=[1048591,2097632,4209664,8880128,16811041,33622082,67244164,134488328]) (vb 0x1311451861c72082652892ca30b34c3a63cd40e44f4904de5115525935d46156566976d87306d96eb66d9aea2f99ba1da27 vgU573 rfl) rfl) (bc (vi 493339 939253495 230931 (b:=[1048599,2097888,4217856,9142272,16811041,33622082,67244164,268976656]) (vb 0xdc1041451861c721e2482892ca30b36538c3cd40e44f49d4d05115525935d461565669766f6986996ab96d9aea306b195a99ba27 vgU585 rfl) rfl) vc)))))))))))))))))))))))))))))))) vgSolved587
lemma vgU589 : V vgN7 6092 vgA2 9 := va (Q:=6092) (M:=vgN7) (A:=vgA2) (K:=9) (target:=6092) (ngoal:=1042483) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkn : V 4095 1335 [519,56,448,1097,146,2340] 8 := va (Q:=1335) (M:=4095) (A:=[519,56,448,1097,146,2340]) (K:=8) (target:=1335) (ngoal:=2760) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf2 : V 8191 2508 [7,56,960,1097,2194,4388] 8 := va (Q:=2508) (M:=8191) (A:=[7,56,960,1097,2194,4388]) (K:=8) (target:=2508) (ngoal:=5683) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlp : V 1023 244 [67,140,304,21,42] 7 := va (Q:=244) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=244) (ngoal:=779) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU597 : V 65535 2293 vgA0 7 := va (Q:=2293) (M:=65535) (A:=vgA0) (K:=7) (target:=2293) (ngoal:=63242) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU604 : V vgN7 34725 vgA2 9 := va (Q:=34725) (M:=vgN7) (A:=vgA2) (K:=9) (target:=34725) (ngoal:=1013850) (m60:=0xffffffffffffffffffffffff) (guard:=vgNf) (binit:=37086701729) (lanes:=[(1040327,8),(899629,7),(908101,7),(974214,7),(978352,7),(1012223,7)]) (by decide +kernel) (bc (vb 0xd911a1691841c52062472882c930a36638b3cc40d44e48f4d05de4254a842b46c4b04f1 vgU597 rfl) (bc (vb 0x180940e411e1601931c620124c29a2483173633a83cb41242c18e09132560a3e91031a60c70f0ab112b via rfl) (bc (vb 0x180940c711e1590e41c622024c29a2483173663a33cb41242c48e0913250093e91033a80d30f0ab112b via rfl) (bc (vb 0x640a00c711e15a0d31d821425928c2883233663973cb42b0ce2113a83c91691031063250f0110131 via rfl) (bc (vb 0x860c71240a00d31d821425928c2883253633973cb42b0ce2113a83c966974375a0e611e0f0110131 via rfl) (bc (vb 0x25929a2de30a34b38c3e940d44e48f4d04254664a842b46c4b04f1 vf1 rfl) vc)))))) (by decide +kernel)
lemma vf3 : V 1023 411 [67,140,304,533,42] 7 := va (Q:=411) (M:=1023) (A:=[67,140,304,533,42]) (K:=7) (target:=411) (ngoal:=612) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU611 : V 511 225 [3,12,48,85,170] 6 := va (Q:=225) (M:=511) (A:=[3,12,48,85,170]) (K:=6) (target:=225) (ngoal:=286) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU613 : V 1023 465 [7,56,73,146,292] 6 := va (Q:=465) (M:=1023) (A:=[7,56,73,146,292]) (K:=6) (target:=465) (ngoal:=558) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vlq : V 8191 3713 [7,56,448,585,1170,2340] 8 := va (Q:=3713) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=8) (target:=3713) (ngoal:=4478) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5851,7),(8135,7)]) (by decide +kernel) (bc (vb 0xac0c310414a1851c62161c72882ee3094ab4d3331 vgU611 rfl) (bc (vb 0xeb12c1711841c52062472882c930a56e31630c vgU613 rfl) vc)) (by decide +kernel)
lemma vji : V 127 50 [3,28,37,10] 6 := va (Q:=50) (M:=127) (A:=[3,28,37,10]) (K:=6) (target:=50) (ngoal:=77) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vko : V 255 149 [19,44,69,138] 6 := va (Q:=149) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=149) (ngoal:=106) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlr : V 16383 4846 [519,1080,448,2121,4242,292] 8 := va (Q:=4846) (M:=16383) (A:=[519,1080,448,2121,4242,292]) (K:=8) (target:=4846) (ngoal:=11537) (m60:=vkq) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU627 : V 1023 868 [67,140,48,277,554] 7 := va (Q:=868) (M:=1023) (A:=[67,140,48,277,554]) (K:=7) (target:=868) (ngoal:=155) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vls : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vlt : V 1023 541 [7,56,73,146,292] 7 := va (Q:=541) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=541) (ngoal:=482) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vee : V 1023 741 [7,120,9,146,292] 7 := va (Q:=741) (M:=1023) (A:=[7,120,9,146,292]) (K:=7) (target:=741) (ngoal:=282) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkp : V 65535 65036 vgA0 7 := va (Q:=65036) (M:=65535) (A:=vgA0) (K:=7) (target:=65036) (ngoal:=499) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU659 : V 65535 65164 vgA0 7 := va (Q:=65164) (M:=65535) (A:=vgA0) (K:=7) (target:=65164) (ngoal:=371) (m60:=vd9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU663 : V vgN7 1045516 vgA2 9 := va (Q:=1045516) (M:=vgN7) (A:=vgA2) (K:=9) (target:=1045516) (ngoal:=3059) (m60:=0x7ffffffffffffffffffffffff) (guard:=vc5) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x25f2a22e330a34b38c3ea40d44e48f4d04264674a842b46e4af4f1 vkp rfl) (bc (vb 0x1931d62172472882c930a34b3a83cc40d44e40f4d04624e37a64674ea7ab46e42f4f1791 vgU659 rfl) (bc (vb 0x20e211f1631882452842c630a36a38c3cb40e44d48f4d04664e74a846b4ee4af4314514d2 vkp rfl) (bc (vb 0x2305f0a20c31011421891c72462842c532a34a38c3cb40f44d48e4d04a64e74284ab4ee42f4714914d2 vkp rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := va5 (Ms:=vik) (Ks:=10) (by decide +kernel) (vq rfl vgU7)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := va5 (Ms:=732695275) (Ks:=10) (by decide +kernel) (vq rfl vgU15)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := va5 (Ms:=vhr) (Ks:=10) (by decide +kernel) (vq rfl vkg)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := va5 (Ms:=vik) (Ks:=10) (by decide +kernel) (vq rfl vkt)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := va5 (Ms:=46903593664) (Ks:=10) (by decide +kernel) (vq rfl vmf)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := va5 (Ms:=38177484835) (Ks:=10) (by decide +kernel) (vb 0x1405315832035f46461a vly rfl)
abbrev vgExt2047 : List Nat := [63,4032,258048,ve9,vfa,vfb,vgh,vh1,vjt,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vat 2047 6 vgExt2047 (fun w : Nat => if w = vfc then vgh else if w = vfd then vh1 else if w = vfe then vjt else if w = vff then 558482096648 else if w = vfg then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3505562324160,327683072,9),(2442762651840,70866962432,7),(2405181831360,137438959616,7),(243739539648,208305920000,8),(2817498716736,549755820032,7),(3908434919424,1108109950976,7),(2652779839488,2201271402496,7),(2405768888355,2336512540705,7),(3574285208832,2474236709888,7),(3436825804800,3298845786112,7)]) (by decide +kernel) (bc (vb 0x1705809d0de1131541811c221925a2832c432b36c3af3f190d94ea0fa50 vkx rfl) (bc (vb 0x18832536646a78e7cd8d2 vgU0 rfl) (bc (vb 32841296106 vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521811c222426b2ac90a94b vid rfl) (bc (vb 128973846291056874 vgU0 rfl) (bc (vb 0x1961d72d832236346a7a87e98d2 vgU0 rfl) (bc (vb 0x3203a14644a65275ea61a vb1 rfl) (bc (vb 30071742325329930067 vbw rfl) (bc (vb 0x1b04916729a2d44a95ea61d753 vbw rfl) (bc (vb 0x1d0571694a64da5d462a5d9753 vbw rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := va5 (Ms:=28998219456) (Ks:=10) (by decide +kernel) (vb 0x19f1e42632a22e03523d14d8557 vgU77 rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := va5 (Ms:=vhr) (Ks:=10) (by decide +kernel) (vq rfl vmi)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := va5 (Ms:=33294251999) (Ks:=12) (by decide +kernel) (vq rfl vgU106)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := va5 (Ms:=28998219456) (Ks:=10) (by decide +kernel) (vq rfl vk0)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := va5 (Ms:=63265312384) (Ks:=10) (by decide +kernel) (vb 0x480ca10b14c05e0e41184dd5636e0 vkg rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := va5 (Ms:=vhr) (Ks:=10) (by decide +kernel) (vb 0x5e0e41184dd5636e0 vkg rfl)
abbrev vgExt3071 : List Nat := [63,4032,258048,ve9,vfa,vfb,vgh,vh1,vjt,558482096648,vgi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vat 3071 6 vgExt3071 (fun w : Nat => if w = vfc then vgh else if w = vfd then vh1 else if w = vfe then vjt else if w = vff then 558482096648 else if w = vgNf then vgi else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3711771872694,378014772,10),(2844342093376,77309412352,7),(2405181764800,137438958592,7),(206163489984,206158959616,8),(2542620726592,274877912064,7),(2886224838682,549756338192,7),(3490499788850,1101961101360,8),(3489674035200,2201179652096,7),(2405186744339,2336462737425,8),(3436825804800,3298845786112,7)]) (by decide +kernel) (bc (vb 0x180410820f11031441971c52062552872c831a35b39d3de42c46d4b04c9951992a13a54 vgU118 rfl) (bc (vb 0x18818a28c32236846378e7e58ea vgU0 rfl) (bc (vb 183593323351402730 vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521811c222426b2832ac4064874c858990a94b vid rfl) (bc (vb 0x1c928c34f4127a57e78ea vgU0 rfl) (bc (vb 0x470c810c3143564577a67e88ea vgU0 rfl) (bc (vb 0x1a05311815432936a46305e15d7a67cd8ce vcs rfl) (bc (vb 0x3203a44634a64d952959e5db5ea vb1 rfl) (bc (vb 0x200ce1141663224164a35ea8e5 vks rfl) (bc (vb 0x2a0661694974d95c14dd742 vbw rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := va5 (Ms:=61218229881) (Ks:=10) (by decide +kernel) (vq rfl vgU140)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := va5 (Ms:=1005326075) (Ks:=11) (by decide +kernel) (vq rfl vgU152)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := va5 (Ms:=vit) (Ks:=10) (by decide +kernel) (vq rfl vgU156)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := va5 (Ms:=61218463296) (Ks:=10) (by decide +kernel) (vb 0x19f1e42632a22e03523d14d8557 vk0 rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := va5 (Ms:=62159822400) (Ks:=10) (by decide +kernel) (vq rfl vgU161)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := va5 (Ms:=49073541165) (Ks:=10) (by decide +kernel) (vq rfl vgU169)
abbrev vgExt3583 : List Nat := [63,4032,258048,ve9,vfa,vfb,vgh,vh1,vjt,vh2,vgi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vat 3583 6 vgExt3583 (fun w : Nat => if w = vfc then vgh else if w = vfd then vh1 else if w = vfe then vjt else if w = vfg then vh2 else if w = vgNf then vgi else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3979169762937,9009368113,10),(2844342093376,77309412352,7),(3908434919424,558354137088,7),(645318940224,627065230336,8),(3411277942784,1108101566464,7),(3367254528041,2199023259681,7),(3848305377336,2199031644208,7),(3367942225961,3298685878305,7),(3849230221368,3298937536560,7)]) (by decide +kernel) (bc (vb 0x5c09d0c21031441851de2192462872c831f3623a33e442b46f4b04f19119d2a13a54 vgU178 rfl) (bc (vb 0x18e1e825228d2e21a37887e58ea vgU0 rfl) (bc (vb 0x1aa1e32e23183574567a97e88c7 vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521851d12242462840a22881a33c928726b00202c28190b9ca vid rfl) (bc (vb 0x1a51ea2e23503527877e98c8 vgU0 rfl) (bc (vb 0x190de15b3903924a55295ea vb1 rfl) (bc (vb 0xde11b15932a3974564a95285cd vb1 rfl) (bc (vb 0x190650d31414dc5ea15a169742 vbw rfl) (bc (vb 0x290680d31191414dc5ea65d742 vbw rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := va5 (Ms:=viy) (Ks:=11) (by decide +kernel) (vq rfl vgU203)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := va5 (Ms:=50175934510) (Ks:=10) (by decide +kernel) (vb 9161558054947 vmi rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := va5 (Ms:=vg0) (Ks:=11) (by decide +kernel) (vq rfl vgU254)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := va5 (Ms:=vg1) (Ks:=11) (by decide +kernel) (vq rfl vgU289)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := va5 (Ms:=viy) (Ks:=11) (by decide +kernel) (vq rfl vgU303)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := va5 (Ms:=50175934510) (Ks:=10) (by decide +kernel) (vb 0x5e0980e41034dd5175636946e0816 vkg rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,ve9,vfa,vfb,vgh,vh1,vju,vh2,vgi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vat 3839 6 vgExt3839 (fun w : Nat => if w = vfc then vgh else if w = vfd then vh1 else if w = vff then vju else if w = vfg then vh2 else if w = vgNf then vgi else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3477423521830,2257059876,9),(3436611373478,137539618852,8),(2611343785998,274878431236,7),(3621395628076,1108302888996,8),(3161103796126,412317385748,9),(3161103794206,962073198612,8),(3476785987584,2201179652096,7),(2351498264590,2347200151556,8),(3436621332480,3298644459520,7)]) (by decide +kernel) (bc (vb 0x5e09b15a1e42212e03693aa4664d8 vla rfl) (bc (vb 0x30061ce2122cd49e4da5db7a97e68ea vcs rfl) (bc (vb 0x4708c0c83143564557a67e78ea vgU0 rfl) (bc (vb 0x1c05e0980d315432236a46115b7a77e98ce vcs rfl) (bc (vb 138985855154344 vjd rfl) (bc (vb 0x50a00c80141661962e749751f5e88ea vgU310 rfl) (bc (vb 0x3203a44614a64d951e5db5ea529 vb1 rfl) (bc (vb 0x140410820c31151561a01e122226c2b194aa4b vib rfl) (bc (vb 0x2a0661694954d95c14db742 vbw rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := va5 (Ms:=54774205683) (Ks:=10) (by decide +kernel) (vb 0x1905e11c15a19f1e42632a22e04d8557 vmf rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := va5 (Ms:=596523235) (Ks:=10) (by decide +kernel) (vb 0x1a05e15918e1d22cd2e01a41df4824c65c1 vly rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := va5 (Ms:=869010675) (Ks:=10) (by decide +kernel) (vq rfl vgU329)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := va5 (Ms:=54774414528) (Ks:=10) (by decide +kernel) (vb 0x19f1e42632a22e03523d14d8557 vkt rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := va5 (Ms:=54774414528) (Ks:=10) (by decide +kernel) (vb 0x19f1e42632a22e03523d14d8557 vgU7 rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := va5 (Ms:=vge) (Ks:=10) (by decide +kernel) (vq rfl vgU339)
abbrev vgExt3967 : List Nat := [63,4032,258048,ve9,vfa,vfb,vgh,141802094852,vju,vh2,vgi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vat 3967 6 vgExt3967 (fun w : Nat => if w = vfc then vgh else if w = vfe then 141802094852 else if w = vff then vju else if w = vfg then vh2 else if w = vgNf then vgi else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3971784379635,2156399665,10),(2817503528128,68720002048,7),(2817503604736,549756342272,7),(618480350400,618475820032,8),(3404835467264,1101659115520,7),(3367254503459,2199023259681,7),(3367263535139,2267751645217,7),(3367841562659,3298585215009,7),(3849129558066,3298836873264,7)]) (by decide +kernel) (bc (vb 0x970d81031441851c62302712872c831f3603a33e442b46f4894ca9119d2a13a54 vgU347 rfl) (bc (vb 0x18e1d228d2d41971d37a87e58ea vgU0 rfl) (bc (vb 0x1931d72d435240e7a57e88ea vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521851c622426b2840942881894072932825815912ac90b9ca vid rfl) (bc (vb 0x1a51ea2e93527877cc8c8 vgU0 rfl) (bc (vb 0x1905e15b35238e4a55295ea vb1 rfl) (bc (vb 95789696697105295209 vbw rfl) (bc (vb 0x190531410654e95ea15a154742 vbw rfl) (bc (vb 0x290531191410684dd5ea654742 vbw rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := va5 (Ms:=vik) (Ks:=10) (by decide +kernel) (vb 0x1901d62e235345f5e0 vkt rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := va5 (Ms:=38177343715) (Ks:=10) (by decide +kernel) (vb 0x61921ce2cd49e4da5d97a4 vly rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := va5 (Ms:=vit) (Ks:=10) (by decide +kernel) (vb 36951495370703463588 vgU362 rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := va5 (Ms:=64356331520) (Ks:=11) (by decide +kernel) (vq rfl vgU374)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := va5 (Ms:=54774414528) (Ks:=10) (by decide +kernel) (vb 0x1921e426328c29835f3d13c73d33ce4e05575482942a2 vkt rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := va5 (Ms:=46903590955) (Ks:=10) (by decide +kernel) (vb 0x1805e0e41014974dd5636146e0796 vkg rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,ve9,vfa,vfb,70901047426,141802094852,vju,vh2,vgi]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vat 4031 6 vgExt4031 (fun w : Nat => if w = vfd then 70901047426 else if w = vfe then 141802094852 else if w = vff then vju else if w = vfg then vh2 else if w = vgNf then vgi else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3917879393472,327687168,10),(2817498625216,68719481856,7),(2542623522827,274878431233,7),(3050500624384,558345752576,7),(618480350400,618475820032,8),(3404835467264,1101659115520,7),(3404844498944,2201179652096,7),(3367263535139,2267751645217,7),(3849112783936,3298820099072,7),(3367850737664,3298594127872,7)]) (by decide +kernel) (bc (vb 0x2c06f0970d811915a1811c22302712832c430534639d3de4074484894ca9119d2a13a54 vgU385 rfl) (bc (vb 0x1921ce28d2cb4077a87e58ea vgU0 rfl) (bc (vb 0xc0470c83143564537a57e78ea vgU0 rfl) (bc (vb 0x1901d12e230c3634677927e88ea vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521861c522426b2840ac2831c24011914894c858790b9ca vid rfl) (bc (vb 0x1aa1e52e930c3474487927cd8ce vgU0 rfl) (bc (vb 0x3203a445f49e4d95295db5ea4a5 vb1 rfl) (bc (vb 23155923332537669481 vbw rfl) (bc (vb 0xc0681691932994cb5ea65d742 vbw rfl) (bc (vb 48451156994693011266 vbw rfl) vc)))))))))))
abbrev vgExt4063 : List Nat := [vfh,vgj,vh3,vjv,1100568592384,vfc,vfd,vfe,vff,vfg,vgNf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vat 4063 6 vgExt4063 (fun w : Nat => if w = 63 then vfh else if w = 4032 then vgj else if w = 258048 then vh3 else if w = ve9 then vjv else if w = vfa then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3138558799915,vhz,10),(2982861604506,79457420304,9),(2614561353920,139586441216,7),(3066617298944,283476230144,7),(3033323048960,558345752576,7),(868668051456,833232048128,8),(2547989368837,2199023259653,7),(2275258953735,2269890220037,8),(2423435297873,2199023256593,7),(2922734160000,2338618607616,7)]) (by decide +kernel) (bc (vb 0xa00c311f1441a41e72282712962d83053463a23c74254484894caa54 vgU401 rfl) (bc (vb 11347946539050 vjd rfl) (bc (vb 0x18e2e64677927cc8ea vgU0 rfl) (bc (vb 0x1961d02e231836a44e7a87e78d2 vgU0 rfl) (bc (vb 0x1901d62e23534677927e88ea vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521901d622426b2ac0a21131811471c25c898a9cb vid rfl) (bc (vb 0x1908d09b4614a55275ea75f vb1 rfl) (bc (vb 0x704108408e1151560601e122226c2b130938611f10890aa4b vib rfl) (bc (vb 0xd11918f29b45f4a55265ea763 vb1 rfl) (bc (vb 0xc0481664a44da5d95ea4e0768 vbw rfl) vc)))))))))))
abbrev vgExt4079 : List Nat := [vfh,vgj,vh3,vjv,vgk,vfc,vfd,vfe,vff,vfg,vgNf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vat 4079 6 vgExt4079 (fun w : Nat => if w = 63 then vfh else if w = 4032 then vgj else if w = 258048 then vh3 else if w = ve9 then vjv else if w = vfb then vgk else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3093024104486,109576228,9),(2268185755674,69156208656,8),(3024270540800,274953404416,7),(2748966502411,549940887553,8),(2818146041894,2199132831780,8),(2818077884450,2267785199648,7),(2405735336033,2336478988321,7),(2887035915264,2749055896576,7),(2955584997798,2955047077924,9)]) (by decide +kernel) (bc (vb 0x120410820e71281431941d521825a29b2de3253443853f1a50 vgU418 rfl) (bc (vb 0x140410960c210315719a1dc21d2652b1a4b vle rfl) (bc (vb 0x1951cf2db31835e44e7a87e78ea vgU0 rfl) (bc (vb 0x404609600501405719a1dc21d2652b1481483482607609268a4b vle rfl) (bc (vb 0x301a15432a36546849549e61b vje rfl) (bc (vb 0x251414a84da5d95ea753 vbw rfl) (bc (vb 0x1a0471592c14a54e65ea154753 vbw rfl) (bc (vb 0x2a05716829a2d94a64dd5c1753 vbw rfl) (bc (vb 0x1e0410820d51181431941c420525a29b2c63253663a83f1a50 vgU439 rfl) vc))))))))))
abbrev vgExt4087 : List Nat := [vfh,vgj,vh3,vh4,vgk,vfc,vfd,vfe,vff,vfg,vgNf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vat 4087 6 vgExt4087 (fun w : Nat => if w = 63 then vfh else if w = 4032 then vgj else if w = 258048 then vh3 else if w = vfa then vh4 else if w = vfb then vgk else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3092972974115,59248673,9),(3412362526762,79465807904,8),(2405183259014,137439477764,7),(2611344909440,274878432256,7),(4167890800640,558505136128,9),(3608855056384,1099520020480,7),(2542629691426,343606296608,7),(2542621970437,2199023259653,7),(2817549664259,2267793588225,7),(2542629425185,2473909555233,7),(2749409677312,2748871348224,8)]) (by decide +kernel) (bc (vb 0xa09d0de1131ac1d821901a2972d43093413af3f144544c44429230b34336b30790e98d9cfa50927 vkx rfl) (bc (vb 0x250ce1543224564aa7a97c18d3 vcs rfl) (bc (vb 0x4708d20e2d44557a57e68ea vgU0 rfl) (bc (vb 0x1911c728d2d43484577a67e78ea vgU0 rfl) (bc (vb 0x190de12815c3d242749f5645a95e28aa vlh rfl) (bc (vb 0x1931ea2d836744778e7e98c8 vgU0 rfl) (bc (vb 0x4815424e2c64567e58678ea vgU2 rfl) (bc (vb 0x1908d09b46749e5125ea4a5 vb1 rfl) (bc (vb 5995669352 vbw rfl) (bc (vb 0x1905215a3014ea5d4167765 vbw rfl) (bc (vb 0x1405e0980d21151561a01e122226c2b13093860c348801b0c26070049caa4b vib rfl) vc))))))))))))
abbrev vgExt4091 : List Nat := [vfh,vgj,vjw,vh4,vgk,vfc,vfd,vfe,vff,vfg,vgNf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vat 4091 6 vgExt4091 (fun w : Nat => if w = 63 then vfh else if w = 4032 then vgj else if w = ve9 then vjw else if w = vfa then vh4 else if w = vfb then vgk else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(3757034093248,vil,10),(3439195074752,139586441216,7),(2611344643136,274877912064,7),(3454227518528,1099511632896,7),(1257351754944,1239098070016,8),(1418423865344,1382987862016,8),(3343643222016,2209769586688,8),(2611352898560,2199031647232,7)]) (by decide +kernel) (bc (vb 0x240680b10d811f1601811c222a2432962c43053463a23c74264484894ca992a13a14 vgU469 rfl) (bc (vb 0x18818e2e630c1921a97877cd8ea vgU0 rfl) (bc (vb 0x1d328d2cb3574127a67e78ea vgU0 rfl) (bc (vb 0x1e628d2cb3634127887e98ea vgU0 rfl) (bc (vb 0x1f06008c0cd10e1521821c522426b2880ac0c32864092a318428794ba0a vid rfl) (bc (vb 0x1f06008c0cd10e1521901d322426b2ac0a20c31161861891c25c898ba0a vid rfl) (bc (vb 0xe0500920d41161581a01e222426a2b1a0aa0b vgU480 rfl) (bc (vb 0x28d2d939741241e4a65275db5ea vb1 rfl) vc)))))))))
abbrev vgExt4093 : List Nat := [vfh,137439211520,vjw,vh4,vgk,vfc,vfd,vfe,vff,vfg,vgNf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vat 4093 6 vgExt4093 (fun w : Nat => if w = 63 then vfh else if w = 258048 then 137439211520 else if w = ve9 then vjw else if w = vfa then vh4 else if w = vfb then vgk else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(4177707666560,2458389504,9),(2611344909440,137439478784,7),(2611344643136,274877912064,7),(2611352898560,412325252096,7),(4023897962688,551953635328,9),(3454227518528,1099511632896,7),(2886268367040,2199073591296,7),(2886503306304,2336747426816,7),(2749366417600,2748829407232,8)]) (by decide +kernel) (bc (vb 0x1705809d0de1131541a31cc21925a28432b36c3af3f112414a00200622000b00798e9cfa0da50 vkx rfl) (bc (vb 0x1971d228c3144087a77e68ea vgU0 rfl) (bc (vb 0x1921d728c3534077a67e78ea vgU0 rfl) (bc (vb 0x1d22512a22e04e75575d42e68ea vgU2 rfl) (bc (vb 0x190de12815a19f1e42e23523ce4264875485a95e08aa vlh rfl) (bc (vb 0x1921e328c36640778e7e98ea vgU0 rfl) (bc (vb 0x19e1d231b34f4a85265ea64d vb1 rfl) (bc (vb 0xd0511661932945ea65d768 vbw rfl) (bc (vb 0x1405e08c0d211515618818522226c2b10823093460c301a1a16070047d99caa4b vib rfl) vc))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vjw,vh4,vgk,vfc,vfd,vfe,vff,vfg,vgNf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vat 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = ve9 then vjw else if w = vfa then vh4 else if w = vfb then vgk else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(4164618289190,2257059876,9),(2611341713414,137439477764,7),(3583078825993,283467841537,7),(4168981413930,560669917216,9),(3746294009889,1099520020513,8),(3608854921249,1374397923361,7),(3023827369994,2199191552000,7),(3023759212550,2474002350084,7),(3024236314658,2748821536800,7),(4161345945635,3025863704609,9),(3326458986522,3309272825872,8)]) (by decide +kernel) (bc (vb 0x1704c08409e1131481a115521925a29b05d32b36c3af3f11244ca1420180062204cb4c301400798e9cfa0da50 vkx rfl) (bc (vb 0x5208c1951cf3147a77e68ea vgU0 rfl) (bc (vb 0xc0d21a91d33223567877e78ea vgU0 rfl) (bc (vb 0x640a80e311c1601de2292a22da4d85275572c61c282a vlb rfl) (bc (vb 0x50ea00619226629830b3e74137a38697a4 vgU498 rfl) (bc (vb 0xc1581d325f4c656a7e78698d6 vgU2 rfl) (bc (vb 0x5e0d231c3964a84db5275ea61a vb1 rfl) (bc (vb 0x30530141670555ea61b659768 vbw rfl) (bc (vb 0x2a0531540671595da1685c1742 vbw rfl) (bc (vb 0x980d31141431991da21e25f2a02e43283693aa3f198d98e98f990 vgU509 rfl) (bc (vb 0x140480950c50c21561a00e122226c2b10090970e3004a0aa4b vib rfl) vc))))))))))))
abbrev vgExt4095 : List Nat := [vfh,vgj,vh3,vjv,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vat 4095 13 vgExt4095 (fun w : Nat => if w = 63 then vfh else if w = 4032 then vgj else if w = 258048 then vh3 else if w = ve9 then vjv else if w = vfa then 1100568592384 else if w = vfb then 2266668990464 else if w = vfc then 4399137296449 else if w = vfd then 8798274592898 else if w = vfe then 17596549185796 else if w = vff then 35193098371592 else if w = vfg then 70386196743184 else if w = vgNf then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vaa (L:=[(551337385516925,486546485,11),(399769556484122,79893626896,9),(71606063859094,137808053268,8),(5841742868515,274928242721,8),(284303215296522,629213233152,7),(437262626851043,1099570874401,9),(10514659278882,1168273571872,7),(5704270219361,1236967360545,7),(72156268465152,1649544268800,7),(7768572428291,2269940547585,7),(284388044834368,2894807958528,8),(145204267191409,4398054902833,8),(84662719087808,4398365803520,8),(288090300089408,6597069767680,6),(13537736929283,8864812503041,6),(290545947664390,9070970929156,6),(432177436688422,9895714226212,8),(46258945261578,8875549917184,6),(13606457192640,13331579015168,7),(93458840769856,17592538371072,8),(115449163939866,35184808820752,8),(317209110904856,35734127902736,6),(84662714184896,8796411794432,8),(329853491217099,48378512146433,8),(215573011566641,70368752570417,8),(361259141169202,70437774557232,8),(354094296334336,72567775821824,6),(145204875251749,140737572245541,8),(152869193908224,141839181021184,6),(167195124432934,149533682040868,7),(228836729949440,158330009947136,7),(220452933337088,211106543435776,7),(527826650398720,211115225120768,7),(351981965151232,281475245149184,6),(474989761396780,281475178037284,7),(291095712505890,290545956552736,7),(439942100027776,299204610623488,7),(387165531932249,316796787754001,7),(317785032884224,281483969298432,6),(361217493827584,352404214644736,7),(354231735290880,354042752535552,7),(318937831571466,316738806218752,7),(12685833404416,2201280315392,8),(321332273270797,316934226710533,7),(394614085621312,394595825357824,9),(459656929476608,424420480909312,7),(286491502969937,286422779036689,7),(284328991391778,281477133107232,7)]) (by decide +kernel) (bc (vb 0x6b0820c31041451861ef2072482892ca30b36e38c3cd40e44f4b04f15255665a75e961066d6916d2713754 vgU587 rfl) (bc (vb 0x310410960c210315719a1dc21d2602a22e33253683a93ea42c46e4af4c4 vgU589 rfl) (bc (vb 0x300480850d308215d1980872042652812db21722b09a0892c62c326f94ba0ca26 vkn rfl) (bc (vb 0x70410ab0ef10f14405d1db20e26929a2ed30820211241e60928331130690b98c24d90a vf2 rfl) (bc (vb 0x160410940c21201621a51e822a271 vlp rfl) (bc (vb 0x9e0f01311431841c521825929a2c63253663a83e942b46c4874c8 vgU604 rfl) (bc (vb 0x140430650cc11914419e1e622926b15814211a1861881a826c vf3 rfl) (bc (vb 0x5e0a50cc1191421831e622926b vf3 rfl) (bc (vb 0xb05e0a50cc1191581971e622926b0c218314411d1a81c726f vf3 rfl) (bc (vb 0x50460a50cc01905a19f1e622926b0e01831891ea vf3 rfl) (bc (vb 0x220630930d711416b1851df2162422882ee3310861ac2030c928424794b9cca4a96a vlq rfl) (bc (vb 0x6b0b00d31021431841d72182652852c6 vkn rfl) (bc (vb 0x1905d0ab0ef10f1511821c121b2692832ed31411315730464721a28cacb vf2 rfl) (bc (vb 0xe07108b0cf12716c18108219f0e318312aa86 vji rfl) (bc (vb 0xa00e412916a1ac1f0303344905986a87a88 vko rfl) (bc (vb 0xe0410820cf12716c1b1 vji rfl) (bc (vb 0x170450860d405808419a1dd21e2652a82ec32f37108850901504768324b2692cd2f0 vlr rfl) (bc (vb 0x1a0a012916a1ac1f002208190812e147145 vko rfl) (bc (vb 0x2606708d0ce1131541811c222b26c vgU627 rfl) (bc (vb 0x1905d0ab0ef10f1511811db2022692832ed304 vf2 rfl) (bc (vb 0x190410ab0c210315119d1db22f26928f2ed31429615730428531a3071dc3092ac2ee vf2 rfl) (bc (vb 0xe04f0a70c110216c1b10d61170c310412816e vji rfl) (bc (vb 0x1905d0ab0ef10f1511811c221b2692832ed30434564821aacc vf2 rfl) (bc (vb 0x930c311416b1841c52162462ac2ee331 vlq rfl) (bc (vb 0x705d0ab0ef10814901311b1572692982ed30439240538638228340f90a2f030c vf2 rfl) (bc (vb 0x170410980d410214319a1dd21e2652a82ec32f371 vlr rfl) (bc (vb 0xe0570980cf12716c1b10230e404108212a16f vji rfl) (bc (vb 0x306b0020d313014119e1d721826529b2d93093884470d22c6285 vkn rfl) (bc (vb 0x1a05e0a00e412916a1ac1f0 vko rfl) (bc (vb 0x250430410cc11914519e1e622926b0da15b14218618a1ec2301ad vf3 rfl) (bc (vb 0xb05e0a50cc11915d1a91e620326b0c50db14222f1ca1b01ed207 vf3 rfl) (bc (vb 0x1405e0a50cc11915a1971e622926b0dd1835c51421ac1ef9ca230 vf3 rfl) (bc (vb 0x1605e0940e41201621a51e822a27109d0236c50410441b01ef22e vlp rfl) (bc (vb 0xb04c09d0de12616f1b1 vls rfl) (bc (vb 0x1e05b0810c211c1431ad1ee230271 vlt rfl) (bc (vb 0xb0440b10521181411a61ee22f24e1542452431ac9889c9 vee rfl) (bc (vb 0x140660b10d511814b1ae1c420526f14c1c22031c7b08270249 vee rfl) (bc (vb 0x660b10c210314b1841ee22f245 vee rfl) (bc (vb 0xb04c09d0de12616f1b101c0620820e3129b46 vls rfl) (bc (vb 0x220660b10e312014b1961ee22f2571541842452431821a8ac91ec vee rfl) (bc (vb 0x180660b10e410c14b1971ee22f263103184245182189a48 vee rfl) (bc (vb 0x140b10c50e014b1961ee22f266162184183908265a49247 vee rfl) (bc (vb 0x1905d0ab0ef10f1511951db2212692a02ed31812415e4c74c13046491c305a2889cb24da4caca vf2 rfl) (bc (vb 0x30660c213114b18f1ee22f25014d1842451a7a89 vee rfl) (bc (vb 0x2f05f0a20e612a16b1811d62172422832e33043673a83c540646e4874f1 vgU663 rfl) (bc (vb 0x1d0660b10de11c14b1a31ee22f2641621030c21842451aa1c91f0 vee rfl) (bc (vb 0x60660b10d710300b1841ee22f2532451829091ab9c8 vee rfl) (bc (vb 0x1e0940db11c1451ad1ee2302710815c41600a41439089c7a49 vlt rfl) vc)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vbu vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vie : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[5,10]⟩,⟨.or,[4,11]⟩,⟨.and,[2,6]⟩,⟨.or,[3,10]⟩,⟨.or,[6,15]⟩,⟨.or,[1,9]⟩,⟨.or,[0,7]⟩,⟨.or,[17,18]⟩,⟨.or,[8,16]⟩,⟨.or,[12,13]⟩,⟨.or,[13,14]⟩,⟨.and,[19,21]⟩,⟨.or,[18,22]⟩,⟨.and,[20,24]⟩,⟨.or,[23,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125396__k15_aux
theorem PEqualNP.Outside.V_meta_125396__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11266432053 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11266432053 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125396__k15_aux.vie, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125396__k15_aux.vie], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125396__k15_aux.lower PEqualNP.Outside.V_meta_125396__k15_aux.vgAll C hf rb hr
