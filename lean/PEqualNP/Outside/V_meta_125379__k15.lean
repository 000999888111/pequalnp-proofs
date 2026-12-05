import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125379__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbg : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbg k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbg k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbg k (insert z av))
def vag : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vag u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vag u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vag u (insert z av0) av)
def vfo (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def va9 (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vfo bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vl : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', va9 bop uop s z s' ∧ vl zs s'
variable {bop uop goal}
theorem vb1 {k n : ℕ} {av : Finset α} (h : vbg bop uop goal k av) (hle : k ≤ n) :
    vbg bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbx {k : ℕ} {av1 av2 : Finset α} (h : vbg bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbg bop uop goal k av2 := by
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
theorem vda {u m : ℕ} {av0 av : Finset α}
    (hr : vag bop uop u av0 av) (hb : vbg bop uop goal m av) :
    vbg bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbx hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vb3 {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av) :
    vag bop uop (u + 1) av0 av := Or.inl h
theorem vcd {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av)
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
theorem vce {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av)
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
    (hr : vag bop uop u av0 s) (hs : va9 bop uop s z s') :
    vag bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va3 (vcd hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va3 (vce hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vcv {k : ℕ} {av : Finset α} (h : vbg bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vl bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) :
    vbg bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbx hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbx hb hsub⟩)
theorem v7 {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) : ∃ w ∈ s, D w := by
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
    {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) (hc : s.card = zs.length + 1) :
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
def vc0 (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vfo bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vba : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vc0 bop uop ls s z s' ∧ vba z zs s'
variable {bop uop goal}
theorem vn {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vba bop uop goal ls zs s) :
    vl bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : va9 bop uop s0 z1 s1) (h2 : va9 bop uop s1 z2 s2)
    (hnot : ¬ vc0 bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, va9 bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, va9 bop uop s0 z2 sm ∧ va9 bop uop sm z1 s2) := by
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
def vdn : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vdn xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vdn xs ys) :
    vdn (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vdn ys xs := by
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
  | z :: zs, s0, s => ∃ sm, va9 bop uop s0 z sm ∧ vz bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : vz bop uop p s0 s1) (h2 : vz bop uop q s1 s2) :
    vz bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : vz bop uop p s0 s1) (h2 : va9 bop uop s1 z s2) :
    vz bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : vz bop uop p s0 s1) (h2 : vl bop uop goal q s1) :
    vl bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : vz bop uop p s0 s) :
    vag bop uop p.length av0 s := by
  have h0 : vag bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vag bop uop u av0 s1 → vz bop uop p s1 s2 → vag bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vl bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vl bop uop goal ys s') → ¬ vdn ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      vz bop uop pfx s0 s →
      vl bop uop goal sfx s →
      vba bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vc0 bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, vz bop uop prev_rev.reverse s0 s_prev ∧ va9 bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, vz bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, vz bop uop L s_cur s_prev ∧ va9 bop uop s_prev z1 s := by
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
              change ∃ sm, va9 bop uop s_cur u sm ∧ vz bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vag bop uop prev_rev.reverse.length av0 s' :=
            va3 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vl bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbg bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbg bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vda hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vcv hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vl bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdn ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : vz bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vcx {k : ℕ} {av0 : Finset ℕ} (h : vbg bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vba bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vcv h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vl bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vl bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vl bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vl bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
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
lemma vfm {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma v9 (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vdw (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vcp (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vv (x : ℕ) : ve x 0 = x % 64 := by rw [vcp]; simp
lemma vu (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vcp, vcp, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vaq (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbs (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vby : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
def vj : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vj L
def vy (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * vy K rest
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
      | zero => rw [vv]; exact h0
      | succ l => rw [vu]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vv] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vu] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbi (K : ℕ) (lanes : List (ℕ × ℕ))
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
lemma vaf {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma ve9 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma vej {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma vat {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vo (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vfi (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vp (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v2 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbc {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma var {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vb4 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vo M' av (a &&& M')) (hb : vo M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vo M' av (z &&& M') ∨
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
      · rw [v2] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, var (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, var (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vb5 {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vo M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vo M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbc hsub]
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
theorem vah {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vl (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vo M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vf M' w = true)).card ≤ zs.length ∧
        vbg (bopM M') (uopM M') (target &&& M') m av := by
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
    have hinv_rest : ∀ w ∈ rest, vo M' av (w &&& M') := fun w hw =>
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
        · rw [v2]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vf M' a = true ∨ vf M' b = true ∨ vf M' z = true
      · have hz_in : vo M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vr M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h0]; left; simp
              · rw [v2, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v2, h1, Nat.or_comm, var (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vr M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h0]; left; simp
              · rw [v2, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v2, h1, var (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vr M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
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
        · have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' (insert (z &&& M') av) (w &&& M') := by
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
        rw [hzeq, Bool.eq_iff_iff, vr, vr, vbc hsub]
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
      · have hz_in : vo M' av (z &&& M') := by
          rcases (vr M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vb5 hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vo M' (insert (z &&& M') av) (w &&& M') := by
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
theorem vc2 (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vc7 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v4 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vc2, vc7]
lemma v3 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vc2, vc7]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v4, v4, v4]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v4, v4, v4]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v3, v3, v3]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v3, v3, v3]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v4, v4]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v3, v3]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vau (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcb (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vau M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vau, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem veo (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbv (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vfl (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vel (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vfl ls a b s = true := by
  unfold vfl; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vel ls a s = true := by
  unfold vel; simp only [brec]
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
theorem vbk (d : Bool) : vx d [] = 0 := rfl
theorem van (d : Bool) (w : W) (ws : List W) : vx d (w :: ws) = (wsep d w) ||| vx d ws := rfl
theorem vdv (d : Bool) (l1 l2 : List W) : vx d (l1 ++ l2) = vx d l1 ||| vx d l2 := by
  induction l1 with
  | nil => simp [vbk]
  | cons x xs ih => simp [van, ih, Nat.or_assoc]
theorem vca (d : Bool) (ws : List W) (r : ℕ) :
    (vx d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbk]
  | cons w ws ih => simp [van, ih]
def vbo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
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
def vcn (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbo m60 ws 0 0) true (Nat.beq (vx false ws) m60)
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
def va0 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vc8 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va0 cell z ws = true := by
  unfold va0; simp only [brec, memW_eq]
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
theorem vhd (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vb7 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vco (target : ℕ) (ws : List W) : vb7 target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vb7]; rfl
    | cons _ _ => simp [vb7]
def vbm (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vck (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vhc (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vci (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vcn m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vx false c) m60))
    chkT
def vjc (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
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
            (vci m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vci m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vci m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vci m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vjd (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vjc m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va0 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vjd cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vfl ls a.tt b.tt tt)
def vgm (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vgn (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vgm cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vje (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vx d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vci m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vci m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vjf (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vje m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va0 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vjf cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vel ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vfn (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vb7 target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vgn cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vgn cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vx false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vex (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vb7 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbm target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vck cell target ngoal ws)
            (fun k2 _ => vfn cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb0 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vx false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vcn m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem ve4 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vci m60 chkT chkS next ls pz c = (vb0 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vci vb0; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vx false c) m60 <;> cases vcn m60 c <;> simp
def va8 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vfl ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va0 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (vx d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb0 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb0 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb0 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb0 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    va8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    va8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbb cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vam (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbb cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vam cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vb8 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vel ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va0 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vx d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb0 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb0 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vfb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vb8 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vfb cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vfa (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vx false st0.ws) m60 then vam cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vam cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vfb cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vcz {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vg9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (va8 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vjd vjc va8 rOfW
  simp only [veo, brec, vhd, vbv, ve4]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vfl ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va0 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vcz, hd, Bool.and_assoc]
  · cases vfl ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va0 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vcz, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vgm cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbb cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vgm cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [veo, brec, brec, ih, vg9, vg9]
    simp only [vbb, List.any_append]
    cases (va8 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (va8 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vgn cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vam cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vgn cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vgm cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [veo, brec, ih, bInner_eq]
    simp only [vam, List.any_append]
    cases (vbb cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vb8 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vjf vje vb8
  simp only [veo, brec, vhd, vbv, ve4]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vel ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va0 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vcz, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vfb cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vfb, List.any_append]
    cases (vb8 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vfc (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vfn cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vb7 target st0.ws || (vfa cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vfn vfa
  simp only [veo, vbv, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vx false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va5 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vx (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vcn m60 l else true)
end FastEval
section Soundness
def vcy (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vcy w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vcy w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vcy w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vcy w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vaa {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vcy w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vat hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbs]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := ve9 ha1 hb1
  refine ⟨h1, fun he => (vr _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vaw {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v4, v3]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbj {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v4, v3]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va4 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v4, v3]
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
  · refine ⟨vat ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbs]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve9 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vp]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vaf ha.hb.1, fun l hl => ?_⟩
    rw [vaq]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vej u1 v1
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
  · rw [v2, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vaf ha.ha.1, fun l hl => ?_⟩
    rw [vaq]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vej u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v2, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vat ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbs]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve9 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v2]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, var (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, var (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v4, v3]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbc (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbc (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vaq, vbs]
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
lemma vc6 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vx true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vca, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va4 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va4 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vaj {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vx false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v7 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vca, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbt (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vc6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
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
    ∀ (zs : List ℕ) (s : Finset ℕ), vl (bopM M) (uopM M) target zs s → s.card = zs.length →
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
        obtain ⟨w, hw, hd⟩ := vbt (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vc6 M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vc6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vc6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
        ⟨hpr.2.1, hpr.2.2.2⟩ (vc6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vcr {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vx true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, v9, v9]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vca, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va4 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va4 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va4 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbo (2 ^ pairs.length - 1) ws r0 sA = true := by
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (vx true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, veo, brec]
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
        rw [v9, Nat.testBit_lor, vw, vbj hwf_w]; simp [h1, h2, hlt]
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
          · subst huw; right; left; rw [v9, Nat.testBit_lor, vw, vbj hwf_w]; simp [hr, hu1, hu2]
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
            · subst huw; right; left; rw [v9, Nat.testBit_lor, vw, vbj hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vcr rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
              · subst huw; right; left; rw [← heq_s, v9, Nat.testBit_lor, vw, vbj hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vcr rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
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
            have hsuf := vcr rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vcr rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma va7 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vcn (2 ^ pairs.length - 1) ws = true := by
  unfold vcn; rw [brec]
  by_cases h0 : Nat.beq (vx false ws) (2 ^ pairs.length - 1) = true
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
lemma vbn {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbm target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vai hnd h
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
          · simp only [vbm, vbv, Bool.or_eq_true, Nat.beq_eq, v9]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vai hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbm, vbv, hx, hae]
lemma vcc {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vck M target (M ^^^ target) ws = true := by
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
      | nil => simpa [vck, vbm] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbm, vbv, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vck, veo, vbv, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbm] at hr1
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
            simp [vck, vbv, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vck, veo, vbv, Bool.or_eq_true, Nat.beq_eq, vw, v9, vdw]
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
            simp only [vck, veo, vbv, Bool.or_eq_true, Nat.beq_eq, vw, v9]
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
def vk (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vk ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vk]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vaa hwf_w).2 l hl
    simp only [vk, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vk at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbe (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vag (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vo M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vk ws l = 32 + u + k
lemma va1 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbe avM_fn lanes k pz ws)
    (htr : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vj lanes.length = vj lanes.length := by
  rw [vac lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vo (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vah hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vda hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb1 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vx d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vx d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbb cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbb, List.mem_append, List.reverse_nil, vbk, v9, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbb, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, van, v9, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vx d l0)) (vx d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ va8 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vx d l0)) (vx d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vam cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vam, List.mem_append, List.reverse_nil, vbk, v9, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vam, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, van, v9, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vb8 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vx d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vfb cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vfb, List.mem_append, List.reverse_nil, vbk, v9, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vfb, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, van, v9, Nat.or_assoc] using hc
lemma vdb {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vk l1 l = vk l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbe avM_fn lanes (k + 1) pz ws)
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
    vbe avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := vaa hwf_a
  have hbc_bl := vaa hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vaf hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vat (vat hwf_a.ha.1 hwf_b.ha.1) (vaf hwf_a.hb.1)
    · exact vat (vaf hwf_a.ha.1) (vat hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vaq, vbs]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vaq]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (vej h1 h2).1
  have hadd := vby lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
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
        (∀ w ∈ (nw :: a :: b :: r), vo M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vk (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vk ws l = ve a.c l + ve b.c l + vk r l := by
      rw [vdb hperm l]; simp only [vk, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vk (nw :: r) l = ve nw.c l + vk r l := by
      simp only [vk, List.map_cons, List.sum_cons]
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vaq, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcd hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vaq, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vo (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vr _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h0]; left; simp
            · rw [v2, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v2, h1, Nat.or_comm, var (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vr _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h0]; left; simp
            · rw [v2, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v2, h1, var (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vaq] at hpz0_eq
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
    have hsc : vk (nw :: b :: r) l = ve b.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vi lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vk (nw :: a :: r) l = ve a.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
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
    have hsc : vk (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbe avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbe avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vaa hwf_a
  have hsub0 := vi lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vag (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vo M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vk (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vk ws l = ve a.c l + vk r l := by
      rw [vdb hperm l]; simp only [vk, List.map_cons, List.sum_cons]
    have hsum_nwr : vk (nw :: r) l = ve a.c l + vk r l := by
      simp only [vk, List.map_cons, List.sum_cons, hnw_c]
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
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vce hr_av ha' hz', ?_, by omega⟩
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
      have hz_in : vo (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbc (hL_sub _ hmem)]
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
  · have hsa := vi lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vk (nw :: a :: r) l = ve a.c l + vk (nw :: r) l := by
      simp only [vk, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma ve6 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbe avM_fn lanes (k + 3) pz ws)
    (hpor : vba (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vfa M (2 ^ pairs.length - 1) (vj lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbe avM_fn lanes (k + 2) c.pz c.ws ∧
        vba (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vn hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vn htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v7 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vac lanes.length pz hinv.1).mp (va1 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vj lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb0 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb0; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := va7 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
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
            (cws.map W.tt).toFinset = insert z rest → vx d cws = m60) →
          ∃ c ∈ vam M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbe avM_fn lanes (k + 2) c.pz c.ws ∧
              vba (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : va0 M z ws = true :=
          vc8 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vfl ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbe avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va1 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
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
        have hcut : vx d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) (vx d post) = vx d r := by
          simp [r, vdv, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ va8 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) r post isOr := by
          unfold va8
          have hpor' : vfl ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vw, v9, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vw, v9, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va0 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vw, v9, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) (vx d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vx d r := by
            rw [hbase_cut, v9, Nat.or_comm]; cases d <;> rfl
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
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vw, v9, vdw] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| vx d r) m60 = true := by simpa [Nat.beq_eq, van] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vx d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, v9, ← hcut, van, van]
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
              rw [Nat.beq_eq, v9, ← hcut, van, van]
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vam M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vam M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vfa; simp only [vhc]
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
          exact vaj hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vfm hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vfi M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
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
        obtain ⟨l0, l1, post, hws | hws⟩ := vfm hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v8 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vfi M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v8 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va0 M z ws = true :=
        vc8 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vel ls a.tt z = true := porOk1_of ls a.tt z (by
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
      have hcpz_gd : cpz &&& gd = gd := va1 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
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
      have hcut : vx true cws = m60 := v8 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vx true l0)) (vx true post) = vx true r := by
        simp [r, vdv]
      have hun : ⟨z, cpz, cws⟩ ∈ vb8 M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vx true l0)) r post := by
        unfold vb8
        have hpor' : vel ls a.tt (Nat.xor M a.tt) = true := by simpa [vdw, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va0 M (Nat.xor M a.tt) ws = true := by simpa [vdw, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vx true l0)) (vx true post)) a.s1 = wsep true nw ||| vx true r := by
          rw [hbase_cut, v9, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| vx true r) m60 = true := by simpa [Nat.beq_eq, van] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vfb M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vfb M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vfa; simp only [vhc]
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
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbe avM_fn lanes k pz ws →
      vba (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vex M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vex, vco, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbn hnd (vn hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcc hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vn hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vfn M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vex M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws = true
        have hst := vfc M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vex M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vco, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := ve6 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vao (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vao tt rest
def vap (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vap tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vcy (vao tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vao], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vao
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vv]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vao tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vw] using he
      | succ l =>
        rw [vu]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vao tt rest) / 64 =
            vao tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vcy (vap tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vap], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vap
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vv]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vap tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vw] using he
      | succ l =>
        rw [vu]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vap tt rest) / 64 =
            vap tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vdo {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vk ws l ∧ vk ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vk, vcp], by simp [vk]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vaa hwf_w
    have hadd := vby lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vk rest l ∧
      ve w.c l + vk rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vg : ℕ := 9580529057
lemma vfj : vd = 2 ^ NM - 1 := by decide +kernel
lemma vab (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vfj, Nat.testBit_two_pow_sub_one]
def vgl : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vc5 : List (List Bool) := vgl.map oneRow
def vbq : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbq.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vch (M k : ℕ) : Prop := ¬ vbg (bopM M) (uopM M) (vg &&& M) k (avM M)
def vdu (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vao w.tt lanes) && Nat.beq w.b (vap w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vao w lanes
  let b := vap w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va6 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va6 xs acc else va6 xs (x :: acc)
lemma vdm {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vdu M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vdu at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vw, v9, vdw] at h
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
theorem vae (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vc2, getD_map_row]
theorem ven {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vem {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem vek (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vf7 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vae, vae, vek]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (ven h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vem (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vae, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (ven h)]; exact hi)
  · rw [vem (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vae, vem (by omega)]; rfl
lemma vfk {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vab]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vgp {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vab]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vf9 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vb6 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vae, vek]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (ven h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vo vd av (beh W i))
    (g : Gate) (hg : vf9 g) :
    ∃ z, (vo vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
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
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vb6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vb6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vb6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vb6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vb6 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vb6 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vae, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vb6 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vfk (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vfk (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vb6 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vgp (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vgp (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vb6 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vae, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vep (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vep gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vep]
  | cons g gs ih => intro W; show vep gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vf9 g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vo vd av (beh W i)) → ∀ o, beh (vep gs W) o = vg →
      vbg (bopM vd) (uopM vd) vg gs.length av := by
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
    · have hinv' : ∀ i, vo vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vf7 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vo vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vf7 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vo vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vf7 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vc5.length = NM := by decide +kernel
lemma vhb : ∀ w ∈ vc5, w.length = 12 := by decide +kernel
lemma vbz : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vc5 i
    Nat.beq x 0 || Nat.beq x vd || (vbq.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vgl.map (fun p => (9580529057 : ℕ).testBit (6 * p.1.val + p.2.val))) = vg := by decide +kernel
def vas (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vas i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vas]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vas, if_pos h] using h
    · simp only [vas, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vas, if_pos h] using h.symm
    · simp only [vas, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vas
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vm : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vas i j (vm xs w)
def vb9 : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vb9 xs)
theorem vav (xs : List (Nat × Nat)) (w k : Nat) :
    (vm xs w).testBit k = w.testBit (vb9 xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vm xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vb9 xs).surjective k
  simpa only [vav] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a &&& b) = vm xs a &&& vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vav, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a ||| b) = vm xs a ||| vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vav, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a ^^^ b) = vm xs a ^^^ vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vav, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vm xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vav]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbg (bopM m) (uopM m) g k s →
    vbg (bopM (vm xs m)) (uopM (vm xs m))
      (vm xs g) k (s.image (vm xs)) := by
  let f := vm xs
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
def vbf (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbg (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def vc9 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vc9 xs (am / 2) else vc9 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vc9 vbq am
theorem subRefute_of_all {M k : ℕ} (h : vbf M vbq k) : vch M k := h
def vc4 (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vba (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vc4 M A K []) :
    vbf M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vcx hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vc1 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbh (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vau M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va6 raw []).map (mkW pairs lanes)
def vcm (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vau M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vdu M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vdl (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vau M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vcm M target ngoal m60 guard binit K lanes inpw A =
      (vdl M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdu M (vau M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcj : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va6 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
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
theorem vcw : ∀ (xs acc : List ℕ), acc.Nodup → (va6 xs acc).Nodup := by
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
theorem vcq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbh M target lanes A).map W.tt =
      va6 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem ve5 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vdu M pairs lanes (mkW pairs lanes y) = true := by
  have e : vdu M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vao y lanes) (vao y lanes) && Nat.beq (vap y lanes) (vap y lanes) &&
      Nat.beq (Nat.lor (vao y lanes) (vap y lanes))
        (Nat.lor (vao y lanes) (vap y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbu {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbh M target lanes A) :
    ∃ x ∈ A, w = mkW (vau M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbh, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vcj _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vdl M target ngoal m60 guard binit K lanes = true) :
    vcm M target ngoal m60 guard binit K lanes (vbh M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcq]; exact vcw _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbu hw
    exact ve5 (by rw [vw, vw, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbh M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcq]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcj _ _ _).mpr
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
def vfp : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vfp n (Nat.div h 4096)
abbrev vgr (h : ℕ) : List (ℕ × ℕ) := vfp 96 h

theorem vbl : ∀ (L : List ℕ) (am : ℕ), (vc9 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vc9]
    split_ifs
    · exact (vbl xs (am / 2)).cons₂ x
    · exact (vbl xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbq.map (· &&& vd)).Nodup := by decide +kernel
def vha (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vax {Ms Ks K m : ℕ} (h : vha Ms Ks K (inpA m) = true) (hL : vbf Ms (inpA m) Ks) :
    vc4 vd (inpA m) K (inpA m) := by
  unfold vha at h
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
  have htr := vn hpor
  have hinv : ∀ w ∈ S, vo Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
        (· &&& vd)).Sublist (vbq.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbl vbq m)).map _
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
    (hchk : vcm M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbf p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vc1 M req l && va5 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vba (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    vc4 M A K req := by
  unfold vcm at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdw,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vau M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcb M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vdm (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vba (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbi K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdo hwf_l (by omega)
  have hsub_bi := vi lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbe (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va1 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vbk] at h1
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
          simp only [pairs, vau, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va5 m60 guard binit K l = true := by
    unfold va5
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va7 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc1 M req l = true := by
    simp only [vc1, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc1 M req l && va5 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vau vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vdl vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbh vd vg [] vbq).sublists.filter (va5 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vc4 vd (inpA m) K (inpA m)) : vbf vd vbq K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbq) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va5 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbh vd vg [] vbq).sublists.filter (va5 m60F 0 0 K)).map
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
abbrev root (a:Nat):=vc4 vd (inpA a) 14 (inpA a)
def vgo : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vgo,root a):vch vd 14 :=
 subRefute_of_all (coverTop (masks:=vgo) (by decide +kernel) ha)
theorem refute_core (main_refute:vch vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vf9 g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (9580529057 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vo vd (avM vd) (beh vc5 i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vc5 i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vc5 i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vhb (Nat.le_of_not_lt h))
  have hfin : beh (vep C.gates vc5) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vc5; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb1 (to_buildM C.gates hF vbz.1 vbz.2.1 12 vc5 (avM vd) vhb hX_len hinv C.output hfin) hs
  rw [← vbz.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vch vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (9580529057 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125379__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125379__k15_aux
namespace PEqualNP.Outside.V_meta_125379__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vfo (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vfo (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vfo (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vp,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v2,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbc sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vl (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vl (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vl]⟩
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
def Y (j:Nat):Nat:=9580529057+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vfj,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=9580529057 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=9580529057+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vq (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbg (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vei (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vba (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va2 {M K : ℕ} {A : List ℕ} (h : vei Q M A K []) :
    vq Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vcx hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vay (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vau M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vdu M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vay Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc1 M req l && va5 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vex M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vei Q M A K req := by
  unfold vay at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdw,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vau M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcb M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vdm (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vba (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbi K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdo hwf_l (by omega)
  have hsub_bi := vi lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbe (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va1 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vbk] at h1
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
          simp only [pairs, vau, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va5 m60 guard binit K l = true := by
    unfold va5
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va7 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc1 M req l = true := by
    simp only [vc1, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc1 M req l && va5 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vex M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vb2 (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vc1 M [] l && p l) = L.filter p := by
  have h : (fun l => vc1 M [] l && p l) = p := by
    funext l; simp [vc1]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : vay Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vex M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K := by
  refine va2 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vb2]; exact hRoots
def vbr (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vau M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vj lanes.length) &&
  Nat.beq binit (vy K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vay Q M target ngoal m60 guard binit K lanes inpw A =
      (vbr Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdu M (vau M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcu {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbr Q M target ngoal m60 guard binit K lanes = true) :
    vay Q M target ngoal m60 guard binit K lanes (vbh M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcq]; exact vcw _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbu hw
    exact ve5 (by rw [vw, vw, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbh M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcq]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcj _ _ _).mpr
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
    (hRoots : (((vbh M target lanes A).sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vex M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K :=
  prove_submatAV (vcu hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125379__k15_aux
namespace PEqualNP.Outside.V_meta_125379__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbg (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vm (vgr code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vgr code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vl (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vjb (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vjb d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vjb,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vo m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vah sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb1 hb (by omega))
lemma vak (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vn tr) hok
 have et:vg &&& vd=vg:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125379__k15_aux
namespace PEqualNP.Outside.V_meta_125379__k15_aux
abbrev vdx:=Nat × Nat × List Nat
def vhe (M T:Nat) (b:vdx):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vq T b.1 b.2.2 b.2.1
def vgb (M T:Nat) (b:vdx):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vau m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbr T m t (m ^^^ t) q 0 0 k [] &&
 (((vbh m t [] b.2.2).sublists.filter (va5 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vex m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vdx} (h:vgb M T b=true):vhe M T b:=by
 simp only [vgb,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vdx) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vl (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vdx} (h:vhe M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vo b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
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
  obtain ⟨n,hn,hv⟩:=vah hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb1 hv (by omega))
inductive vbd where
| leaf : vdx → vbd
| branch : Nat → vbd → vbd → vbd
def vaz (M T:Nat):vbd → Bool
| .leaf b => vgb M T b
| .branch _ l r => vaz M T l && vaz M T r
def vgz (x:Nat):vbd → vdx
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vgz x l else vgz x r
lemma goodPick {M T} (t:vbd) (x:Nat) (h:vaz M T t=true):vhe M T (vgz x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vaz,Bool.and_eq_true] at h
  simp only [vgz];split
  · exact il h.1
  · exact ir h.2
def vhw : vbd → List vdx
 | .leaf x => [x]
 | .branch _ a b => vhw a ++ vhw b
def vhx (f: vdx → Nat) (l:List vdx):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vdc (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vb7 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbm target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vck cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vfn cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbe avM_fn lanes k pz ws →
      vba (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdc f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vdc, vco, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbn hnd (vn hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcc hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vn hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vfn M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdc f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vn hpor) hle]
        dsimp only
        have hst := vfc M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdc f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vco, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := ve6 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vay Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc1 M req l && va5 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vei Q M A K req := by
  unfold vay at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdw,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vau M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcb M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbg (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vdm (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vba (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v7 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbi K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdo hwf_l (by omega)
  have hsub_bi := vi lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbe (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va1 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v8 hpairs hwf_l htr'
      rw [hl, vbk] at h1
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
          simp only [pairs, vau, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va5 m60 guard binit K l = true := by
    unfold va5
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v8 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va7 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc1 M req l = true := by
    simp only [vc1, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc1 M req l && va5 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdc f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vay Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K := by
  refine va2 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vb2]; exact hRoots
theorem vh {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbr Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : (((vbh M target lanes A).sublists.filter (va5 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K :=
  prove_submatAVX safe (vcu hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125379__k15_aux
namespace PEqualNP.Outside.V_meta_125379__k15_aux
section
variable {Q:Nat}
end
def ved (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ved x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ved x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ved x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ved x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [veo,vw] at h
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
def vcl (t:vbd) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vgz x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma v5 {M T} {t:vbd} (key:Nat → List W → Nat) (h:vaz M T t=true):
 Safe M T (vcl t key):=by
 intro k ws zs nd tr hl
 unfold vcl
 rw [veo]
 cases Nat.beq (key k ws) 0
 · let b:=vgz (key k ws) t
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
def vgq (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vga (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vgq (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:vbd):Nat → List W → Nat:=
 let a:=vhw t
 let col:=fun (i:Nat)=>vhx (fun b=>b.2.2.getD i 0) a
 stT (vhx (fun _=>1) a) fun rep=>
 stT (vhx Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vhx (fun b=>b.2.1) a) fun k=>vga rep m p q r s t k
end PEqualNP.Outside.V_meta_125379__k15_aux

namespace PEqualNP.Outside.V_meta_125379__k15_aux
abbrev vgA0 : List Nat := [15,240,3840,4369,8738,18568]
abbrev vgA1 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA2 : List Nat := [4103,8248,16832,585,1170,2340]
abbrev vgA3 : List Nat := [65551,131312,323584,4369,8738,17476,34952]
abbrev vgA4 : List Nat := [15,240,3840,61440,69905,139810,297096]
abbrev vgA5 : List Nat := [32775,65592,131520,265728,4681,9362,18724]
abbrev vgA6 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgN7 : Nat := 1048575
abbrev vgN8 : Nat := 8521760
abbrev vgN9 : Nat := 34359738367
abbrev vgNa : Nat := 537004064
abbrev vgNb : Nat := 16781377
abbrev vgNc : Nat := 637534208
abbrev vgNd : Nat := 1152921504606846975
abbrev vgNe : Nat := 9961472
abbrev vgNf : Nat := 2147491970
abbrev vcs : Nat := 9223372036854775807
abbrev vct : Nat := 34905131040
abbrev vdd : Nat := 8589967880
abbrev vde : Nat := 738197504
abbrev vdf : Nat := 4362092800
abbrev vdg : Nat := 537004032
abbrev vdh : Nat := 2181046400
abbrev vdr : Nat := 67125248
abbrev vds : Nat := 4294967295
abbrev vdy : Nat := 4294983940
abbrev vdz : Nat := 68719476735
abbrev vd0 : Nat := 67125504
abbrev vd1 : Nat := 67109124
abbrev vd2 : Nat := 16781376
abbrev vd3 : Nat := 1073745985
abbrev vd4 : Nat := 16515072
abbrev vd5 : Nat := 1056964608
abbrev vd6 : Nat := 67645734912
abbrev vd7 : Nat := 1090785345
abbrev vd8 : Nat := 2181570690
abbrev vd9 : Nat := 4363141380
abbrev vea : Nat := 8726282760
abbrev veb : Nat := 17452565520
abbrev vec : Nat := 68719476799
abbrev ves : Nat := 68157700
abbrev vet : Nat := 2233928386592
abbrev veu : Nat := 67125508
abbrev vey : Nat := 571097472
abbrev vez : Nat := 134251016
abbrev ve0 : Nat := 69810262081
abbrev ve1 : Nat := 1134416758816
abbrev ve2 : Nat := 137438957504
abbrev ve3 : Nat := 1167157362688
abbrev vff : Nat := 8589967368
abbrev vfg : Nat := 8590082080
abbrev vfh : Nat := 889412981
abbrev vfq : Nat := 8589967360
abbrev vfr : Nat := 4362092544
abbrev vfs : Nat := 34896742400
abbrev vft : Nat := 9294725504
abbrev vfu : Nat := 44023414784
abbrev vfv : Nat := 139620524162
abbrev vfw : Nat := 567208379408
abbrev vfx : Nat := 274878164992
abbrev vfy : Nat := 550812778496
abbrev vgc : Nat := 4294983684
abbrev vgd : Nat := 47983020800
abbrev vge : Nat := 8724185600
abbrev vgf : Nat := 2181046272
abbrev vgg : Nat := 50164067200
abbrev vgh : Nat := 1073745921
abbrev vgi : Nat := 36028797018963967
abbrev vg0 : Nat := 49392123904
abbrev vg1 : Nat := 9150170671482912
abbrev vg2 : Nat := 34359871520
abbrev vg3 : Nat := 27917287424
abbrev vg4 : Nat := 34368258080
abbrev vg5 : Nat := 279241048324
abbrev vg6 : Nat := 283604189704
abbrev vg7 : Nat := 549772328960
abbrev vg8 : Nat := 274894422016
abbrev vhh : Nat := 72057594037927935
abbrev vhi : Nat := 18446744073709551615
abbrev vhy : Nat := 18014398509481983
abbrev vgFullK : Nat := 14
abbrev vdp := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vdp) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vcf (d K : Nat) (A : List Nat) (L : List vdp) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v6 {d : Nat} {A : List Nat} {L : List vdp}
    (checked : vcf d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcf,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vjb
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vbw {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vc3 (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vau M T (List.range NM)).length-1
  let guard := vj L.length
  let init := vy K L
  (((vbh M T L A).sublists.filter (va5 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vdq (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vfa M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vex M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vf8 (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vb7 target s.ws) = true)
    (h2 : (L.flatMap (vfa cell m60 guard (k + 2))).all
      (fun (s : St) => !vdc f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdc f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vfn cell target m60 guard (k + 2) (vdc f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vfn cell target m60 guard (k+2) (vdc f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vfc]
  have hng : vb7 target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vfa cell m60 guard (k + 2) s).any (fun c => vdc f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vfa cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vbp (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdc f M T (M^^^T) bits guard K s.ls s.pz s.ws
def veg (f : vdx → Nat) (entries : List vdx) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def vad (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vgq (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vfe (tree : vbd) : Nat → List W → Nat :=
  let a := vhw tree
  let col := fun i => veg (fun b => b.2.2.getD i 0) a
  stT (veg (fun _ => 1) a) fun rep =>
  stT (veg Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (veg (fun e => e.2.1) a) (vad rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbx trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma v0 {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 47244823340 8590082336 [44,2816,180224,vdy,vdd] 8 := va (Q:=8590082336) (M:=47244823340) (A:=[44,2816,180224,vdy,vdd]) (K:=8) (target:=8590082336) (ngoal:=38654741004) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhl : vbd := (.branch 160 (.branch 80 (.branch 40 (.leaf (12885082156,5,[44,180224,vgc,vff])) (.leaf (12884951040,3,[49152,vfq]))) (.branch 120 (.leaf (13623279616,4,[180224,vfr,9328164864])) (.leaf (12884951040,3,[49152,4294983680])))) (.branch 240 (.branch 200 (.leaf (12885082112,4,[180224,4294983680,12884951040])) (.leaf (738377728,4,[180224,vdr,134250496]))) (.branch 280 (.leaf (12885082112,3,[180224,vfq])) (.leaf (201375744,3,[49152,vdr])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK1 : vaz 47983018028 9261170720 vhl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU1 : V 47983018028 9261170720 [44,180224,vde,4362092548,8724185096] 8 := vh (Q:=9261170720) (M:=47983018028) (A:=[44,180224,vde,4362092548,8724185096]) (K:=8) (target:=9261170720) (ngoal:=38721847308) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (v5 (marker5 vhl) vgTreeOK1) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU2 : V vgd 9261170944 [2816,180224,vde,vdf,vge] 8 := va (Q:=9261170944) (M:=vgd) (A:=[2816,180224,vde,vdf,vge]) (K:=8) (target:=9261170944) (ngoal:=38721849856) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU3 : V 47244643116 8589934880 [44,2816,4294967556,8589935112] 7 := va (Q:=8589934880) (M:=47244643116) (A:=[44,2816,4294967556,8589935112]) (K:=7) (target:=8589934880) (ngoal:=38654708236) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU4 : V 47982840620 9261023520 [44,2816,vde,4362076420,8724152840] 8 := va (Q:=9261023520) (M:=47982840620) (A:=[44,2816,vde,4362076420,8724152840]) (K:=8) (target:=9261023520) (ngoal:=38721817100) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(47244643116,8)]) (by decide +kernel) (bc (v0 rfl vgU3) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU5 : V 47983020844 9261170976 [44,2816,180224,vde,4362092804,8724185608] 10 := va (Q:=9261170976) (M:=47983020844) (A:=[44,2816,180224,vde,4362092804,8724185608]) (K:=10) (target:=9261170976) (ngoal:=38721849868) (m60:=vhh) (guard:=vgN8) (binit:=8788065) (lanes:=[(47244823340,9),(47983018028,9),(vgd,9),(47982840620,9)]) (by decide +kernel) (bc (v0 rfl vgU0) (bc (v0 rfl vgU1) (bc (v0 rfl vgU2) (bc (v0 rfl vgU4) vc)))) (by decide +kernel)
lemma vgU6 : V 323825683 319356929 [19,77824,4980736,17043457,34086914] 8 := va (Q:=319356929) (M:=323825683) (A:=[19,77824,4980736,17043457,34086914]) (K:=8) (target:=319356929) (ngoal:=4468754) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU8 : V 637692288 570573184 [2432,vgNc,33562752,vdg] 7 := va (Q:=570573184) (M:=637692288) (A:=[2432,vgNc,33562752,vdg]) (K:=7) (target:=570573184) (ngoal:=67119104) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU9 : V 41439881600 570573184 [2432,vgNc,40802189312,vdh,vfs] 8 := va (Q:=570573184) (M:=41439881600) (A:=[2432,vgNc,40802189312,vdh,vfs]) (K:=8) (target:=570573184) (ngoal:=40869308416) (m60:=vdz) (guard:=32) (binit:=32) (lanes:=[(637692288,8)]) (by decide +kernel) (bc (v0 rfl vgU8) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjg : V 637692288 570573184 [155648,vd0,vdg,vgNc] 7 := vb 0x1cf2122ce2db1de21a vgU8 rfl
set_option maxRecDepth 10000 in
lemma vjh : V 647653760 vey [155648,vgNe,vgNc,68174080,545392640] 8 := va (Q:=vey) (M:=647653760) (A:=[155648,vgNe,vgNc,68174080,545392640]) (K:=8) (target:=vey) (ngoal:=76556288) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(637692288,8)]) (by decide +kernel) (bc (v0 rfl vjg) vc) (by decide +kernel)
lemma vgj : V 203889 197665 [49,3136,4161,133152] 6 := va (Q:=197665) (M:=203889) (A:=[49,3136,4161,133152]) (K:=6) (target:=197665) (ngoal:=6224) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhn : V 872418612 805307680 [52,3328,vd1,536872992] 6 := va (Q:=805307680) (M:=872418612) (A:=[52,3328,vd1,536872992]) (K:=6) (target:=805307680) (ngoal:=67110932) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vf1 : V 212211 197793 [51,3264,4161,8322,133152] 8 := va (Q:=197793) (M:=212211) (A:=[51,3264,4161,8322,133152]) (K:=8) (target:=197793) (ngoal:=14418) (m60:=vdz) (guard:=2080) (binit:=2145) (lanes:=[(203889,7),(208050,7)]) (by decide +kernel) (bc (v0 rfl vgj) (bc (vb 18890242656425054 vhn rfl) vc)) (by decide +kernel)
def vgKey19 : Nat → List W → Nat := vga 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xb8e02e000000002eb80000e02eb80000002eb800000026980000002eb8000060269800000026980000a02aa800b8e000b80000002aa80000c02cb00088202288000000269800b8e02e000038e00e000000a02aa80038e00038000020228800b8e000b80000a02aa80000002aa800986026000038000e0000b8002e0000b0002c000030000c000000002aa8000000228800b8e02e00000000228800a8a02aa800a8a02a0000a8002a0000a000280000a8a02a000 0x2e0000000000b800000000b80000000208000000020800000002080000000098000000020800000000a800000000b8000000020800000000b0000000008800000000980000002e000000000e0000000000a80000000038000000008800000000b80000002a0000000000a800000026000000000e000000002e000000002c000000000c00000000020800000002080000002e00000000008800000000a80000002a000000002a0000000028000000002a000 0x820020000000002080000002e00000000082000000026100000000410000000269800000004100000002aa8000820000800000008a80000002c0000000022880000000208000820020000082002000000002a000008200008000000228800082000080000002aa800000002080008200200000800020000080002000020000800002000080000000008200000002200000820020000000002080000002a0000082002000008000200002000080000082002000 0x10400400000000041000002002080000002e10000000000000000008200000200208000000260000002002080010400010000000000000004004100008200208000000041000208008000020800800000020020800208000200000200208002080002000002002080000000820009840040000200008000020000800000000000000000000000000002a00000000000000208008000000000000000820020800208008000020000800000000000000208008000 0x2080080000000008200000400410000000000000000000000000002e000000400410000000000000008008200020800020000000000000008008200088000000000000000000b8402e000038400e0000008008200038400010000000000000b840001000008008200000000000000000000000000000000000000000000000000000000000000000000000000000000000b84004000000000000002080082000a80000000000000000000000000000a8002a000 0xb80000000000000000000080082000000000000000000000000000000000000000000000000000000000000000b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a800000000000000000000000000000000000000000000000 0x600000000050000000007000000000400000000030000000005000000000600000000040000000005000000000600000000030000000006000000000500000000040000000006000000000600000000050000000005000000000400000000050000000006000000000400000000040000000004000000000400000000030000000003000000000400000000030000000006000000000300000000070000000005000000000400000000030000000006
def vgTree19 : vbd := (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (45265100800,6,[172032,vgf,8724185088,45097328640])) (.leaf (42949836800,3,[163840,vfq]))) (.branch 120 (.leaf (45097328640,4,[172032,2147491840,vfq])) (.leaf (45265100800,5,[172032,vgf,8724185088,45097156608])))) (.branch 240 (.branch 200 (.leaf (45265103488,7,[2688,172032,vdh,vge,45097156608])) (.leaf (141440,3,[2176,8320]))) (.branch 280 (.leaf (49627193344,6,[188416,vgf,8724185088,49459249152])) (.branch 320 (.leaf (141440,3,[8320,139264])) (.leaf (174720,4,[8320,33280,172032])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (12884951040,3,[49152,vfq])) (.leaf (47244820480,3,[180224,vfq]))) (.branch 480 (.leaf (49392312320,4,[188416,2147491840,vfq])) (.leaf (15032442880,4,[57344,2147491840,vfq])))) (.branch 600 (.branch 560 (.leaf (40903008256,4,[155648,vgf,40869314560])) (.leaf (174720,4,[2688,8320,33280]))) (.branch 640 (.leaf (167946880,6,[172032,174720,33562752,134251008])) (.branch 680 (.leaf (49627007872,5,[2944,2181038208,8724152832,49459233024])) (.leaf (33695872,4,[2176,141440,33562752]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (15267267456,5,[896,2181038208,8724152832,15099494656])) (.leaf (167946880,5,[2688,172032,33562752,134251008]))) (.branch 840 (.leaf (15267323904,6,[57344,vgf,8724185088,15099551744])) (.leaf (49627193344,6,[188416,vgf,8724185088,49459421184])))) (.branch 960 (.branch 920 (.leaf (158080,4,[2432,8320,16640])) (.leaf (36540917888,5,[2176,141440,vdh,36507222016]))) (.branch 1000 (.leaf (201509632,6,[2816,180224,vd0,134251008])) (.branch 1040 (.leaf (174720,3,[8320,35456])) (.leaf (49627007872,6,[2944,2181038208,4362076416,8724152832,vg0])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (167946880,5,[2688,174720,33562752,134251008])) (.leaf (158080,4,[8320,16640,155648]))) (.branch 1200 (.leaf (100821376,6,[2432,158080,33562752,vd0])) (.leaf (191360,5,[8320,16640,33280,188416])))) (.branch 1320 (.branch 1280 (.leaf (158080,3,[8320,155904])) (.leaf (191360,4,[8320,33280,188672]))) (.branch 1360 (.leaf (235072384,7,[2944,188416,33562752,vd0,134251008])) (.branch 1400 (.leaf (191360,5,[2944,8320,16640,33280])) (.leaf (49627193344,6,[188416,vgf,vfr,8724185088,vg0]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK19 : vaz vgg vft vgTree19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU19 : V vgg vft [2944,188416,vg0,vdh,vdf,vge] 10 := vh (Q:=vft) (M:=vgg) (A:=[2944,188416,vg0,vdh,vdf,vge]) (K:=10) (target:=vft) (ngoal:=40869341696) (m60:=vhi) (guard:=vgN8) (binit:=8788065) (lanes:=[(45801974400,9),(41439881600,9),(771943296,9),(vgd,9)]) (v5 vgKey19 vgTreeOK19) (by decide +kernel) (bc (vb 0x804a10c31034d4124a04e25a461c65971e vgU6 rfl) (bc (vb 0x1de21a2db34c3884497e4820 vgU9 rfl) (bc (vb 0x1de21225835b3d54dc vjh rfl) (bc (vb 0x906111b14f18a1e229c2cd2d036441e vf1 rfl) vc)))) (by decide +kernel)
lemma vgU20 : V 46171074603 8590065697 [43,176128,vgh,2147491842,vff] 7 := va (Q:=8590065697) (M:=46171074603) (A:=[43,176128,vgh,2147491842,vff]) (K:=7) (target:=8590065697) (ngoal:=37581008906) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU24 : V 47256354860 vfg [44,180224,11534336,4296032260,8592064520] 7 := va (Q:=vfg) (M:=47256354860) (A:=[44,180224,11534336,4296032260,8592064520]) (K:=7) (target:=vfg) (ngoal:=38666272780) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU26 : V 47244820524 vfg [44,180224,vgc,vff] 6 := va (Q:=vfg) (M:=47244820524) (A:=[44,180224,vgc,vff]) (K:=6) (target:=vfg) (ngoal:=38654738444) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey28 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xddc0000002ec0002a828000003300001dc0000174340000077000070ff0000aa0a0001fc3c000383b800060660000ccc0000199800001d858000700f0000a1ba000183b8000155500000aaa0000e00e000181980000770000050050000a1ba0001541400005d8000000aa0000a0aa00002ec0000303000005d0d0000a01a00017434000055000005005 0x1c000000088000028000000022000004400000003400000110000000f0000000a0000003c000000380000060000000c00000018000008808000000f0000001a000003800000050000000a00000000e000000180000070000000050000001a000000140000058000000220000000a000006c000000300000000d0000001a00000034000005000000005 0x4440000002c0000028280000030000009c0000014000000022000010f100000a0000003c0000000380000202600004c4000001800000110580002002000001a00000808800011150000022a0000400400000180000011000001001000021a2000014000000088000000a0000000a000000880000101000000d000000800800003400000011000004004 0x5c400000000000022020000000000000000000034000000070000020220000220200004404000101100000000000000000000888000015810000400400008088000080b8000151100000a220000800800008088000022000000000000080880001101000001100000000000008088000000000000000000011010000000000011010000000000000000 0x88800000000000000000000000000000000000110100000000000040440000000000008808000202200000000000000000000000000000000000000000000000000101100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044040000000000015414000000000000000 0x11010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xa0000000c000000200000003000000060000001400000020000000600000008000000180000003000000030000000600000010000000200000004000000080000001400000020000000400000008000000100000002000000030000000800000010000000200000003000000080000000c0000001800000050000000600000018000000180000003
def vgTree28 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (20485,3,[5,16388])) (.leaf (2720,3,[160,544]))) (.branch 93 (.leaf (23821,6,[13,3328,17412,21765])) (.leaf (20493,3,[13,16388])))) (.branch 186 (.branch 155 (.leaf (23821,5,[13,3328,4353,17412])) (.leaf (24672,3,[96,8224]))) (.branch 217 (.leaf (2992,3,[432,544])) (.branch 248 (.leaf (20565,4,[5,80,16452])) (.leaf (170,3,[34,160])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (2992,4,[176,272,544])) (.leaf (21765,4,[5,1280,17412]))) (.branch 372 (.leaf (20701,4,[13,4305,16452])) (.leaf (20485,3,[5,4097])))) (.branch 465 (.branch 434 (.leaf (3808,4,[224,544,1088])) (.leaf (24678,4,[6,96,8226]))) (.branch 496 (.leaf (28679,4,[7,8194,16388])) (.branch 527 (.leaf (2730,4,[160,554,2594])) (.leaf (10922,4,[160,8746,10786]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (24814,5,[224,8226,8238,16452])) (.leaf (20701,4,[13,208,16452]))) (.branch 651 (.leaf (28687,4,[15,8194,16388])) (.leaf (15115,4,[4353,8715,11010])))) (.branch 744 (.branch 713 (.leaf (26208,4,[96,1536,8736])) (.leaf (26208,3,[96,9760]))) (.branch 775 (.leaf (24678,3,[96,8230])) (.branch 806 (.leaf (28791,6,[7,112,8226,16452])) (.leaf (32527,6,[15,3840,4353,8706,17412])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (21765,4,[5,1280,4353])) (.leaf (28927,6,[15,4337,8226,16452]))) (.branch 930 (.leaf (238,4,[34,68,224])) (.leaf (23821,5,[13,1280,3328,17412])))) (.branch 1023 (.branch 992 (.leaf (3808,3,[544,1248])) (.leaf (51,3,[34,48]))) (.branch 1054 (.leaf (21765,4,[1280,1285,17412])) (.branch 1085 (.leaf (187,3,[34,176])) (.leaf (28384,5,[224,8736,11808,17472]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK28 : vaz 65535 18473 vgTree28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi3 : V 65535 18473 [15,240,3840,4369,8738,17476] 10 := vh (Q:=18473) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=10) (target:=18473) (ngoal:=47062) (m60:=vgi) (guard:=545392672) (binit:=596256930) (lanes:=[(65295,8),(57582,8),(61152,8),(56797,8),(56589,7)]) (v5 vgKey28 vgTreeOK28) (by decide +kernel) (bc (vb 0x8408610708810a08c20d10e29009221f1203a22a4 vgU20 rfl) (bc (vb 0x4304404610704910a1cc04d10e2901d205f1213a22a41c27c5 vgU3 rfl) (bc (vb 0x900d210714910a1cc14d1032841c61df3613a212428e7c52a0 vgU3 rfl) (bc (vb 0xf0900d211514819615820324e2842c632126002222428d10710a78929f vgU24 rfl) (bc (vb 0xf0900d210714810a14c20310e28432112002222428d78929f vgU26 rfl) vc))))) (by decide +kernel)
lemma vi4 : V 647498150 570950048 [38,vgNe,vgNc,ves,545261600] 7 := va (Q:=570950048) (M:=647498150) (A:=[38,vgNe,vgNc,ves,545261600]) (K:=7) (target:=570950048) (ngoal:=76548102) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU31 : V 102261126 34095488 [6,24576,1572864,100663296,68174084] 6 := va (Q:=34095488) (M:=102261126) (A:=[6,24576,1572864,100663296,68174084]) (K:=6) (target:=34095488) (ngoal:=68165638) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi5 : V vgd 9261170944 [2816,vde,47244640256,vge,vfs] 7 := va (Q:=9261170944) (M:=vgd) (A:=[2816,vde,47244640256,vge,vfs]) (K:=7) (target:=9261170944) (ngoal:=38721849856) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhq : V 47983017984 9261170688 [180224,vde,vfr,34896740352] 6 := va (Q:=9261170688) (M:=47983017984) (A:=[180224,vde,vfr,34896740352]) (K:=6) (target:=9261170688) (ngoal:=38721847296) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey38 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x30c2001861800004d34800090092448001200024024911451411228a202248001248026024980000493009009244800120000618418008208226980926451450000000249004d300000980926451440001801800030030002288082245100044022880880451411001861004c00124c0260249800c30000000092401145000022020880440011008a2000 0xc000104100000013000000000240800020000000090000001100000022000000480000009800000130000002440001000000000180002002000000260004400000000090001300000000026000440000001800020020000000002200000044000000880000011000060000000004c000000980003000000000240004400000000088000001100022000 0x2080001800000000820800090082048000000020020800011000000220004000104000400410000041000100104480000000001800000820000410010441041000000004100082000001001044104000010010000300000020800820410000400008800000110000010410008000208004004100082000000008200104100002002080040001000820000 0x1801800004104000000000000000000024000010410410208200204800000002402490000000000900000000000000041041000000002080082044000000000000000410000008008204400000000000000000000022000000440000000208008004104100018600040001040020020800000000000000000000000000000000000000000000000 0x4d3400000000000000000000000001100000022000000000000000260000000000000000000000000000006180000000000209808200000000000000000000000000980820000000000000000000000000000000000000000000000000000000000000004c000000026000000000000000000000000000000000000000000000000000 0x2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x600000014000000280000003000000060000001000000028000000500000008000000180000001800000040000000600000014000000180000007000000080000000c000000200000005000000080000000c00000018000000400000008000000100000002000000040000000c00000014000000180000003000000060000000c000000180000003
def vgTree38 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (9052160,3,[139264,8519680])) (.leaf (8912930,3,[34,8388640]))) (.branch 93 (.leaf (8914978,3,[34,8390688])) (.leaf (9054208,3,[139264,8521728])))) (.branch 186 (.branch 155 (.leaf (2340,3,[36,2080])) (.leaf (1597440,3,[24576,1064960]))) (.branch 217 (.leaf (9963814,5,[38,1048836,8390688,vgNe])) (.branch 248 (.leaf (637536550,6,[38,vd1,536872992,vgNc])) (.leaf (1597696,4,[24576,1065216,1597440])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (9054242,4,[34,139264,vgN8])) (.leaf (9052194,4,[34,139264,8519712]))) (.branch 372 (.leaf (579338274,4,[34,545259552,570425344])) (.leaf (579340322,4,[34,545261600,570425344])))) (.branch 465 (.branch 434 (.leaf (100687872,3,[vdr,100663296])) (.leaf (100687872,3,[24576,vdr]))) (.branch 496 (.leaf (579477504,4,[139264,545390592,570425344])) (.branch 527 (.leaf (9963814,5,[38,1048836,8390688,9963552])) (.leaf (10117120,4,[155648,1064960,8519680]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (2340,3,[36,260])) (.leaf (579479552,4,[139264,545392640,570425344]))) (.branch 651 (.leaf (647498022,7,[38,ves,545261600,546834464,vgNc])) (.leaf (1065220,3,[16388,1064960])))) (.branch 744 (.branch 713 (.leaf (1597702,5,[6,24576,1065220,1597440])) (.leaf (603982080,3,[536872960,603979776]))) (.branch 775 (.leaf (9439524,4,[36,1048836,9437184])) (.branch 806 (.leaf (2342,3,[38,2080])) (.leaf (9963814,6,[38,1048836,9439524,vgNe])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (603982116,4,[36,536872992,603979776])) (.leaf (579477538,5,[34,139264,545390624,570425344]))) (.branch 930 (.leaf (579479586,5,[34,139264,545392672,570425344])) (.leaf (9439524,4,[36,8390688,9437184])))) (.branch 1023 (.branch 992 (.leaf (603982080,3,[67109120,603979776])) (.leaf (9439524,3,[36,9439264]))) (.branch 1054 (.leaf (10119424,5,[155648,1065216,8521728,10119168])) (.branch 1085 (.leaf (102260736,5,[68173824,100663296,100687872])) (.leaf (1597696,3,[24576,1064960]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK38 : vaz 647653798 571097504 vgTree38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU38 : V 647653798 571097504 [38,155648,vgNe,vgNc,68174084,545392672] 10 := vh (Q:=571097504) (M:=647653798) (A:=[38,155648,vgNe,vgNc,68174084,545392672]) (K:=10) (target:=571097504) (ngoal:=76556294) (m60:=vhh) (guard:=vet) (binit:=2443358906594) (lanes:=[(647498150,8),(102261126,7),(637692288,8),(10119590,8),(158118,7),(10119552,7),(637536678,7)]) (v5 vgKey38 vgTreeOK38) (by decide +kernel) (bc (v0 rfl vi4) (bc (v0 rfl vgU31) (bc (v0 rfl vjg) (bc (vb 0x610a41621cf2122582d035b1de2d521c4c9 vi5 rfl) (bc (vb 0x6109b14f1e221c2d036415e vhq rfl) (bc (vb 0x910e14f1981d10122942cd2d5 vgj rfl) (bc (vb 0x1e04d08711b1411d120b2c545a vgj rfl) vc))))))) (by decide +kernel)
lemma vcg : V 47244820524 vfg [44,180224,vgc,34359869472] 7 := va (Q:=vfg) (M:=47244820524) (A:=[44,180224,vgc,34359869472]) (K:=7) (target:=vfg) (ngoal:=38654738444) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU42 : V 30534647836 8992669696 [28,114688,469762048,4362092548,17448370192] 7 := va (Q:=8992669696) (M:=30534647836) (A:=[28,114688,469762048,4362092548,17448370192]) (K:=7) (target:=8992669696) (ngoal:=21541978140) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU43 : V 65431142460 9529458720 [60,1006632960,4362076164,17448304656,34896609312] 7 := va (Q:=9529458720) (M:=65431142460) (A:=[60,1006632960,4362076164,17448304656,34896609312]) (K:=7) (target:=9529458720) (ngoal:=55901683740) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU46 : V 208947 196641 [51,4097,8194,131104] 5 := va (Q:=196641) (M:=208947) (A:=[51,4097,8194,131104]) (K:=5) (target:=196641) (ngoal:=12306) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vji : V 65431388220 9529671712 [60,245760,1006632960,4362092548,17448370192,34896740384] 10 := va (Q:=9529671712) (M:=65431388220) (A:=[60,245760,1006632960,4362092548,17448370192,34896740384]) (K:=10) (target:=9529671712) (ngoal:=55901716508) (m60:=vhi) (guard:=vet) (binit:=2512061868194) (lanes:=[(47244820524,8),(30534647836,8),(65431142460,8),(47983017984,7),(60129771576,8),(30534647808,7),(26172555288,6)]) (by decide +kernel) (bc (v0 rfl vcg) (bc (v0 rfl vgU42) (bc (v0 rfl vgU43) (bc (v0 rfl vhq) (bc (vb 2235111459 vcg rfl) (bc (vb 17489324196 vhq rfl) (bc (vb 0x220630ce10215d31040145c vgU46 rfl) vc))))))) (by decide +kernel)
lemma vgk : V 40802347430 147872 [38,2432,155648,vgNf,vdy] 7 := va (Q:=147872) (M:=40802347430) (A:=[38,2432,155648,vgNf,vdy]) (K:=7) (target:=147872) (ngoal:=40802199558) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjj : V 4095 371 [7,56,448,585,1170] 7 := va (Q:=371) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=371) (ngoal:=3724) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU55 : V 4095 372 [7,56,448,585,1170] 6 := va (Q:=372) (M:=4095) (A:=[7,56,448,585,1170]) (K:=6) (target:=372) (ngoal:=3723) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU57 : V 32767 2972 [7,56,448,3584,4681,9362] 9 := va (Q:=2972) (M:=32767) (A:=[7,56,448,3584,4681,9362]) (K:=9) (target:=2972) (ngoal:=29795) (m60:=vhh) (guard:=vgN8) (binit:=9050209) (lanes:=[(29183,8),(32319,8),(32760,8),(32711,7)]) (by decide +kernel) (bc (vb 0x20030060c810900c18e0cf11225a29b01e3201a10e432c1ad0f1 vgk rfl) (bc (vb 0x30060c910800c19b11a0de24f28e0123212a026400500a18b0c11ad32c0f1 vgk rfl) (bc (vb 0x1e0710920c11021431841c52062472882c930a34b38c66c6ad31b64d vjj rfl) (bc (vb 0xdb11e1711841c52062472882c930a34b38c44f66c32d35264d vgU55 rfl) vc)))) (by decide +kernel)
def vgs : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (45,3,[9,40])) (.leaf (432,3,[48,144]))) (.branch 93 (.leaf (557,3,[40,521])) (.leaf (1456,3,[48,1168])))) (.branch 186 (.branch 155 (.leaf (1599,5,[7,56,521,1042])) (.leaf (2040,5,[56,448,584,1168]))) (.branch 217 (.leaf (365,4,[40,73,320])) (.branch 248 (.leaf (438,4,[6,48,146])) (.leaf (877,4,[40,320,585])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (1462,4,[6,48,1170])) (.leaf (872,4,[40,64,584]))) (.branch 372 (.leaf (1078,4,[2,48,1042])) (.leaf (45,3,[5,9])))) (.branch 465 (.branch 434 (.leaf (432,3,[144,384])) (.leaf (2040,5,[56,64,584,1168]))) (.branch 496 (.leaf (557,3,[5,8,521])) (.branch 527 (.leaf (1599,5,[2,56,521,1042])) (.leaf (45,3,[5,8,9]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (557,4,[5,45,521])) (.leaf (1456,4,[384,432,1168]))) (.branch 651 (.leaf (63,4,[7,9,18])) (.leaf (1456,3,[16,384,1168])))) (.branch 744 (.branch 713 (.leaf (504,4,[72,144,448])) (.leaf (432,3,[16,144,384]))) (.branch 775 (.leaf (1599,6,[56,63,521,1042])) (.branch 806 (.leaf (2040,6,[56,504,584,1168])) (.leaf (1991,4,[7,448,577,1154])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (63,4,[9,18,56])) (.leaf (877,4,[5,8,320,585]))) (.branch 930 (.leaf (504,4,[56,72,144])) (.leaf (45,3,[9,13,40])))) (.branch 1023 (.branch 992 (.leaf (365,4,[5,8,73,320])) (.leaf (1462,4,[6,16,384,1170]))) (.branch 1054 (.leaf (557,3,[40,521,525])) (.branch 1085 (.leaf (1599,5,[7,63,521,1042])) (.leaf (438,4,[6,16,146,384]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK61 : vaz 2047 1697 vgs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdt : V 2047 1697 [7,56,448,585,1170] 8 := vh (Q:=1697) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1697) (ngoal:=350) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (v5 (vfe vgs) vgTreeOK61) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi6 : V 49392126894 8589935008 [46,2944,2147483778,4294967556,8589935112] 8 := va (Q:=8589935008) (M:=49392126894) (A:=[46,2944,2147483778,4294967556,8589935112]) (K:=8) (target:=8589935008) (ngoal:=40802191886) (m60:=vds) (guard:=32) (binit:=32) (lanes:=[(47244643116,8)]) (by decide +kernel) (bc (v0 rfl vgU3) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU69 : V 49392315264 8590082432 [2944,188416,2147491968,4294983936,8589967872] 8 := va (Q:=8590082432) (M:=49392315264) (A:=[2944,188416,2147491968,4294983936,8589967872]) (K:=8) (target:=8590082432) (ngoal:=40802232832) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(45097331328,8)]) (by decide +kernel) (bc (vb 39983746016647137 vgU3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjk : V 45097331370 8590065824 [42,2688,172032,vgNf,vdd] 8 := va (Q:=8590065824) (M:=45097331370) (A:=[42,2688,172032,vgNf,vdd]) (K:=8) (target:=8590065824) (ngoal:=36507265546) (m60:=vds) (guard:=32) (binit:=32) (lanes:=[(45097159338,8)]) (by decide +kernel) (bc (vb 1125947361 vgU3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi7 : V 49392315310 8590082464 [46,2944,188416,vgNf,vdy,vdd] 10 := va (Q:=8590082464) (M:=49392315310) (A:=[46,2944,188416,vgNf,vdy,vdd]) (K:=10) (target:=8590082464) (ngoal:=40802232846) (m60:=vgNd) (guard:=vgN8) (binit:=8788065) (lanes:=[(47244823340,9),(49392126894,9),(49392315264,9),(45097331370,9)]) (by decide +kernel) (bc (v0 rfl vgU0) (bc (v0 rfl vi6) (bc (v0 rfl vgU69) (bc (v0 rfl vjk) vc)))) (by decide +kernel)
lemma vi8 : V 352408917 285295873 [21,1344,86016,vgNb,veu] 7 := va (Q:=285295873) (M:=352408917) (A:=[21,1344,86016,vgNb,veu]) (K:=7) (target:=285295873) (ngoal:=67113044) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhz : V 822287473 822281249 [49,3136,200704,vgNb,vgNa] 7 := va (Q:=822281249) (M:=822287473) (A:=[49,3136,200704,vgNb,vgNa]) (K:=7) (target:=822281249) (ngoal:=6224) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi9 : V 872631604 805520672 [52,3328,212992,veu,vgNa] 7 := va (Q:=805520672) (M:=872631604) (A:=[52,3328,212992,veu,vgNa]) (K:=7) (target:=805520672) (ngoal:=67110932) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU77 : V 285283409 285279233 [17,1088,69632,vgNb] 5 := va (Q:=285279233) (M:=285283409) (A:=[17,1088,69632,vgNb]) (K:=5) (target:=285279233) (ngoal:=4176) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vfd : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x638e29000340128006a000000c710a02a02a000c71c50800638a103103148001200000c71c4001a81aa1031c400a00a00a000c71c5281a81aa4000d340202202294096500000a80a850150150004b2ca000440440018e38a502594048001248900034d0280a80aa4000d3440061860940d4000001861825035d40420638e2940940012812ca000031c7148001200140145010818e200001101148049200000c40c40000638a402490048001248000c40c4000a80a810004510a000a8014000500280280000000451000018601401451400006ba8000514500000aaa14000514000069a000009650a00a00a9000240000088088500514000001248000031c40002802800004510000028a14000500280280000000c30 0x621000040000006a0000000310000002a000000c400000188000003108000200000000c4000080080000c400000000a00003100000280000000034000000220000250000008008000500000001280000000440000018800009400000104000002080000a8000000003400000060000d4000000001800000d40000000620009400000004a00000003100001200000005000000620000000110000120000004004000001880000900000012000000400400008008000044000000a8000000500000280000000011000000600000050000000208000014000000082000005000000410000000410000a0000000240000008008000014000001040000001040000800800000410000008200000500000280000000820 0x2082900000000800420000008200000a000000031000000620000310004800000000003100000201a810004400000a00a000041040800800800008200002002004004100000200a8100100100002082000400400000620000250000000120000003400080080a80000d3400001800040040000000600000350000000188004004000001280000000c40080002000001400008008200000100100048000000c40800000020a00248004000104000080080000a800010000410200008010000400200200000000041000010400001400000004100000104100000a8004000104000068000000820020020028000200000088000000500000001200000020800002800000004400000028004000100080080000000c00 0x4104090002400200008000000c30020020020000410408004308100102100000000000041040002800010010400800800800082080200201a80000d0000022022100104000002800040040150004b0400000000000008208100104008000248100004d0200200204000d044004104010010000001041001001040000620001001000008008200000104100000000100104010018c0000000000400410000000000000004100000000000000000000c40000000000000000000000000000000000000000000000000000000000400410400006a0000050000000000000000000000000000000940000000000000000000000000100104000000000000031000000000000000000000000000000000000000000000000 0x6200000000000000000000000c4008008008000c6080000000000000000000000000008208000100100000000000000000000c71010010010040001040000000080096000000000000000000000000000000000000104100400410000000000000000002802802a000082000000000000000000000000040041000200208200000000200208000020820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x6388000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e2021021840000000000000000000000000000000000000000000000000000000200208004004104000000001001040000031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xc000000140000002000000050000000a0000001800000020000000400000006000000180000002800000050000000a000000180000002800000050000000a000000180000002000000040000000a0000000c000000300000006000000080000001000000028000000500000008000000100000002000000060000000c000000100000003000000060000000600000010000000200000003000000080000000c0000002000000030000000600000010000000180000003000000060000000c0000001800000030000000600000010000000200000004000000060000000c000000180000004000000060000000c0000001800000040000000600000010000000180000003000000060000000c000000180000003
def veh : vbd := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (3120,3,[2080,3072])) (.leaf (83906560,3,[20480,16781312]))) (.branch 93 (.leaf (83886400,3,[320,16777280])) (.leaf (325,3,[65,320])))) (.branch 186 (.branch 155 (.leaf (1105,3,[65,1088])) (.leaf (20485,3,[4097,20480]))) (.branch 217 (.leaf (3185,4,[65,2080,3136])) (.branch 248 (.leaf (2340,3,[2080,2304])) (.leaf (83906880,4,[320,20480,vd2])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (69649,3,[4097,69632])) (.leaf (603982080,3,[2304,536872960]))) (.branch 372 (.leaf (83906565,3,[20480,16781313])) (.leaf (2405,4,[65,2080,2368])))) (.branch 465 (.branch 434 (.leaf (3380,3,[2080,3328])) (.leaf (83886405,3,[320,16777281]))) (.branch 496 (.leaf (1365,3,[65,1344])) (.branch 527 (.leaf (20805,4,[320,4161,20480])) (.leaf (3445,4,[65,2080,3392]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (83906885,4,[320,20480,vgNb])) (.leaf (3120,3,[48,2080]))) (.branch 651 (.leaf (1105,3,[17,65])) (.leaf (83906560,3,[20480,vdr])))) (.branch 744 (.branch 713 (.leaf (83886400,3,[320,67109120])) (.leaf (83887424,3,[1344,16777280]))) (.branch 775 (.leaf (16778321,3,[1088,16777281])) (.branch 806 (.leaf (86037,3,[4097,86016])) (.leaf (200753,4,[4097,131104,200704])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (603982116,3,[2304,536872992])) (.leaf (604129536,3,[2304,537020416]))) (.branch 930 (.leaf (3185,4,[49,65,2080])) (.leaf (200753,3,[4097,200736])))) (.branch 1023 (.branch 992 (.leaf (604129536,4,[2304,147456,vdg])) (.leaf (69649,3,[17,4097]))) (.branch 1054 (.leaf (553851968,4,[3136,vd2,537073664])) (.branch 1085 (.leaf (83906880,4,[320,20480,vd0])) (.leaf (603982080,3,[2304,67109120])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (203889,6,[49,3136,4161,133152,200704])) (.leaf (620910912,6,[2368,151552,vd2,vd0,vdg]))) (.branch 1209 (.leaf (620908544,4,[151552,16781312,vdr])) (.leaf (553852017,6,[49,3136,200704,vgNb,vgNa])))) (.branch 1302 (.branch 1271 (.leaf (620977472,6,[3392,217088,vd2,vd0,vdg])) (.leaf (199728,4,[48,3072,133152]))) (.branch 1333 (.leaf (620974080,4,[217088,16781312,vdr])) (.branch 1364 (.leaf (537070640,4,[48,3072,vgNa])) (.leaf (603983156,5,[52,3380,67112196,536872992])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (83972117,5,[86016,16781333,67125252,83906565])) (.leaf (603983156,4,[2080,3328,67109172]))) (.branch 1488 (.leaf (603982116,4,[2080,2304,67109156])) (.leaf (620910912,6,[2368,151552,vd2,vd0,553785408])))) (.branch 1581 (.branch 1550 (.leaf (203889,6,[49,3136,4161,133152,203840])) (.leaf (69649,3,[17,65552]))) (.branch 1612 (.leaf (153957,5,[2368,4161,153632])) (.branch 1643 (.leaf (83972117,4,[20480,16781313,67125269])) (.leaf (86037,4,[4097,16405,20480]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (620910912,6,[2368,vd2,vd0,537024512])) (.leaf (16846865,5,[17,65552,69649]))) (.branch 1767 (.leaf (603983156,5,[52,2080,3328,vd1])) (.leaf (620974133,5,[20480,16781313,67125301,537002016])))) (.branch 1860 (.branch 1829 (.leaf (203889,6,[3136,4161,133152,203840])) (.leaf (83906565,5,[5,20485,67125252]))) (.branch 1891 (.leaf (553851968,5,[3136,16778304,vd2])) (.branch 1922 (.leaf (217141,5,[4097,16437,20480,131104])) (.leaf (203889,6,[49,3136,4161,133152])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (603982080,3,[67109120,603979776])) (.leaf (553848881,4,[49,200704,16781345]))) (.branch 2046 (.leaf (553651313,4,[49,3136,16779361])) (.leaf (203889,6,[49,3136,4161,202784])))) (.branch 2139 (.branch 2108 (.leaf (83972117,5,[21,20480,16781313,67125252])) (.leaf (3185,5,[49,2080,3120,3136]))) (.branch 2170 (.leaf (620760384,4,[3392,16779328,67109120])) (.branch 2201 (.leaf (603983104,5,[67109120,603979776,603982080])) (.leaf (203889,6,[49,4161,133152,200704,203840])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK82 : vaz vfh 822297889 veh = true := by decide +kernel
abbrev vgP82 : List (Nat × Nat) := [(352408917,8),(822287473,8),(872631604,8),(872418612,7),(285283409,6),(889409589,8),(889412928,8),(352322901,7),(352407573,7)]
abbrev vi2 := vc3 vfh 822297889 10 [53,3392,217088,vgNb,veu,vgNa] vgP82
abbrev vi0 := vdq vfh vgNd vg1 10 vi2
abbrev vi1 := vbp (vcl veh vfd) vfh 822297889 vgNd vg1 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck82_0 : ((vi0.drop 0).take 15).all vi1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck82_1 : (vi0.drop 15).all vi1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved82 : vi2.all (vbp (vcl veh vfd) vfh 822297889 vgNd vg1 10) = true := vf8 (vcl veh vfd) vfh 822297889 67115092 vgNd vg1 7 vi2 (by decide +kernel) (vbw (xs:=vi0) (p:=vi1) (d:=0) vgCheck82_0 vgCheck82_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU82 : V vfh 822297889 [53,3392,217088,vgNb,veu,vgNa] 10 := vh (Q:=822297889) (M:=vfh) (A:=[53,3392,217088,vgNb,veu,vgNa]) (K:=10) (target:=822297889) (ngoal:=67115092) (m60:=vgNd) (guard:=vg1) (binit:=10007929395488930) (lanes:=[(352408917,8),(822287473,8),(872631604,8),(872418612,7),(285283409,6),(889409589,8),(889412928,8),(352322901,7),(352407573,7)]) (v5 vfd vgTreeOK82) (by decide +kernel) (bc (v0 rfl vi8) (bc (v0 rfl vhz) (bc (v0 rfl vi9) (bc (v0 rfl vhn) (bc (v0 rfl vgU77) (bc (vb 10455973992055231518 vi9 rfl) (bc (vb 10455973992055231518 vhz rfl) (bc (vb 102286878 vhn rfl) (bc (vb 1725076050073118 vhn rfl) vc))))))))) vgSolved82
def vgKey87 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1840060220008804d34c0000020c30000c38e020820800492492000249240038c38002698000000045100000924013cd380006180180061061809e60000030c3000259259400e3000000249650030c3000000030c0440451008a28a200045144022880880060001800008a2011000440000051400c30c0001860000030c0000228a2000011440008a2000 0x60000008800004c0000000030000000e00002080000001200000024000003800041000000000110000002400001380000000180000061801040000020830000002500008200000000940000003000000000c0000440000008800000110000208008000000180000082001000040000001400000c0000820000020800000002200000044000082000 0x104004002000080041040000000c3000003800200008000004800000090000104100006180000000041000001040010410000410010004104100186000003000000041041000c3000000041040020820000000208004004100082082000041040220000000400010000088001100000000004100041040001800000030000000208200000104000880000 0x1800060000000000820800000208200004104000000000082082000041040030c300026000000000000000000000020820000600000006000180820000000000000208209400e00000002082500300000000000000440000008800000000000000000000000000000000000000000000000000000c0000000000000000000002200000000000000000000 0x410400000000000000820800000000048000000000000003800000000000000000000000000001041000000000000000000009c000000000000025000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x4c00000000000000000000000000000000000000000000000000000000000000000000000000013800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80000000c0000003000000040000000c0000000c0000002800000040000000a000000140000001800000030000000c000000100000003000000050000000600000014000000200000004000000080000000c000000200000004000000060000000c000000180000003000000060000000c0000002000000030000000600000010000000180000003
def vgTree87 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (9052160,3,[532480,8912896])) (.leaf (141440,3,[2176,8320]))) (.branch 93 (.leaf (9054336,4,[2176,532608,8912896])) (.leaf (1597440,3,[1064960,1572864])))) (.branch 186 (.branch 155 (.leaf (1597440,3,[532480,1572864])) (.leaf (1597824,4,[384,532608,1572864]))) (.branch 217 (.leaf (325,3,[5,260])) (.branch 248 (.leaf (8912930,3,[524290,8912896])) (.leaf (2210,3,[130,2176])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (786435,3,[3,524290])) (.leaf (9052194,3,[532482,8912896]))) (.branch 372 (.leaf (141474,3,[2176,8322])) (.leaf (9054370,4,[2176,532610,8912896])))) (.branch 465 (.branch 434 (.leaf (8915106,4,[2176,524418,8912896])) (.leaf (195,3,[3,130]))) (.branch 496 (.leaf (1597824,4,[384,1065216,1572864])) (.branch 527 (.leaf (149861,4,[2368,16644,133157])) (.leaf (1859584,4,[1064960,1597440,1835008]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (9849189,5,[2368,1065220,8521765,9699328])) (.leaf (1597824,3,[1065344,1572864]))) (.branch 651 (.leaf (10379264,5,[1064960,1597440,8519680,10223616])) (.leaf (794819,6,[195,532610,786435])))) (.branch 744 (.branch 713 (.leaf (1597446,4,[6,1064964,1572864])) (.leaf (10381760,6,[2496,532608,1065216,8521728,10223616]))) (.branch 775 (.leaf (2340,3,[36,260])) (.branch 806 (.leaf (2210,3,[34,130])) (.leaf (10117120,5,[1064960,1597440,vgNe])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (1860032,5,[448,532608,1597824,1835008])) (.leaf (149796,4,[36,2304,16644]))) (.branch 930 (.leaf (9586980,5,[36,2304,1065220,9437184])) (.leaf (vgN8,3,[2080,8388640])))) (.branch 1023 (.branch 992 (.leaf (25031,6,[7,448,8322,16644])) (.leaf (8387,4,[3,195,8322]))) (.branch 1054 (.leaf (10119552,6,[2432,532608,1065216,8521728,vgNe])) (.branch 1085 (.leaf (8912930,3,[34,524290])) (.leaf (794627,4,[3,532482,786435]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK87 : vaz 10385895 672161 vgTree87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vja : V 10385895 672161 [39,2496,10223616,532610,1065220,vgN8] 10 := vh (Q:=672161) (M:=10385895) (A:=[39,2496,10223616,532610,1065220,vgN8]) (K:=10) (target:=672161) (ngoal:=9713734) (m60:=vcs) (guard:=vgN8) (binit:=8792225) (lanes:=[(162279,9),(1863687,8),(10385856,8),(10383399,9)]) (v5 vgKey87 vgTreeOK87) (by decide +kernel) (bc (vb 0x2204a09015c1a11c91cf2db32434c1d21de vgU2 rfl) (bc (vb 0x60430442142552d33243613a2 vgU3 rfl) (bc (vb 0x580951541a11c91cf2c332434c1d21c64a0 vgk rfl) (bc (vb 0x2204a08409515c2142ce32438645e4a15db vgU4 rfl) vc)))) (by decide +kernel)
lemma vh0 : V 60129775160 8590132256 [56,3584,60129542144,vdd,vg2] 7 := va (Q:=8590132256) (M:=60129775160) (A:=[56,3584,60129542144,vdd,vg2]) (K:=7) (target:=8590132256) (ngoal:=51539642904) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh1 : V 27917393946 8590000128 [26,vg3,2147491842,vff] 5 := va (Q:=8590000128) (M:=27917393946) (A:=[26,vg3,2147491842,vff]) (K:=5) (target:=8590000128) (ngoal:=19327393818) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjl : V 27917395584 8590001280 [1664,vg3,2147491968,8589967872] 5 := va (Q:=8590001280) (M:=27917395584) (A:=[1664,vg3,2147491968,8589967872]) (K:=5) (target:=8590001280) (ngoal:=19327394304) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh2 : V 357912597 285294593 [21,86016,5505024,17043457,68173828] 7 := va (Q:=285294593) (M:=357912597) (A:=[21,86016,5505024,17043457,68173828]) (K:=7) (target:=285294593) (ngoal:=72618004) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU100 : V 27917395610 8590001280 [26,1664,vg3,vgNf,vdd] 6 := va (Q:=8590001280) (M:=27917395610) (A:=[26,1664,vg3,vgNf,vdd]) (K:=6) (target:=8590001280) (ngoal:=19327394330) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhm : V 289738769 285278209 [17,69632,4456448,17043457] 5 := va (Q:=285278209) (M:=289738769) (A:=[17,69632,4456448,17043457]) (K:=5) (target:=285278209) (ngoal:=4460560) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh3 : V 369188886 302071808 [22,90112,33562626,67125252] 5 := va (Q:=302071808) (M:=369188886) (A:=[22,90112,33562626,67125252]) (K:=5) (target:=302071808) (ngoal:=67117078) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vee : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1d5dc00002bb800000660000eae00001f7e0000266400003130000008cc0001d5dc0003a83800004ee8000eae000019198000003b800075000000fbf0000154140001cdc000030300000fbf0000015dc00002bb8000757000007070000154000003ab8000055000000e0e0000017e00003ab8000075700000aaa00001d5c00003ab8000075700000eae0000001320001c1c0000004c800000ee0001554000002330000007f800009d0000133320003838000050050000e0e00001d400000189800001818000000bb000121320002664000075000000eae00001d5c000018980000006e800009990001d5c00000033000004c80000aa00000001dc00026640000303000000099000001980002a80000004c800006060 0x1c000003800000006000000e0000001e00002220000000300000000c0000445c000000380000006800000e000000018000000880000500000000f000000014000001c00000030000000f00000045c0000003800000700000007000001400000003800000500000000e0000001e0000003800000070000000a000004440000003800001110000000e000000012000001c000000088000000e00000140000003000000011000000d000000120000080800004004000000e0000044000000018000000180000002200000120000002400004400000000e0000001c000008880000004400000090000001c00000003000000480000880000000044000002400000030000000880000011000008800000004800002020 0x1c0000008b8000002200000ae0000023e000024000000202000000044000045c4000088080000048000088800001111000000198000440000000ae00000440400004440000202000001110000005c4000003800004440000010100001100000002b800001100000080800000022000008880000057000000aa0000045c0000009800004440000022200000011000008080000004800000022000111000000222000000440000088000011110000202000005000000020200001c0000000888000010100000008800010110000044400005500000022200000444000018000000006800000888000111000000022000000880000a00000000110000222000001010000000900000018000028000000044000006000 0x15c00000222000000000000222000004440000264000003030000000cc000111100002202000000888000c8c00001800000000380000550000002220000110100000ccc00000000000033300000111000000888000646000003030000000000002220000000000000c0c00000044000038000000111000008880000111000000888000070000000626000000000000000000000000000000880001400000000000000007800000000000120000003800000000000000808000000000000181800000000000000b0000120000002400000070000000888000011100000000000000000000000000001554000000000000000000000000000001c0000240000000000000000000000000000000000000000000000000 0x44440000000000000000000626000011100000000000000000000000000001c0000003803800004440000e0e00001901800000000000000000008880000140140001c0000000000000088800000000000000998000700000007000000000000002aa80000000000000000000006e00003a2000004440000000000001c0000003800000075000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000001c1c0000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x11110000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xe000000100000001800000060000000e000000140000002000000050000000c000000140000002800000060000000a000000140000002000000060000000a00000014000000180000007000000080000001400000028000000500000006000000180000001800000050000000a000000140000002800000050000000a00000018000000300000006000000060000000c000000180000004000000080000000c0000002000000030000000800000010000000180000004000000060000001000000018000000400000008000000100000002000000050000000c0000000c0000001800000030000000c0000000c0000001800000030000000800000010000000180000003000000060000000c000000180000003
def vdi : vbd := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (24672,3,[8224,24576])) (.leaf (2448,3,[144,2176]))) (.branch 93 (.leaf (43520,3,[8704,40960])) (.leaf (204,3,[136,192])))) (.branch 186 (.branch 155 (.leaf (153,3,[136,144])) (.leaf (24672,3,[96,8224]))) (.branch 217 (.leaf (39312,4,[144,34944,36864])) (.branch 248 (.leaf (238,4,[34,136,224])) (.leaf (43520,3,[34816,40960])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (2448,3,[144,272])) (.leaf (204,3,[12,136]))) (.branch 372 (.leaf (60128,6,[224,34944,43680,57344])) (.leaf (2457,3,[144,2184])))) (.branch 465 (.branch 434 (.leaf (221,3,[136,208])) (.leaf (25184,3,[8736,24576]))) (.branch 496 (.leaf (60128,6,[224,8736,34944,57568])) (.branch 527 (.leaf (60128,5,[224,8736,34944,57344])) (.leaf (59904,4,[34816,43520,57344]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (39312,4,[144,4368,36864])) (.leaf (37017,4,[144,32904,36864]))) (.branch 651 (.leaf (187,4,[34,136,176])) (.leaf (12336,3,[48,8224])))) (.branch 744 (.branch 713 (.leaf (25184,4,[96,8736,24672])) (.leaf (59904,3,[8704,57344]))) (.branch 775 (.leaf (57568,4,[224,8224,32896])) (.branch 806 (.leaf (40970,3,[32776,40960])) (.leaf (57568,4,[8224,32896,57344])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (39321,4,[144,34952,36864])) (.leaf (2512,3,[208,2176]))) (.branch 930 (.leaf (255,4,[34,136,240])) (.leaf (2252,3,[192,2184])))) (.branch 1023 (.branch 992 (.leaf (43680,4,[160,34944,40960])) (.leaf (238,4,[14,34,136]))) (.branch 1054 (.leaf (153,3,[17,144])) (.branch 1085 (.leaf (28784,3,[112,8224])) (.leaf (153,3,[9,136])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (60128,6,[224,8736,25184,57344])) (.leaf (60128,6,[8736,34944,57344,59904]))) (.branch 1209 (.leaf (60128,6,[224,608,8736,57344])) (.leaf (60128,5,[8736,8928,34944,57344])))) (.branch 1302 (.branch 1271 (.leaf (43680,5,[160,2720,34944])) (.leaf (60128,5,[224,2784,8736,34944]))) (.branch 1333 (.leaf (60128,5,[224,8736,57344,59520])) (.branch 1364 (.leaf (3056,5,[240,272,544,880])) (.leaf (57568,5,[224,32896,49344])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (43520,3,[2560,8704])) (.leaf (60128,6,[224,2784,34944,43680]))) (.branch 1488 (.leaf (43520,3,[2560,34816])) (.leaf (28784,5,[112,4112,12336,28672])))) (.branch 1581 (.branch 1550 (.leaf (60128,5,[224,34944,51392,57344])) (.leaf (2798,5,[14,224,546,614]))) (.branch 1612 (.leaf (2798,4,[558,738,2184])) (.branch 1643 (.leaf (64496,7,[240,4368,13104,34944,61440])) (.leaf (24672,3,[96,16448]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (29552,5,[112,4368,13104,28672])) (.leaf (43530,5,[10,8706,34824,40970]))) (.branch 1767 (.leaf (64496,6,[240,2784,8736,34944])) (.leaf (59904,4,[2560,34816,43520])))) (.branch 1860 (.branch 1829 (.leaf (238,5,[34,102,224])) (.leaf (51404,5,[12,34952,49152,51212]))) (.branch 1891 (.leaf (60128,6,[224,34944,51392,57568])) (.branch 1922 (.leaf (2525,5,[13,144,273,2184])) (.leaf (59918,5,[14,8706,34824,57358])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (60142,6,[8750,8930,34952,57344])) (.leaf (2252,5,[12,68,204]))) (.branch 2046 (.leaf (25184,4,[96,16448,24672])) (.leaf (39312,5,[34944,36864,39168])))) (.branch 2139 (.branch 2108 (.leaf (64496,7,[240,4592,8736,34944,61440])) (.leaf (60128,6,[224,2784,8736,25184]))) (.branch 2170 (.leaf (204,3,[12,68])) (.branch 2201 (.leaf (2798,4,[224,558,2184])) (.leaf (60142,7,[14,224,2784,8738,34952])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK109 : vaz 65535 11352 vdi = true := by decide +kernel
abbrev vgP109 : List (Nat × Nat) := [(61166,8),(30471,6),(30576,6),(4095,8),(56797,8),(65520,8),(3549,7),(65295,7),(4080,6),(52428,6),(3822,6),(56784,6),(60942,6)]
abbrev vhj := vc3 65535 11352 10 [15,240,61440,4369,8738,34952] vgP109
abbrev veq := vdq 65535 vgNd 0x20820820820820820820 10 vhj
abbrev ver := vbp (vcl vdi vee) 65535 11352 vgNd 0x20820820820820820820 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck109_0 : ((veq.drop 0).take 10).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck109_1 : ((veq.drop 10).take 7).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck109_2 : ((veq.drop 17).take 8).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck109_3 : (veq.drop 25).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved109 : vhj.all (vbp (vcl vdi vee) 65535 11352 vgNd 0x20820820820820820820 10) = true := vf8 (vcl vdi vee) 65535 11352 54183 vgNd 0x20820820820820820820 7 vhj (by decide +kernel) (vbw (xs:=veq) (p:=ver) (d:=0) vgCheck109_0 (vbw (xs:=veq) (p:=ver) (d:=10) vgCheck109_1 (vbw (xs:=veq) (p:=ver) (d:=17) vgCheck109_2 vgCheck109_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh4 : V 65535 11352 [15,240,61440,4369,8738,34952] 10 := vh (Q:=11352) (M:=65535) (A:=[15,240,61440,4369,8738,34952]) (K:=10) (target:=11352) (ngoal:=54183) (m60:=vgNd) (guard:=0x20820820820820820820) (binit:=0x249249248e38a28a4922) (lanes:=[(61166,8),(30471,6),(30576,6),(4095,8),(56797,8),(65520,8),(3549,7),(65295,7),(4080,6),(52428,6),(3822,6),(56784,6),(60942,6)]) (v5 vee vgTreeOK109) (by decide +kernel) (bc (vb 0x200408500608800a18b08c20e0101910923202223a3024 vh0 rfl) (bc (vb 0x200408500608800a18b08c20e0101910923202223a3024 vh1 rfl) (bc (vb 0x200408500608800a18b08c20e0101910923202223a3024 vjl rfl) (bc (vb 0x305501b0cf1011531991cd20525729d2d11e03620e33e42c744214a4441502cb20e2d21cc1c6 vh2 rfl) (bc (vb 0x304400504104f14a1911cd21b15029d2d91d53620571534421641e04632d220e1cc vh2 rfl) (bc (vb 0x202008e0c81061241920cc2052632910cb3040a239038a30730300d009 vh0 rfl) (bc (vb 0x304400504600904a18b1cc01b05019d1de3203623a306440744200e1d2008 vhn rfl) (bc (vb 0x202008e0c81061241920cc2052632910cb3040a239038a30730300d009 vgU100 rfl) (bc (vb 0x200408e0061011131991cd20525729d2d11e00a23a33e42c744320a2102cb2d21cc1c9 vhm rfl) (bc (vb 0x200408508814a19108d20e15029d2d90a02223971534431643a32d2 vhm rfl) (bc (vb 0xa04305b0cf10814219a10e20c00529d2113200220e33e420744420b150212009006 vh3 rfl) (bc (vb 0x240440a304610f04a1911ce21b05029d2da3031e24602d220c20d1c9 vh3 rfl) (bc (vb 0x202008e0c81061241920cc2052632910cb3040a239038a30730300d009 vjl rfl) vc))))))))))))) vgSolved109
lemma vdk : V 637536678 570425760 [38,vgNc,33554562,vd1] 7 := va (Q:=570425760) (M:=637536678) (A:=[38,vgNc,33554562,vd1]) (K:=7) (target:=570425760) (ngoal:=67110918) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh5 : V 203889 197665 [3136,4161,133152,200704] 7 := vb 0x904508704c14814b31b41e45a vdk rfl
set_option maxRecDepth 10000 in
lemma vgU118 : V 886050100 805307680 [52,13631488,872415232,ves,272630800] 8 := va (Q:=805307680) (M:=886050100) (A:=[52,13631488,872415232,ves,272630800]) (K:=8) (target:=805307680) (ngoal:=80742420) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(872418612,8)]) (by decide +kernel) (bc (vb 1159509597 vdk rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU121 : V 61203521145 8590132257 [3648,233472,61203283968,vd3,vdd,vg2] 10 := va (Q:=8590132257) (M:=61203521145) (A:=[3648,233472,61203283968,vd3,vdd,vg2]) (K:=10) (target:=8590132257) (ngoal:=52613388888) (m60:=vgNd) (guard:=vct) (binit:=35995916450) (lanes:=[(203889,8),(26843547225,8),(60129775160,9),(61203517497,9),(237177,9),(26843649625,9)]) (by decide +kernel) (bc (v0 rfl vh5) (bc (vb 0x2209f0e112414b1842012432e3 vgU3 rfl) (bc (vb 0x850e10a416220b2432062c43db41e45c2e3 vgU4 rfl) (bc (vb 0x609f0cc12401e2112500cd22245c685823 vgU4 rfl) (bc (vb 0x60870d810c01e21125528911b3053d745d vgU118 rfl) (bc (vb 0x2205f0e012414b1841c12422e331034d412 vjk rfl) vc)))))) (by decide +kernel)
lemma vh6 : V 20406154451 590977 [19,1216,77824,4980736,1074008129,2148016258] 8 := va (Q:=590977) (M:=20406154451) (A:=[19,1216,77824,4980736,1074008129,2148016258]) (K:=8) (target:=590977) (ngoal:=20405563474) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU124 : V 32767 924 [7,56,448,3584,4681,10532] 8 := va (Q:=924) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=924) (ngoal:=31843) (m60:=vhy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU126 : V 41876093415 147873 [39,2496,159744,vd3,vgNf,vdy] 8 := va (Q:=147873) (M:=41876093415) (A:=[39,2496,159744,vd3,vgNf,vdy]) (K:=8) (target:=147873) (ngoal:=41875945542) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU128 : V 65535 710 vgA0 8 := va (Q:=710) (M:=65535) (A:=vgA0) (K:=8) (target:=710) (ngoal:=64825) (m60:=vgi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU131 : V 65535 713 vgA0 7 := va (Q:=713) (M:=65535) (A:=vgA0) (K:=7) (target:=713) (ngoal:=64822) (m60:=vgi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU133 : V 37581109475 131233 [35,2240,143360,vd3,vgNf] 6 := va (Q:=131233) (M:=37581109475) (A:=[35,2240,143360,vd3,vgNf]) (K:=6) (target:=131233) (ngoal:=37580978242) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU135 : V vgN7 11369 vgA4 10 := va (Q:=11369) (M:=vgN7) (A:=vgA4) (K:=10) (target:=11369) (ngoal:=1037206) (m60:=0x7ffffffffffffffffffffff) (guard:=vet) (binit:=2442268121185) (lanes:=[(751479,9),(978670,9),(987135,9),(1048560,9),(855517,8),(1048335,8),(722807,7)]) (by decide +kernel) (bc (vb 0x850c60870c808b0cc20d24e0910d22132543973d809f0e02302630ab0ec271 vh6 rfl) (bc (vb 0x170410820c31301441851c622c2472882c931334a38b3cc42b44d44e4cf4f15d0418 vgU124 rfl) (bc (vb 0x804708c0c91021411061030ce24d29210f2530d41173d842029f2610e41112ac12b2700f128424b vgU126 rfl) (bc (vb 0x110520ab0ec1011421831c42052462872c830934a38b3cc48f4d05b05f14974d8 vgU128 rfl) (bc (vb 0x804708c0c91021411061030ce24d29210f2530d41173d84202ac2610e411112b2700f128424b vgk rfl) (bc (vb 0x1111521971d82052462872c830934a38b3cc48f4d04b04f1 vgU131 rfl) (bc (vb 0x804708c0cb10214110620e24d0d20912532143973d80a00df2702240ec0ab231249 vgU133 rfl) vc))))))) (by decide +kernel)
lemma ve7 : V 110619 65537 [27,4097,8194,32776] 5 := va (Q:=65537) (M:=110619) (A:=[27,4097,8194,32776]) (K:=5) (target:=65537) (ngoal:=45082) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU148 : V 26843648025 8590000129 [25,26843545600,vgh,vff] 5 := va (Q:=8590000129) (M:=26843648025) (A:=[25,26843545600,vgh,vff]) (K:=5) (target:=8590000129) (ngoal:=18253647896) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU153 : V 28998217755 8590524417 [27,7077888,28991029248,1074008065,2148016130,8592064520] 9 := va (Q:=8590524417) (M:=28998217755) (A:=[27,7077888,28991029248,1074008065,2148016130,8592064520]) (K:=9) (target:=8590524417) (ngoal:=20407693338) (m60:=281474976710655) (guard:=585610922974906400) (binit:=640511947003803875) (lanes:=[(110619,6),(7188480,6),(18258137105,6),(19332145170,6),(25776193560,6),(28991139840,6),(5058579,6),(6656025,6),(6922266,6),(20401172499,6)]) (by decide +kernel) (bc (v0 rfl ve7) (bc (vb 5635206842249998 ve7 rfl) (bc (vb 23377752026870755 ve7 rfl) (bc (vb 5644897230091235 ve7 rfl) (bc (vb 0x220560c210e3231173c5 ve7 rfl) (bc (vb 39226086677468472080 ve7 rfl) (bc (vb 19198592385164707 vgU148 rfl) (bc (vb 0x220560e012331034d484585 vh1 rfl) (bc (vb 19198593509754275 vh1 rfl) (bc (vb 9576750020440848 vh1 rfl) vc)))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU160 : V 65535 37914 [15,240,3840,4369,8738,17476] 9 := va (Q:=37914) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=37914) (ngoal:=27621) (m60:=vgNd) (guard:=vgN8) (binit:=8788065) (lanes:=[(48059,8),(56797,8),(61695,8),(65295,8)]) (by decide +kernel) (bc (vb 0xd04f0900d11011431961c52132552a22d71d935b06e15d2204e32462c82ec36d27180a4cc4ce vh2 rfl) (bc (vb 0xc04f08a0cb1061151841c52240a11a202331236d05005105632c4d71d40477c90ae07100e082 vh0 rfl) (bc (vb 0xd0410930d910f1431951db2202612a22e30513453573dd0441504ed18654734806c36e57104e vh2 rfl) (bc (vb 0xc0460a40d21140551961d720a2042a201030b3453a301102123136d04f7c902032c04e0ae041082 vh0 rfl) vc)))) (by decide +kernel)
lemma vh7 : V 738380588 671236384 [44,2816,vde,vez,vgNa] 8 := va (Q:=671236384) (M:=738380588) (A:=[44,2816,vde,vez,vgNa]) (K:=8) (target:=671236384) (ngoal:=67144204) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU167 : V 30534649600 8992670976 [1792,114688,469762048,vdf,17448371200] 7 := va (Q:=8992670976) (M:=30534649600) (A:=[1792,114688,469762048,vdf,17448371200]) (K:=7) (target:=8992670976) (ngoal:=21541978624) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh8 : V 31625170944 9009446912 [118784,486539264,1090523136,vfr,17448370176] 8 := va (Q:=9009446912) (M:=31625170944) (A:=[118784,486539264,1090523136,vfr,17448370176]) (K:=8) (target:=9009446912) (ngoal:=22615724032) (m60:=vdz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh9 : V 15032443776 8589951360 [896,57344,2147491968,4294983936] 7 := vb 0x8e0ca14814f2120d07e17e4 vcg rfl
lemma vgU172 : V 65431388160 9529671680 [245760,1006632960,vfr,17448370176,34896740352] 7 := va (Q:=9529671680) (M:=65431388160) (A:=[245760,1006632960,vfr,17448370176,34896740352]) (K:=7) (target:=9529671680) (ngoal:=55901716480) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma via : V 32715696000 9026225536 [1920,122880,503316480,vdh,vdf,17448371200] 10 := va (Q:=9026225536) (M:=32715696000) (A:=[1920,122880,503316480,vdh,vdf,17448371200]) (K:=10) (target:=9026225536) (ngoal:=23689470464) (m60:=vcs) (guard:=545392672) (binit:=579479650) (lanes:=[(30534649600,8),(32715694080,9),(15032443776,8),(27917395584,8),(32715573120,8)]) (by decide +kernel) (bc (v0 rfl vgU167) (bc (vb 13126182816 vh8 rfl) (bc (v0 rfl vh9) (bc (vb 0x8e0ca1511cf0d02927e18a4 vcg rfl) (bc (vb 0x1d120f25029265d65e7e37e4 vgU172 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vib : V 647653760 vey [2432,155648,vgNc,68174080,545392640] 8 := va (Q:=vey) (M:=647653760) (A:=[2432,155648,vgNc,68174080,545392640]) (K:=8) (target:=vey) (ngoal:=76556288) (m60:=vgN9) (guard:=2080) (binit:=2145) (lanes:=[(10119552,7),(647651328,7)]) (by decide +kernel) (bc (vb 0x1dc21e2db3503924e25245e1 vhq rfl) (bc (vb 238776701631219292 vhq rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU187 : V vgg vft [2944,188416,vg0,vdh,vdf,vfs] 10 := va (Q:=vft) (M:=vgg) (A:=[2944,188416,vg0,vdh,vdf,vfs]) (K:=10) (target:=vft) (ngoal:=40869341696) (m60:=vhi) (guard:=vg1) (binit:=9449447247980705) (lanes:=[(45801974400,9),(15267324800,8),(vgd,8),(50163878784,8),(50164064256,8),(15267267456,7),(47983017984,7),(10905232000,6),(771943296,9)]) (by decide +kernel) (bc (vb 0x804c10a3203533d742245436461e6596dd vgU6 rfl) (bc (vb 0x1de21c25b2e03643a23e145a25020f vi5 rfl) (bc (vb 0x2222612e439c3db45e vi5 rfl) (bc (vb 0x600a11621de20624c2584dc5246824c8 vi4 rfl) (bc (vb 0x640a114f1dc2222d035845e4d2520654682 vi4 rfl) (bc (vb 0x910a1481a12a22e031b41c45a vgj rfl) (bc (vb 0xf11015e1a12a22e431b41c446 vgj rfl) (bc (vb 0x810a3203533d742261a6dd vhm rfl) (bc (vb 0x1c91cf2552db34c1d23d81de4dc648 vib rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU188 : V 51254590400 9311502720 [3008,192512,50465865728,1090523200,vdh,vdf,vfs] 11 := va (Q:=9311502720) (M:=51254590400) (A:=[3008,192512,50465865728,1090523200,vdh,vdf,vfs]) (K:=11) (target:=9311502720) (ngoal:=41943087680) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(vgg,11)]) (by decide +kernel) (bc (v0 rfl vgU187) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vic : V 47256177452 8589934880 [44,2816,11534336,4296016132,8592032264] 8 := va (Q:=8589934880) (M:=47256177452) (A:=[44,2816,11534336,4296016132,8592032264]) (K:=8) (target:=8589934880) (ngoal:=38666242572) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(47244643116,8)]) (by decide +kernel) (bc (v0 rfl vgU3) vc) (by decide +kernel)
def vgKey194 : Nat → List W → Nat := vga 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xa8000002a088088002200008eb02b00008e30230a4086902900008c002b0a008280000a400290290a4084002900000c300300008eb02b00008aa02a00008c002b00000c00030a4086902900000c000b0a000280000a0082802802400400090a400290000a8088002a00008aa0000a008000280a0002800000000c0003000088002a00008a20220a4000002900008a2000024000000900008800220a000000280a4002902900008e30230a4086902900008eb02b 0x800000020000000022000000002b00000000230000029000000000002b0800820000000000002900400400010000000003000000002b000000002a000000002b00000000030000000029000000000b0000028000000002800000400400010040001000000000002a000002a000080080002008000200000000000003000000002a000000002200400000010000022000004000000100000000220800000020000000002900000000230000000029000000002b 0x8000000200080080002000002b0000000023000004004100100000800020a00000000000002900008008000200000003000000002b000000002a00000000400010000040001000002900000000800020800020000080082002002400000000800020000008008000200000820000a000000000a0000000000000800020000080002000002200008000000200000082000024000000000000800020a00000000004002900100000630010040069001000006b001 0xa80000000088000000000000820020000041001080082002000000c00030a0002800000400010010a4000000000000820020000041001000008200200000800020000000000004004100100000c000300000000000a0000000002400000090a40000000080080002000008a20000a0000002800000000000000000000000088002200000820020a4000000000000000000000000000000000000000000000000800020020000008200208008200200000082002 0xc300300000820020a400000000000800020000000000008000200200a400000290000000000000008200200008a2022000088002200000000000800820020000000000000000000000a00000028000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4000000000008200200a400000000000820020 0x82002000008200200a40000029000000000000000000000a400000000000000000000000000000008200200000000000000000000000000000000a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x400000000040000000007000000000600000000070000000005000000000400000000060000000005000000000400000000060000000005000000000500000000030000000006000000000400000000030000000005000000000400000000040000000005000000000400000000040000000003000000000300000000040000000004000000000400000000030000000003000000000300000000030000000006000000000600000000060000000006
def vgTree194 : vbd := (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (9351211,6,[43,438273,532482,8519712])) (.leaf (44032233513,6,[41,1074171905,vg4,vfu]))) (.branch 120 (.leaf (9318435,6,[35,405505,532482,8519712])) (.leaf (44023582761,6,[41,1073909761,34359869472,vfu])))) (.branch 240 (.branch 200 (.leaf (42949673000,3,[34359738400,42949672960])) (.leaf (8912930,3,[34,524290]))) (.branch 280 (.leaf (9663676425,3,[1073741825,9663676416])) (.branch 320 (.leaf (9052160,3,[139264,532480])) (.leaf (44023414825,4,[1073741825,34359738400,vfu])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (9052194,4,[34,139264,532482])) (.leaf (8912938,4,[42,524290,8912930]))) (.branch 480 (.leaf (786435,3,[3,524290])) (.leaf (42949836800,3,[34359869440,42949672960])))) (.branch 600 (.branch 560 (.leaf (42958061608,4,[34368127008,42949672960,42949673000])) (.leaf (9084928,4,[172032,532480,9052160]))) (.branch 640 (.leaf (45106069546,5,[42,2148007938,34368127008,45097156608])) (.branch 680 (.leaf (44023582720,4,[1073745920,34359869440,vfu])) (.leaf (9663938569,4,[1074003969,9663676416,9663676425]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (42958225448,5,[163840,vg4,42949672960,42949673000])) (.leaf (42949836800,3,[163840,34359869440]))) (.branch 840 (.leaf (786443,4,[11,524290,786435])) (.leaf (44032233513,6,[41,167936,1074008065,vg4,vfu])))) (.branch 960 (.branch 920 (.leaf (786435,3,[3,262145])) (.leaf (9175083,5,[43,262145,524290,8912930]))) (.branch 1000 (.leaf (9084970,5,[42,172032,532482,9052194])) (.branch 1040 (.leaf (9351211,6,[43,176128,266241,532482,8519712])) (.leaf (798723,4,[3,12288,532482])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (44032065577,5,[1074003969,34368127008,vfu,44023414825])) (.leaf (44023582761,6,[41,167936,vgh,34359869472,vfu]))) (.branch 1200 (.leaf (42958225408,4,[34368258048,42949672960,42949836800])) (.leaf (9175083,5,[43,524290,786435,8388640])))) (.branch 1320 (.branch 1280 (.leaf (44032233513,7,[167936,1074008065,vg4,vfu,44023414825])) (.leaf (9318435,6,[35,143360,266241,532482,8519712]))) (.branch 1360 (.leaf (9351211,7,[43,176128,532482,798723,8519712])) (.branch 1400 (.leaf (36516134946,4,[34,2148007938,36507222016])) (.leaf (45097156650,4,[2147483650,34359738400,45097156608]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK194 : vaz 46182346795 8590589985 vgTree194 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vid : V 46182346795 8590589985 [43,176128,46170898432,1074008065,2148016130,vg4] 10 := vh (Q:=8590589985) (M:=46182346795) (A:=[43,176128,46170898432,1074008065,2148016130,vg4]) (K:=10) (target:=8590589985) (ngoal:=37591756810) (m60:=vgi) (guard:=vgN8) (binit:=8788065) (lanes:=[(11814088715,9),(46182346752,9),(45108338730,9),(46182170667,9)]) (v5 vgKey194 vgTreeOK194) (by decide +kernel) (bc (vb 0x904a09f0cc1540e03153563d84a1162364 vic rfl) (bc (vb 0x8e0e015421225f2d33153e12d8564256 vic rfl) (bc (vb 0x8e0e01481542122562d83e1264 vi6 rfl) (bc (vb 0x804a0960cc14915405f0d30e01620a45e1 vi6 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU196 : V 28998219483 8590525569 [27,1728,110592,7077888,1074008129,2148016258,8592065032] 11 := va (Q:=8590525569) (M:=28998219483) (A:=[27,1728,110592,7077888,1074008129,2148016258,8592065032]) (K:=11) (target:=8590525569) (ngoal:=20407693914) (m60:=0xfffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(28991141595,11)]) (by decide +kernel) (bc (vb 0x60450920c70480240c20c121f2432842e030a3493a23cb40c311890 vi3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vie : V 33286125535 8590017921 [31,126976,33285996544,vd3,vgNf,vdy,17179935760] 11 := va (Q:=8590017921) (M:=33286125535) (A:=[31,126976,33285996544,vd3,vgNf,vdy,17179935760]) (K:=11) (target:=8590017921) (ngoal:=24696107614) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(16106189775,11)]) (by decide +kernel) (bc (vb 0x604a0820ce12001f18818c2040902a419230538108d1a238708b803 vi3 rfl) vc) (by decide +kernel)
lemma vgt : V 195567 147873 [47,192512,4161,8322,16644,133152] 8 := va (Q:=147873) (M:=195567) (A:=[47,192512,4161,8322,16644,133152]) (K:=8) (target:=147873) (ngoal:=47694) (m60:=vhy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgu : V 65535 1187 vgA0 8 := va (Q:=1187) (M:=65535) (A:=vgA0) (K:=8) (target:=1187) (ngoal:=64348) (m60:=vgi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vho : V 65535 1235 vgA0 8 := va (Q:=1235) (M:=65535) (A:=vgA0) (K:=8) (target:=1235) (ngoal:=64300) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU209 : V 32767 1505 [7,56,448,3584,4681,10532] 7 := va (Q:=1505) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=7) (target:=1505) (ngoal:=31262) (m60:=vhy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU211 : V vgN7 19875 vgA4 10 := va (Q:=19875) (M:=vgN7) (A:=vgA4) (K:=10) (target:=19875) (ngoal:=1028700) (m60:=0xffffffffffffffffffffffff) (guard:=vct) (binit:=37069658209) (lanes:=[(751479,9),(978670,9),(1044735,9),(1048335,9),(1048560,9),(908765,8)]) (by decide +kernel) (bc (vb 0x1204608c0f110d0411e220f24328925e10e1022883e44101044b04ca6616cb4ed64542c4da vgt rfl) (bc (vb 0x220410870cd12408c1d221a24328924f0e03422483ce42c2444904ca2a16cb76d4f06c549e6f149c4d3 vgt rfl) (bc (vb 0x21a25b29c2de30934a38b3cc40d44e48f4d04204614a24e442c46d4b04f1 vgu rfl) (bc (vb 0x12d1701b11d22052462872c830934a38b3cc40d3ce48f4d06606a16e276466c69a6db75c7514d3 vho rfl) (bc (vb 0x120700b10ed1041421831c12082462872c530c34a38b3c940f3ce48d4d06606a16e276466c69a6db75c75149e4d3 vho rfl) (bc (vb 0x5e0820c31041711851c620725b2882c930a36138b3cc40d46d48e4cf6604246e23f066c4906d241a vgU209 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU222 : V 50466061295 8590082465 [47,3008,192512,vd3,vgNf,vdy,vdd] 11 := va (Q:=8590082465) (M:=50466061295) (A:=[47,3008,192512,vd3,vgNf,vdy,vdd]) (K:=11) (target:=8590082465) (ngoal:=41875978830) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(49392315310,11)]) (by decide +kernel) (bc (v0 rfl vi7) vc) (by decide +kernel)
lemma vgU224 : V 218157901 151011585 [13,832,53248,vgNb,vez] 7 := va (Q:=151011585) (M:=218157901) (A:=[13,832,53248,vgNb,vez]) (K:=7) (target:=151011585) (ngoal:=67146316) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU228 : V 14159286 525728 [54,14155776,524418,1048836,4195344] 7 := va (Q:=525728) (M:=14159286) (A:=[54,14155776,524418,1048836,4195344]) (K:=7) (target:=525728) (ngoal:=13633558) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU230 : V 251720655 184566145 [15,960,61440,vgNb,33562754,vez] 10 := va (Q:=184566145) (M:=251720655) (A:=[15,960,61440,vgNb,33562754,vez]) (K:=10) (target:=184566145) (ngoal:=67154510) (m60:=vcs) (guard:=545392672) (binit:=579479650) (lanes:=[(218157901,8),(251659215,9),(117469632,8),(234939264,8),(251719695,8)]) (by decide +kernel) (bc (v0 rfl vgU224) (bc (vb 0xf05b0a10c314819015c22224445965e064 vgU1 rfl) (bc (vb 0x4e08d14f19b1da21e2c7609 vdk rfl) (bc (vb 0x4e09014f1da21e25b2ca6c9 vdk rfl) (bc (vb 0x140550980d711014f1d921a29c2db302343 vgU228 rfl) vc))))) (by decide +kernel)
lemma vif : V 647653760 vey [2432,vgNe,vgNc,34087040,545392640] 8 := va (Q:=vey) (M:=647653760) (A:=[2432,vgNe,vgNc,34087040,545392640]) (K:=8) (target:=vey) (ngoal:=76556288) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vig : V 637692326 570573216 [38,2432,vgNc,33562754,vgNa] 8 := va (Q:=570573216) (M:=637692326) (A:=[38,2432,vgNc,33562754,vgNa]) (K:=8) (target:=570573216) (ngoal:=67119110) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(637692288,8)]) (by decide +kernel) (bc (v0 rfl vgU8) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vih : V 647653798 571097504 [38,2432,vgNe,vgNc,34087042,545392672] 10 := va (Q:=571097504) (M:=647653798) (A:=[38,2432,vgNe,vgNc,34087042,545392672]) (K:=10) (target:=571097504) (ngoal:=76556294) (m60:=vhh) (guard:=vgN8) (binit:=8788065) (lanes:=[(647653760,9),(647651366,9),(637692326,9),(10119590,9)]) (by decide +kernel) (bc (v0 rfl vif) (bc (vb 0x4d09f1593503a241a45c4cf5215db5e371e vh8 rfl) (bc (v0 rfl vig) (bc (vb 0x1408e103148198212289315391 vf1 rfl) vc)))) (by decide +kernel)
lemma vgU239 : V 13372659 525473 [3264,13369344,262209,524418,8390688] 7 := va (Q:=525473) (M:=13372659) (A:=[3264,13369344,262209,524418,8390688]) (K:=7) (target:=525473) (ngoal:=12847186) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU244 : V 10119590 672160 [38,155648,vgNe,532610,1065220] 8 := va (Q:=672160) (M:=10119590) (A:=[38,155648,vgNe,532610,1065220]) (K:=8) (target:=672160) (ngoal:=9447430) (m60:=vdz) (guard:=32) (binit:=32) (lanes:=[(158118,8)]) (by decide +kernel) (bc (vb 18890242655888478 vdk rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vii : V 13581555 722081 [3264,208896,13369344,266305,532610,vgN8] 10 := va (Q:=722081) (M:=13581555) (A:=[3264,208896,13369344,266305,532610,vgN8]) (K:=10) (target:=722081) (ngoal:=12859474) (m60:=vcs) (guard:=vct) (binit:=36012955746) (lanes:=[(13372659,8),(5059795,9),(13315250,9),(203889,8),(5058579,8),(212211,9)]) (by decide +kernel) (bc (v0 rfl vgU239) (bc (vb 0x2206108e0cd1241511901cf2142532922d7 vgU0 rfl) (bc (vb 0x611241621cf2142582922d035b2d741e29c vgU2 rfl) (bc (v0 rfl vh5) (bc (vb 0x2206108e0cd1241512142532d7 vgU3 rfl) (bc (vb 0x605808d10c0121821d421128810e115381 vgU244 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU247 : V 15711995 722081 [3776,241664,15466496,266305,532610,2130440,vgN8] 11 := va (Q:=722081) (M:=15711995) (A:=[3776,241664,15466496,266305,532610,2130440,vgN8]) (K:=11) (target:=722081) (ngoal:=14989914) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(13581555,11)]) (by decide +kernel) (bc (v0 rfl vii) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhp : V 65535 3014 vgA0 9 := va (Q:=3014) (M:=65535) (A:=vgA0) (K:=9) (target:=3014) (ngoal:=62521) (m60:=vcs) (guard:=2080) (binit:=2145) (lanes:=[(46967,8),(56797,8)]) (by decide +kernel) (bc (vb 0xe04f0920db1021431861da20824928c29e3200211303e418d6070cb62b02c3f1605019 vgk rfl) (bc (vb 0x20190860c310e0cd1921cf20825a28c2890e012c2a13e401b00b74476b0303f1745 vgk rfl) vc)) (by decide +kernel)
lemma vij : V 318846163 318833793 [19,1216,77824,33562754,268502032] 8 := va (Q:=318833793) (M:=318846163) (A:=[19,1216,77824,33562754,268502032]) (K:=8) (target:=318833793) (ngoal:=12370) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey271 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x61868008a2880011c71a10238e3420471800009e7010811c60000279c04a04f3808408e38c0011451000279c00004d3009009a6010811c60000269800a00e3800008e3010811c60200228a20004d3000008e3010011440210238c0000471800000259400004f3800001c7000451000000051400004d300000924000451000000238c0000061800008a2 0x186000022880000011800000230004718000004100000046000001040000013800000008c0000451000009c00000930000098000001180000000980000003800008200000004600000002200008200000041000011000000008c0000011800000010400000208000004100001100000001040000410000008200004100000000104000002080000820 0x20820008a20000004600002300002046080000104000011800000049c00004e00000002300001041000001040000410000009a6000011c60000041000000e0000008c10000118000002200000041000000820000011440000238c000002080000020800000410000001c0000410000000050000004c0000009000004400000002080000006000000880 0x6180800820800000820800238c04004100000082000081182000020800020020800008e300001144000004100000000001001040008008200002080002002080000000000800820000228800004c0000008c001001040001001040000410000000250000004e00000000000000000000000000000000000000000000000000002300000000000000000 0x1041001001041000000000009c0010010400000000000800820004004104000000000020800000000008008200100104000000000008008200000000010010400200208200000000000000000000000020020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x11c602002082000000000000000000000000000000004004100080082080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80000001000000030000000600000008000000140000002800000040000000e0000001800000020000000500000006000000180000002800000040000000c0000000c00000028000000500000008000000100000002000000060000000800000010000000200000003000000060000000c0000001800000030000000600000010000000180000003
def vgTree271 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (2210,3,[2080,2176])) (.leaf (195,3,[65,192]))) (.branch 93 (.leaf (2275,4,[65,2080,2240])) (.leaf (141440,3,[133120,139264])))) (.branch 186 (.branch 155 (.leaf (2340,3,[2080,2304])) (.leaf (2470,3,[2080,2432]))) (.branch 217 (.leaf (325,3,[65,320])) (.branch 248 (.leaf (141440,3,[2176,133120])) (.leaf (455,3,[65,448])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (2535,4,[65,2080,2496])) (.leaf (2405,4,[65,2080,2368]))) (.branch 372 (.leaf (145600,4,[2240,4160,133120])) (.leaf (553793728,6,[2240,145600,vd2,vdg])))) (.branch 465 (.branch 434 (.leaf (537012352,4,[139264,141440,vdg])) (.leaf (145600,4,[4160,133120,143360]))) (.branch 496 (.leaf (158080,4,[16640,133120,155648])) (.branch 527 (.leaf (537012386,5,[34,139264,141440,vgNa])) (.leaf (553793728,5,[2240,143360,vd2,vdg]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (145600,3,[133120,143424])) (.leaf (83915200,6,[448,28672,vd2,vd0]))) (.branch 651 (.leaf (158080,4,[2432,16640,133120])) (.leaf (553793728,5,[143360,145600,vd2,vdg])))) (.branch 744 (.branch 713 (.leaf (604137856,6,[155648,158080,vd0,vdg])) (.leaf (158080,3,[18816,133120]))) (.branch 775 (.leaf (162240,5,[2496,4160,16640,133120])) (.branch 806 (.leaf (141474,4,[2210,133152,141440])) (.leaf (553793763,6,[35,2240,145600,vgNb,vgNa])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (620919232,7,[2496,159744,vd2,vd0,vdg])) (.leaf (162240,4,[4160,18880,133120]))) (.branch 930 (.leaf (553793728,5,[2240,143360,16920640,vdg])) (.leaf (162240,5,[4160,16640,133120,159744])))) (.branch 1023 (.branch 992 (.leaf (553793728,4,[145600,16920640,vdg])) (.leaf (553793763,6,[35,143360,145600,vgNb,vgNa]))) (.branch 1054 (.leaf (145635,6,[35,2240,4161,133152,145600])) (.branch 1085 (.leaf (537012386,4,[2210,141440,vgNa])) (.leaf (12483,4,[195,4161,12480]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK271 : vaz 654473703 587350433 vgTree271 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU271 : V 654473703 587350433 [39,2496,159744,vgNb,veu,vgNa] 10 := vh (Q:=587350433) (M:=654473703) (A:=[39,2496,159744,vgNb,veu,vgNa]) (K:=10) (target:=587350433) (ngoal:=67123270) (m60:=vcs) (guard:=vgN8) (binit:=8788065) (lanes:=[(587348195,9),(637692326,9),(654473664,9),(117469639,9)]) (v5 vgKey271 vgTreeOK271) (by decide +kernel) (bc (vb 0x804710c14b30e41261a71e vij rfl) (bc (vb 18890242655888478 vig rfl) (bc (vb 0x1951c91cf2db31834c1d21de4d9648 vjh rfl) (bc (vb 0x804e08211b14918c01229918330738141a vf1 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU274 : V 12516335 672161 [47,3008,12320768,266305,1065220,2130440,vgN8] 11 := va (Q:=672161) (M:=12516335) (A:=[47,3008,12320768,266305,1065220,2130440,vgN8]) (K:=11) (target:=672161) (ngoal:=11844174) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(10385895,11)]) (by decide +kernel) (bc (vb 0x1408e10314819821228931739150d vii rfl) vc) (by decide +kernel)
lemma vgU275 : V 620910949 553795873 [37,2368,620756992,vgNb,vgNa] 7 := va (Q:=553795873) (M:=620910949) (A:=[37,2368,620756992,vgNb,vgNa]) (K:=7) (target:=553795873) (ngoal:=67115076) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU278 : V 15267324800 8757723520 [896,57344,234881024,vdh,vdf] 8 := va (Q:=8757723520) (M:=15267324800) (A:=[896,57344,234881024,vdh,vdf]) (K:=8) (target:=8757723520) (ngoal:=6509601280) (m60:=vdz) (guard:=32) (binit:=32) (lanes:=[(15032443776,8)]) (by decide +kernel) (bc (v0 rfl vh9) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU281 : V 654473703 587350433 [39,2496,654311424,vgNb,33562754,vgNa] 10 := va (Q:=587350433) (M:=654473703) (A:=[39,2496,654311424,vgNb,33562754,vgNa]) (K:=10) (target:=587350433) (ngoal:=67123270) (m60:=vcs) (guard:=vct) (binit:=35996178594) (lanes:=[(637692288,8),(620910949,8),(654473664,9),(117469191,8),(117469639,9),(162279,9)]) (by decide +kernel) (bc (v0 rfl vgU8) (bc (v0 rfl vgU275) (bc (vb 0x1981de21231535b4d9 vif rfl) (bc (vb 0x60430443243613a23db45964f vcg rfl) (bc (vb 0xf04e09019b1da21c247321060022609 vgU278 rfl) (bc (vb 2233512849 vf1 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU283 : V 922975735 855852449 [55,225280,922746880,vgNb,veu,268502032,vgNa] 11 := va (Q:=855852449) (M:=922975735) (A:=[55,225280,922746880,vgNb,veu,268502032,vgNa]) (K:=11) (target:=855852449) (ngoal:=67123286) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(654473703,11)]) (by decide +kernel) (bc (vb 88812978692573475930 vgU281 rfl) vc) (by decide +kernel)
lemma vgU288 : V 15179385 197665 [57,3648,233472,266305,2130440,vgN8] 8 := va (Q:=197665) (M:=15179385) (A:=[57,3648,233472,266305,2130440,vgN8]) (K:=8) (target:=197665) (ngoal:=14981720) (m60:=vgi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vik : V vgN7 11369 [15,240,3840,61440,69905,148548,297096] 10 := va (Q:=11369) (M:=vgN7) (A:=[15,240,3840,61440,69905,148548,297096]) (K:=10) (target:=11369) (ngoal:=1037206) (m60:=0x7ffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(751479,9),(978670,9),(1048335,9),(1048560,9)]) (by decide +kernel) (bc (vb 0x450820c60870cb08808c2132570d409235138e3d839f0a02300e35092553ab0ad0f1084243 vh6 rfl) (bc (vb 0x1404708d0c111814904f1c315524c2922461d334804e3c242b29028428a12d130 vgt rfl) (bc (vb 0x430441311521b01e12052472882c630934b38c3ca40d48e4d05225ec7d37d85148d5a917ebb24 vgu rfl) (bc (vb 0x90cf1101511921cd0042452862c11ca34b1c73561d84d751436b5311ed348355bce vgU288 rfl) vc)))) (by decide +kernel)
lemma vgU303 : V 52613553265 197665 [49,3136,52613349376,vd3,vg2] 7 := va (Q:=197665) (M:=52613553265) (A:=[49,3136,52613349376,vd3,vg2]) (K:=7) (target:=197665) (ngoal:=52613355600) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU307 : V 41449687424 570950016 [vgNe,vgNc,40802189312,4363124992,34904999936] 6 := va (Q:=570950016) (M:=41449687424) (A:=[vgNe,vgNc,40802189312,4363124992,34904999936]) (K:=6) (target:=570950016) (ngoal:=40878737408) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU309 : V 323826880 319358080 [1216,77824,318767104,17043520,272696320] 6 := va (Q:=319358080) (M:=323826880) (A:=[1216,77824,318767104,17043520,272696320]) (K:=6) (target:=319358080) (ngoal:=4468800) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey311 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x249800265800175ca0002aa940005550828028a0030000c00002eb801c00070028028a4930004c00002eb965800160000038e0830000c92400091600001728a80aaa515015549240009000001c7000009a60130004cb00000b000000c3000009a60000155420000a2800c0003000001861800071c00002aa80000145000008a200001144a0002aa80000145 0x9800000000005c000000a80000004000002800000000c000004100080002000002800000004c000000b8000001600000104003000000000009000000170000002a000000540000009000000070000010400200008000000b00000082000000260000041000000a000080002000000060000001c000000a800000050000082000000044000000a80000104 0x9800260000170020000820000001500280000002000080000082001c00040020020808200008000004102080002000002080030000c02400000200000200000a800000150010400010000008200000820010000401000001000000c000000104000010402000082000c00000000010400000700000008200000104000008800000104000002a000000140 0x41000040800020880002080000054008200208000000000000208000000000028000009300008000008206580006000003800820000810400010600000600a80000115004101240001000001040000098001300000300000300000000000008200000150000000000000000000000000080002080000208000000000000000000000000200008200000000 0x2080002010000410a00000a84000104000000000000000000002e0000000000000000041000040000020800000000000000000000000000000001000001008200208410010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004100000000000000000000000000000000800020800000000 0x4000104000000001000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xa0000001c000000300000006000000080000000c000000280000003000000080000001400000028000000300000008000000100000001800000050000000e00000018000000180000004000000080000001000000018000000300000008000000100000001800000030000000600000018000000200000003000000060000000c000000300000003
def vgTree311 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (325,3,[260,320])) (.leaf (335545685,6,[21,1344,vd1,268436496]))) (.branch 93 (.leaf (1105,3,[17,1040])) (.leaf (1105,3,[1040,1088])))) (.branch 186 (.branch 155 (.leaf (325,3,[5,260])) (.leaf (1365,4,[21,260,1040]))) (.branch 217 (.leaf (100663751,6,[7,448,33554562,vd1])) (.branch 248 (.leaf (195,3,[3,130])) (.leaf (786435,3,[524290,786432])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (67109189,3,[320,vd1])) (.leaf (1365,4,[260,1040,1344]))) (.branch 372 (.leaf (1235,4,[19,130,1040])) (.leaf (195,3,[130,192])))) (.branch 465 (.branch 434 (.leaf (369098774,3,[22,33554434,100663302])) (.leaf (4980755,4,[524290,4194320,4980736]))) (.branch 496 (.leaf (1235,4,[130,1040,1216])) (.branch 527 (.leaf (455,4,[7,130,260])) (.leaf (306708498,3,[18,34078722,38273026]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (341050709,6,[21,1344,72614148,272630800])) (.leaf (341050709,7,[21,1344,5505024,ves,272630800]))) (.branch 651 (.leaf (369098775,5,[23,33554434,100663302,268435472])) (.leaf (306708498,3,[18,4718592,34078722])))) (.branch 744 (.branch 713 (.leaf (34340867,4,[786432,786435,34078722])) (.leaf (455,4,[130,260,448]))) (.branch 775 (.leaf (374865942,3,[22,34078722,106430470])) (.branch 806 (.leaf (1495,5,[23,130,260,1040])) (.leaf (306970643,5,[19,34078722,38535170,272629776])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (1311045,4,[320,1048836,1310720])) (.leaf (1835015,3,[524290,1835012]))) (.branch 930 (.leaf (1495,5,[130,260,1040,1472])) (.leaf (786435,3,[3,524290])))) (.branch 1023 (.branch 992 (.leaf (68419909,4,[320,1310720,ves])) (.leaf (335545685,6,[4,21,1344,vd1,268436496]))) (.branch 1054 (.leaf (335545685,6,[21,vd1,268436496,335544341])) (.branch 1085 (.leaf (369100247,7,[23,1472,33554562,vd1,268436496])) (.leaf (306970643,5,[4980736,4980755,34078722,272629776]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK311 : vaz 391906775 319292801 vgTree311 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU311 : V 391906775 319292801 [23,1472,6029312,34078850,ves,272630800] 10 := vh (Q:=319292801) (M:=391906775) (A:=[23,1472,6029312,34078850,ves,272630800]) (K:=10) (target:=319292801) (ngoal:=72613974) (m60:=vhi) (guard:=vet) (binit:=2443359168609) (lanes:=[(119275975,9),(323749075,9),(357827925,8),(117440967,7),(352322901,7),(391905303,7),(391906752,7)]) (v5 vgKey311 vgTreeOK311) (by decide +kernel) (bc (vb 0x904c08a0d515419b1de01c0933993c745a vh7 rfl) (bc (vb 79680834928759621213 vij rfl) (bc (vb 0xb08710c14908514131b41945d4a351f5a4 vgU303 rfl) (bc (vb 0xb04c08710314820131b41945a vgj rfl) (bc (vb 0xb08710c14908514131b41945d vgj rfl) (bc (vb 0x905b0a11151d92d34de124598060714 vgU307 rfl) (bc (vb 0x1971dd21131535b4d9 vgU309 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU312 : V 528222175 453510529 [31,1984,8126464,34078850,ves,136315400,272630800] 11 := va (Q:=453510529) (M:=528222175) (A:=[31,1984,8126464,34078850,ves,136315400,272630800]) (K:=11) (target:=453510529) (ngoal:=74711646) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(391906775,11)]) (by decide +kernel) (bc (v0 rfl vgU311) vc) (by decide +kernel)
def vgKey316 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xb2e0000061c000000b80b800130130000e00e540540540208808800070072eb2e000596580000082802924920002eb2e0000165c000b00b000170170000030c0001c01c0009249000155150150c00c000540540540249800175800172690002655454054000a80a9551500000022022000140140249000000150150002202200014014a80a80005005000 0x2e0000001c00000010010000200200008008000540540000008800020020002e000000580000000002800120000002e0000005c000000b000000170000000c0000001c0000009000000000150000c000000000540009800000000170000002600000054000000a8001500000000022000000140009000000040040002002000010010000a80000005000 0x30c000002080000002002000100100000e004100100100008808800040040820800010410000000280292082000041040000020800020020000400400000104000100100001041000000150150800800000054000004100004100004208000200005400000020020410400000020020000100100041000000100100002200000014000200200004004000 0x9240000061800000080080001300000000000400400400208008000070002082000041040000008200200000000082080000041000080080001001000000000000000000009000000041040040000000010010010024900010400010261000041041001000080081041000000000000000000000000000000150000000000000000000800800000000000 0xb8000000000000000000540540000000000000000002e12e00058258000000000000000000249240000124800000000000000000000000000000000000000000104100100000000040040040000000017080002000000004104004000000001501500000000000000000000000000000000000000000000000000000000000000000 0x2e0000000000000000000000000000000000000000000000000000150000000000000054000000000000000000000000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xc0000001000000028000000400000006000000180000002000000040000000a000000140000002000000030000000e00000014000000200000004000000060000000c00000020000000700000006000000180000002000000050000000800000018000000200000005000000060000000c000000180000004000000060000000c000000200000003
def vgTree316 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (83906560,3,[20480,vdr])) (.leaf (352407552,4,[86016,vdr,268500992]))) (.branch 93 (.leaf (20485,3,[16388,20480])) (.leaf (69649,3,[65552,69632])))) (.branch 186 (.branch 155 (.leaf (86037,4,[16388,65552,86016])) (.leaf (4792320,3,[73728,532480]))) (.branch 217 (.leaf (20485,3,[5,16388])) (.branch 248 (.leaf (69649,3,[17,65552])) (.leaf (357650432,5,[86016,68173824,272695296,352407552])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (86037,4,[21,16388,65552])) (.leaf (357650453,6,[21,86016,68173828,272695312,352321536]))) (.branch 372 (.leaf (323485715,4,[19,272629776,319291394])) (.leaf (391643159,5,[23,68157444,272629776,386400258])))) (.branch 465 (.branch 434 (.leaf (4796416,4,[77824,532480,4792320])) (.leaf (352407573,6,[21,86016,67125252,268501008,352321536]))) (.branch 496 (.leaf (100687872,3,[24576,vdr])) (.branch 527 (.leaf (357650453,7,[21,86037,68173828,272695312,352321536])) (.leaf (306782208,4,[73728,34086912,301989888]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (117469184,3,[28672,vdr])) (.leaf (1597440,3,[24576,532480]))) (.branch 651 (.leaf (385970176,4,[94208,vdr,268500992])) (.leaf (369188864,4,[90112,vdr,268500992])))) (.branch 744 (.branch 713 (.leaf (5861376,5,[94208,532480,1064960,4792320])) (.leaf (391737344,7,[94208,34086912,68173824,306782208,385875968]))) (.branch 775 (.leaf (306782208,3,[73728,302522368])) (.branch 806 (.leaf (1069061,4,[5,20485,1064964])) (.leaf (374956032,5,[90112,68173824,272695296,369713152])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (391737344,5,[94208,68173824,272695296,386494464])) (.leaf (28679,4,[8194,16388,28672]))) (.branch 930 (.leaf (4263953,4,[17,69649,4259856])) (.leaf (352407573,6,[86037,67125252,268501008,352407552])))) (.branch 1023 (.branch 992 (.leaf (28679,3,[16388,28674])) (.leaf (77843,4,[8194,65552,77824]))) (.branch 1054 (.leaf (94231,5,[8194,16388,65552,94208])) (.branch 1085 (.leaf (1601536,4,[28672,532480,1597440])) (.leaf (5861376,6,[94208,1597440,4792320]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK316 : vaz 391999511 319373313 vgTree316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU316 : V 391999511 319373313 [23,94208,385875968,34086914,68173828,272695312] 10 := vh (Q:=319373313) (M:=391999511) (A:=[23,94208,385875968,34086914,68173828,272695312]) (K:=10) (target:=319373313) (ngoal:=72626198) (m60:=vcs) (guard:=133152) (binit:=141474) (lanes:=[(1863687,8),(5058579,8),(357912597,8)]) (v5 vgKey316 vgTreeOK316) (by decide +kernel) (bc (vb 0x604420f24e2cd4a44e2521 vgU3 rfl) (bc (vb 0x604408521124e2cd4a44e25a1 vgU3 rfl) (bc (vb 0x60450821dd2112cd35b3884594a45205a1 vgk rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU317 : V 14646775 738721 [55,3520,14417920,532610,1065220,4260880,vgN8] 11 := va (Q:=738721) (M:=14646775) (A:=[55,3520,14417920,532610,1065220,4260880,vgN8]) (K:=11) (target:=738721) (ngoal:=13908054) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(10385895,11)]) (by decide +kernel) (bc (v0 rfl vja) vc) (by decide +kernel)
lemma vgU321 : V 32767 2993 [7,56,448,3584,5266,10532] 8 := va (Q:=2993) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=2993) (ngoal:=29774) (m60:=vhh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU323 : V 65535 3041 [15,240,3840,4642,9284,18568] 8 := va (Q:=3041) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=8) (target:=3041) (ngoal:=62494) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU326 : V vgN7 48353 [15,240,3840,61440,74274,148548,297096] 10 := va (Q:=48353) (M:=vgN7) (A:=[15,240,3840,61440,74274,148548,297096]) (K:=10) (target:=48353) (ngoal:=1000222) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(751479,9),(974301,9),(1044735,9),(1048335,9)]) (by decide +kernel) (bc (vb 0x804e0820c50cc15218600b20724d0d124908f3dd0d02444af4ca62d6716994ec4db4da vgt rfl) (bc (vb 0x510820c31041711851c620726f2882c930a35a38b3cc3ec44d48e4cf62d499710492 vgU321 rfl) (bc (vb 0x22c26d2af2d130934a38b3cc3cd44e48f4d07314dd vgU323 rfl) (bc (vb 0xb04c08a0c911c1511b01e20c30023073483863c544e48d4d062466c4d973175d7da45e4e04ed4d2b93 vho rfl) vc)))) (by decide +kernel)
lemma vgU333 : V 255 166 [7,56,18,100] 6 := va (Q:=166) (M:=255) (A:=[7,56,18,100]) (K:=6) (target:=166) (ngoal:=89) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU335 : V 48318382125 8589934625 [45,1073741825,4294967300,34359738400] 5 := va (Q:=8589934625) (M:=48318382125) (A:=[45,1073741825,4294967300,34359738400]) (K:=5) (target:=8589934625) (ngoal:=39728447500) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vfz : vbd := (.leaf (432,3,[48,144]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK337 : vaz 2047 1190 vfz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vil : V 2047 1190 [7,56,448,146,804] 8 := vh (Q:=1190) (M:=2047) (A:=[7,56,448,146,804]) (K:=8) (target:=1190) (ngoal:=857) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1599,7),(1901,6)]) (v5 (vfe vfz) vgTreeOK337) (by decide +kernel) (bc (vb 0x1931d421524728826d2b1 vgU333 rfl) (bc (vb 0x1f0480810e410e1a10542032442a232d4894872b124d vgU335 rfl) vc)) (by decide +kernel)
lemma vgU342 : V 65535 980 vgA2 8 := va (Q:=980) (M:=65535) (A:=vgA2) (K:=8) (target:=980) (ngoal:=64555) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vim : V 766955565 688013345 [45,184320,754974720,17043457,136347656,545390624] 8 := va (Q:=688013345) (M:=766955565) (A:=[45,184320,754974720,17043457,136347656,545390624]) (K:=8) (target:=688013345) (ngoal:=78942220) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU347 : V vgN7 8084 vgA5 10 := va (Q:=8084) (M:=vgN7) (A:=vgA5) (K:=10) (target:=8084) (ngoal:=1040491) (m60:=0xffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(782847,9),(917055,9),(982983,9),(1015800,9)]) (by decide +kernel) (bc (vb 0x90450810cc04814418a04608219c29d09e30b3473833cd40f44e4a94d04e04214e442386c42d4d19319709a29a54e7 vgu rfl) (bc (vb 0x1b11d12122472882c930a34b38c3cd3a748f4d06e27237646e572676949e vgU342 rfl) (bc (vb 0x1004409c04a10b14c18d1c121905210611e18f34319b1d64260530584d54f11e506921d1a435120212384584e1a21c7989 vim rfl) (bc (vb 0xc04509d0d005c14418d1d920125229e20618f35b1832254162532584d54f14262691d136304b1821a484a1a2207989 vim rfl) vc)))) (by decide +kernel)
lemma vgU356 : V 65535 17836 vgA2 8 := va (Q:=17836) (M:=65535) (A:=vgA2) (K:=8) (target:=17836) (ngoal:=47699) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU358 : V 65535 17833 vgA2 8 := va (Q:=17833) (M:=65535) (A:=vgA2) (K:=8) (target:=17833) (ngoal:=47702) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU360 : V 15470331 525473 [59,3776,262209,524418,2097672,8390688] 7 := va (Q:=525473) (M:=15470331) (A:=[59,3776,262209,524418,2097672,8390688]) (K:=7) (target:=525473) (ngoal:=14944858) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU362 : V 32767 8374 [1027,2060,4144,8384,341,682] 7 := va (Q:=8374) (M:=32767) (A:=[1027,2060,4144,8384,341,682]) (K:=7) (target:=8374) (ngoal:=24393) (m60:=vhy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU364 : V 65535 17804 vgA2 7 := va (Q:=17804) (M:=65535) (A:=vgA2) (K:=7) (target:=17804) (ngoal:=47731) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vin : V 3993615 540673 [15,61440,266241,532482,1064964] 6 := va (Q:=540673) (M:=3993615) (A:=[15,61440,266241,532482,1064964]) (K:=6) (target:=540673) (ngoal:=3452942) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey368 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xc06c000780d8000700300000fc0000c1f800000186c0001b0d80006036000061b6000180180032da0000612400000db0c00001b600001b6c00006186000461800000c30c00036c000006180000061b60001b0180001861800036c00000c00c0000c06c00303600000301b00006c3000182d00000030c000030d800000d800000c300003012000003018 0xc000080480001001000001c00000048000000060000000c0000000600000006000000180000920000012400000000c00000060000000c00000006000020800000000c00000c00000018000000030000000180000060000000c00000000c0000000c0000120000000180000003000000900000000c000000180000018000000300000012000000018 0x60000180d8000300300000240000012000000082c0000905800000300000003000008008000248000020040000003000000030000000600000018000040180000003000000600000041000000018000003000000082180001240000080080000006000100600000100b00002410000024000000104000000c00000048000004100001002000001008 0x8048000200180004003000009000004038000000000000000000002012000001800000000000100a000000000000018000000092000009240000410400000000000041040002480000000000000209600012010000000000000000000000000000402400000000000000000000000000805000000000000010480000000000000000000000000000000 0x400c0000000000000000000000000000000000000000000000000002092000000000030da000000000000092080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 0x800000014000000200000004000000080000000c0000001800000040000000a0000000c0000002800000030000000a000000100000002000000040000000600000010000000200000003000000080000001000000018000000300000006000000100000001800000030000000600000010000000180000004000000060000000c000000180000003
def vgTree368 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (12312,3,[24,4104])) (.leaf (393792,3,[576,131136]))) (.branch 93 (.leaf (12480,3,[192,4160])) (.leaf (1728,3,[192,576])))) (.branch 186 (.branch 155 (.leaf (12504,4,[24,192,4168])) (.leaf (1560,3,[24,520]))) (.branch 217 (.leaf (396096,4,[576,2304,131392])) (.branch 248 (.leaf (13848,3,[24,4616])) (.leaf (12315,3,[24,4107])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (394944,3,[576,131264])) (.leaf (12315,4,[3,24,4105]))) (.branch 372 (.leaf (24582,3,[6,16388])) (.leaf (14016,3,[192,4672])))) (.branch 465 (.branch 434 (.leaf (12483,3,[192,4163])) (.leaf (27654,4,[6,3072,18436]))) (.branch 496 (.leaf (12507,4,[24,192,4171])) (.branch 527 (.leaf (24960,3,[384,16640])) (.leaf (28032,4,[384,3072,18688]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (12483,4,[3,192,4161])) (.leaf (143552,3,[4160,131264]))) (.branch 651 (.leaf (24966,4,[6,384,16644])) (.leaf (14040,4,[24,192,4680])))) (.branch 744 (.branch 713 (.leaf (1752,4,[24,192,584])) (.leaf (28038,5,[6,384,3072,18692]))) (.branch 775 (.leaf (397888,3,[4672,131136])) (.branch 806 (.leaf (416576,5,[4672,18688,131392,400192])) (.leaf (24582,3,[6,8194])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (12507,5,[3,24,192,4169])) (.leaf (24630,4,[6,48,8210]))) (.branch 930 (.leaf (13851,3,[24,4619])) (.leaf (1563,3,[24,523])))) (.branch 1023 (.branch 992 (.leaf (397248,4,[576,2304,131520])) (.leaf (4032,4,[448,576,2304]))) (.branch 1054 (.leaf (57350,4,[8194,24582,32774])) (.branch 1085 (.leaf (122934,5,[8210,24630,32774,65584])) (.leaf (24630,4,[6,48,16420]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK368 : vaz vgN7 273740 vgTree368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU368 : V vgN7 273740 vgA5 10 := vh (Q:=273740) (M:=vgN7) (A:=vgA5) (K:=10) (target:=273740) (ngoal:=774835) (m60:=0xffffffffffffffffffffffff) (guard:=vet) (binit:=2442268383329) (lanes:=[(782847,9),(982983,9),(1015800,9),(1029851,8),(1039213,8),(917055,8),(651327,7)]) (v5 vgKey368 vgTreeOK368) (by decide +kernel) (bc (vb 0x50490810c808c14418618a19b29c09e30734b3833cd40f44e4a94d04ed4624127e482c4217f19309519a09654e7 vgu rfl) (bc (vb 0xde1211641841c52062472882c930a34b38c3cd42644e48f4d06b16e24d24e56e749b4dc4e94d3 vgU356 rfl) (bc (vb 0x240690920c11021431841c52062472882c930a34b38c3e540d38e48f4d06b16e28266e741b4dc8114e1 vgU358 rfl) (bc (vb 0x404a08f1071501061cc21228829e30534b0a43164132184144173254312276a16e234968d6ce69c951a26 vgU360 rfl) (bc (vb 0x660820c31241441851d020624729c2c830936238a2cb40c44d48e4cf6b14257617674a94db41e451 vgU362 rfl) (bc (vb 0x1a91f12122472882c930a34b38c3cd40e3a748f4d06a16e27646a56e675b75c75149e4d3 vgU364 rfl) (bc (vb 0xd04e08f0c11021431861e521225b29c2de0d31141954042274291161a41312452c980c86685180a861 vin rfl) vc))))))) (by decide +kernel)
lemma vio : V 6923930 590976 [1664,106496,6815744,532610,2130440] 6 := va (Q:=590976) (M:=6923930) (A:=[1664,106496,6815744,532610,2130440]) (K:=6) (target:=590976) (ngoal:=6332954) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU378 : V 41876090919 147489 [39,159744,vgh,2147491842,vgc] 6 := va (Q:=147489) (M:=41876090919) (A:=[39,159744,vgh,2147491842,vgc]) (K:=6) (target:=147489) (ngoal:=41875943430) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU380 : V 65535 371 [4103,8248,19968,585,1170,2340] 9 := va (Q:=371) (M:=65535) (A:=[4103,8248,19968,585,1170,2340]) (K:=9) (target:=371) (ngoal:=65164) (m60:=vgNd) (guard:=vgN8) (binit:=9054369) (lanes:=[(45567,8),(57287,7),(61432,7),(64365,7)]) (by decide +kernel) (bc (vb 0x70410840881021451492602a12e430a34b3aa3cc32c36d3f194d98e vjj rfl) (bc (vb 0x805408e0cc10f15218b0172111960d03020a710421e3091a101b6473268c38ea8f1 vio rfl) (bc (vb 0x1204908c0ce11414819115704b25005608a3260c238408519a00608f0a101b7677e409e7c37ea7f1 vio rfl) (bc (vb 0x4908d0c311e14f1861db0522422a72ce0df2e11a03e425a24712a0e62cb3f10cc vgU378 rfl) vc)))) (by decide +kernel)
lemma vgU382 : V 255 116 [67,12,21,42] 6 := va (Q:=116) (M:=255) (A:=[67,12,21,42]) (K:=6) (target:=116) (ngoal:=139) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU384 : V 255 118 [67,12,21,42] 5 := va (Q:=118) (M:=255) (A:=[67,12,21,42]) (K:=5) (target:=118) (ngoal:=137) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vf0 : vbd := (.branch 62 (.branch 31 (.leaf (365,4,[5,40,73])) (.leaf (731,4,[89,146,515]))) (.branch 93 (.leaf (45,3,[9,40])) (.leaf (557,3,[9,40]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK386 : vaz 2047 972 vf0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vip : V 2047 972 [519,56,73,146,292] 8 := vh (Q:=972) (M:=2047) (A:=[519,56,73,146,292]) (K:=8) (target:=972) (ngoal:=1075) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1755,7),(1901,6)]) (v5 (vfe vf0) vgTreeOK386) (by decide +kernel) (bc (vb 0x910c31041571851c621d24728825425625a29c2672b1 vgU382 rfl) (bc (vb 0x500820c31161441851dc20624728821121421725a21d2672b1 vgU384 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU397 : V 65535 60309 vgA2 9 := va (Q:=60309) (M:=65535) (A:=vgA2) (K:=9) (target:=60309) (ngoal:=5226) (m60:=vgNd) (guard:=vgN8) (binit:=8788065) (lanes:=[(48703,8),(57287,8),(61432,8),(63195,8)]) (by decide +kernel) (bc (vb 0x904304f0c710114d0cc1c611224b2450d11db3590673dd0de26534a1e63f10c23441ce vi8 rfl) (bc (vb 0x904304f0c710114d0cc1c611224b2450d11db36605e3dd0e726560a1d93f11c4 vi9 rfl) (bc (vb 0x904304f0c710114d0cc1c611224b2450d11e535905e3dd0e725b34a3663f11c4 vhz rfl) (bc (vb 0x430460c710904c0cd1cf11225929b05e0c534b1d13dd1e70e53663f1 vi8 rfl) vc)))) (by decide +kernel)
lemma vgU399 : V 939757112 939721760 [56,3584,229376,vez,vgNa] 7 := va (Q:=939721760) (M:=939757112) (A:=[56,3584,229376,vez,vgNa]) (K:=7) (target:=939721760) (ngoal:=35352) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU400 : V 956538489 956498977 [57,3648,233472,vgNb,vez,vgNa] 9 := va (Q:=956498977) (M:=956538489) (A:=[57,3648,233472,vgNb,vez,vgNa]) (K:=9) (target:=956498977) (ngoal:=39512) (m60:=vcs) (guard:=2080) (binit:=2145) (lanes:=[(822287473,8),(939757112,8)]) (by decide +kernel) (bc (v0 rfl vhz) (bc (v0 rfl vgU399) vc)) (by decide +kernel)
lemma viq : V vgN7 17033 vgA3 9 := va (Q:=17033) (M:=vgN7) (A:=vgA3) (K:=9) (target:=17033) (ngoal:=1031542) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vir : V 32767 713 [4111,8432,273,546,1092,2184] 8 := va (Q:=713) (M:=32767) (A:=[4111,8432,273,546,1092,2184]) (K:=8) (target:=713) (ngoal:=32054) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vis : V 32767 1065 [4111,12032,273,546,1092,2184] 7 := va (Q:=1065) (M:=32767) (A:=[4111,12032,273,546,1092,2184]) (K:=7) (target:=1065) (ngoal:=31702) (m60:=17592186044415) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU411 : V vgN7 713 vgA3 9 := va (Q:=713) (M:=vgN7) (A:=vgA3) (K:=9) (target:=713) (ngoal:=1047862) (m60:=0x7ffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(724991,9)]) (by decide +kernel) (bc (vb 0x31f3603a33e440d44e4aa4cf4254674f1 vir rfl) vc) (by decide +kernel)
lemma vhr : V 65535 2177 [4103,8248,19968,585,1170,2340] 7 := va (Q:=2177) (M:=65535) (A:=[4103,8248,19968,585,1170,2340]) (K:=7) (target:=2177) (ngoal:=63358) (m60:=549755813887) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU418 : V vgN7 17025 vgA3 9 := va (Q:=17025) (M:=vgN7) (A:=vgA3) (K:=9) (target:=17025) (ngoal:=1031550) (m60:=vhi) (guard:=vgN8) (binit:=9050209) (lanes:=[(1013623,8),(1031099,8),(1044206,8),(723899,7)]) (by decide +kernel) (bc (vb 0xe71041451861d12072482892d730a34b38c3e344e48f4d05604a27a55714aa4d3794796 vhr rfl) (bc (vb 0xa70c310a14b1a31cc2071081571093043453913c638d44f48e4d05604e27a55714ea794796 vhr rfl) (bc (vb 0x1104508408606308b18a1cc2171880870893273423813c338e44f48d4d05604e27a55714ea453794796 vhr rfl) (bc (vb 0xa50c310d14e1a71cf2132542b12d511f1601e23e340445022a2562d724b1d1447 vin rfl) vc)))) (by decide +kernel)
def vef : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xb6b02c018c63000298c030010681a00409cc0017de078000c6018005294000605ad600c0b5ac01837bd80306f7b000e7380000e701c00294a000018c030060d6b400c139cc0339ce000539c070060d6b400c139cc005ad60000b58160060529400c0318c035ad60005b581600c63180014c6018004a52000094812000094800001204800014a000000c030006300000412048008260980206b400060d6b400c139cc004a52000094812000018c60000a528000252000004812002018060080a500000c6018005294000063180000c6018035ad60005b581600609ce600c1ad68000060180539c0700605ad60000a5000218c00006739c000ce738000c139cc01835ad0003180000605ad6016d6058035ad6000539c07 0x420080008420000108020000080200000840000420080000001800001400000084200001084000021080000421000003800000001c00000a0000000030000421000001084000842000008401000084200001084000001600000001600001084000010840008420000108020002108000042008000012000000012000004800000004800000a000000003000420000000200800004010000084000001084000010840000120000000120000000600000028000012000000012000010040000210000000018000014000000180000000180008420000108020000084200002108000000180008401000008420000050000084000001084000021080000021080000421000108000000108400042008000842000010802 0x108020008423000088403000020080000108000084010000420080042100000010840000210800010840000210800021080000210040029080000184010000842000010840001084000010802002010b40040004c00084200001080200004210000021080010840000210040004210000084010004a10000094010000084000001004000010800000040100060000000120480000601800029400000421000002108000842000010802000000c000000500000042000000802000018060000a5000008401000108400002108000042008001084000021004000010840000842000004010001080200001084000021000018c0000021080000631800000318c00014a500030000000018c6000c60180018c6000018c03 0x22102c018c030002980030000601800008c4000210040000c0000005000000004210000084200002108000042100004210000042008000000000000000002010b40080298800210800002100400204234008019840010840000210040020001400800180004210000084010004001800040001800000000000000000000000000000000000000000000000000000000400048000200800004200000084200001084000480000009000000001084000021080000000000000000020000600800500000c0000005000000060000000c0000004a52000094812000094a400012948000000000031806000052940000000002180000005294000084200000108400002108000000000000421000210040004210000021004 0xb6002c0000000000000000010001a004004c0005080780000000000000000020001600800580008042d80200b620008420000084010000000000000000006006b400c009cc01000e00010000700400680008029880042100000840100060029400c0018c01001600010001600c60180014c001800000000000000000000000000000000000000000000000000000000000000008000980200340002000340040004c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010016000100016002000260040006800000000010000700200016000000000000000002001c0004003800040004c008000d000000000020001600400058010016000100007 0x13c0000000000000000000006002d600c005ac01801bd8030037b000e0380000e001c000000000000000000000000000000003380e00053800700000000000000000058160000b001600000000000000000358160005b001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400680008009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258000004b0000004004c000800d00000000000438000004002c000000000000000000470000008e00000080098001001a000000000004002c0012c0000025800000438000 0xa000000100000002000000050000000a000000180000002000000040000000c000000180000003800000070000000c000000180000001800000030000000c000000180000003000000060000000c000000180000003000000060000000a000000140000003000000060000000a00000014000000180000003000000060000000c00000018000000300000006000000100000002800000050000000c000000180000002000000040000000800000010000000180000003000000080000001000000020000000400000008000000100000003800000070000000e0000001c0000001800000070000000e0000000c0000002000000070000000e0000001c0000003800000030000000e0000001c000000380000007
def vdj : vbd := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (5479431,7,[67586,101379,135172,1048583,4423680])) (.leaf (7035584,7,[67648,202944,541184,2097856,4915200]))) (.branch 93 (.leaf (5986326,7,[67586,202758,540688,1048598,4915200])) (.leaf (3157355,7,[2114,3171,8456,1048587,2097504])))) (.branch 186 (.branch 155 (.leaf (202752,3,[67584,196608])) (.leaf (3173210,7,[2114,10570,16912,1048602,2097984]))) (.branch 217 (.leaf (3165811,7,[2114,3171,16912,1048595,2097760])) (.branch 248 (.leaf (6764992,7,[67648,202944,270592,2097600,4653056])) (.leaf (6764992,7,[67648,135296,338240,2097600,4653056])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (4397056,4,[67584,202752,4390912])) (.leaf (10560,3,[320,2112]))) (.branch 372 (.leaf (3157355,7,[1057,2114,10570,1048587,2097504])) (.leaf (5479431,7,[33793,67586,202758,1048583,4423680])))) (.branch 465 (.branch 434 (.leaf (3075,3,[3,2050])) (.leaf (3173210,7,[2114,8456,19026,1048602,2097984]))) (.branch 496 (.leaf (3165811,7,[1057,2114,19026,1048595,2097760])) (.branch 527 (.leaf (5986326,7,[67586,135172,608274,1048598,4915200])) (.leaf (7035584,7,[67648,135296,608832,2097856,4915200]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (202758,4,[6,67586,196608])) (.leaf (202944,4,[192,67648,196608]))) (.branch 651 (.leaf (338240,4,[320,67648,327680])) (.leaf (101379,4,[3,67586,98304])))) (.branch 744 (.branch 713 (.leaf (2107712,4,[2112,10560,2097472])) (.leaf (1051651,4,[2050,3075,1048579]))) (.branch 775 (.leaf (18450,3,[18,2050])) (.branch 806 (.leaf (19008,3,[576,2112])) (.leaf (10570,4,[10,320,2114])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (3171,4,[3,96,2114])) (.leaf (608274,4,[18,67586,589824]))) (.branch 930 (.leaf (608832,4,[576,67648,589824])) (.leaf (3165811,6,[1057,2114,16912,1048595,2097760])))) (.branch 1023 (.branch 992 (.leaf (3173210,6,[2114,8456,16912,1048602,2097984])) (.leaf (2124608,5,[2112,10560,16896,2097984]))) (.branch 1054 (.leaf (1068051,5,[2050,3075,16400,1048595])) (.branch 1085 (.leaf (1067026,4,[2050,18450,1048594])) (.leaf (202752,3,[135168,196608])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (3075,3,[3,1025])) (.leaf (10560,3,[320,8448]))) (.branch 1209 (.leaf (18450,3,[18,16400])) (.leaf (19008,3,[576,16896])))) (.branch 1302 (.branch 1271 (.leaf (608274,3,[18,606224])) (.leaf (608832,3,[576,606720]))) (.branch 1333 (.leaf (5445638,5,[67586,135172,1048582,5439494])) (.branch 1364 (.leaf (6494400,5,[67648,135296,2097344,6488256])) (.leaf (5986326,6,[67586,135172,540688,1048598,5963798])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (7035584,6,[67648,135296,541184,2097856,7013056])) (.leaf (3148899,5,[1057,2114,2097248,3145827]))) (.branch 1488 (.leaf (3156298,5,[2114,8456,1048586,3146058])) (.leaf (743446,6,[22,67586,135172,540688,720918])))) (.branch 1581 (.branch 1550 (.leaf (744128,6,[704,67648,135296,541184,721600])) (.leaf (3165811,6,[16912,1048595,2098785,2099810]))) (.branch 1612 (.leaf (3173210,6,[16912,1050714,1057050,2097984])) (.branch 1643 (.leaf (5479431,6,[33793,67586,135172,1048583,5472263])) (.leaf (6764992,6,[67648,135296,270592,2097600,6750656]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (3165811,6,[1057,16912,2099810,3146355])) (.leaf (3173210,6,[8456,16912,1050714,3146586]))) (.branch 1767 (.leaf (101379,3,[3,99329])) (.leaf (338240,3,[320,336128])))) (.branch 1860 (.branch 1829 (.leaf (236551,6,[7,33793,67586,135172,229383])) (.leaf (473536,6,[448,67648,135296,270592,459200]))) (.branch 1891 (.leaf (3174267,7,[1057,8456,16912,2100066,3146619])) (.branch 1922 (.leaf (3174267,7,[1057,8456,16912,1050715,3146619])) (.leaf (3157355,6,[1057,2114,8456,2097504,3146091])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (3157355,6,[1057,2114,8456,1048587,3146091])) (.leaf (338240,4,[320,270592,327680]))) (.branch 2046 (.leaf (101379,4,[3,33793,98304])) (.leaf (6256670,6,[67586,135172,540688,1318942,5177344])))) (.branch 2139 (.branch 2108 (.leaf (2117216,5,[1056,2112,17952,2097760])) (.leaf (1075226,5,[2050,8200,24600,1048602]))) (.branch 2170 (.leaf (5445638,4,[135172,1116166,5439494])) (.branch 2201 (.leaf (6494400,4,[135296,2164928,6488256])) (.leaf (5986326,5,[135172,540688,1116182,5963798])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK420 : vaz 16777215 133905 vdj = true := by decide +kernel
abbrev vgP420 : List (Nat × Nat) := [(16506615,10),(16743390,10),(11562875,9),(14408727,8),(15694784,8),(16641915,10),(16236015,10)]
abbrev vhk := vc3 16777215 133905 11 [1048607,2098144,5210112,33825,67650,135300,270600,541200] vgP420
abbrev vhf := vdq 16777215 0xfffffffffffffffffffffffffff vet 11 vhk
abbrev vhg := vbp (vcl vdj vef) 16777215 133905 0xfffffffffffffffffffffffffff vet 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck420_0 : ((vhf.drop 0).take 12).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck420_1 : (vhf.drop 12).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved420 : vhk.all (vbp (vcl vdj vef) 16777215 133905 0xfffffffffffffffffffffffffff vet 11) = true := vf8 (vcl vdj vef) 16777215 133905 16643310 0xfffffffffffffffffffffffffff vet 8 vhk (by decide +kernel) (vbw (xs:=vhf) (p:=vhg) (d:=0) vgCheck420_0 vgCheck420_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU420 : V 16777215 133905 [1048607,2098144,5210112,33825,67650,135300,270600,541200] 11 := vh (Q:=133905) (M:=16777215) (A:=[1048607,2098144,5210112,33825,67650,135300,270600,541200]) (K:=11) (target:=133905) (ngoal:=16643310) (m60:=0xfffffffffffffffffffffffffff) (guard:=vet) (binit:=2303772731489) (lanes:=[(16506615,10),(16743390,10),(11562875,9),(14408727,8),(15694784,8),(16641915,10),(16236015,10)]) (v5 vef vgTreeOK420) (by decide +kernel) (bc (vb 0xdf1041451861c72252482892ca30b35738c3cd40e44f4a34d05115525135d45677ea8715168d88d58e0 viq rfl) (bc (vb 0x250460870c50c805f0820c32012442972ca30b34938c3e340e44f48d4d05125515d45277ea8715d68d88d58e0 viq rfl) (bc (vb 0xa70c31041451861d02072482892ca31634b38c39f4204624a34e450d50e5aa5cf5d24135d4417915 vir rfl) (bc (vb 0xd31041651aa1d02112522852c630735738838938a38b3a34cc50d5675cf7987df8604d5554 vis rfl) (bc (vb 0x1106a0900d31121651821c32012442972c63073453883a320a34b4cc52754d5cf7987df8604d5 vis rfl) (bc (vb 0xa00c31041451861e42072482892ca31634b38c3cd40e46248f4d05114d25935d47a752a5f1897898915 vgU411 rfl) (bc (vb 0x1201451861c72082672892ca30b34c3983cd40e44f4904e45115525935547a55aa871896897795 vgU418 rfl) vc))))))) vgSolved420
lemma vgU427 : V 255 225 [67,12,21,42] 5 := va (Q:=225) (M:=255) (A:=[67,12,21,42]) (K:=5) (target:=225) (ngoal:=30) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU429 : V 255 218 [67,12,21,42] 5 := va (Q:=218) (M:=255) (A:=[67,12,21,42]) (K:=5) (target:=218) (ngoal:=37) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey431 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x76c000008fc000001f800000db0000076c0000036c00001db000001b0000003f000000ed800000db000001f80000038e00000f1c0000161800003860000036c000006d800000618000018600000360000007e00000061800001860000070c0000061800000d8000002c3000001860000030c0000161800001b0000003f000000e1800000c3000001b0 0x2400000024000000380000003000000040000000c00000180000001000000020000000c000000030000003800000004000000080000020800001040000000c0000001800000018000000600000020000001e0000000180000002000000040000001800000180000008200000006000000080000001000000300000007000000208000000300000030 0x6000000048000000480000018000000600000006000000490000003000000070000004900000018000000480000000e0000010400000618000018600000060000000c000000410000010400000060000004800000020800000060000020800000208000004800000203000000860000000c0000020800000900000009000000818000004100000120 0x2480000081c000000900000092000002480000012400001030000013000000090000006d80000049000000900000008200000410000010180000206000001240000049000000000000000000000240000000000000000000001040000040c0000000000000000000024300000104000001040000101800001300000024000000c18000008300000000 0x40c000000000000000000000000000040c00000000000019b000000000000024000000818000009b00000138000002080000081c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 0x80000000c0000001800000040000000a00000010000000200000003000000080000001400000020000000400000008000000100000002000000040000000800000010000000180000003000000060000000c000000180000003000000060000000c000000180000003000000060000000c000000180000003000000080000000c000000180000003
def vgTree431 : vbd := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (432,3,[48,288])) (.leaf (390,3,[6,130,262]))) (.branch 93 (.leaf (902,3,[130,518,774])) (.leaf (504,4,[56,72,288])))) (.branch 186 (.branch 155 (.leaf (432,3,[48,144,304])) (.leaf (707,3,[2,65,515]))) (.branch 217 (.leaf (195,3,[2,3,65])) (.branch 248 (.leaf (195,3,[3,67,130])) (.leaf (707,3,[130,515,579])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (432,3,[48,144])) (.leaf (390,3,[6,130]))) (.branch 372 (.leaf (902,3,[2,260,518])) (.leaf (390,3,[2,6,260])))) (.branch 465 (.branch 434 (.leaf (195,3,[3,65])) (.leaf (504,3,[120,288]))) (.branch 496 (.leaf (432,3,[16,48,288])) (.branch 527 (.leaf (390,3,[6,260])) (.leaf (195,3,[3,130]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (438,4,[6,48,292])) (.leaf (438,4,[6,48,146]))) (.branch 651 (.leaf (902,4,[260,390,518])) (.leaf (707,4,[65,195,515])))) (.branch 744 (.branch 713 (.leaf (967,4,[2,65,260,519])) (.leaf (455,4,[2,7,65,260]))) (.branch 775 (.leaf (504,4,[56,72,144,312])) (.branch 806 (.leaf (438,4,[6,48,146,310])) (.leaf (950,5,[48,292,438,518])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (504,4,[16,56,72,288])) (.leaf (432,3,[16,48,304]))) (.branch 930 (.leaf (950,4,[48,146,518,822])) (.leaf (219,4,[3,24,73])))) (.branch 1023 (.branch 992 (.leaf (950,5,[2,48,292,518])) (.leaf (219,4,[3,24,146]))) (.branch 1054 (.leaf (63,3,[7,9,18])) (.branch 1085 (.leaf (575,3,[9,18,519])) (.leaf (950,4,[18,48,292,518]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK431 : vaz 2047 1701 vgTree431 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgv : V 2047 1701 [519,56,73,146,292] 8 := vh (Q:=1701) (M:=2047) (A:=[519,56,73,146,292]) (K:=8) (target:=1701) (ngoal:=346) (m60:=1073741823) (guard:=2080) (binit:=2210) (lanes:=[(1755,6),(1974,6)]) (v5 vgKey431 vgTreeOK431) (by decide +kernel) (bc (vb 0x940c31041521851c621824728830e31328d2a527128a vgU427 rfl) (bc (vb 0x180410820cd1031441931c520624728821235420e265231289 vgU429 rfl) vc)) (by decide +kernel)
lemma vit : V 47256357632 8590082304 [2816,180224,11534336,4296032512,8592065024] 7 := va (Q:=8590082304) (M:=47256357632) (A:=[2816,180224,11534336,4296032512,8592065024]) (K:=7) (target:=8590082304) (ngoal:=38666275328) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viu : V 47244823296 8590082304 [2816,180224,4294983936,8589967872] 6 := va (Q:=8590082304) (M:=47244823296) (A:=[2816,180224,4294983936,8589967872]) (K:=6) (target:=8590082304) (ngoal:=38654740992) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma viv : V 65535 10577 [4103,8640,19968,585,1170,2340] 9 := va (Q:=10577) (M:=65535) (A:=[4103,8640,19968,585,1170,2340]) (K:=9) (target:=10577) (ngoal:=54958) (m60:=vgNd) (guard:=vgN8) (binit:=9054305) (lanes:=[(63195,8),(64950,8),(45275,7),(60848,7)]) (by decide +kernel) (bc (vb 0x904a0840a112215b18f1d001c0552962d930c3521981e436905f28d1aa28714804304b125171102 vit rfl) (bc (vb 0x560950cd1221611991d020f25f28a2c90d83521e436908404306568829b14b12a171 vit rfl) (bc (vb 0x904a0840a112215b18f1d001c05f28d2d928c3521aa1e436928714804304b125171102 viu rfl) (bc (vb 0x4304404d1221611991d020f25f28a2c90653521e436968829b14b12a171 viu rfl) vc)))) (by decide +kernel)
lemma vhs : V 65535 375 vgA1 6 := va (Q:=375) (M:=65535) (A:=vgA1) (K:=6) (target:=375) (ngoal:=65160) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU471 : V 65535 371 vgA1 6 := va (Q:=371) (M:=65535) (A:=vgA1) (K:=6) (target:=371) (ngoal:=65164) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma ve8 : V 4095 53 [519,1080,73,146,292] 4 := va (Q:=53) (M:=4095) (A:=[519,1080,73,146,292]) (K:=4) (target:=53) (ngoal:=4042) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf2 : V 766771245 687865889 [45,754974720,17039361,136314888,545259552] 4 := va (Q:=687865889) (M:=766771245) (A:=[45,754974720,17039361,136314888,545259552]) (K:=4) (target:=687865889) (ngoal:=78905356) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vev : V 511 19 [7,56,73,146] 3 := va (Q:=19) (M:=511) (A:=[7,56,73,146]) (K:=3) (target:=19) (ngoal:=492) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey496 : Nat → List W → Nat := vad 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x5caa00014c2a800298550004d9090009f3320001e6640003ccc80007aaa0009f3320015eaa8001b330000356060005caa0000ac154003186600065c0c000b161600176c2c002c5858005db0b000b17600017aec0002c05d8005b0bb000b01760016c2ec002c5d80005ebb0000ad5400013a640002b550000530aa0003a6060013a640000d8198004d9090000e666000e1dc0001b3300003b077000d61ba0013e664001eb8380057aaa000ad540001d7838003406e80070e0e000dba1a0014c2a8003186600065c0c000e61dc001bb7400003d550002f5550006eccc0019f330003b770000079990003606600074c0c0026c848004e990000560aa000d5818002985500056aa0000cb818000b9540003186600036660 0x8a000000828000010500000490000002012000004440000444000008880000201200004028000103000001006000040a00000401400008060000100c000000160000402c00000058000100b00000160000082c000000058000100b000000160000402c0000058000020b0000041400000824000010500000100a00002006000082400000801800010090000044400001c000001030000010070000201a0000402400008038000100a000041400000403800000068000000e00009a000000402800008060000100c000041c0000134000000444000010050000200c00008300000107000000888000020060000400c0002480000049000000200a000040180001050000020a00000980000011400000106000002060 0x1022000040088000801100008101000041200000402400008048000100a000061320000828000023000000460000008a0000008140000106000004c000000160000012c00000058000004b000000160000012c000000058000020b000000160000082c0000058000004b0000020440000124000002500000020a0000086000001240000010180000490000002006000205c000023000000a071000141a2000124000004080800020a00000940000053808000406880010e020001020200008280000106000004c000002004400028740000080500004500000040c000013000000a71000001009000140620002040400040808000a190000140a200051808000801100014a200004080800028540001002200014620 0x142a0000440a8002004400040808000092000000622400010c8800020a00000920000016828000a31000014602000142a0000281440010022000204040001020200020404000408080008101000102200002044000040088000801100010162000282c400040d80000a1b00002944000020440000a51000010022000102020002864000050188000810100004262000408800008110000100220004008800028644000a38100014a2200020440000810100010022000204040004080800040088001002200020404000400880008110000010500000a15100028c44000811100010220000021910002004400050c080020c048004088000040088000810100020845000408800008301800081100002084600020440 0x40880001042280020845000418090001022200008240000184c80004a220001432200052888001022000020404000408800008011000208460004180c0002040400040808000858100014b020002164000052c800008011000100220002004400040088000811000010220000811000010220000204400004108a00028604001022000008011000418090000860000081100001022000020044000801100010222000102020004088800081100001020200020044000408080008301a001002200020044000408080008211c001022000002511000204440004088800106230002044000004900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x8311200012400000248000005a0a00081110001022200000000000000000000000000000000000000000000000000810160010602c002040400040808000811000010220000200458004108b000801100010022000204400004088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x60000000c00000018000000300000008000000100000002000000040000000800000010000000180000003000000060000000c000000180000003000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000060000000c000000180000003000000060000000c000000180000003000000080000001000000018000000400000008000000100000002000000040000000600000010000000200000004000000080000000c00000018000000300000008000000100000002000000040000000800000010000000200000004000000060000000c000000180000003000000060000000c000000180000003000000060000000c000000180000003
def vgTree496 : vbd := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (222816,3,[8288,83488,132160])) (.leaf (405708,3,[8384,131140,266380]))) (.branch 93 (.leaf (189776,3,[17664,41296,132160])) (.leaf (416780,3,[19456,132100,268300])))) (.branch 186 (.branch 155 (.leaf (354976,3,[8352,84512,264320])) (.leaf (340138,3,[8352,65570,266378]))) (.branch 217 (.leaf (218630,3,[4102,83458,132100])) (.branch 248 (.leaf (176213,3,[4101,41041,131140])) (.leaf (321936,3,[18688,41360,264320])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (317705,3,[18688,33025,268297])) (.leaf (119555,3,[4099,33025,82690]))) (.branch 372 (.leaf (110643,3,[4099,41009,65570])) (.leaf (31129,4,[2184,4105,8593,18688])))) (.branch 465 (.branch 434 (.leaf (487136,4,[8416,85536,132160,264320])) (.leaf (425164,4,[8384,19456,132164,268428]))) (.branch 496 (.leaf (226918,4,[4102,8288,83490,132164])) (.branch 527 (.leaf (193877,4,[4101,17664,41297,132164])) (.leaf (31402,4,[2184,4106,8352,18978]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (454096,4,[19712,41424,132160,264320])) (.leaf (471278,4,[8416,65570,131140,266382]))) (.branch 651 (.leaf (416780,3,[4108,19456,132100,264200])) (.leaf (405708,3,[4108,8384,131140,262280])))) (.branch 744 (.branch 713 (.leaf (340138,3,[4106,8352,65570,262280])) (.leaf (449805,4,[19712,33025,132100,268301]))) (.branch 775 (.leaf (462350,4,[14,69122,132100,264200])) (.branch 806 (.leaf (426205,4,[13,32977,131140,262280])) (.leaf (482830,4,[4110,85506,132100,264200])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (354976,3,[8352,18944,66080,264320])) (.leaf (359082,4,[4106,8352,84514,264328]))) (.branch 930 (.leaf (251655,4,[4103,33025,83714,132100])) (.leaf (326041,4,[4105,18688,41361,264328])))) (.branch 1023 (.branch 992 (.leaf (438493,4,[4109,41169,131140,262280])) (.leaf (241783,4,[4103,41073,65570,131140]))) (.branch 1054 (.leaf (222816,3,[8288,17920,66080,132160])) (.branch 1085 (.leaf (231280,4,[1792,33136,66080,132160])) (.leaf (29491,4,[546,4099,8497,17152])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (317705,3,[4105,18688,33025,268297])) (.leaf (110643,3,[4099,8240,41009,65570]))) (.branch 1209 (.leaf (321936,3,[8336,18688,41360,264320])) (.leaf (119555,3,[4099,17152,33025,82690])))) (.branch 1302 (.branch 1271 (.leaf (340138,3,[4106,8352,65570,266378])) (.leaf (354976,3,[8352,18944,84512,264320]))) (.branch 1333 (.leaf (321936,3,[8336,18688,33040,264320])) (.branch 1364 (.leaf (354976,3,[8352,66080,84512,264320])) (.leaf (388016,4,[8368,19200,41392,66080,264320])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (363440,4,[176,2816,33200,66080,264320])) (.leaf (372923,4,[4107,8368,41137,65570,262280]))) (.branch 1488 (.leaf (360635,4,[11,176,32945,65570,262280])) (.leaf (372923,4,[4107,8368,32785,65570,266379])))) (.branch 1581 (.branch 1550 (.leaf (360635,4,[11,176,32785,65570,262283])) (.leaf (388016,4,[8368,19200,33040,84768,264320]))) (.branch 1612 (.leaf (363440,4,[176,2816,33040,68384,264320])) (.branch 1643 (.leaf (383755,4,[4107,19200,33025,84738,264200])) (.leaf (363275,4,[11,2816,33025,68354,264200]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (383755,4,[4107,19200,33025,66050,268299])) (.leaf (363275,4,[11,2816,33025,66050,264203]))) (.branch 1767 (.leaf (416780,3,[4108,19456,132100,268300])) (.leaf (405708,3,[4108,8384,131140,266380])))) (.branch 1860 (.branch 1829 (.leaf (176213,3,[4101,8272,41041,131140])) (.leaf (189776,3,[8272,17664,41296,132160]))) (.branch 1891 (.leaf (218630,3,[4102,17920,83458,132100])) (.branch 1922 (.leaf (222816,3,[8288,17920,83488,132160])) (.leaf (359082,4,[4106,8352,23050,84514,264328])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (326041,4,[4105,12441,18688,41361,264328])) (.leaf (31402,4,[2184,4106,8352,18978,23050]))) (.branch 2046 (.leaf (31129,4,[2184,4105,8593,12441,18688])) (.leaf (31129,4,[273,4105,6281,8336,18688])))) (.branch 2139 (.branch 2108 (.leaf (326041,4,[4105,8336,18688,33041,268425])) (.leaf (317705,3,[18688,33025,264200,268297]))) (.branch 2170 (.leaf (340138,3,[8352,65570,262280,266378])) (.branch 2201 (.leaf (340138,3,[8352,65570,69674,266378])) (.leaf (189776,3,[17664,33040,41296,132160])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK496 : vaz vgN7 3559 vgTree496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU496 : V vgN7 3559 [4111,8432,20224,33041,66082,132164,264328] 9 := vh (Q:=3559) (M:=vgN7) (A:=[4111,8432,20224,33041,66082,132164,264328]) (K:=9) (target:=3559) (ngoal:=1045016) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820) (binit:=0x9659659659649249249249249248a28a2) (lanes:=[(784247,7),(916411,7),(982493,7),(1015534,7),(850329,5),(883370,5),(897211,5),(912304,5),(949452,5),(962781,5),(974093,5),(978384,5),(995566,5),(1007118,5),(1011424,5),(634931,4),(643843,4),(700501,4),(714064,4),(742918,4),(747104,4),(841993,4)]) (v5 vgKey496 vgTreeOK496) (by decide +kernel) (bc (vb 0xe91041451861d22072482892de30a34b38c3cd40e3cf4b04d065d6a66674ed6ac66f6b14da4db vhs rfl) (bc (vb 0xa70c31041451911c620724829d2c930a34b38c3cd38e46f48f4d065e6a64a966d6ac4f04926b149b4d3 vgU471 rfl) (bc (vb 0x505208600809e1890070022692832c130b34c38a3ce4303cf48d4d065d6a66674ad6ac66f4d16b149a49b4d3 vhs rfl) (bc (vb 0x120450860690821831c121e2482892c730b34a38c3f040e40f48d4d065d6a66674ad6ac66f6b149a49b4d3 vhs rfl) (bc (vb 0x580a710214f19e1c520325b29d2c63073482c93ca42d46f48b4cc5b03696513e54923ec9714ce4da4d34d74e6 ve8 rfl) (bc (vb 0x170410a710e14319e1c621a24229d2c53072c93883ec40a46f48b4cc4295f04d16a54926ad97139b4cf4d34d84e6 ve8 rfl) (bc (vb 0x430670c210418f1c521a25b29d2de30a34b1a93c740946f4884cc5b05ed3253524cd4e64ce4b13d8ad0ad34d74ec ve8 rfl) (bc (vb 0x170580a70f110414518f1c620124229d2c332634b18a3c740846f4894cc4ad3f06516a535274d6a974e4db4dead04da ve8 rfl) (bc (vb 0x804909c10e14f19905a26f29e2c63161132d83ec42d45b1034d54f13262e919144a10b73010c98599d vf2 rfl) (bc (vb 0x580c210414f1861c521a25b29d2de30a34b1a93c742d4494884cc5b04af4513253524cd4e64ce9b13e7ad04d34d74ec ve8 rfl) (bc (vb 0x4908610e08f1911d205926929e2dc30312731b3d31ad1d83d64d54f13f01ef05a30a2dd2e628c28dad0 vf2 rfl) (bc (vb 0x804908b0cc10414f18118605c26909911e32634319b3d642d4534584d54f13ec47035d64218a36710e192407b91 vf2 rfl) (bc (vb 0x804108610e09919e05c21a26729d2d130311b3a93ec2d34582d64d54f12f046f30f20210a2122a618c28db07 vf2 rfl) (bc (vb 0x170410c210e14f19e1dd21a2442862c530a2e93ec4074494884cc3305ef4516a549248d6a69b14e7b13 ve8 rfl) (bc (vb 0x804908b0cc10e15c19901e05a24408124632611b3833ec4164534584d54f142d47019110a10f729127712b9d vf2 rfl) (bc (vb 0x8b0cc1041451911d221a25b09d15e3033463a93c73c83ef4b04c94f126630a98f990ae7b2c vev rfl) (bc (vb 0x208b0cc11b15a1911d220524409d25e3033673863c83ef4b04c93b14e630a30e4cd4cfa10ae9b2c vev rfl) (bc (vb 0x4b0820cc1041511851d221a25b09d19e3033463a93c736f4b04c94f126630a3ce98f990ae7b2c vev rfl) (bc (vb 0x1a05d08b0cc1041511851d220125b08219e3263463833c736f4b04c94f126938a3ce98f990ae7b2c vev rfl) (bc (vb 0xb0410820cc11b15d1911d221a24408525e3033673863ef4b04c94f132638a38ea10ae9b2c vev rfl) (bc (vb 0x1d05108b0cc11b1411821d221a24408525e3263433863ef4b04c94f136738a38ea10ae9b2c vev rfl) (bc (vb 0x505a08b00c15e1911d220225b09d3063673833c81b03ef4874c94f126938a30e94d94f950ae6b2c vev rfl) vc)))))))))))))))))))))) (by decide +kernel)
lemma vgw : V 4095 956 [519,1080,448,73,146,2340] 8 := va (Q:=956) (M:=4095) (A:=[519,1080,448,73,146,2340]) (K:=8) (target:=956) (ngoal:=3139) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU502 : V 65535 3491 vgA0 7 := va (Q:=3491) (M:=65535) (A:=vgA0) (K:=7) (target:=3491) (ngoal:=62044) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viw : V 187245 147745 [45,184320,4161,16644,133152] 6 := va (Q:=147745) (M:=187245) (A:=[45,184320,4161,16644,133152]) (K:=6) (target:=147745) (ngoal:=39500) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU506 : V 255590415 185073665 [15,251658240,17039361,34078722,136314888] 6 := va (Q:=185073665) (M:=255590415) (A:=[15,251658240,17039361,34078722,136314888]) (K:=6) (target:=185073665) (ngoal:=70516750) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU509 : V 65535 412 vgA1 6 := va (Q:=412) (M:=65535) (A:=vgA1) (K:=6) (target:=412) (ngoal:=65123) (m60:=vgi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU511 : V 65535 2396 vgA1 6 := va (Q:=2396) (M:=65535) (A:=vgA1) (K:=6) (target:=2396) (ngoal:=63139) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU513 : V 4095 305 [7,56,448,585,1316] 5 := va (Q:=305) (M:=4095) (A:=[7,56,448,585,1316]) (K:=5) (target:=305) (ngoal:=3790) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU515 : V vgN7 35740 vgA6 9 := va (Q:=35740) (M:=vgN7) (A:=vgA6) (K:=9) (target:=35740) (ngoal:=1012835) (m60:=0xffffffffffffffffffffffff) (guard:=vet) (binit:=2442268387489) (lanes:=[(1044472,8),(779992,7),(974214,7),(978352,7),(1012223,7),(1031743,7),(965686,6)]) (by decide +kernel) (bc (vb 0x1a05b0b00c11021441851c620824928a3253433873cb40d44e48f4d04e649c4a975242c4f199e4a7 vgU502 rfl) (bc (vb 0x201b0a90d210612618d1c120824f2832de1a534c2473c94104b04ca67140b35a4ce12712d42c viw rfl) (bc (vb 0x3004409c04810914c18e04111925e28215a3161a63933d442c44339b3d53f132511214a38b10610f9ada10985 vgU506 rfl) (bc (vb 0x201b09e0c810114d18e0c621225a2832cf0e53c942c3c44904ca4f110b1294a74ad130485 viw rfl) (bc (vb 0x25a29b2de30a34b38c3e940d44e48f4d04254664a742c46d4b04f1 vgU509 rfl) (bc (vb 0x1ad1f02122472882c930a34b3a73cc40d3ce48f4d06656a676966c69a49b77149149e4d3 vgU511 rfl) (bc (vb 0x260470890e91011430651cf15225a2842c63083423273c542c2ca48b4cc4eb6ad3713db4904f048e4d3 vgU513 rfl) vc))))))) (by decide +kernel)
lemma vgx : V 1023 691 [71,56,137,274,548] 7 := va (Q:=691) (M:=1023) (A:=[71,56,137,274,548]) (K:=7) (target:=691) (ngoal:=332) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf3 : V 1023 244 [7,56,73,146,292] 7 := va (Q:=244) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=244) (ngoal:=779) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU522 : V 511 209 [71,184,9,18,36] 6 := va (Q:=209) (M:=511) (A:=[71,184,9,18,36]) (K:=6) (target:=209) (ngoal:=302) (m60:=vgN7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU524 : V 1023 457 [67,140,304,21,42] 6 := va (Q:=457) (M:=1023) (A:=[67,140,304,21,42]) (K:=6) (target:=457) (ngoal:=566) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vix : V 8191 3601 [519,1080,2496,73,146,292] 8 := va (Q:=3601) (M:=8191) (A:=[519,1080,2496,73,146,292]) (K:=8) (target:=3601) (ngoal:=4590) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5695,7),(7899,7)]) (by decide +kernel) (bc (vb 0x18d1ce2102472882e72492a627190a vgU522 rfl) (bc (vb 0xa60c31041711851c62102472882c930a34d2e790e90b vgU524 rfl) vc)) (by decide +kernel)
lemma vf4 : V 8191 4218 [7,568,448,1097,2194,4388] 8 := va (Q:=4218) (M:=8191) (A:=[7,568,448,1097,2194,4388]) (K:=8) (target:=4218) (ngoal:=3973) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vht : V 127 56 [19,12,37,10] 6 := va (Q:=56) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=56) (ngoal:=71) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viy : V 16383 5491 [519,56,1472,73,2194,4388] 8 := va (Q:=5491) (M:=16383) (A:=[519,56,1472,73,2194,4388]) (K:=8) (target:=5491) (ngoal:=10892) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vf5 : V 255 165 [19,44,69,138] 6 := va (Q:=165) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=165) (ngoal:=90) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU551 : V 1023 850 [3,76,176,277,554] 7 := va (Q:=850) (M:=1023) (A:=[3,76,176,277,554]) (K:=7) (target:=850) (ngoal:=173) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgy : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viz : V 1023 565 [7,56,73,146,292] 7 := va (Q:=565) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=565) (ngoal:=458) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vew : V 1023 876 [67,140,48,277,42] 7 := va (Q:=876) (M:=1023) (A:=[67,140,48,277,42]) (K:=7) (target:=876) (ngoal:=147) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhu : V 1023 865 [3,76,176,21,298] 7 := va (Q:=865) (M:=1023) (A:=[3,76,176,21,298]) (K:=7) (target:=865) (ngoal:=158) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU575 : V 65535 65185 vgA1 7 := va (Q:=65185) (M:=65535) (A:=vgA1) (K:=7) (target:=65185) (ngoal:=350) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhv : V 65535 65057 vgA1 7 := va (Q:=65057) (M:=65535) (A:=vgA1) (K:=7) (target:=65057) (ngoal:=478) (m60:=vcs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU581 : V vgN7 1044641 vgA6 9 := va (Q:=1044641) (M:=vgN7) (A:=vgA6) (K:=9) (target:=1044641) (ngoal:=3934) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x25f2a02e130a34b38c3ea40d44e48f4d04254674a842b46c4ad4f1 vgU575 rfl) (bc (vb 0x1931d42152472882c930a34b3a83cc40d44e40f4504617a57e746a7ab7ec42d4717917d2 vhv rfl) (bc (vb 0x430d31151541841c62052472892c830a36838b3cc40d44f40e4617a57e746a7ab7ec42d4717917d2 vhv rfl) (bc (vb 0x140550930c21031411851c62042482892c732834a38b3cc40e44f3cd4104617a57e746a7ab7ec42d4717917d2 vhv rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := vax (Ms:=47983020844) (Ks:=10) (by decide +kernel) (v0 rfl vgU5)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := vax (Ms:=vgg) (Ks:=10) (by decide +kernel) (v0 rfl vgU19)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := vax (Ms:=46182346795) (Ks:=10) (by decide +kernel) (vb 0x430520c21201441931d421f2562a42d830934b3a23ca14c18d1cf3ce1501851c6 vi3 rfl)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := vax (Ms:=647653798) (Ks:=10) (by decide +kernel) (vb 0x580951541d220f2ce65e vgU38 rfl)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := vax (Ms:=47983020844) (Ks:=10) (by decide +kernel) (vb 0x842222612e439c3db45e vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := vax (Ms:=920128950) (Ks:=10) (by decide +kernel) (vb 0x640a10d81231621d220f2912d04c650358565e6da vji rfl)
abbrev vgExt2047 : List Nat := [63,4032,258048,vd4,vd5,vd6,ve0,vfv,vg5,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vak 2047 6 vgExt2047 (fun w : Nat => if w = vd7 then ve0 else if w = vd8 then vfv else if w = vd9 then vg5 else if w = vea then 558482096648 else if w = veb then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(2611977808294,570573216,9),(2931315179562,146028888096,7),(2611350077478,274878431264,7),(732292098688,695784833152,8),(2611350079872,2199023780224,7),(2611340274048,2336462356864,7),(2611977652608,2474471588224,7),(3071639816960,2483162185984,8)]) (by decide +kernel) (bc (vb 0x1e0410820f11121431ad1c420525a29b2c632c34738894d98ea4f vgU57 rfl) (bc (vb 0x440822262602ea8288498cc vgU3 rfl) (bc (vb 0x430442142552d88268678ea vgU3 rfl) (bc (vb 0x2206c08c0ce1101521a01c12242422ae94a9cb vdt rfl) (bc (vb 0x950d81541d220f2d082786a8e6 vcg rfl) (bc (vb 0x21a2ce39e2266a73aa vgU8 rfl) (bc (vb 0x1da2082ce2e63aa46721e68c212 vgU8 rfl) (bc (vb 0x2204a12815c1a11c92a72ce3242db42a45e vf1 rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := vax (Ms:=61203521145) (Ks:=10) (by decide +kernel) (vb 0x80470850ca08c14914b30e3913927a0823824 vi7 rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := vax (Ms:=vfh) (Ks:=10) (by decide +kernel) (v0 rfl vgU82)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := vax (Ms:=13581555) (Ks:=10) (by decide +kernel) (vb 0x1408508e14819820b212315391317 vja rfl)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := vax (Ms:=62277267130) (Ks:=10) (by decide +kernel) (vb 0x240410920c21031441911c52222462872c83203493a33ca vh4 rfl)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := vax (Ms:=62292471424) (Ks:=10) (by decide +kernel) (vb 0x240580920d61171541911cc2221c93203483a33c60853c43c23c1310 vh4 rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := vax (Ms:=61203521145) (Ks:=10) (by decide +kernel) (v0 rfl vgU121)
abbrev vgExt3071 : List Nat := [63,4032,258048,vd4,vd5,vd6,ve0,vfv,vg5,558482096648,ve1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vak 3071 6 vgExt3071 (fun w : Nat => if w = vd7 then ve0 else if w = vd8 then vfv else if w = vd9 then vg5 else if w = vea then 558482096648 else if w = vct then ve1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3504706895091,722081,10),(2844342093376,77309412352,7),(2914135416832,146028953600,7),(2886224945152,549756403712,7),(715118977024,695785291776,8),(3908420242944,1108101563392,7),(2983935606811,2207613714433,9),(3367254560817,2267742928929,7),(3193316171776,2345052749824,9),(3092862992413,2474320592897,8),(3908420468792,2757369200672,8),(3435986947250,3298535408800,8),(206163488787,206159020033,8)]) (by decide +kernel) (bc (vb 0xab0ec1031441851c62302712872c830934a3973d840b44c48d4ce911952a13a54 vgU135 rfl) (bc (vb 0x9f0c714b2252432e38288498ea vgU3 rfl) (bc (vb 0x900ce1512262602e38288498ea vgU3 rfl) (bc (vb 0x8e0d01512142562d78268688ea vgU3 rfl) (bc (vb 0x2206c08c0ce1101521a01d42242562ae0974061c124288994a9cb vdt rfl) (bc (vb 0xaa0e314b2292432c48288498ca vgU3 rfl) (bc (vb 55333779047466 vgU153 rfl) (bc (vb 0x810e15a2252cd3aa41241e6a9 vgU8 rfl) (bc (vb 0x2d06e0b10d11141551961d72202612a22e332c3413823c394d98e9cfa50 vgU160 rfl) (bc (vb 0x1c08a1101412270a82e53aa45d61e68c vh7 rfl) (bc (vb 0x2a0640c710d1411e22a82d0129363412406 vf1 rfl) (bc (vb 0x1410e14819829231712642a2a9 vf1 rfl) (bc (vb 0x8c0ce1031521a01e222426c2ae1103043054064874c858990a94b vdt rfl) vc))))))))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := vax (Ms:=32715696000) (Ks:=10) (by decide +kernel) (v0 rfl via)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := vax (Ms:=51254590400) (Ks:=11) (by decide +kernel) (v0 rfl vgU188)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := vax (Ms:=46182346795) (Ks:=10) (by decide +kernel) (v0 rfl vid)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := vax (Ms:=50478379055) (Ks:=11) (by decide +kernel) (vb 0x1408e0e01031481982642923173913e350d55f810 vgU196 rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := vax (Ms:=33286125535) (Ks:=11) (by decide +kernel) (v0 rfl vie)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := vax (Ms:=48318569325) (Ks:=10) (by decide +kernel) (vb 0x604708c0e40121c120826008e3033893e178425f3ca vi7 rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,vd4,vd5,vd6,ve0,vfv,vg5,vfw,ve1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vak 3583 6 vgExt3583 (fun w : Nat => if w = vd7 then ve0 else if w = vd8 then vfv else if w = vd9 then vg5 else if w = veb then vfw else if w = vct then ve1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3761015810944,vft,10),(3411277942784,77309542400,7),(2416992845835,146028888065,7),(2556579282957,283467841537,7),(3481070996096,1108101562496,7),(1282047912576,1245540647040,8),(2611343786880,2199023780224,7),(3573412973312,2199023403264,7),(3574151168000,2474572398592,7),(2611574997888,2474068935040,7)]) (by decide +kernel) (bc (vb 0x2d05a09b0de1211621a41c120224329c2c43203453863c742c4484b04f1951992a13a54 vgU211 rfl) (bc (vb 0xaa0df16521224d2d08298468c3 vgU3 rfl) (bc (vb 0x904a09f0cc1660e08258468ea vgU3 rfl) (bc (vb 0x908a0cc16709f0e58048468ea vgU3 rfl) (bc (vb 0xa00ea1691c924c8268468c4 vgU3 rfl) (bc (vb 0x2206c08c0ce1101521a01c12242432ae2420c710914894aa0b vdt rfl) (bc (vb 0x950d61541d220f25082786a8e6 vcg rfl) (bc (vb 0x8c0ca14939282986a8e7 vcg rfl) (bc (vb 0x1ea2272e935038845a45c68c vgU8 rfl) (bc (vb 0x1da20824e2e63aa45c21e68c227 vgU8 rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := vax (Ms:=50466061295) (Ks:=11) (by decide +kernel) (vb 0x804708c0ca14930e3927a0824 vgU222 rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := vax (Ms:=16357848000) (Ks:=10) (by decide +kernel) (vb 0x220600a10df18a31061c vgU230 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := vax (Ms:=10385895) (Ks:=10) (by decide +kernel) (vb 23098422085665497877 vja rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := vax (Ms:=647653798) (Ks:=10) (by decide +kernel) (v0 rfl vih)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := vax (Ms:=647653798) (Ks:=10) (by decide +kernel) (vb 0x580951541d220f2ce65e vih rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := vax (Ms:=12516335) (Ks:=11) (by decide +kernel) (vb 9148468630807 vgU247 rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,vd4,vd5,vd6,ve0,vfv,vg6,vfw,ve1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vak 3839 6 vgExt3839 (fun w : Nat => if w = vd7 then ve0 else if w = vd8 then vfv else if w = vea then vg6 else if w = veb then vfw else if w = vct then ve1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3505347787200,587350400,9),(2556579283776,77309411584,7),(2626372558848,146028904448,7),(206160293895,206158970881,8),(2611343843328,274878447616,7),(2611340174208,412316877184,7),(3620657433344,1108101562624,7),(1421634177836,1382979469600,8),(2542838743053,2199174250497,7),(3367254511653,2267742879777,7),(2405299126279,2199073587201,7),(3436611526656,2337032781824,7),(3436611373440,3299105309056,7)]) (by decide +kernel) (bc (vb 0x300520990de12b16c1811c220325a29b2c43053463873f190d94ea0fa50 vhp rfl) (bc (vb 0x9f0c71652062432e780c8498ea vgU3 rfl) (bc (vb 0x900ce14f2262602e780c8498ea vgU3 rfl) (bc (vb 0xce1101521a01e222426c2ae3043053864874c850990a94b vdt rfl) (bc (vb 0x8e0d014f2142562d58268678ea vgU3 rfl) (bc (vb 0x4a0901671da2082ea35b389766 vdk rfl) (bc (vb 0xaa0e71692062432c480c8498ca vgU3 rfl) (bc (vb 0x2206c0c21101411a01d22062452ae2c434c24e1e41a118918898ba0a vdt rfl) (bc (vb 0x608439c3db45982786a8e5 vcg rfl) (bc (vb 0x808e15a2252cd39239e6a93aa vgU8 rfl) (bc (vb 0x604304439a3db45982686a8e5 vcg rfl) (bc (vb 0x1ea2262e934c39239e64868e39a vgU8 rfl) (bc (vb 0x1de2123663aa22968e vgU8 rfl) vc))))))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := vax (Ms:=15270994816) (Ks:=10) (by decide +kernel) (vb 0x950d61541d220f2502ce65e7e4 vgU5 rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := vax (Ms:=654473703) (Ks:=10) (by decide +kernel) (v0 rfl vgU271)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := vax (Ms:=920346678) (Ks:=10) (by decide +kernel) (vb 0x443504e25215a35e465c vji rfl)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := vax (Ms:=12516335) (Ks:=11) (by decide +kernel) (v0 rfl vgU274)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := vax (Ms:=922975735) (Ks:=11) (by decide +kernel) (v0 rfl vgU283)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := vax (Ms:=119304647) (Ks:=10) (by decide +kernel) (vb 0x220640a10d31541901d220f24d2ce50361c65e vgU5 rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,vd4,vd5,vd6,ve0,141802094852,vg6,vfw,ve1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vak 3967 6 vgExt3967 (fun w : Nat => if w = vd7 then ve0 else if w = vd9 then 141802094852 else if w = vea then vg6 else if w = veb then vfw else if w = vct then ve1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3504703699431,672161,10),(3367254505664,68719607936,7),(2626376171520,146029412352,7),(2611343843328,274878447616,7),(427352973312,420907335680,8),(3618509949568,1108101562496,7),(3435973992486,2199023403040,7),(2626607439872,2345219932160,8),(3435973994880,3298535031168,7)]) (by decide +kernel) (bc (vb 0xed1301441851c62072712952c830934a38b3d842b44c48d4ce911952a13a54 vik rfl) (bc (vb 0x8e0c714821224d2c38298658ea vgU3 rfl) (bc (vb 0x960d51542262672e080a8498ea vgU3 rfl) (bc (vb 0x950d615420f2502ce8268678ea vgU3 rfl) (bc (vb 0x2206c08c0ce1101521a01cf2242562ae0950c31c110215424518980794a98b vdt rfl) (bc (vb 0xaa0e01482292432c48278498ca vgU3 rfl) (bc (vb 19198607538694377 vcg rfl) (bc (vb 0x2205012715c1a11cf2a62db32042a45a vf1 rfl) (bc (vb 0x1d221e39a3aa6a6229 vgU8 rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := vax (Ms:=16106189775) (Ks:=10) (by decide +kernel) (vb 0x2205f0a40e01491841c124231034d3924874c854a5e1 vid rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := vax (Ms:=528222175) (Ks:=11) (by decide +kernel) (v0 rfl vgU312)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := vax (Ms:=391999511) (Ks:=10) (by decide +kernel) (v0 rfl vgU316)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := vax (Ms:=14646775) (Ks:=11) (by decide +kernel) (v0 rfl vgU317)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := vax (Ms:=33286125535) (Ks:=11) (by decide +kernel) (vb 0x220600a10df12318a310 vie rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := vax (Ms:=385971671) (Ks:=10) (by decide +kernel) (vb 0x220600a112318a31061c via rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vd4,vd5,vd6,70901047426,141802094852,vg6,vfw,ve1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vak 4031 6 vgExt4031 (fun w : Nat => if w = vd8 then 70901047426 else if w = vd9 then 141802094852 else if w = vea then vg6 else if w = veb then vfw else if w = vct then ve1 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(2955323471319,318850433,10),(2817498624019,68719542273,7),(2405183520775,137439477761,7),(2611340116813,274877907201,7),(3050500522009,558345748481,7),(618480349203,618475880449,8),(2336464073152,2199023796608,8),(2886570345792,2336747422976,7),(2405299126720,2336512541056,7)]) (by decide +kernel) (bc (vb 0xd910415b1851c620725a2882ec30934a38b3dd40c46d4af4f19119529d3a54 vgU326 rfl) (bc (vb 0x604408521124e2cd8288658ea vgU3 rfl) (bc (vb 0x60430442142552d38258668ea vgU3 rfl) (bc (vb 1716097779136746 vgU3 rfl) (bc (vb 0x60850c32282632df8278498ea vgU3 rfl) (bc (vb 0x604508c0ce0440121a01d12242502ae08d26c1c11e24894c858790b9ca vdt rfl) (bc (vb 0x130540950cd10e14f1811c220326d2b194aa4b vil rfl) (bc (vb 0x18e1e620829a2e83aa45968c71e vgU8 rfl) (bc (vb 0x18e1da2082e53aa45921e68c226 vgU8 rfl) vc))))))))))
abbrev vgExt4063 : List Nat := [vec,ve2,vfx,vg7,1100568592384,vd7,vd8,vd9,vea,veb,vct]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vak 4063 6 vgExt4063 (fun w : Nat => if w = 63 then vec else if w = 4032 then ve2 else if w = 258048 then vfx else if w = vd4 then vg7 else if w = vd5 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3840640519736,9529656352,10),(2828238585866,77309935616,7),(2448131361320,146028888096,7),(266287975992,214748365856,8),(2552284352521,283467841537,7),(3049433169920,558345814016,7),(852557930496,833224245248,8),(3827554241324,1108772798752,10),(2578054254625,2199023386657,7),(2892662047104,2199023780224,7),(457414191744,420906926208,8),(2617782591872,2199023272320,7)]) (by decide +kernel) (bc (vb 0x1c05d09e0c11021431a51e62272442852c63223633a43c74084494a94f1a54 vgU347 rfl) (bc (vb 0x4a0961652142e08288468ea vgU3 rfl) (bc (vb 0xaa0c31491662442ca8258468cc vgU3 rfl) (bc (vb 0x2206c08c0c50c21481a016e2242442810873500a328690b94a vdt rfl) (bc (vb 0x90900c316724d2df8258468ea vgU3 rfl) (bc (vb 0x900d61682112572e38278468ea vgU3 rfl) (bc (vb 0x2206c08c0ce1101521a01d42242562ae0970c240815114124408788998b9ca vdt rfl) (bc (vb 0x1e0670810c211b1431a41e520424529c2c63213623873c84264494a94f1a54 vgU368 rfl) (bc (vb 0x608d0df0123813e582786a8d0 vcg rfl) (bc (vb 0x950e81491d23943e080486a8e6 vcg rfl) (bc (vb 0x2206c08c0ce1101521a01c12242442ae08724214894a98b vdt rfl) (bc (vb 0x8e0e01482123e781086a8e6 vcg rfl) vc)))))))))))))
abbrev vgExt4079 : List Nat := [vec,ve2,vfx,vg7,ve3,vd7,vd8,vd9,vea,veb,vct]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vak 4079 6 vgExt4079 (fun w : Nat => if w = 63 then vec else if w = 4032 then ve2 else if w = 258048 then vfx else if w = vd4 then vg7 else if w = vd6 then ve3 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3752291625344,570573184,9),(2336881641049,137858384897,8),(2474344292352,275314704384,8),(3578865405952,1099528421376,7),(2611977808256,2199593828736,8),(2611944245504,2336999227648,7),(2611440804224,2473934733696,7),(2680680503653,2611893911841,9),(2680294531982,2680227381632,9)]) (by decide +kernel) (bc (vb 0x1b05e0a40e712a15219a1c12022602a12c33263443853f1a0fa10 vgU380 rfl) (bc (vb 0x40500910050060171811dc21d24228335a2672b14ce55419660794aa4b vip rfl) (bc (vb 0xe0500910d411615719a1dc21d2672b1a4b vip rfl) (bc (vb 0x8d0df15920f2672db80a8698ea vgU3 rfl) (bc (vb 0x1c91cf2db34c1d21de4ea5265e7648 vib rfl) (bc (vb 0x1e620836739a45e3aa68e vgU8 rfl) (bc (vb 0x1de21a2e634c38846721268e3aa vgU8 rfl) (bc (vb 0x5e0820e51121431841e720525929b2c63073663883f1a50 vgU397 rfl) (bc (vb 0xf05008408a11b1491821d208c2a530e41a6276cb72a766 vgU400 rfl) vc))))))))))
abbrev vgExt4087 : List Nat := [vec,ve2,vfx,vfy,ve3,vd7,vd8,vd9,vea,veb,vct]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vak 4087 6 vgExt4087 (fun w : Nat => if w = 63 then vec else if w = 4032 then ve2 else if w = 258048 then vfx else if w = vd5 then vfy else if w = vd6 then ve3 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3705498742843,8590655521,11),(2542622236678,68720017408,7),(3584152870912,283468365824,7),(3403770495010,1099512152096,7),(1180045148171,1176821563393,8),(2267752583205,2199023403041,8),(2267752050723,2267743387681,8)]) (by decide +kernel) (bc (vb 0xa70c31041451aa1df2202622a32e43063473b13c840944a48b4cc52554d58e5cfa17a18 vgU420 rfl) (bc (vb 0x4408a15420f08e2d58278658ea vgU3 rfl) (bc (vb 0xa00ce1542272502d68298498ea vgU3 rfl) (bc (vb 0x430e014915426a2d88258698ca vgU3 rfl) (bc (vb 0x4408c0471101520601e222425f2ae09336c10e15454924224590aa0b vdt rfl) (bc (vb 0x60540890cd10e0031981d200f26d2b10c50d500800248401300790aa4b vil rfl) (bc (vb 0x920cd10e1431931d42182652b1a4b vgv rfl) vc))))))))
abbrev vgExt4091 : List Nat := [vec,ve2,vg8,vfy,ve3,vd7,vd8,vd9,vea,veb,vct]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vak 4091 6 vgExt4091 (fun w : Nat => if w = 63 then vec else if w = 4032 then ve2 else if w = vd4 then vg8 else if w = vd5 then vfy else if w = vd6 then ve3 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(3161743583616,vey,9),(2817699921932,68853710848,7),(3478923676160,146029019136,7),(2542621970437,274877923329,7),(3931186974733,558496759809,9),(2817834172436,618743808000,7),(3372623089669,1099511644161,7),(2817548890115,2199073587201,7),(2817783828497,2268028010497,7),(2748896538631,2748829417473,8)]) (by decide +kernel) (bc (vb 0x300520990de12b16c1951ca2021da29b2c631834b3833f12074c94c13053941cc34434894e98d9cfa50 vhp rfl) (bc (vb 0x8408a14f21c09b2d08288658ea vgU3 rfl) (bc (vb 0xaa0d01522262c48298498c3 vgU3 rfl) (bc (vb 0x90d514f2532cd8258678ea vgU3 rfl) (bc (vb 0x650820c312a1711991db21c25f2a12e23043693853c69ce9cf9d0 viv rfl) (bc (vb 0x451651d120f2ea65d768 vdk rfl) (bc (vb 0x90e514f25f2cd8048698ea vgU3 rfl) (bc (vb 0xf0430ce15a31045982586a8e8 vcg rfl) (bc (vb 0x810c22530e3aa41261a6a871e vgU8 rfl) (bc (vb 0x604408504d08e0191931d42182652b104908738845a09205b003268a4b vgv rfl) vc)))))))))))
abbrev vgExt4093 : List Nat := [vec,137439211520,vg8,vfy,ve3,vd7,vd8,vd9,vea,veb,vct]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vak 4093 6 vgExt4093 (fun w : Nat => if w = 63 then vec else if w = 258048 then 137439211520 else if w = vd4 then vg8 else if w = vd5 then vfy else if w = vd6 then ve3 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(2955575191974,570573216,9),(2817699873548,68853694720,7),(3446711296640,146028888192,7),(3964993014572,559016837408,9),(2817834091796,618743727360,7),(3403761584290,1099511627936,7),(2817649541705,2199174250497,7),(2817548878019,2267793064065,7),(2748997174093,2748930064641,8)]) (by decide +kernel) (bc (vb 0x300450810de06b1491991c714325a29b2cb3123463823f130a1ec3082c490d94e9cfa509e59e6 vhp rfl) (bc (vb 0x8408a15c20608c09b8288658ea vgU3 rfl) (bc (vb 0xa00ce14822624c2508298498ea vgU3 rfl) (bc (vb 0x310650820c312a1411991db2052462a12c432236939c3df19e3893e430c3ca9ce9cf9d0 viv rfl) (bc (vb 79652101939320444776 vdk rfl) (bc (vb 0x430e01491c626a8258698ca vgU3 rfl) (bc (vb 0xf08a0c315c19045982586a8e8 vcg rfl) (bc (vb 0x804c18e0122253aa61a61e6a8 vgU8 rfl) (bc (vb 0x605b08508e0191891d41882472b109209c4a5258253003268a4b vgv rfl) vc))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vg8,vfy,ve3,vd7,vd8,vd9,vea,veb,vct]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vak 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = vd4 then vg8 else if w = vd5 then vfy else if w = vd6 then ve3 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(2680069978599,672161,10),(3376918037065,77309411329,7),(2405181698243,137438953601,7),(2405181823073,206158561313,7),(2611341447173,274877923329,7),(412318724103,412317401089,8),(3441342566405,1099511644161,7),(2405181710726,2199023272320,7),(2267752696230,2267743256992,8),(2542622212486,2199023780224,7)]) (by decide +kernel) (bc (vb 0xe08a0ed1301901c420c0b129520830f00330b19842b44748d4c1489445913952991a54926 vik rfl) (bc (vb 0x609f0cc1842258298498ea vgU3 rfl) (bc (vb 0x604c0870cd1c924e8258668ea vgU3 rfl) (bc (vb 0x906a0871481652c231b45a766 vdk rfl) (bc (vb 0x608c0d320f25508d8268678ea vgU3 rfl) (bc (vb 0x60430490ce1100121a01d40642532ae2ec3050c238802224438150724c94b98a vdt rfl) (bc (vb 0x608c0df20f26608d80a8698ea vgU3 rfl) (bc (vb 0x4409014821234382686a8e5 vcg rfl) (bc (vb 0x180490870cd10e1480931430412652b12c20d510c454152a4b vgv rfl) (bc (vb 0x500840951491d239482786a8e5 vcg rfl) vc)))))))))))
abbrev vgExt4095 : List Nat := [vec,ve2,vfx,vg7,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vak 4095 13 vgExt4095 (fun w : Nat => if w = 63 then vec else if w = 4032 then ve2 else if w = 258048 then vfx else if w = vd4 then vg7 else if w = vd5 then 1100568592384 else if w = vd6 then 2266668990464 else if w = vd7 then 4399137296449 else if w = vd8 then 8798274592898 else if w = vd9 then 17596549185796 else if w = vea then 35193098371592 else if w = veb then 70386196743184 else if w = vct then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v6 (L:=[(520482222992768,839075200,9),(141081958367284,69524996128,8),(71606517046336,138261234688,8),(71743452558528,275196740736,8),(450181929789862,1100082200992,9),(19104618662144,1237487599872,7),(10308022198656,1374423105920,7),(281956013185121,412316991521,7),(281956013093579,481036337281,8),(84662719164416,4398365868032,8),(286432445071360,4956392259584,6),(49490018959371,8804867506177,8),(290556685099008,9079560863744,6),(309238283004288,9896175223168,8),(312261302317504,13194139550080,7),(26526092887424,17592488560000,8),(23158547546117,18691714449409,6),(28037648744448,18691731750912,6),(56088179245056,18700421824512,6),(97032270340096,26388581138432,7),(111051093837401,35184791520257,8),(115477081227264,70377770844160,8),(501377302470706,79164837396512,7),(395824192816768,105553116791936,7),(247451185319424,140747017815040,8),(422392853694976,140883517243392,6),(441042239383936,141837570556288,8),(167263206533504,149533581525376,7),(178713599672360,176480206192672,7),(404650813554688,87969922809856,7),(343047631593486,61572651696128,8),(317785032884224,281483969298432,6),(422281184677921,281474976841761,6),(444202697773093,281474976858145,7),(303602648373568,286010462322944,7),(291095704252419,290545948164097,7),(431077277720614,290339789357088,7),(308413250142208,299617086865408,7),(356310491856915,351912440889345,7),(22402549436736,4672924434688,6),(317896970471976,316797458841632,7),(299342040811776,281474976858368,6),(492778777742848,422358493955072,7),(292613974417792,292470093005184,7),(145341693298785,140874927308833,6),(286079181789281,286010462306337,7),(299411095765012,299136150749184,7),(315361196797959,315353679282177,9),(286972585181187,281475027042305,6),(281956013197604,281474976858400,7)]) (by decide +kernel) (bc (vb 0x2f05a09d0de1271691ad1c120225b2832c43263453863ec4074484b04f1 vgU496 rfl) (bc (vb 0x120510810cf10214319b1dd21e2652a72f0 vgw rfl) (bc (vb 0x1205109b0cf1301671811dd21e2652832c23070d92c930828d2862c52662a9b8c vgw rfl) (bc (vb 0x1205108d0cf10e15a21e2652892f00811020d910311d1452a726928ab8c vgw rfl) (bc (vb 0x1e0410820e712d1431a61c420525a29b2c63253473883e942c4494b04f1 vgU515 rfl) (bc (vb 0x2c06d08c0ce10f1521a61de20127008409b1021451c6188989a0a vgx rfl) (bc (vb 0x2c06d08c0ce10f1521a61c220527009b0c320621a20118998aa08 vgx rfl) (bc (vb 0x306c0120ce10d1811ef2302712c4102185909947988 vf3 rfl) (bc (vb 0xb10c310e1651841c52102462a62e7307 vix rfl) (bc (vb 0x2906e0af0dc11d15e1a21e322424e2912f03032412824894c7588606644a8dacba8c vf4 rfl) (bc (vb 0xe0500a00e212716c1b1013056783128a86 vht rfl) (bc (vb 0x70490af0c811d15e0220e306425f2a92e03306046466c56d92412c324226e28aa8bacda8c vf4 rfl) (bc (vb 0xe0500a00e212716c1b1 vht rfl) (bc (vb 0x1b05e0ad0f110f15219a1c62052662a92c43303432021c1189267acd34c viy rfl) (bc (vb 0x1104d0920ce12c14f1841c52062710411822031af230a87b09 vf3 rfl) (bc (vb 0x120510950cf11715e19b1c62032652892f00d405a01d2811070452882a726d94c2ac vgw rfl) (bc (vb 0x550820db1281691ac1ed09a603905a87 vf5 rfl) (bc (vb 0x1405509a0db1281691ac1ed vf5 rfl) (bc (vb 0x1405509a0db1281691ac1ed02206109c12a1ae vf5 rfl) (bc (vb 0x2c06d08c0ce10f1521a61dd21127009b0c310120215a1c51a71ca208b89 vgx rfl) (bc (vb 0x706e0af0c910815e1230e42432822e23306046c67056d92e92caa8ba8d vf4 rfl) (bc (vb 0x2906e0af0dc11d15e1a21e32242602942d63302872c85896446456462412822c3acbaccacd vf4 rfl) (bc (vb 0x110410920ce1021431ac1ef230271 vf3 rfl) (bc (vb 0x110560920ce1171541ac1c623024428527100b0af1c3041189b47 vf3 rfl) (bc (vb 0x2906e0af0dc11d15e1a21e32242412822c3330 vf4 rfl) (bc (vb 0xe0500a00e212716c1b12422c10a4945170 vht rfl) (bc (vb 0x1b05e0ad0f110f15219a1c12022662a92c3330344 viy rfl) (bc (vb 0x2c06d08c0ce10f1521a61c1202270 vgx rfl) (bc (vb 0x180640960c11221421a81ea22e270 vgU551 rfl) (bc (vb 0x110610920ce1231621ac1ef2302710db01d09c0860050411adb49 vf3 rfl) (bc (vb 0xf0460c910e0651961d40d02552a62e73311041071c524226d2ac2ee vix rfl) (bc (vb 0x1c05d0a20e312916e1b1 vgy rfl) (bc (vb 0x201d0a20e31291411b13044436ee15c905170 vgy rfl) (bc (vb 0x520820cd10f1431ab1ed230271 viz rfl) (bc (vb 0xf05b0a50d110d15d1811e72032712c52c21841ad44622b9491e61c7 vew rfl) (bc (vb 0x8d0ce1131541a71e822c271 vhu rfl) (bc (vb 0xf0410850d108e1431a51e722d2711420d21891f0ac7 vew rfl) (bc (vb 0xf05b0950d111615d1a51e722d2710140da0036c61a81ec189 vew rfl) (bc (vb 0x608d0ce1040141a71e822c2710971139091af1eb vhu rfl) (bc (vb 0x1405509a0db1281691821ed2013043831ac945986a881ab vf5 rfl) (bc (vb 0xf05b0b10c50cc1a51e722d2410c225c41e0d12431a61e922e vew rfl) (bc (vb 0x1c05d0a20e312916e1b12032c4381442985b06 vgy rfl) (bc (vb 0x2207108d0ce1131541a71e822c2422862c40a41239491b01ef vhu rfl) (bc (vb 0xf05b0a00d112115d1a51c320427134500622d04e0271c11aa948ac9 vew rfl) (bc (vb 0x5509a0db1281431821ed2c41ac16990794812b170 vf5 rfl) (bc (vb 0x305b0250d110c1441811e722d27110230515d446188947a89 vew rfl) (bc (vb 0xf05b0810d110215d1a51e722d271 vew rfl) (bc (vb 0xe51271681ad1f121525f2a02e13043453863ea42b46c4874c8 vgU581 rfl) (bc (vb 0x304402206312916e1b16016426d971aa86 vgy rfl) (bc (vb 0x3005208408d10f1411ab1ed2052712c208c206907948989 viz rfl) vc)))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vch vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vf6 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[1,3]⟩,⟨.or,[0,7]⟩,⟨.or,[5,8]⟩,⟨.or,[4,11]⟩,⟨.or,[12,6]⟩,⟨.or,[1,2]⟩,⟨.or,[17,9]⟩,⟨.or,[14,10]⟩,⟨.or,[12,14]⟩,⟨.not,[20]⟩,⟨.and,[15,21]⟩,⟨.and,[16,13]⟩,⟨.and,[18,19]⟩,⟨.or,[22,23]⟩,⟨.or,[25,24]⟩],26⟩
end PEqualNP.Outside.V_meta_125379__k15_aux
theorem PEqualNP.Outside.V_meta_125379__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9580529057 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9580529057 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125379__k15_aux.vf6, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125379__k15_aux.vf6], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125379__k15_aux.lower PEqualNP.Outside.V_meta_125379__k15_aux.vgAll C hf rb hr
