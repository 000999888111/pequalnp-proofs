import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125341__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbk : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbk k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbk k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbk k (insert z av))
def vam : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vam u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vam u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vam u (insert z av0) av)
def vgg (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbe (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgg bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vp : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbe bop uop s z s' ∧ vp zs s'
variable {bop uop goal}
theorem vca {k n : ℕ} {av : Finset α} (h : vbk bop uop goal k av) (hle : k ≤ n) :
    vbk bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vb3 {k : ℕ} {av1 av2 : Finset α} (h : vbk bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbk bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va8 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vam bop uop u av0 av1) (hsub : av2 ⊆ av1) : vam bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vdv {u m : ℕ} {av0 av : Finset α}
    (hr : vam bop uop u av0 av) (hb : vbk bop uop goal m av) :
    vbk bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vb3 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcc {u : ℕ} {av0 av : Finset α} (h : vam bop uop u av0 av) :
    vam bop uop (u + 1) av0 av := Or.inl h
theorem vcq {u : ℕ} {av0 av : Finset α} (h : vam bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vam bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vcr {u : ℕ} {av0 av : Finset α} (h : vam bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vam bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vam bop uop u av0 s) (hs : vbe bop uop s z s') :
    vam bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va8 (vcq hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va8 (vcr hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdd {k : ℕ} {av : Finset α} (h : vbk bop uop goal k av) :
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) :
    vbk bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vb3 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vb3 hb hsub⟩)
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
theorem vby (D : α → Prop) (hd : D goal)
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
def vdj (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgg bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbf : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdj bop uop ls s z s' ∧ vbf z zs s'
variable {bop uop goal}
theorem vu {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbf bop uop goal ls zs s) :
    vp bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbe bop uop s0 z1 s1) (h2 : vbe bop uop s1 z2 s2)
    (hnot : ¬ vdj bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbe bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbe bop uop s0 z2 sm ∧ vbe bop uop sm z1 s2) := by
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
def vd9 : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vd9 xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vd9 xs ys) :
    vd9 (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vd9 ys xs := by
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
def v6 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbe bop uop s0 z sm ∧ v6 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v6 bop uop p s0 s1) (h2 : v6 bop uop q s1 s2) :
    v6 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v6 bop uop p s0 s1) (h2 : vbe bop uop s1 z s2) :
    v6 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v6 bop uop p s0 s1) (h2 : vp bop uop goal q s1) :
    vp bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v6 bop uop p s0 s) :
    vam bop uop p.length av0 s := by
  have h0 : vam bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vam bop uop u av0 s1 → v6 bop uop p s1 s2 → vam bop uop (u + p.length) av0 s2 := by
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
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vp bop uop goal ys s') → ¬ vd9 ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v6 bop uop pfx s0 s →
      vp bop uop goal sfx s →
      vbf bop uop goal (pfx.getLastD 0) sfx s := by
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
        have hsplit : ∃ s_prev, v6 bop uop prev_rev.reverse s0 s_prev ∧ vbe bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v6 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v6 bop uop L s_cur s_prev ∧ vbe bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v6 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v6 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbe bop uop s_cur u sm ∧ v6 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vam bop uop prev_rev.reverse.length av0 s' :=
            va8 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vp bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbk bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbk bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vdv hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdd hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vp bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vd9 ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v6 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdf {k : ℕ} {av0 : Finset ℕ} (h : vbk bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbf bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdd h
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
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vao {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vge {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vei (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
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
lemma v2 (x : ℕ) : vf x 0 = x % 64 := by rw [vc4]; simp
lemma v0 (x l : ℕ) : vf x (l + 1) = vf (x / 64) l := by
  rw [vc4, vc4, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vaw (x y l : ℕ) : vf (x &&& y) l = vf x l &&& vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbx (x y l : ℕ) : vf (x ||| y) l = vf x l ||| vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb4 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [v2] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, vf (x / 64) l + vf (y / 64) l < 64 := fun l hl => by
      simpa [v0] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [v2, v2, v2, hmod]
      | succ l => rw [v0, v0, v0, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vl : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
    have h0 : y % 64 ≤ x % 64 := by simpa [v2] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, vf (y / 64) l ≤ vf (x / 64) l := fun l hl => by
      simpa [v0] using hle (l + 1) (Nat.succ_lt_succ hl)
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
          have hhd : b % 64 ≤ a % 64 := by simpa [v2] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [v0] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [v2, v2, v2, hmod]
    | succ l => rw [v0, v0, v0, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vm : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vm L
def v5 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v5 K rest
lemma vah : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vm L = vm L ↔ ∀ l < L, 32 ≤ vf x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vm]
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
    unfold vm
    have hm : (32 + 64 * vm L) % 64 = 32 := by omega
    have hd : (32 + 64 * vm L) / 64 = vm L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [v2]; exact h0
      | succ l => rw [v0]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [v2] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [v0] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbm (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    v5 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (v5 K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [v5], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold v5
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [v2]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [v0]
        have hdiv : ((32 + K - p.2) + 64 * v5 K rest) / 64 = v5 K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vaj {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vfz {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma ve7 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma vaz {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vw (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vga (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vx (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v7 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbh {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vax {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vcd {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vw M' av (a &&& M')) (hb : vw M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vw M' av (z &&& M') ∨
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
      · rw [v7] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vax (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vax (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vce {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vw M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vw M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbh hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vh (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vz (M' w : ℕ) : vh M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vh; simp
theorem van {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vp (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vw M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vh M' w = true)).card ≤ zs.length ∧
        vbk (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vh M' target = false := by
      cases h : vh M' target
      · rfl
      · rcases (vz M' target).mp h with h0 | h1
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
    have hinv_rest : ∀ w ∈ rest, vw M' av (w &&& M') := fun w hw =>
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
        rw [vz] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vx]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [v7]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vh M' a = true ∨ vh M' b = true ∨ vh M' z = true
      · have hz_in : vw M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vz M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h0]; left; simp
              · rw [v7, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v7, h1, Nat.or_comm, vax (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vz M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h0]; left; simp
              · rw [v7, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vx, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v7, h1, vax (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vz M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vw M' av (w &&& M') := fun w hw =>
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
        rcases vcd av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vw M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vw M' (insert (z &&& M') av) (w &&& M') := by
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
        rw [hzeq, Bool.eq_iff_iff, vz, vz, vbh hsub]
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
      · have hz_in : vw M' av (z &&& M') := by
          rcases (vz M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vw M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vce hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vw M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vw M' (insert (z &&& M') av) (w &&& M') := by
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
lemma vds {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v9 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdl, vds]
lemma v8 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdl, vds]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v9, v9, v9]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v9, v9, v9]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v8, v8, v8]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v8, v8, v8]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v9, v9]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v8, v8]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def va0 (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcn (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ va0 M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [va0, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem vfc (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vb0 (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgd (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def ve9 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgd ls a b s = true := by
  unfold vgd; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : ve9 ls a s = true := by
  unfold ve9; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def v4 (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbq (d : Bool) : v4 d [] = 0 := rfl
theorem vas (d : Bool) (w : W) (ws : List W) : v4 d (w :: ws) = (wsep d w) ||| v4 d ws := rfl
theorem veg (d : Bool) (l1 l2 : List W) : v4 d (l1 ++ l2) = v4 d l1 ||| v4 d l2 := by
  induction l1 with
  | nil => simp [vbq]
  | cons x xs ih => simp [vas, ih, Nat.or_assoc]
theorem vcm (d : Bool) (ws : List W) (r : ℕ) :
    (v4 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbq]
  | cons w ws ih => simp [vas, ih]
def vbu (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (v4 true tl) (fun suf =>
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
  Bool.rec (motive := fun _ => Bool) (vbu m60 ws 0 0) true (Nat.beq (v4 false ws) m60)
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
def va5 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vdt {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va5 cell z ws = true := by
  unfold va5; simp only [brec, memW_eq]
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
theorem viv (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vci (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vc3 (target : ℕ) (ws : List W) : vci target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vci]; rfl
    | cons _ _ => simp [vci]
def vbs (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vcx (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem viu (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcv (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vc2 m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v4 false c) m60))
    chkT
def vku (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (v4 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcv m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcv m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcv m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vcv m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vkv (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vku m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va5 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkv cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgd ls a.tt b.tt tt)
def vht (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vhu (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vht cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vkw (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v4 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcv m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vcv m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vkx (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkw m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va5 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkx cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (ve9 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgf (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vci target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhu cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhu cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v4 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vfk (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vci target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbs target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcx cell target ngoal ws)
            (fun k2 _ => vgf cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb7 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v4 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vc2 m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vft (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcv m60 chkT chkS next ls pz c = (vb7 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcv vb7; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v4 false c) m60 <;> cases vc2 m60 c <;> simp
def vbd (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgd ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va5 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v4 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb7 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb7 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb7 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb7 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbg (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbd cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbd cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbg cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def var (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbg cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    var cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcj (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !ve9 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va5 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v4 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb7 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb7 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vf1 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcj cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vf1 cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vf0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v4 false st0.ws) m60 then var cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    var cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vf1 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdi {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem viq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbd cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vkv vku vbd rOfW
  simp only [vfc, brec, viv, vb0, vft]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgd ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va5 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdi, hd, Bool.and_assoc]
  · cases vgd ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va5 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdi, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vht cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbg cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vht cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vfc, brec, brec, ih, viq, viq]
    simp only [vbg, List.any_append]
    cases (vbd cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbd cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhu cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (var cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhu cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vht cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vfc, brec, ih, bInner_eq]
    simp only [var, List.any_append]
    cases (vbg cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcj cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vkx vkw vcj
  simp only [vfc, brec, viv, vb0, vft]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases ve9 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va5 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdi, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vf1 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vf1, List.any_append]
    cases (vcj cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vf2 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgf cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vci target st0.ws || (vf0 cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgf vf0
  simp only [vfc, vb0, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v4 false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def vba (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v4 (!Nat.beq l.length (k + 1)) l) m60 &&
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
lemma vaf {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdh w.c lanes.length (fun l => vh (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vaz hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbx]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vfz ha1 hb1
  refine ⟨h1, fun he => (vz _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma va2 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v9, v8]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbp {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v9, v8]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va9 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v9, v8]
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
  · refine ⟨vaz ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbx]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vfz u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vx]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vaj ha.hb.1, fun l hl => ?_⟩
    rw [vaw]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve7 u1 v1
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
  · rw [v7, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vaj ha.ha.1, fun l hl => ?_⟩
    rw [vaw]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve7 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v7, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vaz ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbx]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vfz u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v7]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vax (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vax (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v9, v8]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbh (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbh (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vaw, vbx]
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
lemma vdr (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
    v4 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va9 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va9 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vap {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v4 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := vac h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vby (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdr M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [va2 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [va2 (hwf w hw)] at hwr; simp [hr] at hwr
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
        obtain ⟨w, hw, hd⟩ := vby (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdr M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdr M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vdr M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vby (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdr M pairs[r].1 pairs[r].2) htl ht_eq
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
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v4 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vae, vae]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va9 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va9 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va9 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbu (2 ^ pairs.length - 1) ws r0 sA = true := by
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v4 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vfc, brec]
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
        rw [vae, Nat.testBit_lor, va2 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vae, Nat.testBit_lor, v3, vbp hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vae, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vae, Nat.testBit_lor, va2 hwf_w]; simp [hr, hu1, hu2]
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
          · subst huw; right; left; rw [vae, Nat.testBit_lor, v3, vbp hwf_w]; simp [hr, hu1, hu2]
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
            · subst huw; left; rw [← heq_r, vae, Nat.testBit_lor, va2 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vae, Nat.testBit_lor, v3, vbp hwf_w]; simp [hr, hu1, hu2]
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
            · left; rw [vae, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vae, Nat.testBit_lor, va2 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vae, Nat.testBit_lor, v3, vbp hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vc6 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vb0, Bool.or_eq_true]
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
lemma vbc {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vc2 (2 ^ pairs.length - 1) ws = true := by
  unfold vc2; rw [brec]
  by_cases h0 : Nat.beq (v4 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := vac h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vap hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbt {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbs target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vao hnd h
    simp [vbs, vb0, ha]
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
        · rcases hz.1 with he | he <;> simp [vbs, vb0, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbs, vb0, Bool.or_eq_true, Nat.beq_eq, v3]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbs, vb0, Bool.or_eq_true, Nat.beq_eq, vae]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vao hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbs, vb0, hx, hae]
lemma vcp {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vcx M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbt hnd h h1
    cases ws with
    | nil => simp [vbs] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vcx, vbs] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbs, vb0, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vcx, vfc, vb0, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbs] at hr1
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
            simp [vcx, vb0, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vcx, vfc, vb0, Bool.or_eq_true, Nat.beq_eq, v3, vae, vei]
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
            simp only [vcx, vfc, vb0, Bool.or_eq_true, Nat.beq_eq, v3, vae]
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
def vo (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => vf w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vo ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vh (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vo]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (vaf hwf_w).2 l hl
    simp only [vo, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vh (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vh (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vo at iht; omega
    · have hc0 : vf w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbi (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    vf pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vam (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vw M_l av (w.tt &&& M_l)) ∧
      vf pz l + lb_l + vo ws l = 32 + u + k
lemma va6 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbi avM_fn lanes k pz ws)
    (htr : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vm lanes.length = vm lanes.length := by
  rw [vah lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vw (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := van hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vdv hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vca hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbd cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v4 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbd cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v4 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbg cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbg, List.mem_append, List.reverse_nil, vbq, vae, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbg, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vas, vae, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbd cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v4 d l0)) (v4 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbd cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v4 d l0)) (v4 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ var cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, var, List.mem_append, List.reverse_nil, vbq, vae, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, var, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vas, vae, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcj cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v4 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vf1 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vf1, List.mem_append, List.reverse_nil, vbq, vae, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vf1, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vas, vae, Nat.or_assoc] using hc
lemma vdw {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vo l1 l = vo l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbi avM_fn lanes (k + 1) pz ws)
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
    vbi avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧
      vf pz0 l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l) := by
  have hac_bl := vaf hwf_a
  have hbc_bl := vaf hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vaj hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vaz (vaz hwf_a.ha.1 hwf_b.ha.1) (vaj hwf_a.hb.1)
    · exact vaz (vaj hwf_a.ha.1) (vaz hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, vf nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vaw, vbx]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, vf (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vaw]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve7 h1 h2).1
  have hadd := vb4 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vl lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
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
        vam (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vw M_l av' (w.tt &&& M_l)) ∧
        vf ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vo (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vo ws l = vf a.c l + vf b.c l + vo r l := by
      rw [vdw hperm l]; simp only [vo, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vo (nw :: r) l = vf nw.c l + vo r l := by
      simp only [vo, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : vf a.c l = 0 ∧ vf b.c l = 0
    · rcases vcd av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcc hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vaw, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcq hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vaw, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : vf a.c l = 1 ∨ vf b.c l = 1 := by omega
      have hz_in : vw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vz _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h0]; left; simp
            · rw [v7, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v7, h1, Nat.or_comm, vax (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vz _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h0]; left; simp
            · rw [v7, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vx, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v7, h1, vax (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vaw] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vl lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vo (nw :: b :: r) l = vf b.c l + vo (nw :: r) l := by
      simp only [vo, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vl lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vo (nw :: a :: r) l = vf a.c l + vo (nw :: r) l := by
      simp only [vo, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vl lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vl lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vo (nw :: a :: b :: r) l = vf a.c l + vf b.c l + vo (nw :: r) l := by
      simp only [vo, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbi avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbi avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧ vf pz0 l = vf pz l - vf a.c l) := by
  have hac_bl := vaf hwf_a
  have hsub0 := vl lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vam (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vw M_l av' (w.tt &&& M_l)) ∧
        vf (pz - a.c) l + lb_l + vo (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vo ws l = vf a.c l + vo r l := by
      rw [vdw hperm l]; simp only [vo, List.map_cons, List.sum_cons]
    have hsum_nwr : vo (nw :: r) l = vf a.c l + vo r l := by
      simp only [vo, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : vf a.c l = 0
    · rcases vce (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcc hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcr hr_av ha' hz', ?_, by omega⟩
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
      have hz_in : vw (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbh (hL_sub _ hmem)]
        rcases (vz _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := vl lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vo (nw :: a :: r) l = vf a.c l + vo (nw :: r) l := by
      simp only [vo, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma vfv {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbi avM_fn lanes (k + 3) pz ws)
    (hpor : vbf (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vf0 M (2 ^ pairs.length - 1) (vm lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbi avM_fn lanes (k + 2) c.pz c.ws ∧
        vbf (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vu hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vao hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vu htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := vac htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ vf pz l :=
      (vah lanes.length pz hinv.1).mp (va6 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vm lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb7 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb7; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vbc hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vap hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → v4 d cws = m60) →
          ∃ c ∈ var M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbi avM_fn lanes (k + 2) c.pz c.ws ∧
              vbf (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : va5 M z ws = true :=
          vdt hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgd ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbi avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va6 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vah lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vah lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : vf cpz l ≤ vf pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vaf hwf_a; have hbc_bl := vaf hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ vf pz0 j := by
              intro j hj
              have hq : vf pz0 j + vf nw.c j = vf pz j + vf (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vaf hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vl lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vl lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vl lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vl lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : v4 d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (v4 d l0)) (v4 d l1)) (v4 d post) = v4 d r := by
          simp [r, veg, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbd M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v4 d l0)) (v4 d l1)) r post isOr := by
          unfold vbd
          have hpor' : vgd ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [v3, vae, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, v3, vae, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va5 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [v3, vae, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v4 d l0)) (v4 d l1)) (v4 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v4 d r := by
            rw [hbase_cut, vae, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v4 d l0)) (v4 d l1)) (v4 d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| v4 d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, v3, vae, vei] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v4 d r) m60 = true := by simpa [Nat.beq_eq, vas] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v4 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vae, ← hcut, vas, vas]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v4 d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v4 d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, vae, ← hcut, vas, vas]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (v4 d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ var M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ var M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vf0; simp only [viu]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → v4 false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vap hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vge hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vga M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vap hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vge hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => vad hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vga M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => vad hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va5 M z ws = true :=
        vdt hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : ve9 ls a.tt z = true := porOk1_of ls a.tt z (by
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
      have hcpz_gd : cpz &&& gd = gd := va6 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vah lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vah lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vaf hwf_a
          have hsa := vl lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v4 true cws = m60 := vad hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v4 true l0)) (v4 true post) = v4 true r := by
        simp [r, veg]
      have hun : ⟨z, cpz, cws⟩ ∈ vcj M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v4 true l0)) r post := by
        unfold vcj
        have hpor' : ve9 ls a.tt (Nat.xor M a.tt) = true := by simpa [vei, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va5 M (Nat.xor M a.tt) ws = true := by simpa [vei, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v4 true l0)) (v4 true post)) a.s1 = wsep true nw ||| v4 true r := by
          rw [hbase_cut, vae, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v4 true r) m60 = true := by simpa [Nat.beq_eq, vas] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vf1 M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vf1 M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vf0; simp only [viu]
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
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbi avM_fn lanes k pz ws →
      vbf (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vfk M target (M ^^^ target) (2 ^ pairs.length - 1) (vm lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vao hnd hpor
    simp [vfk, vc3, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbt hnd (vu hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcp hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vu hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgf M target (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)
          (vfk M target (M ^^^ target) (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)) ls pz ws = true
        have hst := vf2 M target (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)
          (vfk M target (M ^^^ target) (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vc3, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vfv hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vat (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vat tt rest
def vau (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vau tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdh (vat tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vat], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vat
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [v2]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vat tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, v3] using he
      | succ l =>
        rw [v0]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vat tt rest) / 64 =
            vat tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdh (vau tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vau], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vau
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [v2]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vau tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, v3] using he
      | succ l =>
        rw [v0]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vau tt rest) / 64 =
            vau tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vea {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (sumC ws) l = vo ws l ∧ vo ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vo, vc4], by simp [vo]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vaf hwf_w
    have hadd := vb4 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change vf (w.c + sumC rest) l = vf w.c l + vo rest l ∧
      vf w.c l + vo rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vi : ℕ := 7010788759
lemma vgb : vd = 2 ^ NM - 1 := by decide +kernel
lemma vag (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vgb, Nat.testBit_two_pow_sub_one]
def vhs : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdq : List (List Bool) := vhs.map oneRow
def vbv : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbv.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vcu (M k : ℕ) : Prop := ¬ vbk (bopM M) (uopM M) (vi &&& M) k (avM M)
def vef (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vat w.tt lanes) && Nat.beq w.b (vau w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vat w lanes
  let b := vau w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def vbb : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then vbb xs acc else vbb xs (x :: acc)
lemma vd8 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vef M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vef at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, v3, vae, vei] at h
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
  rw [beh, vdl, getD_map_row]
theorem vfb {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vfa {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem ve8 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vhj {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vai, vai, ve8]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfb h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfa (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vai, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfb h)]; exact hi)
  · rw [vfa (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vai, vfa (by omega)]; rfl
lemma vgc {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vag]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vhw {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vag]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vhk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vch {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vai, ve8]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfb h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vw vd av (beh W i))
    (g : Gate) (hg : vhk g) :
    ∃ z, (vw vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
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
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vch hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vch hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vch hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vch hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vch hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vch hl hN _ _ ?_⟩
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
    · refine ⟨beh W i &&& beh W j, ?_, vch hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vgc (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vgc (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vch hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vhw (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vhw (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vai, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vch hl hN _ _ ?_⟩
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
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vhk g)
    (ht0 : vi ≠ 0) (ht1 : vi ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vw vd av (beh W i)) → ∀ o, beh (vfd gs W) o = vi →
      vbk (bopM vd) (uopM vd) vi gs.length av := by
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
    · have hinv' : ∀ i, vw vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vhj hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vw vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhj hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vw vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhj hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdq.length = NM := by decide +kernel
lemma vit : ∀ w ∈ vdq, w.length = 12 := by decide +kernel
lemma vb6 : vi ≠ 0 ∧ vi ≠ vd ∧ vi &&& vd = vi := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdq i
    Nat.beq x 0 || Nat.beq x vd || (vbv.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhs.map (fun p => (7010788759 : ℕ).testBit (6 * p.1.val + p.2.val))) = vi := by decide +kernel
def vay (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vay i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vay]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vay, if_pos h] using h
    · simp only [vay, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vay, if_pos h] using h.symm
    · simp only [vay, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vay
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vr : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vay i j (vr xs w)
def vcl : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcl xs)
theorem va1 (xs : List (Nat × Nat)) (w k : Nat) :
    (vr xs w).testBit k = w.testBit (vcl xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vr xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcl xs).surjective k
  simpa only [va1] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vr xs (a &&& b) = vr xs a &&& vr xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va1, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vr xs (a ||| b) = vr xs a ||| vr xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va1, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vr xs (a ^^^ b) = vr xs a ^^^ vr xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va1, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vr xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [va1]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbk (bopM m) (uopM m) g k s →
    vbk (bopM (vr xs m)) (uopM (vr xs m))
      (vr xs g) k (s.image (vr xs)) := by
  let f := vr xs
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
def vbj (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbk (bopM M) (uopM M) (vi &&& M) k (avMA M A)
def vdu : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vdu xs (am / 2) else vdu xs (am / 2)
def inpA (am : ℕ) : List ℕ := vdu vbv am
theorem subRefute_of_all {M k : ℕ} (h : vbj M vbv k) : vcu M k := h
def vdp (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbf (bopM M) (uopM M) (vi &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdp M A K []) :
    vbj M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdf hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vdk (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbl (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := va0 M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (vbb raw []).map (mkW pairs lanes)
def vc1 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := va0 M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vi M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vm lanes.length) &&
  Nat.beq binit (v5 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vi p.1) 0 && !Nat.beq (Nat.land vi p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vef M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vd7 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := va0 M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vi M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vm lanes.length) &&
  Nat.beq binit (v5 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vi p.1) 0 && !Nat.beq (Nat.land vi p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vc1 M target ngoal m60 guard binit K lanes inpw A =
      (vd7 M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vef M (va0 M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcw : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ vbb xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [vbb]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [vbb, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [vbb, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vde : ∀ (xs acc : List ℕ), acc.Nodup → (vbb xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [vbb]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [vbb, if_pos hc]; exact ih acc h
    · rw [vbb, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vc5 (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbl M target lanes A).map W.tt =
      vbb ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vfu {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vef M pairs lanes (mkW pairs lanes y) = true := by
  have e : vef M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vat y lanes) (vat y lanes) && Nat.beq (vau y lanes) (vau y lanes) &&
      Nat.beq (Nat.lor (vat y lanes) (vau y lanes))
        (Nat.lor (vat y lanes) (vau y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbz {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbl M target lanes A) :
    ∃ x ∈ A, w = mkW (va0 M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbl, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vcw _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vd7 M target ngoal m60 guard binit K lanes = true) :
    vc1 M target ngoal m60 guard binit K lanes (vbl M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vc5]; exact vde _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbz hw
    exact vfu (by rw [v3, v3, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbl M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vc5]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcw _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbz hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgh : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgh n (Nat.div h 4096)
abbrev vhy (h : ℕ) : List (ℕ × ℕ) := vgh 96 h

theorem vbr : ∀ (L : List ℕ) (am : ℕ), (vdu L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vdu]
    split_ifs
    · exact (vbr xs (am / 2)).cons₂ x
    · exact (vbr xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbv.map (· &&& vd)).Nodup := by decide +kernel
def vir (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vi Ms) 0 &&
  !Nat.beq (Nat.land vi Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va3 {Ms Ks K m : ℕ} (h : vir Ms Ks K (inpA m) = true) (hL : vbj Ms (inpA m) Ks) :
    vdp vd (inpA m) K (inpA m) := by
  unfold vir at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vi &&& Ms ≠ 0 := fun he => by simp [v3, he] at ht0b
  have ht1 : vi &&& Ms ≠ Ms := fun he => by simp [v3, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vu hpor
  have hinv : ∀ w ∈ S, vw Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := van (M := vd) (M' := Ms)
    (target := vi &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vh Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbv.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbr vbv m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vz _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vca hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vc1 M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbj p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdk M req l && vba m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbf (bopM M) (uopM M) (vi &&& M) 0 zs (l.map W.tt).toFinset) :
    vdp M A K req := by
  unfold vc1 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, vei,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := va0 M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vi &&& p.1 := by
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
    vd8 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbf (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vu hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbm K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vea hwf_l (by omega)
  have hsub_bi := vl lanes.length (v5 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbi (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va6 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbq] at h1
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
          simp only [pairs, va0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vba m60 guard binit K l = true := by
    unfold vba
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vap hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbc hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdk M req l = true := by
    simp only [vdk, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdk M req l && vba m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (va0 vd vi (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vd7 vd vi (Nat.xor vd vi) m60F 0 0 K [] &&
      (((vbl vd vi [] vbv).sublists.filter (vba m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vdp vd (inpA m) K (inpA m)) : vbj vd vbv K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbv) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : vba m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbl vd vi [] vbv).sublists.filter (vba m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbz (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [v3, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [v3, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdp vd (inpA a) 14 (inpA a)
def vhv : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhv,root a):vcu vd 14 :=
 subRefute_of_all (coverTop (masks:=vhv) (by decide +kernel) ha)
theorem refute_core (main_refute:vcu vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vhk g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (7010788759 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vw vd (avM vd) (beh vdq i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdq i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdq i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vit (Nat.le_of_not_lt h))
  have hfin : beh (vfd C.gates vdq) C.output = vi := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdq; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vca (to_buildM C.gates hF vb6.1 vb6.2.1 12 vdq (avM vd) vit hX_len hinv C.output hfin) hs
  rw [← vb6.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vcu vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (7010788759 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125341__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125341__k15_aux
namespace PEqualNP.Outside.V_meta_125341__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgg (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgg (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vgg (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vx,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v7,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbh sub,hx,Finset.mem_singleton.mp hm]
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
def Y (j:Nat):Nat:=7010788759+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vi) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgb,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=7010788759 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=7010788759+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vy (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbk (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve6 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbf (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va7 {M K : ℕ} {A : List ℕ} (h : ve6 Q M A K []) :
    vy Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdf hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va4 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := va0 M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vm lanes.length) &&
  Nat.beq binit (v5 K lanes) &&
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
    (hchk : va4 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vy Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdk M req l && vba m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfk M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve6 Q M A K req := by
  unfold va4 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, vei,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := va0 M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vd8 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbf (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vu hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbm K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vea hwf_l (by omega)
  have hsub_bi := vl lanes.length (v5 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbi (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va6 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbq] at h1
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
          simp only [pairs, va0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vba m60 guard binit K l = true := by
    unfold vba
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vap hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbc hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdk M req l = true := by
    simp only [vdk, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdk M req l && vba m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vfk M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcb (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdk M [] l && p l) = L.filter p := by
  have h : (fun l => vdk M [] l && p l) = p := by
    funext l; simp [vdk]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va4 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vy Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vba m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfk M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vy Q M A K := by
  refine va7 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcb]; exact hRoots
def vbw (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := va0 M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vm lanes.length) &&
  Nat.beq binit (v5 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va4 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbw Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vef M (va0 M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdc {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbw Q M target ngoal m60 guard binit K lanes = true) :
    va4 Q M target ngoal m60 guard binit K lanes (vbl M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vc5]; exact vde _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbz hw
    exact vfu (by rw [v3, v3, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbl M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vc5]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcw _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbz hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbw Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vy Q p.1 A (p.2 - 1))
    (hRoots : (((vbl M target lanes A).sublists.filter (vba m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfk M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vy Q M A K :=
  prove_submatAV (vdc hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125341__k15_aux
namespace PEqualNP.Outside.V_meta_125341__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbk (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vr (vhy code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vhy code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vp (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkt (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vh m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkt d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkt,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vw m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=van sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vca hb (by omega))
lemma vaq (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vu tr) hok
 have et:vi &&& vd=vi:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125341__k15_aux
namespace PEqualNP.Outside.V_meta_125341__k15_aux
abbrev vd6:=Nat × Nat × List Nat
def viw (M T:Nat) (b:vd6):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vy T b.1 b.2.2 b.2.1
def vhl (M T:Nat) (b:vd6):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(va0 m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbw T m t (m ^^^ t) q 0 0 k [] &&
 (((vbl m t [] b.2.2).sublists.filter (vba q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vfk m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vd6} (h:vhl M T b=true):viw M T b:=by
 simp only [vhl,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vd6) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vh b.1)).length)) &&
 words.all (fun x=>vh b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vp (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vd6} (h:viw M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vw b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vz _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vh b.1)).toFinset=xs.toFinset.filter (fun w=>vh b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vh b.1))
  change (xs.filter (vh b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=van hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vca hv (by omega))
inductive vak where
| leaf : vd6 → vak
| branch : Nat → vak → vak → vak
def vaa (M T:Nat):vak → Bool
| .leaf b => vhl M T b
| .branch _ l r => vaa M T l && vaa M T r
def vic (x:Nat):vak → vd6
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vic x l else vic x r
lemma goodPick {M T} (t:vak) (x:Nat) (h:vaa M T t=true):viw M T (vic x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vaa,Bool.and_eq_true] at h
  simp only [vic];split
  · exact il h.1
  · exact ir h.2
def vji : vak → List vd6
 | .leaf x => [x]
 | .branch _ a b => vji a ++ vji b
def vjj (f: vd6 → Nat) (l:List vd6):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vdx (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vci target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbs target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcx cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgf cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbi avM_fn lanes k pz ws →
      vbf (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdx f M target (M ^^^ target) (2 ^ pairs.length - 1) (vm lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vao hnd hpor
    simp [vdx, vc3, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbt hnd (vu hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcp hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vu hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgf M target (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)
          (vdx f M target (M ^^^ target) (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vu hpor) hle]
        dsimp only
        have hst := vf2 M target (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)
          (vdx f M target (M ^^^ target) (2 ^ pairs.length - 1) (vm lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vc3, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vfv hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va4 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vy Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdk M req l && vba m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdx f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve6 Q M A K req := by
  unfold va4 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, vei,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := va0 M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbk (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vd8 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbf (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vu hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vac htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbm K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vea hwf_l (by omega)
  have hsub_bi := vl lanes.length (v5 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbi (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact va6 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := vad hpairs hwf_l htr'
      rw [hl, vbq] at h1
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
          simp only [pairs, va0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vba m60 guard binit K l = true := by
    unfold vba
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vad hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vap hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbc hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdk M req l = true := by
    simp only [vdk, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdk M req l && vba m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdx f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va4 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vy Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vba m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdx f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vy Q M A K := by
  refine va7 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vcb]; exact hRoots
theorem ve {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbw Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vy Q p.1 A (p.2 - 1))
    (hRoots : (((vbl M target lanes A).sublists.filter (vba m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdx f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vy Q M A K :=
  prove_submatAVX safe (vdc hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125341__k15_aux
namespace PEqualNP.Outside.V_meta_125341__k15_aux
section
variable {Q:Nat}
end
def ve2 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ve2 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ve2 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ve2 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vh m)).length ∧
 (ws.map W.tt).all (fun x=>vh m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve2 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vfc,v3] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vh m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vb0,vh]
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
def veh (t:vak) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vic x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vn {M T} {t:vak} (key:Nat → List W → Nat) (h:vaa M T t=true):
 Safe M T (veh t key):=by
 intro k ws zs nd tr hl
 unfold veh
 rw [vfc]
 cases Nat.beq (key k ws) 0
 · let b:=vic (key k ws) t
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
def vhx (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vck (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vhx (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:vak):Nat → List W → Nat:=
 let a:=vji t
 let col:=fun (i:Nat)=>vjj (fun b=>b.2.2.getD i 0) a
 stT (vjj (fun _=>1) a) fun rep=>
 stT (vjj Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vjj (fun b=>b.2.1) a) fun k=>vck rep m p q r s t k
end PEqualNP.Outside.V_meta_125341__k15_aux

namespace PEqualNP.Outside.V_meta_125341__k15_aux
abbrev vgA0 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA1 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA2 : List Nat := [65551,131312,265984,585728,1052945,2105890,4211780,8423560]
abbrev vgA3 : List Nat := [4111,8432,20224,33041,66082,132164,264328]
abbrev vgA4 : List Nat := [15,240,3840,4369,8738,18568]
abbrev vgA5 : List Nat := [4103,8248,19968,585,1170,2340]
abbrev vgA6 : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev vgA7 : List Nat := [65551,131312,323584,4369,8738,17476,34952]
abbrev vgA8 : List Nat := [65551,134912,323584,4369,8738,17476,34952]
abbrev vgA9 : List Nat := [32775,65592,134656,290816,4681,9362,18724]
abbrev vgNa : Nat := 1048575
abbrev vgNb : Nat := 34359738367
abbrev vgNc : Nat := 33554431
abbrev vgNd : Nat := 68719476735
abbrev vgNe : Nat := 1090781185
abbrev vgNf : Nat := 34078722
abbrev vb1 : Nat := 855638016
abbrev vb8 : Nat := 17039361
abbrev vcf : Nat := 34905131040
abbrev vcg : Nat := 272629776
abbrev vco : Nat := 17452498960
abbrev vc0 : Nat := 34904997920
abbrev vc8 : Nat := 13369344
abbrev vc9 : Nat := 16781377
abbrev vda : Nat := 34087040
abbrev vdb : Nat := 136314888
abbrev vdm : Nat := 17039425
abbrev vdn : Nat := 9223372036854775807
abbrev vdo : Nat := 1152921504606846975
abbrev vdy : Nat := 272630800
abbrev vdz : Nat := 34086912
abbrev vd0 : Nat := 17043520
abbrev vd1 : Nat := 8726249480
abbrev vd2 : Nat := 989855744
abbrev vec : Nat := 2181562370
abbrev ved : Nat := 13893632
abbrev vej : Nat := 822083584
abbrev vek : Nat := 55629840435
abbrev vel : Nat := 2713714707
abbrev vem : Nat := 553656711
abbrev ven : Nat := 33562754
abbrev veo : Nat := 67125508
abbrev vep : Nat := 545392640
abbrev veq : Nat := 973078528
abbrev ver : Nat := 16781313
abbrev ves : Nat := 33562626
abbrev vet : Nat := 16515072
abbrev veu : Nat := 1056964608
abbrev vev : Nat := 67645734912
abbrev vew : Nat := 1090785345
abbrev vex : Nat := 2181570690
abbrev vey : Nat := 4363141380
abbrev vez : Nat := 8726282760
abbrev ve0 : Nat := 17452565520
abbrev ve1 : Nat := 68719476799
abbrev vff : Nat := 1074003969
abbrev vfg : Nat := 272630784
abbrev vfh : Nat := 4294967295
abbrev vfl : Nat := 566231057
abbrev vfm : Nat := 18446744073709551615
abbrev vfn : Nat := 537004064
abbrev vfo : Nat := 545390592
abbrev vfp : Nat := 69810262081
abbrev vfq : Nat := 1134416758816
abbrev vfr : Nat := 137438957504
abbrev vfs : Nat := 1167157362688
abbrev vf4 : Nat := 587202560
abbrev vf5 : Nat := 838860800
abbrev vf6 : Nat := 889192448
abbrev vf7 : Nat := 545259552
abbrev vf8 : Nat := 17448304656
abbrev vf9 : Nat := 18014398509481983
abbrev vg5 : Nat := 2181562368
abbrev vg6 : Nat := 36028797018963967
abbrev vg7 : Nat := 4856554240
abbrev vg8 : Nat := 139620524162
abbrev vg9 : Nat := 567208379408
abbrev vha : Nat := 274878164992
abbrev vhb : Nat := 550812778496
abbrev vhm : Nat := 17184063504
abbrev vhn : Nat := 1005326016
abbrev vho : Nat := 72057594037927935
abbrev vhp : Nat := 585610922974906400
abbrev vhq : Nat := 1005322299
abbrev vid : Nat := 38177341475
abbrev vie : Nat := 53448278065
abbrev vif : Nat := 2233928386592
abbrev vig : Nat := 41875931136
abbrev vih : Nat := 34368258080
abbrev vii : Nat := 39728447488
abbrev vij : Nat := 279241048324
abbrev vik : Nat := 283604189704
abbrev vil : Nat := 549772328960
abbrev vim : Nat := 274894422016
abbrev vjk : Nat := 9150170671482912
abbrev vgFullK : Nat := 14
abbrev veb := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : veb) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vh b.1 w = true)).card)

def vcs (d K : Nat) (A : List Nat) (L : List veb) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vab {d : Nat} {A : List Nat} {L : List veb}
    (checked : vcs d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcs,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vkt
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vbn {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vfe (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(va0 M T (List.range NM)).length-1
  let guard := vm L.length
  let init := v5 K L
  (((vbl M T L A).sublists.filter (vba q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vfw (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vf0 M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vfk M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vis (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vci target s.ws) = true)
    (h2 : (L.flatMap (vf0 cell m60 guard (k + 2))).all
      (fun (s : St) => !vdx f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdx f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgf cell target m60 guard (k + 2) (vdx f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgf cell target m60 guard (k+2) (vdx f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vf2]
  have hng : vci target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vf0 cell m60 guard (k + 2) s).any (fun c => vdx f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vf0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vc7 (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdx f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve5 (f : vd6 → Nat) (entries : List vd6) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def vv (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vhx (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vf3 (tree : vak) : Nat → List W → Nat :=
  let a := vji tree
  let col := fun i => ve5 (fun b => b.2.2.getD i 0) a
  stT (ve5 (fun _ => 1) a) fun rep =>
  stT (ve5 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve5 (fun e => e.2.1) a) (vv rep mask p q r s t)

abbrev vg := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vk {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vg) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vg4 (pitch i : Nat) (d : vg) : vd6 :=
  vk (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vb9 (pitch : Nat) (d : vg) : Nat → Nat → Nat → vak
  | 0, l, _ => .leaf (vg4 pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vg4 pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vb9 pitch d k l mid) (vb9 pitch d k mid r)

abbrev vj (pitch count height : Nat) (d : vg) :=
  vb9 pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vb3 trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vq {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V vid 2709520387 [35,9175040,vf4,vgNe,vec] 7 := va (Q:=2709520387) (M:=vid) (A:=[35,9175040,vf4,vgNe,vec]) (K:=7) (target:=2709520387) (ngoal:=35467821088) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU1 : V vie vfl [49,12845056,vej,vgNe,vco] 7 := va (Q:=vfl) (M:=vie) (A:=[49,12845056,vej,vgNe,vco]) (K:=7) (target:=vfl) (ngoal:=52882047008) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU2 : V 54774202419 2160066579 [51,vc8,vff,2148007938,vhm] 7 := va (Q:=2160066579) (M:=54774202419) (A:=[51,vc8,vff,2148007938,vhm]) (K:=7) (target:=2160066579) (ngoal:=52614135840) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU3 : V 37590138915 2155872259 [35,9175040,vff,2148007938] 6 := va (Q:=2155872259) (M:=37590138915) (A:=[35,9175040,vff,2148007938]) (K:=6) (target:=2155872259) (ngoal:=35434266656) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU4 : V 54539059250 2696937490 [50,13107200,vf5,vec,vco] 7 := vb 6097114844167530403 vgU0 rfl
lemma vgU7 : V 38177341440 2709520384 [9175040,vf4,1090781184,vg5] 6 := va (Q:=2709520384) (M:=38177341440) (A:=[9175040,vf4,1090781184,vg5]) (K:=6) (target:=2709520384) (ngoal:=35467821056) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU9 : V 55629840384 2713714688 [vc8,vb1,1090781184,vg5,17452498944] 8 := va (Q:=2713714688) (M:=55629840384) (A:=[vc8,vb1,1090781184,vg5,17452498944]) (K:=8) (target:=2713714688) (ngoal:=52916125696) (m60:=vgNb) (guard:=2080) (binit:=2145) (lanes:=[(38177341440,7),(54539059200,7)]) (by decide +kernel) (bc (vq rfl vgU7) (bc (vb 332507321133295523 vgU7 rfl) vc)) (by decide +kernel)
def vhz : vg := (0x10000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0xc38c000004710000310031c400000031c4000004f30000330480c80032002288002204c0cc0033003300003300c08c002304b20000320440c4003100230000230000cc0033048048001200c30000030000c8003200310000310000c4003100008c002300320000320430000030004084002100c300000004804800000000880022002200002200008400210030000030,0x8c000000310000000000c40000000104000000330000000000c8000000008800000000cc0000000100000100008c000000320000000000c4000000010000010000040001000000001200000000030000080002000100000100000400010000040001000200000200300000000000840000000300000000004800000000080002000200000200000400010010000010,0x30000000031000031000104000000104000000033000033008008000200020800020000cc00330002000002004004000100820000020000c4003100020000020000080002000048000000030000000000400010001000001000004000100000080002001000001000300000300000840021008200000000800800000000880000002200000000008400000030000000,0x8208000000410000010010400000003100000000410000010080080032002200000000400400010010000010008008000200b2000032004004000100230000000000400010008008000200820000020000c8000000310000000000c4000000008c0000003200000004100000100040040001000000000000000000000000000000000000000000000000000000000000,0xc30c00000410000010000000000000000000000082000002040040001000000000000080080002003300000000808c00230410000010040040001000000000000000cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x410000010000000000000000000000400400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60000000005000000000400000000040000000007000000000500000000040000000007000000000500000000050000000005000000000500000000040000000005000000000400000000040000000004000000000400000000040000000004000000000400000000040000000004000000000300000000030000000003000000000300000000030000000003)
def vgKey10 : Nat → List W → Nat := vk (vck) vhz
def vgTree10 : vak := vj 40 29 5 vhz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK10 : vaa vek vel vgTree10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vky : V vek vel [51,vc8,vb1,vgNe,vec,vco] 10 := ve (Q:=vel) (M:=vek) (A:=[51,vc8,vb1,vgNe,vec,vco]) (K:=10) (target:=vel) (ngoal:=52916125728) (m60:=vfm) (guard:=142971416741920) (binit:=147577803516066) (lanes:=[(vid,8),(vie,8),(54774202419,8),(37590138915,7),(54539059250,8),(55616471091,8),(54525952050,7),(55629840384,9)]) (vn vgKey10 vgTreeOK10) (by decide +kernel) (bc (vq rfl vgU0) (bc (vq rfl vgU1) (bc (vq rfl vgU2) (bc (vq rfl vgU3) (bc (vq rfl vgU4) (bc (vb 6097114844167530403 vgU2 rfl) (bc (vb 1488553429034915 vgU3 rfl) (bc (vq rfl vgU9) vc)))))))) (by decide +kernel)
lemma vbo : V 9177315 8388739 [35,2240,262209,524418] 7 := va (Q:=8388739) (M:=9177315) (A:=[35,2240,262209,524418]) (K:=7) (target:=8388739) (ngoal:=788576) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU14 : V 664535079 562036743 [39,654311424,vb8,vgNf,68157444] 7 := va (Q:=562036743) (M:=664535079) (A:=[39,654311424,vb8,vgNf,68157444]) (K:=7) (target:=562036743) (ngoal:=102498336) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU16 : V 426086425 23068689 [25,102400,419430400,17043457,272695312] 7 := va (Q:=23068689) (M:=426086425) (A:=[25,102400,419430400,17043457,272695312]) (K:=7) (target:=23068689) (ngoal:=403017736) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vin : V 596377635 562036739 [35,vf4,vb8,vgNf] 6 := va (Q:=562036739) (M:=596377635) (A:=[35,vf4,vb8,vgNf]) (K:=6) (target:=562036739) (ngoal:=34340896) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU21 : V 654473703 vem [39,2496,159744,vc9,ven,veo] 10 := va (Q:=vem) (M:=654473703) (A:=[39,2496,159744,vc9,ven,veo]) (K:=10) (target:=vem) (ngoal:=100816992) (m60:=vfm) (guard:=vcf) (binit:=38177220770) (lanes:=[(637689894,8),(637692288,8),(587348195,8),(620910949,8),(587204835,7),(620759397,7)]) (by decide +kernel) (bc (vb 0x318f1ce2d249b4da5de vbo rfl) (bc (vb 0x904e15218f1c22c649b4da5de vbo rfl) (bc (vb 0x1904108e15319a1c22d431b4551475c85de vgU14 rfl) (bc (vb 0x50810c619d2192dc31138d3d249b55e589 vgU16 rfl) (bc (vb 0x1904115319a1c22d41475c85de vin rfl) (bc (vb 0x1904908115319a2d415b5c35de vin rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU22 : V 788724719 vem [47,3008,192512,vc9,ven,veo,134251016] 11 := va (Q:=vem) (M:=788724719) (A:=[47,3008,192512,vc9,ven,veo,134251016]) (K:=11) (target:=vem) (ngoal:=235068008) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(654473703,11)]) (by decide +kernel) (bc (vq rfl vgU21) vc) (by decide +kernel)
lemma vkz : V 869007411 566231059 [51,vb1,vb8,vgNf,vcg] 8 := va (Q:=566231059) (M:=869007411) (A:=[51,vb1,vb8,vgNf,vcg]) (K:=8) (target:=566231059) (ngoal:=302776352) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vb2 : V 834928689 vfl [49,vej,vb8,vcg] 7 := va (Q:=vfl) (M:=834928689) (A:=[49,vej,vb8,vcg]) (K:=7) (target:=vfl) (ngoal:=268697632) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk0 : V 851971250 549454994 [50,3200,vf5,34078850,vdy] 7 := va (Q:=549454994) (M:=851971250) (A:=[50,3200,vf5,34078850,vdy]) (K:=7) (target:=549454994) (ngoal:=302516256) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk1 : V 13372659 12584083 [51,3264,262209,524418,4195344] 8 := va (Q:=12584083) (M:=13372659) (A:=[51,3264,262209,524418,4195344]) (K:=8) (target:=12584083) (ngoal:=788576) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(9177315,8)]) (by decide +kernel) (bc (vq rfl vbo) vc) (by decide +kernel)
lemma vgU27 : V 834931776 566232064 [3136,vej,17039424,vfg] 6 := va (Q:=566232064) (M:=834931776) (A:=[3136,vej,17039424,vfg]) (K:=6) (target:=566232064) (ngoal:=268699712) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhr : V 851968050 549453842 [50,vf5,vgNf,vcg] 6 := va (Q:=549453842) (M:=851968050) (A:=[50,vf5,vgNf,vcg]) (K:=6) (target:=549453842) (ngoal:=302514208) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi9 : V 869010624 566232192 [3264,vb1,17039424,34078848,vfg] 8 := va (Q:=566232192) (M:=869010624) (A:=[3264,vb1,17039424,34078848,vfg]) (K:=8) (target:=566232192) (ngoal:=302778432) (m60:=vgNd) (guard:=2080) (binit:=2145) (lanes:=[(834931776,7),(851971200,7)]) (by decide +kernel) (bc (vq rfl vgU27) (bc (vb 1209053516 vhr rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU31 : V 869010675 566232211 [51,3264,vb1,vdm,34078850,vdy] 10 := va (Q:=566232211) (M:=869010675) (A:=[51,3264,vb1,vdm,34078850,vdy]) (K:=10) (target:=566232211) (ngoal:=302778464) (m60:=vdn) (guard:=vcf) (binit:=35996182689) (lanes:=[(869007411,9),(9177315,8),(834928689,8),(851971250,8),(13372659,9),(869010624,9)]) (by decide +kernel) (bc (vq rfl vkz) (bc (vq rfl vbo) (bc (vq rfl vb2) (bc (vq rfl vk0) (bc (vq rfl vk1) (bc (vq rfl vi9) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU32 : V 937168375 566232471 [55,3520,922746880,vdm,34078850,68157700,vdy] 11 := va (Q:=566232471) (M:=937168375) (A:=[55,3520,922746880,vdm,34078850,68157700,vdy]) (K:=11) (target:=566232471) (ngoal:=370935904) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(869010675,11)]) (by decide +kernel) (bc (vq rfl vgU31) vc) (by decide +kernel)
def vh0 : vg := (0x100000002000000040000000800000010000000200000004000000080000001,0x9241000134c0000124800004510400049248001964900022880000451000009a6180,0x40000004c000000480000011000000120000006400000088000004100000026000,0x10410000104000002080000041040000820800010410000208000044000000082080,0x90000000208000000000000451000004800000192080000000000000000000104100,9961472,0,0x4000000080000000c000000200000004000000080000000c000000180000005)
def vgKey34 : Nat → List W → Nat := vk (vv) vh0
def vgTree34 : vak := vj 31 9 4 vh0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK34 : vaa 14380416 12592512 vgTree34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk2 : V 14380416 12592512 [221184,14155776,532608,1065216,4260864] 8 := ve (Q:=12592512) (M:=14380416) (A:=[221184,14155776,532608,1065216,4260864]) (K:=8) (target:=12592512) (ngoal:=1787904) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (vn vgKey34 vgTreeOK34) (by decide +kernel) (vc) (by decide +kernel)
lemma vee : V 851971200 549454976 [13107200,vf5,34078848,vfg] 7 := va (Q:=549454976) (M:=851971200) (A:=[13107200,vf5,34078848,vfg]) (K:=7) (target:=549454976) (ngoal:=302516224) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU36 : V 906194304 536880512 [221184,905969664,33562752,67125504,268502016] 7 := va (Q:=536880512) (M:=906194304) (A:=[221184,905969664,33562752,67125504,268502016]) (K:=7) (target:=536880512) (ngoal:=369313792) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk3 : V 886050048 549455104 [13631488,68157696,vfg,872415232] 7 := vb 7672256091 vee rfl
lemma vkp : V 42540466176 7004487680 [10223616,654311424,1090781184,vg5,4363124736] 7 := va (Q:=7004487680) (M:=42540466176) (A:=[10223616,654311424,1090781184,vg5,4363124736]) (K:=7) (target:=7004487680) (ngoal:=35535978496) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk4 : V 920350080 549463424 [221184,14155776,905969664,vda,68174080,272696320] 10 := va (Q:=549463424) (M:=920350080) (A:=[221184,14155776,905969664,vda,68174080,272696320]) (K:=10) (target:=549463424) (ngoal:=370886656) (m60:=vdn) (guard:=545392672) (binit:=579479713) (lanes:=[(14380416,9),(851971200,8),(906194304,8),(886050048,8),(647653760,8)]) (by decide +kernel) (bc (vq rfl vk2) (bc (vq rfl vee) (bc (vq rfl vgU36) (bc (vq rfl vk3) (bc (vb 0x1de2182e435939345f4da51422051b1e1 vkp rfl) vc))))) (by decide +kernel)
def vh1 : vg := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x6baa2000034000d12ca0012a500002501880062d34000d0068a01a3100003163880062c71440c52ca2812b001003001082042d00000d006a001aa40040240128004ac70440c52800012b1000031012080489611409520000123400003461a2806802400090068001a30000030018800620210008404a0012a400002460000060024000900420010b1c51031,0x1a800000040001000000128100000100080002000000d0000001a0100000100000062000000c404a0000100100100008200210000010000001a8400400400080002000000c400000128000003100208008000000942000002000000340000006800400010000001a1000001000000062001000040000012800000240000006000000090000001080000031,0x20820000100004004a000004000004008000200340000000820021000001002080002031000c404a0012b000000001080000400000400020000a400000000200008040040040800000810000010120000002100001200000004000004002080080240000000800023000000000080002021000000020000840000042000002000400010002000080c40000,0x8200000034000000820000a5000000018800001040001002080083100000003880002041040040820800b000003001080042d00000000080002240000240128000007004004200000210000010012000480410400400000001000001001a000000000000002000080000000000800020000000000080002000000000000000000000000000000001041001,0x20820000000000002080002000000000000000041000040068001a000000002080002041040040208200200000000000000000000000002000080000000000000000410400400000000000000000000000010010010000000000000000208200200000000000000000000000000000000000000000000000000000000000000000000000000000010410010,0x6a0000000000000128000000000000000000000d000000000000000000000062000000c4000001280000000000000000000000000000000000000000000000000000c40000000000000000000000000000094000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000031000000,0xc0000001000000030000000400000008000000180000002800000040000000c0000001c0000003800000040000000800000010000000280000004000000080000001800000020000000400000008000000180000001800000040000000c0000000c000000200000003000000080000000c000000200000003000000060000000c000000180000007)
def vgKey42 : Nat → List W → Nat := vk (vv) vh1
def vgTree42 : vak := vj 31 36 6 vh1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK42 : vaa 903303221 566231061 vgTree42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk5 : V 903303221 566231061 [53,ved,vf6,17043457,68173828,272695312] 9 := ve (Q:=566231061) (M:=903303221) (A:=[53,ved,vf6,17043457,68173828,272695312]) (K:=9) (target:=566231061) (ngoal:=337072160) (m60:=vdn) (guard:=0) (binit:=0) (lanes:=[]) (vn vgKey42 vgTreeOK42) (by decide +kernel) (vc) (by decide +kernel)
lemma vav : V 323825664 20979712 [77824,4980736,17043456,vdz] 7 := va (Q:=20979712) (M:=323825664) (A:=[77824,4980736,17043456,vdz]) (K:=7) (target:=20979712) (ngoal:=302845952) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vk6 : V 817892400 549454864 [48,3072,805306368,vdy] 5 := va (Q:=549454864) (M:=817892400) (A:=[48,3072,805306368,vdy]) (K:=5) (target:=549454864) (ngoal:=268437536) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU53 : V 255 227 [7,56,9,82] 5 := va (Q:=227) (M:=255) (A:=[7,56,9,82]) (K:=5) (target:=227) (ngoal:=28) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh2 : vg := (0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x28a0000061800001e3800001f8000003f00000036c00000b6800001c70000078e000005b400001d8000003860000030c00000fe000000a2800001c700000360000006c000000c300000145,0x800000020000000038000004800000070000000600000002800000410000000e000000a00000018000000060000000c000001e00000002800000070000006000000240000004100000041,0x82000002080000020800000900000009000000248000001400000082000000820000012400000d800000186000001000000070000000200000004100000100000002c0000004300000045,0x8a000002180000040000001c000000120000003000000020000000c70000038e000001340000148000002820000010400000a40000002080000082000001200000060000000c000000140,0x1410000000000000000000000000000024800001c0000005040000050000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x60000000c000000280000004000000080000000c0000002000000040000000a000000100000002000000040000000600000010000000180000004000000060000000c000000180000003)
def vgKey55 : Nat → List W → Nat := vk (vv) vh2
def vgTree55 : vak := vj 31 20 5 vh2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK55 : vaa 2047 1811 vgTree55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjb : V 2047 1811 [7,56,448,73,658] 8 := ve (Q:=1811) (M:=2047) (A:=[7,56,448,73,658]) (K:=8) (target:=1811) (ngoal:=236) (m60:=1073741823) (guard:=2080) (binit:=2210) (lanes:=[(1974,6),(1991,6)]) (vn vgKey55 vgTreeOK55) (by decide +kernel) (bc (vb 0x450860c704b08c0d31dd21e2570584c226c4c91d41f1 vk6 rfl) (bc (vb 0xec13114c1841c5206247288218 vgU53 rfl) vc)) (by decide +kernel)
lemma vkq : V 56707206400 4831839488 [212992,872415232,55834574848,4362092800,17448371200] 7 := va (Q:=4831839488) (M:=56707206400) (A:=[212992,872415232,55834574848,4362092800,17448371200]) (K:=7) (target:=4831839488) (ngoal:=51875366912) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU62 : V 10385856 8397184 [159744,10223616,266304,532608,1065216] 7 := va (Q:=8397184) (M:=10385856) (A:=[159744,10223616,266304,532608,1065216]) (K:=7) (target:=8397184) (ngoal:=1988672) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh3 : vg := (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x14534000001c03ce00000c30c000000003cf000010038e000008b2c3000000038e00000cb2c0000018e38e000000b2cb000018e00e000000a28a000014514000000c32c000001c7000000000028a000000d340000000038e000000b2c0000014500500000c02cb00000c300000000002cb0000009240000018038e0000145000000010038e000000028a000,0x340000000000e00000000c00000000041000000008200000002c0000000000e000000b000000000000e00000002c0000000000e0000000280000000014000000002c00000041000000000000a000000104000000000820000001040000000000500000002c0000000300000000000410000001040000000000e000000500000000000820000000082000,0x500000000003c000000030000000000082000000010400000010430000000082000000b2c000000003800000001041000008e002000000208200000050000000003000000008700000000000820000004100000000010400000020800000005000000004004b0000041000000000008200000090000000000380000004100000000003800000000280000,0x410400000040040000004104000000001040000000380000000b00000000001040000041040000000e0000000002082000010e004000000a0000000041040000004104000001070000000000000000000d0000000000380000000b00000000410010000080082000000000000000002c0000000000000000800820000000000000000038e0000000000000,0x1051000000080082000000000000000003c000001001040000082082000000000000000820800000082082000000b000000000000000000000000000000000000008308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100104000000000000001001040000000000000,0x10010400000000000000000000000000000000000000000000000000000000000000001041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5000000000600000000040000000005000000000500000000060000000004000000000500000000060000000006000000000400000000040000000004000000000500000000040000000003000000000400000000040000000004000000000400000000040000000003000000000400000000030000000005000000000300000000060000000003)
def vgKey65 : Nat → List W → Nat := vk (vck) vh3
def vgTree65 : vak := vj 40 28 5 vh3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK65 : vaa 16361779200 6461333504 vgTree65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjl : V 16361779200 6461333504 [61440,3932160,251658240,1090785280,2181570560,4363141120] 10 := ve (Q:=6461333504) (M:=16361779200) (A:=[61440,3932160,251658240,1090785280,2181570560,4363141120]) (K:=10) (target:=6461333504) (ngoal:=9900445696) (m60:=vg6) (guard:=545392672) (binit:=596256930) (lanes:=[(11998593024,8),(14180155392,8),(15270993920,8),(16110120960,8),(15036112896,7)]) (vn vgKey65 vgTreeOK65) (by decide +kernel) (bc (vb 0x31f36041c49455760e64d722 vav rfl) (bc (vb 0x31b36141c49449555760e65f722 vav rfl) (bc (vb 0x22028e2e22a13a33e441445c41b51d55e64f vkq rfl) (bc (vb 0x19f1e02212e23d2558 vgU62 rfl) (bc (vb 0x3593933df4da5145605e1756864 vgU7 rfl) vc))))) (by decide +kernel)
lemma vjm : V 323826880 20980864 [1216,77824,4980736,vd0,vda] 8 := va (Q:=20980864) (M:=323826880) (A:=[1216,77824,4980736,vd0,vda]) (K:=8) (target:=20980864) (ngoal:=302846016) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vio : V 852176000 549463168 [3200,204800,13107200,vda,vep] 8 := va (Q:=549463168) (M:=852176000) (A:=[3200,204800,13107200,vda,vep]) (K:=8) (target:=549463168) (ngoal:=302712832) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU69 : V 855850176 553657472 [3264,208896,16781376,33562752,537004032] 7 := va (Q:=553657472) (M:=855850176) (A:=[3264,208896,16781376,33562752,537004032]) (K:=7) (target:=553657472) (ngoal:=302192704) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU71 : V 852176000 549463168 [204800,13107200,vf5,vda,272696320] 8 := va (Q:=549463168) (M:=852176000) (A:=[204800,13107200,vf5,vda,272696320]) (K:=8) (target:=549463168) (ngoal:=302712832) (m60:=vgNd) (guard:=32) (binit:=32) (lanes:=[(851971200,8)]) (by decide +kernel) (bc (vq rfl vee) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk7 : V 869219520 566240384 [3264,208896,vc8,vd0,vda,vep] 10 := va (Q:=566240384) (M:=869219520) (A:=[3264,208896,vc8,vd0,vda,vep]) (K:=10) (target:=566240384) (ngoal:=302979136) (m60:=vdn) (guard:=vcf) (binit:=36012959841) (lanes:=[(323826880,9),(852176000,9),(323825664,8),(855850176,8),(834931776,8),(869010624,9)]) (by decide +kernel) (bc (vq rfl vjm) (bc (vq rfl vio) (bc (vq rfl vav) (bc (vq rfl vgU69) (bc (vb 0x19a1d929e2dd494598 vee rfl) (bc (vb 0x19a1ce2882d429941344741d2d158b5d75de vgU71 rfl) vc)))))) (by decide +kernel)
def vh4 : vg := (0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0xc80022145000148a200089964001132c800226400004428a00028034000500c80022451000448a20008910000110028000a0110004469a0002804400111248000200500014a80000a9964001122000022,0x800000050000008200008064000000c800000400000400a0000001000040080002001100000022000001000001000800000100004001a000000040001004800000010000420000020064000020000020,0x8000200410000482200001040001000c800224400004420800020014000500880022041000048200008110000000020000801100000082000080440000020800020050000080000080104000122000000,0xc8000010500010822000818600010020800026400000028000000034000000c800004400000088000000000000000280000000000006880002004400101248000000500010a8000001040001000000000,0x14000000880000019000000208000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000,0,0x300000008000000100000003000000060000000800000010000000200000004000000080000001000000018000000300000006000000100000001800000030000000600000010000000300000003)
def vgKey74 : Nat → List W → Nat := vk (vv) vh4
def vgTree74 : vak := vj 31 21 5 vh4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK74 : vaa 988282938 551550994 vgTree74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk8 : V 988282938 551550994 [15204352,veq,vgNf,vdb,vf7] 8 := ve (Q:=551550994) (M:=988282938) (A:=[15204352,veq,vgNf,vdb,vf7]) (K:=8) (target:=551550994) (ngoal:=436731944) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (vn vgKey74 vgTreeOK74) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU77 : V 920125494 549453846 [54,905969664,vgNf,68157444,vcg] 7 := va (Q:=549453846) (M:=920125494) (A:=[54,905969664,vgNf,68157444,vcg]) (K:=7) (target:=549453846) (ngoal:=370671648) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkr : V 956305017 553649169 [3648,956301312,16777281,134218248,536872992] 7 := va (Q:=553649169) (M:=956305017) (A:=[3648,956301312,16777281,134218248,536872992]) (K:=7) (target:=553649169) (ngoal:=402655848) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU84 : V 654473703 vem [39,2496,159744,ven,veo,vfn] 10 := va (Q:=vem) (M:=654473703) (A:=[39,2496,159744,ven,veo,vfn]) (K:=10) (target:=vem) (ngoal:=100816992) (m60:=vfm) (guard:=vif) (binit:=2305903175841) (lanes:=[(654471207,9),(117469632,8),(587348195,8),(620910949,8),(654313959,8),(587204835,7),(117469639,9)]) (by decide +kernel) (bc (vb 0x170580960db11915431d35e39c45a15204e vk8 rfl) (bc (vb 0x904e14f1861c22cd49b4da5d9 vbo rfl) (bc (vb 0x1704508e04815d1942da31545b5d92c6 vgU77 rfl) (bc (vb 0x990cd10314721e25228939c69d vkr rfl) (bc (vb 0x1704508b04915d1941c22da5d92c668c vk0 rfl) (bc (vb 0x1704504815d1942da5d92c6 vhr rfl) (bc (vb 0x1704508b04915a1941c22db3133413875d9 vk1 rfl) vc))))))) (by decide +kernel)
lemma vip : V 835132480 566232064 [3136,12845056,vej,vd0,vep] 7 := va (Q:=566232064) (M:=835132480) (A:=[3136,12845056,vej,vd0,vep]) (K:=7) (target:=566232064) (ngoal:=268900416) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vk9 : V 869216256 566239232 [208896,vc8,17043456,vdz,vfo] 8 := va (Q:=566239232) (M:=869216256) (A:=[208896,vc8,17043456,vdz,vfo]) (K:=8) (target:=566239232) (ngoal:=302977024) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(323825664,8)]) (by decide +kernel) (bc (vq rfl vav) vc) (by decide +kernel)
def vh5 : vg := (0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x600018003303300064064031c40c4026006000cc000001145100031000c4022000880c00030009a600003202200044001100c71870000671e600088088001945900cc08c0000000660230008c0440011000c000300180180031c4000044044000c710000004510001144000022880000c4003101800060011000440,0x400010000100100004004000000c40040040000c000000044000000000c4000000880000030000260000020020000400010000003000002082000080080001059000c00c0000000060010000404000100004000100100100000c4000004004000041000000041000010400000088000004000101000040001000040,0x600000000200200040040000c400000600600088000000104100001000040020000808000200008200002202200044000000031000000041660008800000104100088088000000044020000800440000000c00000018000000104000044000000820000000440000110000000208000080002001800000011000000,0x200200006400000104004026000000000000011000000200008000000000000000000104000032000000000000000410400004104000000000001900000cc000000000000023000000000000000000000000000002080000000000000c400000000000000000000000000000c4000000000000000000000,0x33000000000000208008000000000000000000000000000000000000000000000000000000000000000000000000820820000660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x310000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x600000014000000200000006000000080000000c000000200000004000000060000000c00000020000000400000006000000180000002800000030000000800000018000000180000004000000060000000c00000018000000400000006000000100000001800000030000000600000010000000180000003)
def vgKey91 : Nat → List W → Nat := vk (vv) vh5
def vgTree91 : vak := vj 31 32 6 vh5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK91 : vaa 869219520 566240384 vgTree91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vks : V 869219520 566240384 [3264,vc8,vb1,vd0,vda,vep] 10 := ve (Q:=566240384) (M:=869219520) (A:=[3264,vc8,vb1,vd0,vda,vep]) (K:=10) (target:=566240384) (ngoal:=302979136) (m60:=vdn) (guard:=8521760) (binit:=8792162) (lanes:=[(835132480,8),(852176000,9),(323825664,8),(323826880,9)]) (vn vgKey91 vgTreeOK91) (by decide +kernel) (bc (vq rfl vip) (bc (vb 0x1d82972d435e41d45a vio rfl) (bc (vb 54577646916756 vav rfl) (bc (vb 0x1921d829e31135731d48d4d3359654 vk9 rfl) vc)))) (by decide +kernel)
lemma vjn : V 425985625 23069713 [25,1600,419430400,vdm,vdy] 8 := va (Q:=23069713) (M:=425985625) (A:=[25,1600,419430400,vdm,vdy]) (K:=8) (target:=23069713) (ngoal:=402915912) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vla : V 14180155405 4313841669 [3407872,218103808,13958643712,vgNe,vd1] 7 := va (Q:=4313841669) (M:=14180155405) (A:=[3407872,218103808,13958643712,vgNe,vd1]) (K:=7) (target:=4313841669) (ngoal:=9866313736) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjo : V 732692523 564133891 [43,721420288,vb8,vgNf,vdb] 7 := va (Q:=564133891) (M:=732692523) (A:=[43,721420288,vb8,vgNf,vdb]) (K:=7) (target:=564133891) (ngoal:=168558632) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi1 : V 869007360 566231040 [vb1,17039360,34078720,272629760] 5 := va (Q:=566231040) (M:=869007360) (A:=[vb1,17039360,34078720,272629760]) (K:=5) (target:=566231040) (ngoal:=302776320) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU105 : V 9586980 8388868 [36,2304,147456,1065220] 5 := va (Q:=8388868) (M:=9586980) (A:=[36,2304,147456,1065220]) (K:=5) (target:=8388868) (ngoal:=1198112) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgi : vg := (0x4000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x2302300cb20320196406402388188024900900014014013cc000032c80000640019001c6006002880880175800000230230006600000b0002c013480000471000001c60460130004c0011011000e3023008a20220092400000110110045100000180006011000440,0x23000000320006400000000188000000900004004000cc000000c800000000190000000600088000001580000001001000220000000002c001480000031000000000460000004c000100100023000000000220002400000000110001100000000006000000440,0x100100032000008200640018800000090000001400000208000010400000200008000460000008808800410000000200200024000002000080104000004100000004600000200008001100000023023000220000082000000010010041000000100004010000400,0x200200410010010400400020800802080080000000001040000020800000400010000820060020800801040000002300000000000008000200124800004510000008200201000040000000000041001008200200000000000000000000000000000000000000000,0x820020000000000208008000000000000000001144000000000000000000001040040000000001248000000000000000000000000000000000000000000010400400000000000000000082002000000000000000000000000000000000000000000000000,0,0x100000003000000050000000c0000001000000018000000500000008000000100000002800000040000000a0000001000000018000000400000008000000100000002800000040000000600000018000000200000003000000060000000c000000180000003)
def vgKey107 : Nat → List W → Nat := vk (vv) vgi
def vgTree107 : vak := vj 31 27 5 vgi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK107 : vaa vhn 568329344 vgTree107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU107 : V vhn 568329344 [3776,15466496,17039424,34078848,136315392,vfg] 10 := ve (Q:=568329344) (M:=vhn) (A:=[3776,15466496,17039424,34078848,136315392,vfg]) (K:=10) (target:=568329344) (ngoal:=436996672) (m60:=vho) (guard:=vhp) (binit:=658812287255717985) (lanes:=[(971247168,9),(988286592,9),(732695232,8),(869010624,8),(834931776,7),(851971200,7),(732692480,6),(869007360,6),(971243520,6),(973082240,6)]) (vn vgKey107 vgTreeOK107) (by decide +kernel) (bc (vb 0x590ca10b14c19a0dc11e15d494598 vk8 rfl) (bc (vb 0x1e0d411819a1d92472812d30dd54b58525c vjn rfl) (bc (vb 0x1809e0cc1a21d625c49f4d351a1d91e168a vla rfl) (bc (vb 0xb0480c714c49c4da5575595de49d vjo rfl) (bc (vb 0x4b11915319a2d415d5855d75de vhr rfl) (bc (vb 0xb04814c49d4da5995de vin rfl) (bc (vb 0x49d4da5595965de6d3 vi1 rfl) (bc (vb 81178545198558 vi1 rfl) (bc (vb 0x11615c2992d32dd58b5d75de vk6 rfl) (bc (vb 0x8815a20b24f2d545c2dd5de vgU105 rfl) vc)))))))))) (by decide +kernel)
lemma vjp : V 20724842515 2168455187 [4980736,318767104,20401094656,vgNe,vec] 8 := va (Q:=2168455187) (M:=20724842515) (A:=[4980736,318767104,20401094656,vgNe,vec]) (K:=8) (target:=2168455187) (ngoal:=18556387328) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU110 : V 971243577 568328209 [57,956301312,vb8,vdb,vcg] 8 := va (Q:=568328209) (M:=971243577) (A:=[57,956301312,vb8,vdb,vcg]) (K:=8) (target:=568328209) (ngoal:=402915368) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(834928689,8)]) (by decide +kernel) (bc (vq rfl vb2) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU113 : V vie vfl [12845056,vej,52613349376,vgNe,vc0] 8 := va (Q:=vfl) (M:=vie) (A:=[12845056,vej,52613349376,vgNe,vc0]) (K:=8) (target:=vfl) (ngoal:=52882047008) (m60:=vgNd) (guard:=32) (binit:=32) (lanes:=[(834928689,8)]) (by decide +kernel) (bc (vb 26596030901194449177 vb2 rfl) vc) (by decide +kernel)
def vgj : vg := (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0xc0cc000300008400210033cc000004c0cc002304c04c00000033cc0000048048000000134c00030032c800220031c4000004f3000023045144000100e300002300c08c00210031c4000000134c000300134c000200114400010c40c4002100134c000008c08c0000088088000000c0cc002300134c0000001144000004d34c0003001144000004c04c000104c04c000304c04c00000480480000,0xcc000000008000200001040000000080002000400400000000cc0000008008000000010400010000c800000000c4000000200000200011000000002300000000008c0000000104000000004c000000004c000000010400010000c40000000104000000008c000000008800000000cc000000004c0000000044000000004c0000000104000000004c000000004c000000004c00000000480000,0x80080002000084000000020800000000cc0000008008000000010400000480000000000208000200020800020001040000003300000000114400000041000001004004000100208000000001040001000104000000110000000040040001000208000000400400000080080000004004000100010400000001040000001300000000110000000040040001004004000100400400000080080000,0xc080000000000000000020800000004004000104c000000000020800000000000000001300000000208000200020800000004100000100410400010082000002008008000000310000000002080002000208000200114400000c40800020001300000000800800000000000000008008000200020800000000000000004104000100000000000080080000008008000200800800000000000000,0xc084000100000000000033000000008008000200000000000020800000000000000000134c0000003200000000000000000082000002044000000000e000002000c08c00200000000000001300000000134c00000000000000000000000000000000000000000000000000000000c0800020000000000000000000000082080002000000000004c04c000004c000000000000000000000000000,0x4c000000000000000000000000000000000000000000000000000000000000000000004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c000000000000000000000000000000000000000000000000000000000,0x6000000000300000000050000000006000000000400000000050000000003000000000500000000060000000004000000000600000000050000000005000000000600000000040000000005000000000600000000040000000004000000000400000000040000000003000000000600000000040000000003000000000700000000030000000006000000000500000000040000000003)
def vgKey115 : Nat → List W → Nat := vk (vck) vgj
def vgTree115 : vak := vj 40 31 5 vgj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK115 : vaa vek vel vgTree115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU115 : V vek vel [vc8,vb1,54760833024,vgNe,vec,vc0] 10 := ve (Q:=vel) (M:=vek) (A:=[vc8,vb1,54760833024,vgNe,vec,vc0]) (K:=10) (target:=vel) (ngoal:=52916125728) (m60:=vfm) (guard:=8521760) (binit:=8788065) (lanes:=[(20724842515,9),(869007411,9),(vie,9),(54539059250,9)]) (vn vgKey115 vgTreeOK115) (by decide +kernel) (bc (vq rfl vjp) (bc (vb 0x170560da11815315d4dc01e119 vgU110 rfl) (bc (vq rfl vgU113) (bc (vb 0x5e11814c1a41c22854a34dd620 vi9 rfl) vc)))) (by decide +kernel)
lemma vi2 : V 251719695 16785415 [61440,251658240,ver,ves,67125252] 6 := va (Q:=16785415) (M:=251719695) (A:=[61440,251658240,ver,ves,67125252]) (K:=6) (target:=16785415) (ngoal:=234934280) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU121 : V 32767 2963 [7,56,448,3584,4681,10532] 9 := va (Q:=2963) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=9) (target:=2963) (ngoal:=29804) (m60:=vho) (guard:=8521760) (binit:=9050209) (lanes:=[(32319,8),(32711,8),(32760,8),(29183,7)]) (by decide +kernel) (bc (vb 0x180570930cc10b1471c520125e1dd0d931234d3913b136b08404808a370 vip rfl) (bc (vb 0x1905e09d0c710b14c0d31d821724110631f3633a420808232b3703b1 vgU1 rfl) (bc (vb 0x450860c704b08c0d31d721825905d09e3523913b1370 vip rfl) (bc (vb 0xe09a0cf10315b18d1c121925829d2de1901dc1ab4b158824910610c5b0285193 vi2 rfl) vc)))) (by decide +kernel)
def vhc : vak := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (1599,5,[7,56,521,1042])) (.branch 62 (.leaf (1991,5,[7,448,577,1154])) (.leaf (365,4,[5,73,320])))) (.branch 124 (.leaf (438,4,[6,48,146])) (.branch 155 (.leaf (837,4,[5,64,577])) (.leaf (1078,4,[6,16,1042]))))) (.branch 279 (.branch 217 (.leaf (1991,5,[7,64,577,1154])) (.branch 248 (.leaf (45,3,[1,9,40])) (.leaf (1599,5,[7,16,521,1042])))) (.branch 341 (.branch 310 (.leaf (390,3,[2,130,384])) (.leaf (557,4,[40,45,521]))) (.branch 372 (.leaf (1414,4,[384,390,1154])) (.leaf (63,4,[9,18,56])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (455,4,[65,130,448])) (.branch 465 (.leaf (1087,6,[7,9,63,1042])) (.leaf (2040,4,[56,448,584,1168])))) (.branch 527 (.leaf (967,6,[7,130,455,577])) (.branch 558 (.leaf (63,4,[7,9,18])) (.leaf (438,4,[2,48,146,384]))))) (.branch 682 (.branch 620 (.leaf (365,4,[1,40,73,320])) (.branch 651 (.leaf (455,4,[7,65,130])) (.leaf (45,3,[5,9,41])))) (.branch 744 (.branch 713 (.leaf (1599,5,[56,63,521,1042])) (.leaf (390,3,[6,130,386]))) (.branch 775 (.leaf (1752,4,[24,192,584])) (.leaf (1752,4,[24,192,1168])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK125 : vaa 2047 1676 vhc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdg : V 2047 1676 [7,56,448,585,1170] 8 := ve (Q:=1676) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1676) (ngoal:=371) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (vn (vf3 vhc) vgTreeOK125) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjq : V 903086133 566231061 [ved,vf6,vb8,vcg,vf7] 8 := va (Q:=566231061) (M:=903086133) (A:=[ved,vf6,vb8,vcg,vf7]) (K:=8) (target:=566231061) (ngoal:=336855072) (m60:=vgNb) (guard:=2080) (binit:=2145) (lanes:=[(630456357,7),(886046772,7)]) (by decide +kernel) (bc (vb 34606510028727604379 vin rfl) (bc (vb 0x304501805e4954db59965d vin rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi3 : V 391999488 20979712 [94208,6029312,17043456,vdz,68173824] 8 := va (Q:=20979712) (M:=391999488) (A:=[94208,6029312,17043456,vdz,68173824]) (K:=8) (target:=20979712) (ngoal:=371019776) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(323825664,8)]) (by decide +kernel) (bc (vq rfl vav) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjr : V 460173312 23076864 [7077888,452984832,vdz,136347648,272695296] 8 := va (Q:=23076864) (M:=460173312) (A:=[7077888,452984832,vdz,136347648,272695296]) (K:=8) (target:=23076864) (ngoal:=437096448) (m60:=vfh) (guard:=32) (binit:=32) (lanes:=[(187478016,8)]) (by decide +kernel) (bc (vb 0x31d3593da4104914cd54e5966d4 vav rfl) vc) (by decide +kernel)
def vgk : vg := (0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0xa01a68000b00b001860060050001400c71c70008a2800028001a00028a0000071c0001401450038038e00038e3800c7007000c02cb0038079e00228a28008600600140005000145000032c02c00e0007800c02c0001140140030002c0007007000c00c300018018003003000005005000c00030038018e000386380,0x680001001000000060000001400001c00000a0000000001a00000a000001040000000050000000e0000003800070000000000b0000001e00000a00000600000000005000041000000002c0000007800002c0000140000000002c00010010000000300008008000003000001001000000030000000e000000380,0x1a000002002000060000040001000070000000a28000080002000082000002080000001400000038000000e000007007000002c00000078000028000000600600040001000140000002c00000200008004004000014014001000040002002000000c0000180000010010000050000004000100080082000082080,0x200208000b00000082002000000000007007000820800028000a000000000007000000400410008008200008208004100100040041000800820002802800820020000000000000000001040040060001800c00c0001040040030000c000700000040041000000000000000000000000000000000100104000106100,0xa00a2800000000000000000000000004104100000000000000000000000000000000000000000100104000104100082002000c00c3001801860020820800000000000000000000000002080080080002000000000000000000000000000000000000000000000000000000000000000000000000200188000380000,0x820820000000000000000000000000000000000000000020020800038000000000000000000002002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa000000100000002000000030000000e0000001000000020000000300000008000000100000003000000060000000a00000014000000380000005000000080000000c0000001800000050000000a000000100000002000000040000000800000010000000180000003000000060000000c000000300000006)
def vgKey141 : Nat → List W → Nat := vk (vv) vgk
def vgTree141 : vak := vj 31 32 6 vgk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK141 : vaa 255652800 18882944 vgTree141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU141 : V 255652800 18882944 [960,61440,3932160,vd0,vda,68174080] 10 := ve (Q:=18882944) (M:=255652800) (A:=[960,61440,3932160,vd0,vda,68174080]) (K:=10) (target:=18882944) (ngoal:=236769856) (m60:=vg6) (guard:=8521760) (binit:=8788065) (lanes:=[(221565760,9),(255651840,9),(187478720,9),(255591360,9)]) (vn vgKey141 vgTreeOK141) (by decide +kernel) (bc (vb 0x19420e25a3153db4105595966dd vi3 rfl) (bc (vb 16396941021 vi3 rfl) (bc (vb 0x19c1d625031d35725149a1ce18d vjr rfl) (bc (vb 0x1941d62172533073483ca41b3da31c51d359 vjr rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjs : V 9853285 8388869 [37,2368,151552,266305,1065220] 8 := va (Q:=8388869) (M:=9853285) (A:=[37,2368,151552,266305,1065220]) (K:=8) (target:=8388869) (ngoal:=1464416) (m60:=vfh) (guard:=32) (binit:=32) (lanes:=[(9701733,8)]) (by decide +kernel) (bc (vb 1125946581 vbo rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU146 : V 10119590 8397190 [38,2432,155648,532610,1065220] 8 := va (Q:=8397190) (M:=10119590) (A:=[38,2432,155648,532610,1065220]) (K:=8) (target:=8397190) (ngoal:=1722400) (m60:=vgNd) (guard:=32) (binit:=32) (lanes:=[(10117158,8)]) (by decide +kernel) (bc (vb 871851755381909 vbo rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU148 : V 10385895 8397191 [39,2496,159744,266305,532610,1065220] 10 := va (Q:=8397191) (M:=10385895) (A:=[39,2496,159744,266305,532610,1065220]) (K:=10) (target:=8397191) (ngoal:=1988704) (m60:=vdn) (guard:=545392672) (binit:=562436258) (lanes:=[(9177315,8),(9318435,8),(9853285,9),(10119590,9),(10385856,9)]) (by decide +kernel) (bc (vq rfl vbo) (bc (vb 6662447826 vbo rfl) (bc (vq rfl vjs) (bc (vq rfl vgU146) (bc (vb 16179205032647677011 vjs rfl) vc))))) (by decide +kernel)
lemma vgU151 : V 973316154 536879122 [58,237568,ves,134250504,537002016] 7 := va (Q:=536879122) (M:=973316154) (A:=[58,237568,ves,134250504,537002016]) (K:=7) (target:=536879122) (ngoal:=436437032) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi4 : V 187432971 18874371 [11,184549376,vb8,vgNf,vdb] 6 := va (Q:=18874371) (M:=187432971) (A:=[11,184549376,vb8,vgNf,vdb]) (K:=6) (target:=18874371) (ngoal:=168558600) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh6 : V 29444014107 2164260883 [27,452984832,1090519041,2181038082,vf8] 6 := va (Q:=2164260883) (M:=29444014107) (A:=[27,452984832,1090519041,2181038082,vf8]) (K:=6) (target:=2164260883) (ngoal:=27279753224) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgl : vg := (0x40000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0xe1803818618000f00700f0060001800b0c02c5801805803c00091a68001a00e1803818038078b003000060060062cb0402c29a00068d3400000058001600e000381801801892400000068a01a34d000001801800002410090600600000a0002801820060034000d1a68a01a0090002449200000030000c,0x20800800600000000000f000000180000002c0000005800400010000001a000000380000007820020000000000600b000000000006803400000008000200200008000000180240000000820020410000008008000004100104004000002000080082002000400010068000000100004082000000100004,0x41001010410000100100100200008001040040800800800800000068000000208008080080083003000040040040410400401a000001040000001000040040001008008008104000000208008104000001800000002400000600000000a000000180000001000040068001a00900000480000000300000,0xe000001800000030030030000000000208008180180180100000020800020041001010010010b00000006000000082000080820000841000000058000000e00000180000000000000006800003400000000000000024000900000000000000000180006003400000208200200000000000000000000000,0xe080380000000040040040000000000b000005800000003c00000820000800e000001802002000000000000000008b0002c28800020000000000000000000000000000000000000000068001a0000000000000000000000000000000000000000000000000000000820800800000000000000000000000,0xf00000000000000000000000000000000000001a00000000000000000000000000000000000002c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000000,0x1400000020000000700000006000000180000002800000050000000c00000018000000300000004000000080000001c00000030000000400000008000000100000002000000030000000a00000010000000180000004000000060000000c0000002000000040000000e0000000c000000180000003)
def vgKey160 : Nat → List W → Nat := vk (vv) vgl
def vgTree160 : vak := vj 31 31 5 vgl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK160 : vaa 255651855 18882567 vgTree160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU160 : V 255651855 18882567 [15,3932160,251658240,17043457,34086914,68173828] 10 := ve (Q:=18882567) (M:=255651855) (A:=[15,3932160,251658240,17043457,34086914,68173828]) (K:=10) (target:=18882567) (ngoal:=236769288) (m60:=vdo) (guard:=vif) (binit:=2305920219298) (lanes:=[(187478016,8),(238608398,8),(2928651,7),(3727374,7),(221511693,7),(251719695,7),(255651840,9)]) (vn vgKey160 vgTreeOK160) (by decide +kernel) (bc (vb 0x31a3593dd41c494557 vav rfl) (bc (vb 0x8e0da1031543913dd45555e690 vgU151 rfl) (bc (vb 55786966750217560 vgU3 rfl) (bc (vb 0x30c636039f3e4495558 vgU3 rfl) (bc (vb 77270806602154100315 vi4 rfl) (bc (vb 0x8531f3603a33e269d vh6 rfl) (bc (vb 0x31a35939b3dd41c494557 vi3 rfl) vc))))))) (by decide +kernel)
def vgm : vg := (0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x1861800838e3801849248000d3400051451400000e380185960001002cb0011a68000a0c00c00c01c6003030030031a68000a00f3c00079e0000003cf0001248000200b2c00001658000f3c0000165800002cb0000069a00020038e0040071c00000e3800069a00000028a0001a68000024900000014500009240000,0x61800000e000000004800000000050050000000038000016000000041001006800000000c0000040001000030000000000a0003c000082000000041000000000020002c0000020800003c0000005800000410000001a0000000820000001c0000020800008200000000a0000068000004100000004100000240000,0x820800800e380000120000003400000410400000208008082000000082000020800020400400400820020200200202080002001040001040000000820000208000200104000004100001040000020800000820000008200000010400400104000004100002080000000820000208000024000000014000001040000,0x186000000820800808208000104000114000000004100101040001002c0000082000080c00000001c00000300000008200008002080002080000001040001200000000208000016000002080000041000002c0000002080002003800000020800000e000006800000000000000820000000000000000000000000000,0x104100100000000041000040000000000e000005960000002cb0001a0000000000000001c6001000000001a000000004100007800000003c00000000000000000000000000004100000000000000000000069a00000038e00000000000000000000000000000000000000000000000000000000000000000,0x380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa0000001c00000020000000500000008000000140000003000000060000000a000000100000003000000040000000a00000014000000280000005000000080000001000000020000000500000008000000100000003000000060000000800000010000000200000003000000080000000c000000180000003)
def vgKey169 : Nat → List W → Nat := vk (vv) vgm
def vgTree169 : vak := vj 31 32 6 vgm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK169 : vaa 255651855 18882567 vgTree169 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU169 : V 255651855 18882567 [61440,3932160,251658240,17043457,34086914,68173828] 10 := ve (Q:=18882567) (M:=255651855) (A:=[61440,3932160,251658240,17043457,34086914,68173828]) (K:=10) (target:=18882567) (ngoal:=236769288) (m60:=vdo) (guard:=142971416741920) (binit:=147578894035107) (lanes:=[(251719695,7),(221564941,8),(238608398,8),(2928651,7),(3727374,7),(187432971,7),(221511693,7),(187478027,9)]) (vn vgKey169 vgTreeOK169) (by decide +kernel) (bc (vq rfl vi2) (bc (vb 0x908b0cc30f3113d249b51d55e6214a36e4 vkq rfl) (bc (vb 0x4908b0cc3613a33e441445c41b51d55e64f vkq rfl) (bc (vb 0x1805e0e43133593df31431a560 vgU7 rfl) (bc (vb 0x5e0980e43593933df4da514560 vgU7 rfl) (bc (vb 34612430623965841119 vgU7 rfl) (bc (vb 0x1e0980e449a4d556049b6df vgU7 rfl) (bc (vb 0x1805e0e43133593df31431a56058e31d6e3 vgU9 rfl) vc)))))))) (by decide +kernel)
lemma vh7 : V 65535 3243 vgA4 8 := va (Q:=3243) (M:=65535) (A:=vgA4) (K:=8) (target:=3243) (ngoal:=62292) (m60:=vdn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU172 : V 1056694272 551559168 [16252928,1040187392,vdz,136347648,272695296,vfo] 7 := va (Q:=551559168) (M:=1056694272) (A:=[16252928,1040187392,vdz,136347648,272695296,vfo]) (K:=7) (target:=551559168) (ngoal:=505135104) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU174 : V 65535 3114 vgA4 7 := va (Q:=3114) (M:=65535) (A:=vgA4) (K:=7) (target:=3114) (ngoal:=62421) (m60:=vg6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjt : V 4095 225 [7,56,448,585,1170] 6 := va (Q:=225) (M:=4095) (A:=[7,56,448,585,1170]) (K:=6) (target:=225) (ngoal:=3870) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vju : V 27269529625 23068689 [25,6553600,419430400,vgNe,vco] 6 := va (Q:=23068689) (M:=27269529625) (A:=[25,6553600,419430400,vgNe,vco]) (K:=6) (target:=23068689) (ngoal:=27246460936) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfx : V 65535 683 vgA4 6 := va (Q:=683) (M:=65535) (A:=vgA4) (K:=6) (target:=683) (ngoal:=64852) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU185 : V 1023 149 [3,12,48,192,341] 5 := va (Q:=149) (M:=1023) (A:=[3,12,48,192,341]) (K:=5) (target:=149) (ngoal:=874) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgn : vg := (0x10000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0xd90dd00115dc0000c1c1c001803b800ea0e0001d401c00364034004130000082006001040c0002040140075770000ea0e0001b201a002a9b8000553070007bb00001155c00022a838003878780070ff0000c1ddc003a80380075770000d90dd001d5c1c00183838006c80680060ee00016600e003a80b8006c806800d90d000060eee00364374007dd7800030707001d41dc001c03fc006c86e800eae0e001d41c0003a80380018383800eae0e001d41dc00183bb80075070000d900d001d5dc0003ab838007577000060e0e001d5dc0000c0ccc0075007000ea0e0000c1dc0003a80380075070000700ff001b21ba0022b80000757070008a6ee00155dc0001c2ec00059b838007b0b00019415c0002eec00075070000ea00e000f6560001c3fc00071707000e90ff000e17760036403400717700007bbb0001141c000364034003d8580007b0b0000e161a001c2ec0006486e8008a6e00019213a00182fc0004530700070bb00011201a002cdc1c004480680060eee001660ee002898180030707000ea0e000144cc0000c01dc00307700008a00e00154c1c0020c01c006c86e8008300700106e00002283800051003000833070010200a00364374005103000082006001d5dc0002081800051300000b3077001d5c1c002098000059b83800500dd,0xd000001c00000001c0000003800000e00000001c00000034000020000000004000000800000001000007000008a0000000001a0000038000000070000b000000001c0000000380000007800000f00000001c0022800000000700000000d0000001c000000380044800000000e00000000e000000380000006800000d00000000e000003400000078000000040000001c0000003c00000068000000e000001c00000003800000038000000e0000001c0000003800000700000000d000001c00000003800000700000000e000001c0000000cc0000007000000e0000001c00000003800000700000000f0000001a0000380000000070000000e000001c0000002c00000003800000b00000001c000002c000000700000000e00000160000003c000000070000000f00000016000000340000070000000b0000001c0000000340000058000000b00000001a000002c00000006800000e00000001a000003c00000007000000b00000001a0000001c00008008000000e0000000e0000180000000070008a00000000c000000001c0000070000020020000001c000040040000006800000070000220000008080004100000000007000020020000034000410000000200200001c000000808000410000000007000001c000000880000003800000000d,0xd000004440000800180008038800220200004400400044004000030000000006000000c0000000140000770000220200002200200021a00000430400011b000000444000008808000078000000f00000001c0000880080045000000000d000114000000808080008800800202200010600000000080004c80080099010000000e0000003740008d0800000007000001c0000003c0000006800000e0000154040002a8008000038200000e00000001c00000038000110100008900000001c000000380000007000002020200001c0000000c0c00110010002202000040440002280000045000000000f0000001a0000220000000700000000e0000111000008088000003838002b0200000014000002c000055010000aa0020000040000003c000000700000000f00000016000044004000070000000b00000040400020001000058000002b0200000160000002c000000808800022200000012000002c00000110100000b00000020020020c0000004004000000e0001060000020800000007000008a0e000104000000001c000007000000800800010c100000800800000680000100100004400000202000041003000013010010200000224000004103000082000001140000020800000413000008300000114000002080000041800000000d0,0x8900000011d00000808080010011000400c0000800180010003000011000000200200004040000040040045000000480800013200200088880001110100022200000111000002202000080808001011000040444001200200011110000110110004440400103820002400400040e80000220020008808800240040004808000000e8800224000001111000010701001540440008008800088088008a000000901000012002000080808008a0000004404400080888005501000011001000444400008880800450000004080800114000000808880055001000aa0200008110000088008001101000020022001120000002a80000111010000222200011d0000102e00004180000048080000901100000ccc00024040000480080005644000080880001110100021033000016000026400400111100000b000000101000022400000110100003303000060602000808800000868800086800000212200080880000430400020220000100100020dc00004480000000e00001060e000208018001010100022020001040c00004004400101100008a000000444040020c00000448000000200200106000002280000011001000022020000000000224034001101000000000001141c0000000000011100000830070011401c00000000004180380010011,0x110110011000000000000000000000048080000900100012002000000000000000000000000000000000011110000ea0000019201000228000004500000000000000115000002282000181818003033000081d10003a80000024440000990110009101000000000006c800000000000012200a00228000002c80480059090000202220004404400244400002020200090110000c00cc0024044000488080019018000320030001010100048808001540440010222000240400009100500154440002a8808001111000040e0c00091100000000000065004000ca08000081d80002880180051030000400cc00090110002280000024404000086880004444000000000000888080000000000941540002c88000350500006a00a000664600010330000410000004808800040444001200200041000000222200000000000044004001981800000000000810180010220000240440008a2200009011000080cc000451010003033000000000000444040000000000202220002202200088808002040400048080000444400008008800204400000000000114000000000000024044000000000000000000000000000000000083000000000000004404400000000000000000044440000000000000000000110110004440400000000000888080040088,0x4808800000000000000000000000000000000000000000000000000000000000000000000000000000000244400000000000000000002a888000551010000000000114440002288080020404000408800000000000000000007507000059099001d401c00000000000000000000000000000000028809800000000000000000040444001202200045800000000000019019800140264002806e800c8c0c000000000000000000000000006aa0a0019411000103b30000000000000000001951000032a020002444000000000000d5540000000000000000000000000000000000000000000000000050099001901980000000000307070008a2220011400000000000001110100000000001140440000000000000000000000000000000001c2ec00061404000a902200060666000000000061440000333300000000000120020000000000000000000c1410000000000044800000000000011200000182ec00000000000000000000000000088808000000000040888000440440000000000000000000000000000000000000000000000000000000000000000000000002c84c800000000000000000000000000000000000000000000000012022000000000000000000091100000000000000000000220220009101000000000001110100000000,0x600000008000000100000001800000040000000800000010000000180000003000000060000000c00000030000000500000008000000140000002800000040000000a0000001400000028000000500000008000000140000003000000050000000c0000000c0000002800000030000000a0000001800000020000000400000008000000180000003800000030000000800000014000000300000006000000060000000c0000001800000070000000a000000100000002000000050000000a000000140000003000000030000000e0000000c00000020000000400000006000000140000002800000040000000c000000140000003000000060000000c0000000c0000003000000030000000a000000100000002000000040000000a000000100000003000000070000000a000000100000003000000050000000800000010000000200000004000000080000000c0000003000000050000000c00000014000000280000004000000080000001c0000002000000040000000e000000140000001800000050000000a0000000c0000001800000040000000c000000100000003000000040000000800000010000000200000006000000060000001c0000002000000030000000e0000000c0000002000000070000000e0000000c000000380000003)
def vgKey187 : Nat → List W → Nat := vk (vv) vgn
def vgTree187 : vak := vj 31 125 7 vgn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK187 : vaa vgNa 557739 vgTree187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU187 : V vgNa 557739 [15,240,3840,569344,69905,139810,297096] 10 := ve (Q:=557739) (M:=vgNa) (A:=[15,240,3840,569344,69905,139810,297096]) (K:=10) (target:=557739) (ngoal:=490836) (m60:=0xffffffffffffffffffffffff) (guard:=vhp) (binit:=658526345513281697) (lanes:=[(1044735,9),(751479,8),(1048560,8),(749687,7),(751367,7),(905437,7),(978446,7),(978656,7),(479231,7),(681574,6)]) (vn vgKey187 vgTreeOK187) (by decide +kernel) (bc (vb 0x22b26c2b12d130934a39038c38d44e48f4cb56f596497 vh7 rfl) (bc (vb 0x1e0580920c50dc1561901cb21d2571d12ca31a35418819b0954af0ac1712c63131ab0c720d0cc084 vgU172 rfl) (bc (vb 0x310510960eb1011421831c42052462872c830934a39038c34d44e48f4cb4ef5ac4974924d3 vgU174 rfl) (bc (vb 0x80470890d510214110316d10d2612ac2d134438c3d738b44a4af4c63535603d63cf44e854ab13d286b3e2 vjt rfl) (bc (vb 0x80470890d512016106c02d0822412832d130534438c3d738b44a4af4c635354d3d63cf4ce854ab13d23eb vjt rfl) (bc (vb 0x1905709f0c111d1481a314520d24e2902d121a2543a22822dc46c48426054f28648b2132eb2070af25627120a089 vh6 rfl) (bc (vb 0x208408508714808a14b20d09915c2dd2143533a23d742b45f36321620f3c608e2d146c2310af089 vju rfl) (bc (vb 0x808a0cb10714110414520d09915c2dd2143533a23d742b45f36321620f3c608e2d146c2310af089 vju rfl) (bc (vb 0x31335439039740d44e40f45646f431a91ad2aeb vfx rfl) (bc (vb 0x310410820ce1141431841cb20d2451c62d121338a3d72eb44946f38854fad2 vgU185 rfl) vc)))))))))) (by decide +kernel)
lemma vjv : V 920346624 549462016 [221184,14155776,vdz,68173824,vfo] 6 := va (Q:=549462016) (M:=920346624) (A:=[221184,14155776,vdz,68173824,vfo]) (K:=6) (target:=549462016) (ngoal:=370884608) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjw : V 855850176 553657472 [3264,vb1,16781376,33562752,537004032] 6 := va (Q:=553657472) (M:=855850176) (A:=[3264,vb1,16781376,33562752,537004032]) (K:=6) (target:=553657472) (ngoal:=302192704) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU201 : V 852172800 549462016 [204800,13107200,vdz,vfo] 5 := va (Q:=549462016) (M:=852172800) (A:=[204800,13107200,vdz,vfo]) (K:=5) (target:=549462016) (ngoal:=302710784) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgo : vg := (0x10000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x92400000000008a20000003003000002202200000c30c0000094094000000030c300008a288000000228a200008e30000000022022000090090000000008a20000965000000088088000008a200000000030030000145000000092400000000c3000000,0x82000000000000820000002002000000200200000000c0000000094000000000c00000000880000000088000000230000000020020000000090000000008200000025000000000088000000220000000001001000000500000000240000000003000000,0x9000000000000880000000300000000220000000003000000004004000000010410000022000000002082000000410000000022000000080080000000008800000041000000080080000008200000000003000000004100000008200000000041000000,0x41040000080080000000030000000820800000002200000008200000000000000000000000000000000000000820000000000000000000000000000000000000000000000000000000000000000000,0,0,0x30000000003000000000300000000030000000004000000000400000000040000000004000000000400000000040000000003000000000300000000030000000004000000000300000000030000000003000000000300000000030000000003)
def vgKey203 : Nat → List W → Nat := vk (vck) vgo
def vgTree203 : vak := vj 40 20 5 vgo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK203 : vaa 42540625920 7004495872 vgTree203 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfy : V 42540625920 7004495872 [10223616,654311424,vig,1090785280,2181570560,34905128960] 9 := ve (Q:=7004495872) (M:=42540625920) (A:=[10223616,654311424,vig,1090785280,2181570560,34905128960]) (K:=9) (target:=7004495872) (ngoal:=35536130048) (m60:=vdo) (guard:=vif) (binit:=2442268387490) (lanes:=[(596520960,7),(40358903808,7),(7635496960,7),(41449840640,7),(41886314496,7),(42530402304,7),(7633661952,6)]) (vn vgKey203 vgTreeOK203) (by decide +kernel) (bc (vb 0x1e0580d23143560d30da31c059 vi4 rfl) (bc (vb 0x1e0580e449a4d556149b6df vi4 rfl) (bc (vb 0x31135739d45f48f4d54db3595e0654761 vjv rfl) (bc (vb 0x1941e02a12e431534b39145d5d964c692 vjw rfl) (bc (vb 0x31b35e39d41f45a48f4d25115a15ce4e45e0 vjv rfl) (bc (vb 0x19f1e02a12e439169d vjw rfl) (bc (vb 0x31a35e39d41b44d4df5a15e060e vgU201 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjx : V 28998107163 2153775123 [27,7077888,vff,8592031752,vhm] 8 := vb 0xb0570dd19425f0024875595606e20e3 vjn rfl
set_option maxRecDepth 10000 in
lemma vgU209 : V 63366234171 2162163731 [59,15466496,vff,8592031752,vhm,34368127008] 9 := va (Q:=2162163731) (M:=63366234171) (A:=[59,15466496,vff,8592031752,vhm,34368127008]) (K:=9) (target:=2162163731) (ngoal:=61204070440) (m60:=vho) (guard:=32) (binit:=32) (lanes:=[(28998107163,9)]) (by decide +kernel) (bc (vq rfl vjx) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU210 : V 426088025 23069713 [25,1600,102400,419430400,17043521,272696336] 9 := va (Q:=23069713) (M:=426088025) (A:=[25,1600,102400,419430400,17043521,272696336]) (K:=9) (target:=23069713) (ngoal:=403018312) (m60:=vf9) (guard:=32) (binit:=32) (lanes:=[(425985625,9)]) (by decide +kernel) (bc (vq rfl vjn) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi5 : V 596379875 562036867 [35,2240,vf4,vdm,34078850] 8 := va (Q:=562036867) (M:=596379875) (A:=[35,2240,vf4,vdm,34078850]) (K:=8) (target:=562036867) (ngoal:=34343008) (m60:=vgNd) (guard:=32) (binit:=32) (lanes:=[(9177315,8)]) (by decide +kernel) (bc (vq rfl vbo) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjy : V vid 2709520387 [35,9175040,vf4,vgNe,vc0] 8 := vb 0x1905e15a19f1e02e44874cc5c8 vi5 rfl
set_option maxRecDepth 10000 in
lemma vgU214 : V vek vel [51,vc8,vb1,vgNe,vco,vc0] 9 := va (Q:=vel) (M:=vek) (A:=[51,vc8,vb1,vgNe,vco,vc0]) (K:=9) (target:=vel) (ngoal:=52916125728) (m60:=vfm) (guard:=32) (binit:=32) (lanes:=[(vid,9)]) (by decide +kernel) (bc (vq rfl vjy) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU216 : V 63265308730 2699034642 [58,15204352,veq,vd1,vco,vc0] 9 := va (Q:=2699034642) (M:=63265308730) (A:=[58,15204352,veq,vd1,vco,vc0]) (K:=9) (target:=2699034642) (ngoal:=60566274088) (m60:=vdn) (guard:=32) (binit:=32) (lanes:=[(54539059250,9)]) (by decide +kernel) (bc (vb 0x1705e11915a19d1e02e44a34c65c24cc5c8 vi5 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU217 : V 46903590955 2711617539 [43,11272192,721420288,vgNe,vd1,vc0] 9 := va (Q:=2711617539) (M:=46903590955) (A:=[43,11272192,721420288,vgNe,vd1,vc0]) (K:=9) (target:=2711617539) (ngoal:=44191973416) (m60:=vdn) (guard:=32) (binit:=32) (lanes:=[(vid,9)]) (by decide +kernel) (bc (vq rfl vjy) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU218 : V 9320675 8396931 [35,2240,143360,266305,532610] 8 := va (Q:=8396931) (M:=9320675) (A:=[35,2240,143360,266305,532610]) (K:=8) (target:=8396931) (ngoal:=923744) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(9177315,8)]) (by decide +kernel) (bc (vq rfl vbo) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU220 : V 187478731 18882691 [11,704,45056,184549376,17043521,34087042] 9 := va (Q:=18882691) (M:=187478731) (A:=[11,704,45056,184549376,17043521,34087042]) (K:=9) (target:=18882691) (ngoal:=168596040) (m60:=vf9) (guard:=32) (binit:=32) (lanes:=[(2929355,9)]) (by decide +kernel) (bc (vb 13616325403992 vgU218 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi6 : V 64356089915 2715811859 [59,15466496,vd2,vgNe,vd1,vco,vc0] 11 := va (Q:=2715811859) (M:=64356089915) (A:=[59,15466496,vd2,vgNe,vd1,vco,vc0]) (K:=11) (target:=2715811859) (ngoal:=61640278056) (m60:=0x7ffffffffffffffffffffffff) (guard:=vif) (binit:=2303738648674) (lanes:=[(28998107163,9),(63366234171,10),(64340623419,10),(vek,10),(63265308730,10),(46903590955,10),(64356089856,10)]) (by decide +kernel) (bc (vq rfl vjx) (bc (vq rfl vgU209) (bc (vb 0x50570d100b15d18626301e3243e20df49a5606016cd vgU210 rfl) (bc (vq rfl vgU214) (bc (vq rfl vgU216) (bc (vq rfl vgU217) (bc (vb 0x1e0580e419f1e026231d3573e349a5486c7 vgU220 rfl) vc))))))) (by decide +kernel)
lemma vgU224 : V 318846163 16786579 [19,1216,77824,vc9,ven] 7 := va (Q:=16786579) (M:=318846163) (A:=[19,1216,77824,vc9,ven]) (K:=7) (target:=16786579) (ngoal:=302059584) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU225 : V 855846963 553656339 [51,208896,ver,ves,537002016] 7 := va (Q:=553656339) (M:=855846963) (A:=[51,208896,ver,ves,537002016]) (K:=7) (target:=553656339) (ngoal:=302190624) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU230 : V 886263040 549455104 [212992,13631488,872415232,68174080,272696320] 8 := va (Q:=549455104) (M:=886263040) (A:=[212992,13631488,872415232,68174080,272696320]) (K:=8) (target:=549455104) (ngoal:=336807936) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(886050048,8)]) (by decide +kernel) (bc (vq rfl vk3) vc) (by decide +kernel)
def vgp : vg := (0x8000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x1809a6022032032060060060c00030d101901921000c71440640008c002381101041123000023440640000c00c30018098002202288046001180880022881801800220220220600018088088001100044022000022,0x26000000032000000060000000c000001900000c400002000000002300000001100000023000640000000030000098000000088000001180000000880001800000000220000018000088000000044000000022,0x98000003200000006000000003000008008010000710006400004000180000040001000001400400000000c00008008000002200002000080000022000800800000220000200008080080001000040020000020,0x8008200200200202002002040001040019000200008204004000080002080001000020000020440440000400410018018002002080040001000800020800000000200200200000000000000000000000000000000,0x8088002002002000000000000000010010010000000000000000000000001001041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x2800000060000000800000010000000300000004000000080000001800000028000000400000008000000100000002000000040000000800000010000000180000004000000060000000c000000180000003)
def vgKey232 : Nat → List W → Nat := vk (vv) vgp
def vgTree232 : vak := vj 31 22 5 vgp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK232 : vaa 855850227 553657491 vgTree232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU232 : V 855850227 553657491 [51,3264,208896,vc9,ven,vfn] 10 := ve (Q:=553657491) (M:=855850227) (A:=[51,3264,208896,vc9,ven,vfn]) (K:=10) (target:=553657491) (ngoal:=302192736) (m60:=vfm) (guard:=vif) (binit:=2305920215202) (lanes:=[(318846163,8),(855846963,8),(822086769,8),(318846144,7),(839065650,7),(839068800,7),(822287473,9)]) (vn vgKey232 vgTreeOK232) (by decide +kernel) (bc (vq rfl vgU224) (bc (vq rfl vgU225) (bc (vb 0x1711815419d1d929e2da1cb2c7 vee rfl) (bc (vb 0xe04815a1942a031341f5d9724 vgU3 rfl) (bc (vb 0xe12015441f45315a5de724 vgU3 rfl) (bc (vb 0xe04815a2a02d441f4535de724 vgU3 rfl) (bc (vb 0x1711815519d21929e2db31138d39220b2c7 vgU230 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU233 : V 990101243 553657491 [59,3776,241664,vc9,ven,134251016,vfn] 11 := va (Q:=553657491) (M:=990101243) (A:=[59,3776,241664,vc9,ven,134251016,vfn]) (K:=11) (target:=553657491) (ngoal:=436443752) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(855850227,11)]) (by decide +kernel) (bc (vq rfl vgU232) vc) (by decide +kernel)
def vhd : vak := (.branch 496 (.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (603982080,3,[2304,536872960])) (.leaf (2359305,3,[9,262145]))) (.branch 93 (.leaf (603979812,3,[536870944,603979776])) (.leaf (2359305,3,[9,2097160])))) (.branch 186 (.branch 155 (.leaf (603979812,3,[36,536870944])) (.leaf (603982080,3,[536872960,603979776]))) (.branch 217 (.leaf (8650785,3,[33,262145])) (.leaf (738200320,4,[134218240,536872960,738197504]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (738197548,4,[134217736,536870944,738197504])) (.leaf (8650785,3,[33,8388640]))) (.branch 341 (.leaf (153354240,3,[17039360,150994944])) (.leaf (83886400,3,[320,16777280])))) (.branch 434 (.branch 403 (.leaf (83886400,3,[16777280,83886080])) (.leaf (153354249,4,[9,vb8,150994944]))) (.branch 465 (.leaf (2359881,4,[9,576,262209])) (.leaf (218104640,4,[16777280,134218240,218103808])))))) (.branch 744 (.branch 620 (.branch 558 (.branch 527 (.leaf (620759360,4,[16777280,536872960,620756992])) (.leaf (620759360,4,[2368,16777280,536872960]))) (.branch 589 (.leaf (612370688,4,[8388608,545261568,603979776])) (.leaf (748686080,5,[10485760,136315392,545261568,738197504])))) (.branch 682 (.branch 651 (.leaf (8652897,4,[33,2112,262209])) (.leaf (754977600,5,[16777280,134218240,536872960,754974720]))) (.branch 713 (.leaf (612368420,4,[8388608,vf7,603979776])) (.leaf (153354816,4,[576,17039424,150994944]))))) (.branch 868 (.branch 806 (.branch 775 (.leaf (748683308,5,[10485760,vdb,vf7,738197504])) (.leaf (153354240,3,[136314880,150994944]))) (.branch 837 (.leaf (612368420,4,[8388644,vf7,603979812])) (.leaf (2359309,4,[4,13,262145])))) (.branch 930 (.branch 899 (.leaf (603982116,4,[36,2304,536872992])) (.leaf (10747945,4,[41,2097160,8388640]))) (.branch 961 (.leaf (153354825,5,[9,576,vdm,150994944])) (.leaf (153354249,4,[9,vdb,150994944])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK244 : vaa 766774125 564134149 vhd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU244 : V 766774125 564134149 [45,2880,754974720,vdm,136315400,545261600] 10 := ve (Q:=564134149) (M:=766774125) (A:=[45,2880,754974720,vdm,136315400,545261600]) (K:=10) (target:=564134149) (ngoal:=202639976) (m60:=vdn) (guard:=vjk) (binit:=10007998081149025) (lanes:=[(221512525,9),(766774080,9),(11799405,8),(630458725,8),(749734700,8),(766771245,8),(3408717,7),(9701733,7),(749731884,7)]) (vn (vf3 vhd) vgTreeOK244) (by decide +kernel) (bc (vb 0x808b0c70d421725331c35641b25a51d359 vjm rfl) (bc (vb 0x18d1de2192532982c734940a4dc51d55765b vjm rfl) (bc (vb 0x1909e0da15b1932182542d519f2e4560221 vkp rfl) (bc (vb 0x1904305e15a1932182d419f52422015b vgU0 rfl) (bc (vb 0xa00d415a2212552db49c26455855e6162df vkp rfl) (bc (vb 0x20160a00d415a48652401801e60149c69f vgU0 rfl) (bc (vb 0x1909e0da19321825419f524560 vgU7 rfl) (bc (vb 0x1909e15a1932182d419f524220 vgU7 rfl) (bc (vb 0xa00d415a49c52455855e61669f vgU7 rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU245 : V 766958445 564134149 [45,2880,184320,754974720,17043521,136348168,545392672] 11 := va (Q:=564134149) (M:=766958445) (A:=[45,2880,184320,754974720,17043521,136348168,545392672]) (K:=11) (target:=564134149) (ngoal:=202824296) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(766774125,11)]) (by decide +kernel) (bc (vq rfl vgU244) vc) (by decide +kernel)
lemma vgU246 : V 41886314535 6450847751 [39,10223616,vig,1074008065,2148016130,vih] 8 := va (Q:=6450847751) (M:=41886314535) (A:=[39,10223616,vig,1074008065,2148016130,vih]) (K:=8) (target:=6450847751) (ngoal:=35435466784) (m60:=vdn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU248 : V 67612434494 6979330070 [62,1040187392,66571993088,2181046274,8724185096,17448370192,34896740384] 9 := va (Q:=6979330070) (M:=67612434494) (A:=[62,1040187392,66571993088,2181046274,8724185096,17448370192,34896740384]) (K:=9) (target:=6979330070) (ngoal:=60633104424) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(58888249398,9)]) (by decide +kernel) (bc (vb 0x531149d4da51b5de7a3 vgU246 rfl) vc) (by decide +kernel)
lemma vgU251 : V 855846963 553656339 [51,vb1,ver,ves,537002016] 6 := va (Q:=553656339) (M:=855846963) (A:=[51,vb1,ver,ves,537002016]) (K:=6) (target:=553656339) (ngoal:=302190624) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU253 : V 357827925 20972821 [21,1344,352321536,vdm,vdy] 6 := va (Q:=20972821) (M:=357827925) (A:=[21,1344,352321536,vdm,vdy]) (K:=6) (target:=20972821) (ngoal:=336855104) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgq : vg := (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x92402000000220220220025021025096500000000240200240023000023092400000001450000000024000024002500002500c300000308e30000000003003003002200002209650000000024000024000300300000c300000008a2000000014500000009240000000022022000,0x820020000000000002200010010010041000000000000002400010000010820000000004100000000000000240001000001000000000300230000000000000003002000002000250000000020000020000100100000030000000022000000000500000000240000000020020000,0x900000000000200200200200200200820000000002002002000200000200900000000014000000000200000200020000020000300000000410000000001001001002200000000410000000024000000000300000000410000000820000000004100000008200000000022000000,0x924000000002002002000250000000940000000002400002400230000000000000000000000000000000000000025000000004100000108200000000003000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000,0x2200002200250000250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x4000000000500000000050000000004000000000400000000040000000003000000000300000000030000000004000000000400000000040000000004000000000300000000040000000003000000000300000000030000000003000000000300000000030000000003)
def vgKey255 : Nat → List W → Nat := vk (vck) vgq
def vgTree255 : vak := vj 40 22 5 vgq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK255 : vaa 42530402343 6996107271 vgTree255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjz : V 42530402343 6996107271 [39,654311424,vig,1090523137,2181046274,34896740384] 9 := ve (Q:=6996107271) (M:=42530402343) (A:=[39,654311424,vig,1090523137,2181046274,34896740384]) (K:=9) (target:=6996107271) (ngoal:=35534295072) (m60:=vfm) (guard:=133152) (binit:=141473) (lanes:=[(40349356069,8),(654471207,7),(7633661959,7)]) (vn vgKey255 vgTreeOK255) (by decide +kernel) (bc (vb 0x180971531a42a12df31239161e69d vip rfl) (bc (vb 2235111069 vgU251 rfl) (bc (vb 0x4519f2212a031335739565d vgU253 rfl) vc))) (by decide +kernel)
lemma vi7 : V 40359055397 4857004037 [37,9699328,620756992,vii,1090785281,34905128992] 8 := va (Q:=4857004037) (M:=40359055397) (A:=[37,9699328,620756992,vii,1090785281,34905128992]) (K:=8) (target:=4857004037) (ngoal:=35502051360) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU260 : V 460062747 23068691 [27,7077888,452984832,vb8,vgNf,vcg] 7 := va (Q:=23068691) (M:=460062747) (A:=[27,7077888,452984832,vb8,vgNf,vcg]) (K:=7) (target:=23068691) (ngoal:=436994056) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU263 : V 41449840640 6987718656 [155648,9961472,637534208,40802189312,2181570560,4363141120] 7 := va (Q:=6987718656) (M:=41449840640) (A:=[155648,9961472,637534208,40802189312,2181570560,4363141120]) (K:=7) (target:=6987718656) (ngoal:=34462121984) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgr : vg := (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x3003080000500500000002c02802c00240200240000b2802c0000920024000030800c0300f000000d24d0000007007000000b00b0000009009000000300300000002cb0002c002c00002c00240000240d00d00000002cb2802c0000b0002c000030000c000090002405005000000024b0002c0000b0002c0000900024000030000c0b00b00000030030000009009000000b2cb000000b24b00000,0x2002080000400400000000000002c0000000024000000002c0000000024000000000c00004000000000d000000000700000020020000008008000000200200000000000002c000000002c00000000240000d00000000000002c000000002c000000000c00000000240000500000000000002c0000200008000080002000002000080000b00000000030000000009000000000b000000000b00000,0x3000000000500000000000800800800200200200000208008000082002000002080080000800000042440000002002000000800800000090000000003000000000000b000000008000008002000002004004000000000b0002c00002000080000200008000080002004004000000000b00000000080002000009000000000300000020020000002002000000800800000002c0000000224200000,0x30030000000000000000020020020002400002400008200200000900024000030000c0000f00000082080000004004000000b000000000000000000000000000000082000080020000020000000000008008000000008208008000080002000000000000000000000000000000000208000200000b000000000000000000000000008008000000000000000000000000002082000000820800000,0x2c00002c00000000000000b0002c0000000000000000000002002000000d000000000000000000000000000000000000000000000000002080002000000000000000000000000000000000208200200000000000000000000000000000000000000000002420000800000000000000000000000000000000000000000000000000000000000008208000000b00000000,0x2c000000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000000,0x4000000000300000000050000000004000000000500000000040000000004000000000500000000060000000004000000000400000000030000000003000000000600000000040000000003000000000400000000070000000004000000000300000000030000000003000000000600000000040000000003000000000300000000040000000003000000000300000000060000000006)
def vgKey266 : Nat → List W → Nat := vk (vck) vgr
def vgTree266 : vak := vj 40 31 5 vgr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK266 : vaa 65447116860 4846518292 vgTree266 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU266 : V 65447116860 4846518292 [60,15728640,1006632960,64424509440,8726282248,17452564496,34905128992] 10 := ve (Q:=4846518292) (M:=65447116860) (A:=[60,15728640,1006632960,64424509440,8726282248,17452564496,34905128992]) (K:=10) (target:=4846518292) (ngoal:=60600598568) (m60:=0x7ffffffffffffffffffffff) (guard:=545392672) (binit:=579479713) (lanes:=[(56720834612,9),(1022361660,8),(30072225820,8),(47994372140,8),(55848419380,8)]) (vn vgKey266 vgTreeOK266) (by decide +kernel) (bc (vb 0x531149d51b5995de7a3 vi7 rfl) (bc (vb 0x180430560d41171530d561e65b65c vgU260 rfl) (bc (vb 0x970d31181a22a12e331039139251d55909e vip rfl) (bc (vb 0x980d515435639c4620e43610a064469274e vgU263 rfl) (bc (vb 0x971181531a42a12e330f31131251d09e119 vip rfl) vc))))) (by decide +kernel)
def vgs : vg := (0x8000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x71d8cf8041001b0210108c0558bd7800e97e78014274400080888041010400448423010908120012108c040021580d48c09000008460200102400242008020900f800206100002401e01008078008138200000704008200360004002c020000d00e3109b0356312402a6271800494a78142295e0182a836010c867c071884d8042211e0350300002a6211800090c781a918120183633e0384406c050c0c30081a00f0143401e02a02000040d0c78009284f008050bc06a46048000038200a9884601c0201202800024060880d8189181201c3603e0384406c04090c780a8080000a2082200441004028020800050454020808a806a4604800682220041201f0002401e01008078086820800040444001a080004101040000842b010008560012108c00002118020800d8040001a0002001604242048080040900090802,0x20100480400009000000880108842000010c48000210000000088040000400008003010000100000008804000040000800900000044020000200024000002010048002001000004012010080200081000000001040080001200000024020000400010012000200240004001800010a2000000160002082401008024020000480402008020020000004001800010048001001200014208010000240008041000020090002000c022000000001004800100060000002c0004004800003000001000600802000020000040008009000100120002002c00040048000100480a0000000800020000400040200008000000100000082800040048000820200400010000040080100004000082080000040400020800000010400000008000000160002000c000000180200008004000100002000200040048000000900010002,0x21804d8001000100100000000010580008203000004040008008004100000040002200090000001200000000011005008000000084002001000002020000200008000004100000400801000040000108200000404008000200004000402000080041001b014220240286001800080030040201e00802020010800400008009004200100110000002860018000804080a110120002002c00040048000800300010006000140080020200000050820001200f0000408802804000000020200a0800001000002028000000200004808900000080202001004040000800300880000000200020004100000002080000004402000020028040000000022000020040002000200008010080000800000044001200000400004000000220100001000000088000001100008000800000120002000404000040080000800090000,0x800b0001000b020000000508004000010a200002144000000000000000004080230108080000101080040021000508809000000000000000000000000000100200000000000200020000801000002020000000000020002000000000000000004210100204202000020510000900781420010010200020004020402108080042001a0210100000020110000804581001010008040120100404004080400001000b0102000200000000000800300002044008000200400404000000000000804401402000000000000408000810808000001400802040004040108200000000000208200000000000000000001000000000088040040400048000000100010002000c00000058004800000000000000000000000000000080000000004400120000000000000008009000000000000000000240000000000000000000,0x4080408001001202101080000085100048040801426400000000000000000044800000000000000000000000000008008080000000000000000000000000008000800000000000000000000000000000000000000000000000000000000000000081008101120100022402000048000800021440102a824010c026c040804080000016000000000224000000080030089000001020102020400040000000008100010143000c000000000404000000900010080403c02240000000000000890000000000000000000006008080180101001020002028440480408040800000000000000000000000000000000010414000000000224000000000000001001600000000000000000000000000000000000000000000000000800b0000000000000000000000000000000000000000000000000000000000000000000000,0x71588a00000000000000000550b92000e17248000000000000000000000000000000000000000000000000000000044800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1101202121024002421180048423010008560000000000040058050880900000000000000000020210000000000108080001812020028040000000000000000000000000000000000040804080000000000000000420200000000000008084000000000000000000000000000000000143202c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3000000050000000a00000018000000300000005000000060000000c0000002800000040000000800000010000000300000003000000060000000c0000002800000030000000800000010000000200000003000000080000000c0000001800000060000000c000000180000003000000060000000c0000001800000030000000500000008000000180000002800000060000000e000000180000002000000060000000a0000000c0000003000000060000000c00000018000000180000006000000080000000c0000003000000060000000e00000018000000300000003000000080000000c000000180000005000000080000001c0000002000000050000000800000010000000200000003000000060000000c000000280000004000000080000000c0000002000000030000000600000010000000180000003)
def vgKey270 : Nat → List W → Nat := vk (vv) vgs
def vgTree270 : vak := vj 31 82 7 vgs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK270 : vaa vgNc 9775644 vgTree270 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU270 : V vgNc 9775644 [5251081,66582,10539008,17565760,1328640,21106704,41284,8978561] 12 := ve (Q:=9775644) (M:=vgNc) (A:=[5251081,66582,10539008,17565760,1328640,21106704,41284,8978561]) (K:=12) (target:=9775644) (ngoal:=23778787) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=vcf) (binit:=37086439586) (lanes:=[(33487849,10),(22425470,10),(1912815,10),(32225791,11),(15947451,10),(28270258,10)]) (vn vgKey270 vgTreeOK270) (by decide +kernel) (bc (vb 0x60550970c311600f1a31d221124e2942e131c24501a3dd2181d04a02a425b21e622 vgU248 rfl) (bc (vb 0x405b09900311e14f19f1d020d24e29a2e121c2411541dd4184a016250255558641626428540a2112891a3 vjz rfl) (bc (vb 0x605b0990c311600f19f1d220d24e29a2e121c2412543dd41e1d04a02645021155845a228528a2111a3 vjz rfl) (bc (vb 0x60550970c311600f1a31d221124e2942e131c24501a3dd2181d04a02a425b21e622 vgU266 rfl) (bc (vb 0x2405b0970e111914f1a31d221124e29a2c33132451543dd21e1cd1c25205552df2622811ca6d06c82c455c vfy rfl) (bc (vb 0x605b0970c311900f1a31d221124e29a2e13132450143dd21e1cd1e002450255525f28154a6d06c8562 vfy rfl) vc)))))) (by decide +kernel)
lemma vgU272 : V 29451093696 2170553472 [7077888,452984832,28991029248,1090781248,8726249984,17452499968] 8 := va (Q:=2170553472) (M:=29451093696) (A:=[7077888,452984832,28991029248,1090781248,8726249984,17452499968]) (K:=8) (target:=2170553472) (ngoal:=27280540224) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU273 : V 64340627136 2701132928 [vd2,63350767616,1090519104,8724152832,17448305664,34896611328] 7 := va (Q:=2701132928) (M:=64340627136) (A:=[vd2,63350767616,1090519104,8724152832,17448305664,34896611328]) (K:=7) (target:=2701132928) (ngoal:=61639494208) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU277 : V 30541873180 4301258772 [7340032,469762048,30064771072,vd1,vco] 7 := va (Q:=4301258772) (M:=30541873180) (A:=[7340032,469762048,30064771072,vd1,vco]) (K:=7) (target:=4301258772) (ngoal:=26240614408) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgt : vg := (0x10000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x110004400aaa00000008c08c000008e38000000cb2000c0004d30004400aaaa80000068068060002cb0000000c80c8000002c02c000006db000640068068000008e30000000c30000c000a80a80000048048000004d300044008a2000000088088000000c300000002802800000030000c00,0x1000040002a00000000008c00000023000000003200000000130000000000a800000000680000000b0000000000c8000000002c0000001b0000000000680000002300000000300000000000a800000000480000001300000000220000000000880000000300000000002800000020000800,0x1100000002080000000040040000004180000008200008000013000440002a0000000200200200004100000004004000000040040000004100004002002000000041000000082000080002002000000400400000004100004008200000000800800000004100000002002000000030000000,0x820000000080080000008208000000c30000c000041000040020820000004004004000208000000080080000002002000000208000200040040000008200000000c0000000008008000000000000000041000040000000000000000000000000000000000000000000000000000,0xc8000000004100004000820800000068000000000000000000000000000000000000004100004000000000000000000000000000000000000000000000000000004c000000000000000000000000000000000000000000000000000000000,0x6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x30000000004000000000400000000060000000005000000000600000000070000000006000000000400000000040000000004000000000600000000040000000004000000000400000000040000000003000000000500000000030000000003000000000300000000030000000003)
def vgKey282 : Nat → List W → Nat := vk (vck) vgt
def vgTree282 : vak := vj 40 23 5 vgt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK282 : vaa 64356093632 2715812992 vgTree282 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj0 : V 64356093632 2715812992 [15466496,vd2,63350767616,1090781248,8726249984,17452499968,34904999936] 11 := ve (Q:=2715812992) (M:=64356093632) (A:=[15466496,vd2,63350767616,1090781248,8726249984,17452499968,34904999936]) (K:=11) (target:=2715812992) (ngoal:=61640280640) (m60:=0xffffffffffffffffffffffff) (guard:=vjk) (binit:=9726524195223778) (lanes:=[(29451093696,9),(64340627136,8),(596379840,8),(715655808,8),(20724843712,8),(28360312448,8),(28998108864,8),(54774205632,8),(869010624,9)]) (vn vgKey282 vgTreeOK282) (by decide +kernel) (bc (vq rfl vgU272) (bc (vq rfl vgU273) (bc (vb 28849520046684078804 vbo rfl) (bc (vb 0x1605e15a19c1d82532d42c61c2 vbo rfl) (bc (vb 0xb0880c749c4db51a55755949d7a27e17a3 vla rfl) (bc (vb 0x880ca10b4d565b7e1 vgU277 rfl) (bc (vb 0x200e310815f1842462812e249c4dd55e599 vkr rfl) (bc (vb 0x200e310816418425f2812c649c4dd5995de vkr rfl) (bc (vb 0x1704b15d18c1d805e1864874d30191c1654 vi5 rfl) vc))))))))) (by decide +kernel)
lemma vi8 : V 988282938 551550994 [58,veq,vgNf,vdb,vcg] 7 := va (Q:=551550994) (M:=988282938) (A:=[58,veq,vgNf,vdb,vcg]) (K:=7) (target:=551550994) (ngoal:=436731944) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhe : vak := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (39258685440,3,[603979776,34896609280])) (.branch 80 (.leaf (38664142848,3,[9437184,34368126976])) (.leaf (5452595200,3,[83886080,1090519040])))) (.branch 200 (.branch 160 (.leaf (21480079360,3,[5242880,17184063488])) (.leaf (40349204480,4,[620756992,1090519040,34896609280]))) (.branch 240 (.leaf (55848206336,4,[13631488,17184063488,34368126976])) (.leaf (56706990080,4,[872415232,17448304640,34896609280]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (55848206384,6,[48,13631488,vhm,34368127008])) (.leaf (40349204513,6,[33,620756992,1090519041,34896609312]))) (.branch 400 (.leaf (39738146816,4,[9699328,1074003968,34368126976])) (.leaf (22900899840,4,[352321536,1090519040,17448304640])))) (.branch 520 (.branch 480 (.leaf (57797509120,5,[vf6,1090519040,17448304640,34896609280])) (.leaf (21480079376,4,[16,5242880,vhm]))) (.branch 560 (.leaf (5452595201,4,[1,83886080,1090519041])) (.leaf (22554083328,4,[5505024,1074003968,17184063488])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (56922210304,5,[ved,1074003968,17184063488,34368126976])) (.branch 680 (.leaf (39268122624,4,[9437184,603979776,34904997888])) (.leaf (805306416,3,[268435472,805306368])))) (.branch 800 (.branch 760 (.leaf (56706990128,6,[872415232,872415280,vf8,34896609312])) (.leaf (39738146849,6,[9699328,9699361,vff,34368127008]))) (.branch 840 (.leaf (52344913968,4,[805306368,vf8,51539607552])) (.leaf (8650785,3,[262145,8650752]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (35442130977,4,[8650752,vff,35433480192])) (.leaf (8650785,3,[8388640,8650752]))) (.branch 1000 (.leaf (39738146849,5,[9699328,vff,34368127008,vii])) (.leaf (56706990128,5,[872415232,vf8,34896609312,55834574848])))) (.branch 1120 (.branch 1080 (.leaf (38664142848,3,[34368126976,38654705664])) (.leaf (39258685440,3,[34896609280,38654705664]))) (.branch 1160 (.leaf (805306416,3,[536870944,805306368])) (.leaf (39738146849,6,[9699328,vff,35442130977,vii])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK292 : vaa 57811402805 4861198357 vhe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj1 : V 57811402805 4861198357 [ved,vf6,56908316672,vgNe,vco,vc0] 10 := ve (Q:=4861198357) (M:=57811402805) (A:=[ved,vf6,56908316672,vgNe,vco,vc0]) (K:=10) (target:=4861198357) (ngoal:=52950204448) (m60:=vfm) (guard:=142971416741920) (binit:=147578876995745) (lanes:=[(22906404885,9),(40358903845,8),(56720621620,8),(56922210357,8),(57797509173,8),(40349204517,7),(55848206388,7),(903086133,9)]) (vn (marker5 vhe) vgTreeOK292) (by decide +kernel) (bc (vb 0x200300549a4d54dd5995a049b4a34df5a1 vjp rfl) (bc (vb 0x1e0430580e449a4d556149b6df vjo rfl) (bc (vb 0x30450180e405e4954db56159965d6e3 vjo rfl) (bc (vb 0x160430580d31171541556646df723761 vi8 rfl) (bc (vb 0x170610980df11615415b1196646e3704742 vi8 rfl) (bc (vb 0x1706109811915415b66471f742 vhr rfl) (bc (vb 0x43058117154155664723761 vhr rfl) (bc (vq rfl vjq) vc)))))))) (by decide +kernel)
lemma vj2 : V 56922427445 4307550229 [53,ved,56908316672,1074008065,17184129040,vih] 8 := va (Q:=4307550229) (M:=56922427445) (A:=[53,ved,56908316672,1074008065,17184129040,vih]) (K:=8) (target:=4307550229) (ngoal:=52614877216) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj3 : V 65535 668 [15,240,3840,4369,9284,18568] 8 := va (Q:=668) (M:=65535) (A:=[15,240,3840,4369,9284,18568]) (K:=8) (target:=668) (ngoal:=64867) (m60:=vg6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU300 : V 22906490901 4315938837 [21,5505024,352321536,22548578304,1090785281,17452564496] 7 := va (Q:=4315938837) (M:=22906490901) (A:=[21,5505024,352321536,22548578304,1090785281,17452564496]) (K:=7) (target:=4315938837) (ngoal:=18590552064) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj4 : V vgNa 10695 [15,240,3840,61440,69905,148548,297096] 10 := va (Q:=10695) (M:=vgNa) (A:=[15,240,3840,61440,69905,148548,297096]) (K:=10) (target:=10695) (ngoal:=1037880) (m60:=0xffffffffffffffffffffffff) (guard:=vcf) (binit:=37069658209) (lanes:=[(900027,9),(978670,9),(1044735,9),(1048335,9),(1048560,9),(751479,8)]) (by decide +kernel) (bc (vb 0x430450c60530d51971d821925b29d2de31f3613a33e440d46f0524cf42b4f1070 vi7 rfl) (bc (vb 0x50430410c605d0db1991de2172552932d832336139f3e442b44d2924cf2442072c804b4ef0714f04c2 vi7 rfl) (bc (vb 0x430450c60530d51971d821925b29d2de31f3613a33e440d4510524cf06b4f106f070 vj2 rfl) (bc (vb 0x50430410c605d0db1991de2172552932d832336139f3e444d2924cf2442072c804b4ef0714f04c2 vj2 rfl) (bc (vb 0x130570990db1011421831c42052462872c830934a38b3cc40d44e40f4d051845d51e41f4e146352442b4ef4705314d24d5 vj3 rfl) (bc (vb 0x430450c60530d51971d821925b29d2de31f3613a33e440d4510704cf46b4f146f vgU300 rfl) vc)))))) (by decide +kernel)
lemma vgU308 : V 63250104378 2684354578 [58,veq,2181038082,8724152328,vf8] 7 := va (Q:=2684354578) (M:=63250104378) (A:=[58,veq,2181038082,8724152328,vf8]) (K:=7) (target:=2684354578) (ngoal:=60565749800) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU309 : V 63265308672 2699034624 [15204352,veq,vg5,8726249472,17452498944] 7 := va (Q:=2699034624) (M:=63265308672) (A:=[15204352,veq,vg5,8726249472,17452498944]) (K:=7) (target:=2699034624) (ngoal:=60566274048) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj5 : V 63265308730 2699034642 [58,15204352,veq,vec,vd1,vco] 9 := va (Q:=2699034642) (M:=63265308730) (A:=[58,15204352,veq,vec,vd1,vco]) (K:=9) (target:=2699034642) (ngoal:=60566274088) (m60:=vdn) (guard:=133152) (binit:=137313) (lanes:=[(63250104378,8),(63265308672,8),(54539059250,8)]) (by decide +kernel) (bc (vq rfl vgU308) (bc (vq rfl vgU309) (bc (vq rfl vgU4) vc))) (by decide +kernel)
lemma vgU317 : V 117469639 16785799 [7,448,28672,vc9,veo] 7 := va (Q:=16785799) (M:=117469639) (A:=[7,448,28672,vc9,veo]) (K:=7) (target:=16785799) (ngoal:=100683840) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU320 : V 58888031616 6979323264 [905969664,57982058496,2181038208,4362076416,17448305664] 7 := va (Q:=6979323264) (M:=58888031616) (A:=[905969664,57982058496,2181038208,4362076416,17448305664]) (K:=7) (target:=6979323264) (ngoal:=51908708352) (m60:=vgNd) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU324 : V 654473703 vem [39,2496,159744,vc9,veo,vfn] 10 := va (Q:=vem) (M:=654473703) (A:=[39,2496,159744,vc9,veo,vfn]) (K:=10) (target:=vem) (ngoal:=100816992) (m60:=vfm) (guard:=vcf) (binit:=38177220770) (lanes:=[(117469639,8),(587204835,8),(587345955,8),(637692326,8),(117469632,7),(637692288,7)]) (by decide +kernel) (bc (vq rfl vgU317) (bc (vb 0x1705815419d1de2992da vee rfl) (bc (vb 0x170581541ce2992d231d1de2da vee rfl) (bc (vb 0x480a015a04906128e2db3a345d14c164 vgU320 rfl) (bc (vb 0x19a1de2193143583932201a469f vgU7 rfl) (bc (vb 0x1de2192da3583934542e469f1e0 vgU7 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU325 : V 922975735 553657751 [55,3520,225280,vc9,veo,268502032,vfn] 11 := va (Q:=553657751) (M:=922975735) (A:=[55,3520,225280,vc9,veo,268502032,vfn]) (K:=11) (target:=553657751) (ngoal:=369317984) (m60:=0xfffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(654473703,11)]) (by decide +kernel) (bc (vq rfl vgU324) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU330 : V vhn 568329344 [3776,vd2,17039424,136315392,vfg,545261568] 10 := va (Q:=568329344) (M:=vhn) (A:=[3776,vd2,17039424,136315392,vfg,545261568]) (K:=10) (target:=568329344) (ngoal:=436996672) (m60:=vho) (guard:=8521760) (binit:=8788065) (lanes:=[(732695232,9),(869010624,9),(988286592,9),(460064448,9)]) (by decide +kernel) (bc (vb 0x18d1d92532982c735e40a4dd5571ce6d4 vjm rfl) (bc (vb 0x1921de2983594134dd vio rfl) (bc (vb 0x1d82162552972d435e39c41d45a vk2 rfl) (bc (vb 0x1941d725329831c35640a44741a45d3591de vk9 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU347 : V 834931825 566232081 [49,3136,vej,vdm,vdy] 8 := va (Q:=566232081) (M:=834931825) (A:=[49,3136,vej,vdm,vdy]) (K:=8) (target:=566232081) (ngoal:=268699744) (m60:=vgNb) (guard:=32) (binit:=32) (lanes:=[(834928689,8)]) (by decide +kernel) (bc (vq rfl vb2) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU350 : V vhq 568328211 [59,15466496,vgNf,vdb,vcg,vf7] 10 := va (Q:=568328211) (M:=vhq) (A:=[59,15466496,vgNf,vdb,vcg,vf7]) (K:=10) (target:=568328211) (ngoal:=436994088) (m60:=vho) (guard:=8521760) (binit:=8788065) (lanes:=[(460062747,9),(971243577,9),(869007411,9),(732692523,9)]) (by decide +kernel) (bc (vb 26538320422995600729 vjn rfl) (bc (vb 0x1e0560da11915d4864dc5815c5 vkz rfl) (bc (vb 26538329219089147353 vgU347 rfl) (bc (vb 0x1e0590da15d19c1d62822c448c4c75815cb vi9 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU352 : V 800852975 564134279 [47,3008,788529152,34078850,68157700,136315400,545261600] 11 := va (Q:=564134279) (M:=800852975) (A:=[47,3008,788529152,34078850,68157700,136315400,545261600]) (K:=11) (target:=564134279) (ngoal:=236718696) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(732695275,11)]) (by decide +kernel) (bc (vb 0xb0480c714c0d104e24d15249d4da5595965de6d3 vk7 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU353 : V 937393600 566240640 [3520,14417920,922746880,vd0,vda,68174080,vep] 11 := va (Q:=566240640) (M:=937393600) (A:=[3520,14417920,922746880,vd0,vda,68174080,vep]) (K:=11) (target:=566240640) (ngoal:=371152960) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(869219520,11)]) (by decide +kernel) (bc (vq rfl vks) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU356 : V 51266715695 7006584839 [47,12320768,788529152,vec,4363124740,vd1,vc0] 11 := va (Q:=7006584839) (M:=51266715695) (A:=[47,12320768,788529152,vec,4363124740,vd1,vc0]) (K:=11) (target:=7006584839) (ngoal:=44260130856) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(46903590955,11)]) (by decide +kernel) (bc (vb 0xb0480c714c32236041f46449d4da5595965de6d3 vks rfl) vc) (by decide +kernel)
lemma vgU358 : V 1005322240 568328192 [vd2,17039360,34078720,136314880,272629760] 6 := va (Q:=568328192) (M:=1005322240) (A:=[vd2,17039360,34078720,136314880,272629760]) (K:=6) (target:=568328192) (ngoal:=436994048) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU359 : V 13369395 12582931 [51,262145,524290,4194320] 5 := va (Q:=12582931) (M:=13369395) (A:=[51,262145,524290,4194320]) (K:=5) (target:=12582931) (ngoal:=786464) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgu : vg := (0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x1c00001c292400296400006465900065c00001c2b24000b60000060019000655960000002c000b5600000001a0006950000152a00002a54500054451000004920004b2000032440000444510000192400193000003074d00034a8a000a949200002a28002a1248000000a00029100001100240009,0x1c00000029040000040000006440000040000000b200000200000006408200000000000b060000000000006810000010000002a0410000441000000000000480000032040000040410000000000190000003000000034000000a808200000000002a0208000000000028000001100000009,0x4000004010400012000002004100004800000801040001600000000010000410400000004000112000000002000084000004020000021040001044000000082000082000002440000004400000010400011000001004100004082000084920000020800021200000000200008100000100040001,0x8000008092400296400000041000041c00000002000002000000000100004049200000008000200000000010000415000000080000085400000000000000480000010000010000000000000000082000080000000010400034208000a94800000082000080000000000000000000000000000000,0x29000000000000006400000000000000820000b000000000000000158000000000000000000000000000000000000000000005400005400000000000000000000000000000000000000190000000000000020800020a800000000000002a0000000000000000000000000000000000000,0x2b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074000000000000000000000000000000000000000000000000000000000000,0x2000000050000000800000018000000200000007000000060000001000000028000000400000006000000100000002000000040000000c0000000c000000200000004000000060000000c0000003000000030000000e00000014000000200000005000000060000000c000000180000003)
def vgKey362 : Nat → List W → Nat := vk (vv) vgu
def vgTree362 : vak := vj 31 30 5 vgu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK362 : vaa vhq 568328211 vgTree362 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU362 : V vhq 568328211 [59,vd2,vb8,vgNf,vdb,vcg] 10 := ve (Q:=568328211) (M:=vhq) (A:=[59,vd2,vb8,vgNf,vdb,vcg]) (K:=10) (target:=568328211) (ngoal:=436994088) (m60:=vho) (guard:=vjk) (binit:=10289542868117666) (lanes:=[(834928689,8),(732692523,8),(988282938,8),(596377635,7),(851968050,7),(1005322240,7),(13369395,6),(698613801,7),(732692480,6)]) (vn vgKey362 vgTreeOK362) (by decide +kernel) (bc (vq rfl vb2) (bc (vq rfl vjo) (bc (vq rfl vi8) (bc (vq rfl vin) (bc (vq rfl vhr) (bc (vq rfl vgU358) (bc (vq rfl vgU359) (bc (vb 0x20da11915448655e5966dd vhr rfl) (bc (vb 5600989 vi1 rfl) vc))))))))) (by decide +kernel)
def vgv : vg := (0x200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x3e01e001f333000077300005bb0b000bba1a0016e82c002dd858005dc0d000f99980016a02c000d8058001f00f000bdc1e001c2eec00385550005c80d0001fee000177434000e8068005ee0e000bdc1c0016a82800385dd8001cd0d0003561600173030002dd858005dd0d,0x200200011110000003000001101000022020000880800008808000440400011110000220200000800800010010000440400000888000044400008808000000e0000044040000800800044040000440400022020000008880000d010000160200022020000088080001101,0x6006000400300000700000022020000880800022020000440400008808000200180004002c000180180002002000088080000222000080050001000d00001e000002202000028028000880800011010000400280000111000044040000440400040030000110100004404,0x8008000a2320000111000008808000110100004002c00080058001000d0004018000102004000400400005005000110100004002c002050000040801000044400004003400040040001000e0002001c001028000000444000088080001101000103000000440400008808,0x1001000103000000272000040b0000081a0000102800002058000040c00000818000010a00c0008005800080080002001e00102c440020511000448050000888000103400000800680040e0000081c000010a80800080058001000d000200160011301000080058001000d,0x2001e00000000000440000050b0b000a1a1a00106804002158100041c01000898880000000000000000001000f00081c02000000000000000000000000001100000113410000000000042e0200089c08000000000020580000000000000000000000000002058000040d00,0xa000000140000002800000050000000a000000180000002800000060000000a000000140000002000000050000000c000000140000002000000050000000c000000140000002000000050000000a000000100000003000000060000000c00000010000000300000006)
def vgKey375 : Nat → List W → Nat := vk (vv) vgv
def vgTree375 : vak := vj 31 28 5 vgv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK375 : vaa vgNa 26671 vgTree375 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj6 : V vgNa 26671 vgA6 9 := ve (Q:=26671) (M:=vgNa) (A:=vgA6) (K:=9) (target:=26671) (ngoal:=1021904) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vn vgKey375 vgTreeOK375) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU378 : V vgNa 24962 vgA6 9 := va (Q:=24962) (M:=vgNa) (A:=vgA6) (K:=9) (target:=24962) (ngoal:=1023613) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhg : V 65535 1127 [4103,8248,16832,585,1170,2340] 8 := va (Q:=1127) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=8) (target:=1127) (ngoal:=64408) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgw : vg := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x16cc1dc01d819dc002aaaa80b55055000aaaa0024cc00c02d0505007c0ccc00066606035554140019980000ccccc01b99818003333000055505000aaa00003c1c1c005dc01c002aa8280055500001998180033300002e06060095500500141414000cc00c005050000033000000aa0aa001541400060666000c0cc00018181800154014006060000055000,0x4404400080888000000280011011000000a000044004004040400080888000000060004440400001800000000c0011101000000300000000500000a0000001c000001c0000000002800005000000001800003000004040400011001000000140000000c0000500000030000000000a000001400000006000000c00000001800000014000060000005000,0x880880010111000000280005505500000a00000cc00c0050505000c0ccc00000600001554140001800000000c0001998180000300000005000000a00000040404000440040000280000050000000180000030000006060600055005000014000000c000004040000011000000000a000014000000006000000c000000180000014000004040000011000,0x20001c0040001c0000280001000050000a0000040000c00800050010000c0000600000400014000888000000c0000200018000300000005000000888000010101000088008000280000011100000180000022200000800060010000500101010000440040000000000000000000a000000440400000600000808800010101000044004000000000000000,0x4001c0008001c0000280000200050000222200200c0000200500002000c0000222020100140000000000000c000008018000022220000444040000000000181818001540140008880800000000011101000000000020060000805000000000000000000000000000000000000022022000000000040444000000000000000000000000000000000000000,0x100c110010018440008888808050000000000000000000000000000400c00000000000201400000000000008888801018000000000000000000000000000020001c0040001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc000000180000003000000060000000a000000140000002800000060000000a000000180000002000000060000000c000000140000002800000040000000c000000180000002800000040000000a0000001000000028000000500000008000000100000001800000030000000a000000100000002800000040000000800000010000000180000003)
def vgKey383 : Nat → List W → Nat := vk (vv) vgw
def vgTree383 : vak := vj 31 36 6 vgw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK383 : vaa vgNc 399407 vgTree383 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU383 : V vgNc 399407 [1048591,2097392,4198144,8450048,69905,139810,279620,559240] 11 := ve (Q:=399407) (M:=vgNc) (A:=[1048591,2097392,4198144,8450048,69905,139810,279620,559240]) (K:=11) (target:=399407) (ngoal:=33155024) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=545392672) (binit:=579475553) (lanes:=[(25104383,10),(29356287,10),(32505840,10),(31177483,9),(31317261,9)]) (vn vgKey383 vgTreeOK383) (by decide +kernel) (bc (vb 0x31935a39b3dd40d44e48f4d05115525935e95145605a15237a55675a8531795 vj6 rfl) (bc (vb 0x410821d25a29b2d930c34a38b3c941044e48f4cd5115525a95d35605e15237a55675e85317955d7 vj6 rfl) (bc (vb 0x1f0600a10e91011421831c42052462872c830934a38b3cc40d44e48f4d05255515925d36146716957235575685d971a99699d vgU378 rfl) (bc (vb 0x940c31251681a91d12042452952c630734839b3c934a44b4a13cc44d56758e5cf6106575d973179a7d249d89f8a05e3 vhg rfl) (bc (vb 0x540820c31251681a91d12042552852c630735b3883c938a46148b3cc38d56758e5cf61065765973179a7d27dd89f4a0 vhg rfl) vc))))) (by decide +kernel)
lemma vgU390 : V 255 142 [3,76,21,42] 6 := va (Q:=142) (M:=255) (A:=[3,76,21,42]) (K:=6) (target:=142) (ngoal:=113) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU392 : V 255 134 [3,76,21,42] 5 := va (Q:=134) (M:=255) (A:=[3,76,21,42]) (K:=5) (target:=134) (ngoal:=121) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh8 : V 2047 1070 [7,568,73,146,292] 8 := va (Q:=1070) (M:=2047) (A:=[7,568,73,146,292]) (K:=8) (target:=1070) (ngoal:=977) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1901,7),(1755,6)]) (by decide +kernel) (bc (vb 0x560820c311c1441851e220624728821821921e25f2242692b1 vgU390 rfl) (bc (vb 0x980c310415e1851c622424728825925c25f2a22692b1 vgU392 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU401 : V vgNa 9015 [32775,65592,131520,290816,4681,9362,18724] 10 := va (Q:=9015) (M:=vgNa) (A:=[32775,65592,131520,290816,4681,9362,18724]) (K:=10) (target:=9015) (ngoal:=1039560) (m60:=0xffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(757759,9),(917055,9),(982983,9),(1015800,9)]) (by decide +kernel) (bc (vb 0xc04808408a10610218918108b08731f3613a33cf40e44d4aa4d051355959455b71746b42c72f9319519d251d525 vh7 rfl) (bc (vb 0xc04408804a10219f09522110b1030073093413853cf40e46848d4d055959355d69669742b6ac8af931951a5b96a8a5 vh7 rfl) (bc (vb 0x20d911d1601851c420624b3083473893cd42644e48f4d051a59459f51b5174635254a14a84695314924aa vhg rfl) (bc (vb 0x130570990cc10414818914118528218630b3433873e540f44d40e4d051e4555df4217244635eb42f4704f19519d2a58a6896a vj3 rfl) vc)))) (by decide +kernel)
lemma vgU415 : V 32767 3095 [4111,8432,273,546,1092,2184] 8 := va (Q:=3095) (M:=32767) (A:=[4111,8432,273,546,1092,2184]) (K:=8) (target:=3095) (ngoal:=29672) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU417 : V 788532207 553648519 [47,3008,16777281,33554562,67109124,536872992] 8 := va (Q:=553648519) (M:=788532207) (A:=[47,3008,16777281,33554562,67109124,536872992]) (K:=8) (target:=553648519) (ngoal:=234883688) (m60:=vho) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU420 : V 64440483900 4309647380 [60,15728640,64424509440,8592064520,17184129040,vih] 8 := va (Q:=4309647380) (M:=64440483900) (A:=[60,15728640,64424509440,8592064520,17184129040,vih]) (K:=8) (target:=4309647380) (ngoal:=60130836520) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU422 : V vgNa 15383 vgA7 10 := va (Q:=15383) (M:=vgNa) (A:=vgA7) (K:=10) (target:=15383) (ngoal:=1033192) (m60:=0xffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(724991,9),(917263,9),(1013623,9),(1039837,9)]) (by decide +kernel) (bc (vb 0x3203613a33e440d44e4aa4cf4264674f1 vgU415 rfl) (bc (vb 0x20030c610e0cf1911d221a25b2992de3081090c73cc32748a4dc52a5a15e62971144951313d87cd2858a48907cb vgU417 rfl) (bc (vb 0x404808c01710114518905218324725830234638a3e440f48e4d05535544237eb41643196f9aca517e77ea vh7 rfl) (bc (vb 0x170490850e30961711841e20552542832e13183603863e445049224f04a28e00832628d2cb02a18c4a7481 vgU420 rfl) vc)))) (by decide +kernel)
def vgx : vg := (0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x30eee000f55540002aaa8003d5550000aaa0000d55400002aaa8001855500000aaa000415400002aa80000055000030eee000c7760000c2aa800005550007bbbb0000eece00002a80001b7770000bbbb000c6660000c3bb80021818000033300000606000003ffc001855500030eee0006155c0001ffc0003d55500030eee,0x2220001111000000028000111100000a00000044400000002800001110000000a0000044000002800000011000000444000011000000222000000050000222200000e0000002200000111100000b000000444000000888000101000000300000040400000003c0000444000004440000044400002200000111100000222,0x4440001555400002800000555500008880000155400000280000005550000022200001540000088800000500000008880000444000002aa800004440000888800002e0e0000280000022220000111b000066600000111000018180000222000006000000008880008005000006660000111000003c00000800500000444,0x888000200140002222000080050000a0000004140000008888000800500000a000004140000028000000000000000aaa000066600004002800005000001000b0000444400000000000344400002222000406000000222000218000000300000000000000011100010500000008880002001c00004440001050000000888,0x1000e00041400000280000010500000000000009400000028000001050000000000000000000000000000000000001000e0004160000082800000000000021b1100008888000000000008007000088880008600000083800000000000000000000000000000222000105110001000e000414080000888000254440001000e,0x30e0e000940000000000000250000000000000000000000000000000000000000000000000000000000000000000020e00000860000000000000000000004b0000000e0000000000000107000000b00000000000000c38380000000000000000000000000003c00000000000020e00000000000001c000000000000020e00,0x60000000c000000140000003000000040000000a0000001400000028000000400000008000000100000001800000060000000c000000140000002000000060000000c0000000c0000003800000060000000a0000001400000020000000400000006000000180000002000000060000000c00000018000000280000006)
def vgKey434 : Nat → List W → Nat := vk (vv) vgx
def vgTree434 : vak := vj 31 33 6 vgx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK434 : vaa vgNa 6190 vgTree434 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU434 : V vgNa 6190 vgA8 9 := ve (Q:=6190) (M:=vgNa) (A:=vgA8) (K:=9) (target:=6190) (ngoal:=1042385) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vn vgKey434 vgTreeOK434) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU437 : V vgNa 4279 vgA9 8 := va (Q:=4279) (M:=vgNa) (A:=vgA9) (K:=8) (target:=4279) (ngoal:=1044296) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU439 : V vgNa 2175 vgA9 8 := va (Q:=2175) (M:=vgNa) (A:=vgA9) (K:=8) (target:=2175) (ngoal:=1046400) (m60:=0xffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj7 : V 520220703 16785431 [31,520093696,ver,ves,67125252,268501008] 7 := va (Q:=16785431) (M:=520220703) (A:=[31,520093696,ver,ves,67125252,268501008]) (K:=7) (target:=16785431) (ngoal:=503435272) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj8 : V 65535 2231 vgA5 7 := va (Q:=2231) (M:=65535) (A:=vgA5) (K:=7) (target:=2231) (ngoal:=63304) (m60:=vdn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj9 : V 65535 695 vgA5 7 := va (Q:=695) (M:=65535) (A:=vgA5) (K:=7) (target:=695) (ngoal:=64840) (m60:=vdn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU449 : V vgNa 6191 vgA8 9 := va (Q:=6191) (M:=vgNa) (A:=vgA8) (K:=9) (target:=6191) (ngoal:=1042384) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(1031099,9)]) (by decide +kernel) (bc (vb 0x940c310a14b1a91cc2041551c630734839b3c940d44e48f4605a36136577317a546865179a79d vhg rfl) vc) (by decide +kernel)
lemma vgU455 : V 65535 183 vgA5 6 := va (Q:=183) (M:=65535) (A:=vgA5) (K:=6) (target:=183) (ngoal:=65352) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgy : vg := (0x40000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x166264002e60600010cfd000d998000177434000e6868005990900068aaa000c1ddc002ee6e8005ccdd00060eee000c2eec002d5858007cccc000d998000173030003cccc80030bbb000288aa00043c3c00183bb80010707000b3212000c2eec00186ee80030ddd00061332000c266400182aa80030555,0x424400044040000002000011100000010100002202000088080000022200000888000086880004444000004440000044400011010000444400008880000110100000888800002220000800000000c0c00000888000030300002202000008880000088800004440000022200002220000008880000444,0x222200008006000000f10004018000004404000440400010009000080000000111000022220000888800000888000008880004404000088880001110000022020000444400000888000080a20000181800001110000060600011010000022200000222000008880000111000040024000022200010005,0x400240026202000004440009888000022020000608080010909000088880004001c00044440001000d0002000e0000222000080058001000c000401800004003000080048001000b0000888800002020000022200010007000200120004002c00004440001000d0002001200080644000800280020151,0x4226400000000000088800000000000400340008006800491010002000a00080dcc00080068004c000000402e20004002c0025000000200c000098000001300000010048000201b10002000a0004003c0008003800000000009200000080ecc0008006800201d10004012000000000001002800000000,0x12400000000000001000d0000000000134000000868680000000000480a00000000000268000004c0d100000000000802c000250808004c0000000000000000000002480000000000000000000000000000100380000000000000000000000000010068000000000000000000000000000000000000000,0x1000000018000000500000006000000100000002000000030000000a000000100000003000000060000000800000010000000300000004000000060000000c0000002000000040000000a000000100000002000000030000000600000010000000200000004000000060000000c000000180000003)
def vgKey458 : Nat → List W → Nat := vk (vv) vgy
def vgTree458 : vak := vj 31 31 5 vgy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK458 : vaa vgNa 33519 vgTree458 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU458 : V vgNa 33519 vgA7 9 := ve (Q:=33519) (M:=vgNa) (A:=vgA7) (K:=9) (target:=33519) (ngoal:=1015056) (m60:=0x7ffffffffffffffffffffffff) (guard:=vcf) (binit:=37086701665) (lanes:=[(917263,8),(1031099,8),(912910,7),(978656,7),(1013623,7),(1039837,7)]) (vn vgKey458 vgTreeOK458) (by decide +kernel) (bc (vb 0x30050c10c71480c914b0cf24e1512cd2db25a0dd3d914446649c4d05065b14d72542d32e890c vj7 rfl) (bc (vb 0xa60c31041451911c62072482a82c930a34b3953cc3cd44e48f4d04945b19174924a5 vj8 rfl) (bc (vb 0x30050c10c71480c914b0cd2601632df0d335a39d3d940446641c4e25065903544283952d124e27190c vh6 rfl) (bc (vb 0xb0480c91071421410cd2601632df0d335a39d3d942544445c4e25065903544683952d124e271952 vh6 rfl) (bc (vb 0xe61041451861d42072482892d130a34b38c3d738d44e48f4905284b1915 vgU455 rfl) (bc (vb 0xa06b0860c210c0ac18818420b0172071033093543853c140e44f48d4105314139119529d5928965ba6 vfx rfl) vc)))))) (by decide +kernel)
def vgz : vg := (0x400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x14481e4005de2800a490ad01eed61a00a2495004cdc2c0099ad5a008a824e0328248c02910b180e7490d0166d618028d2430049de8c0042012301073a10004d8d3800a21b78010575e0008825e014c87ec00821a700c9b0f9017124b8011104bc04cd87c8011634c01873b100242e16004cdc2c00c198a801a371300306622404c482c0098815201110ab400415d78023a09780c8a8f1017104a00262a14005e013080b82a4001580042039924bc00a21b300b82a400051acac014c87ec04620918094026d01305080024dad380485c2c00c198a901a240d202e0090004c21a10088434e0164d69c004d8d38048492e0000410c005124a8032222840002086004130f001210122011d04bc05c492e00bc827d0026c69c0266e1600404a840010575e0151aa1c0242406004a497e808090080111014202c2e970023a0978013634e010101020366a1e404c482c00909018013374b002a35438044480400b8925c013370b0020240200485c2c0090925c,0x4081400004a080000908000204400000240400004808000085120000020202000404008008080440001002044000009040000810080000010100052a00000c8000008008480001410000002120008064800800840000909000012020000004240004848000042040001290000024040000480800009080000121200100020404800040000811200010a2400005040000008480008090000100200002004004800008090000001000002000904080002081009000000001282000080648000208100040204012000000009040800048080000908000824000024000000002081000041020004820400400420000480800000108000120200200000400020020041200000200020010c0000000480800048031000640000002404000002800000141000012800004000400004848000090000100000200024040000008480100108010000020040814004800040010001000012020020004200400004009000080120001002000020000480800009010,0x10000c40011228000400a10088000200000940000940000102050000880080300048400810200002410000048200020004200014a8800400121010002100001081000801200000420400080042004004240080120004000a1004004080011001000810280001610000040a00004081400009400004000a00020402000024200008002800888000010002100040042002180000040280001200000024000000480120802002000108004200910010002210200002800004084080040042404000808080000001204080000ca0000405400004000a1010000000240090004421000080010800204480000c8000040410200004100000004a0010020000002080000020500120000200110010048480c0010025000008408024240600400084001001080100021000024040002005080808000010101420040894002180000003200001010000010200c4048480c0090000800025000020254200404804009090180121203002020000008102800100250,0x104800000194000024908400048200000041400489404008888000082820401082408028009080800109012002100281201004800840042010201011000004089000020010801002500000820400408140000208100802059002004a001010408044400000100108008001000202a0000081028008000080080010002000024044400000900100010002b000010810002200200802051012004a002408140002001080902240015800000110008400801a000902240000004a00040814004200908090024901105000004089000480004004198800120409202a00800048008000800348004084080001081004800040000000000510408030202840000000004010b00101000000110434010010200240204002086180004a00004040000010430c0140821802020000008012800000000011100000080081000220868010430c000000000104a000008002800808000002044a0008100100444000002002040002500000000000040540000808204,0x144802400546000080000901200212000000000081028009001080088024202202000021108100a448040140940800000000040440000000000000000000009040800020810000450200000256010806cc00800a5008880000151000001100084048005480102240010002100242a020044440000808800010110000202200004c0024009001500111000000400940022001080888800015104000222a000056010000a82800000000000200042400a009000a80a0000008804010002840462000009400290000000002012810048102c0080000901a000520000000004801a0008842040120021000408900048012c0000000000000000022220000000000000000000000000001100084008012800900009002044800040814000000000010025000008a0400000000042410200000000000000000240002002200108010224000000000022220000444000000000000111140000011408000000000100250002040a000000000048000400900008,0xa0800001489408000000000444400009129080000000000000000000000000000000000000000000000000000000000000000000000000d891800800b58000565600000000010c8000000000000c12009005124a8000000000489004800000000101100000000000004dc2800c1988801200010000000000000000000000000000000000011408001208100c000a10000000000000000000000000000000000000000388200000000000000000000518804010c800000000000000000000000000024004200000000008088000000000000000000000000000000000014450000009040800000000000000000000000000000000000000000000000000000000090408054400000a8800000048204022220000000000000045020151000000000000048000480000000000000000282a00000120810002410200000000024000240000000000000000120001002a20000000000000a880000111100000000000000000000000000,0x140000003000000060000000c000000100000003000000070000000c000000140000002800000050000000a0000001000000028000000400000008000000180000003000000060000000a000000180000002800000060000000c000000180000003000000060000000c000000140000003000000060000000c000000140000002800000060000000c000000180000003000000060000000a00000014000000280000005000000080000001c0000003000000050000000c00000018000000300000005000000080000001c0000003000000060000000a000000100000003000000060000000e000000180000003000000030000000600000014000000180000003000000080000001c0000003800000070000000e0000001c0000002000000070000000e00000010000000380000003000000080000001c000000380000007000000060000001c0000002800000040000000e0000001c0000002000000070000000e0000000c000000300000006)
def ve3 : Nat → List W → Nat := vk (vv) vgz
def vd3 : vak := vj 31 95 7 vgz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK460 : vaa vgNc 5562905 vd3 = true := by decide +kernel
abbrev vgP460 : List (Nat × Nat) := [(32497071,10),(28890974,9),(31178235,9),(33516399,9),(28949084,8),(18110463,8),(31045881,8),(29135613,8),(29097822,10),(22509567,10)]
abbrev viz := vfe vgNc 5562905 11 [1057360,4456609,148738,11044864,38032,9437449,4401152,2376196] vgP460
abbrev vix := vfw vgNc 0x3fffffffffffffffffffffffffffffffffffff vhp 11 viz
abbrev viy := vc7 (veh vd3 ve3) vgNc 5562905 0x3fffffffffffffffffffffffffffffffffffff vhp 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck460_0 : ((vix.drop 0).take 28).all viy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck460_1 : (vix.drop 28).all viy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved460 : viz.all (vc7 (veh vd3 ve3) vgNc 5562905 0x3fffffffffffffffffffffffffffffffffffff vhp 11) = true := vis (veh vd3 ve3) vgNc 5562905 27991526 0x3fffffffffffffffffffffffffffffffffffff vhp 8 viz (by decide +kernel) (vbn (xs:=vix) (p:=viy) (d:=0) vgCheck460_0 vgCheck460_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU460 : V vgNc 5562905 [1057360,4456609,148738,11044864,38032,9437449,4401152,2376196] 11 := ve (Q:=5562905) (M:=vgNc) (A:=[1057360,4456609,148738,11044864,38032,9437449,4401152,2376196]) (K:=11) (target:=5562905) (ngoal:=27991526) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=vhp) (binit:=603920200031152289) (lanes:=[(32497071,10),(28890974,9),(31178235,9),(33516399,9),(28949084,8),(18110463,8),(31045881,8),(29135613,8),(29097822,10),(22509567,10)]) (vn ve3 vgTreeOK460) (by decide +kernel) (bc (vb 0x20120880c611b0d11a508120a2192892cf3053693cd0c708b4844d35265505835ce59466855573159a59d vgU434 rfl) (bc (vb 0x1a04e08c0cb10116618d1d920524325b18a0543863c74294554a004f44254959d5c85d05525d359f5a55e88915f1898 vhg rfl) (bc (vb 0x50520a60c815119020b25a20a2cf3073432d714904c4b14d350255d5065ce61452869956991b5d6525 vgU437 rfl) (bc (vb 0x40520890071261510101db08a2a92ce31a2c238c01914838b4864d350154f5855cd5145e851d5319155965e5598 vgU439 rfl) (bc (vb 0x80680910ce1011661841072142452932db2433973d924f45521c44255d2495da5d22e526954a2c62d65f12d8 vj7 rfl) (bc (vb 0x504f0890c814e18d08b2432db16604c3d94284554864e944255d5915da5d25e55535d45b1 vj8 rfl) (bc (vb 0x50680a90c814e18d2142662931433973ca40945529128f44255b2865cb61065256571955a716731 vj9 rfl) (bc (vb 0x50680890c814e18d0942432932db1663973ca4294552863cf44254c3d15cb61065256571955a5d65f1718 vj9 rfl) (bc (vb 0x250520880c61010e619109b20a2042892cf3053433cd04b4954d34c25505a95ce6146685d973155a5d65dd598 vgU449 rfl) (bc (vb 0x605308c0ca1011121911c520e28d09b28928339039918b1cf0484e950255d5875da5145e65a85719155d6918 vgU458 rfl) vc)))))))))) vgSolved460
lemma vgU469 : V 788721711 553656327 [192512,788529152,ver,ves,67125252,537002016] 8 := va (Q:=553656327) (M:=788721711) (A:=[192512,788529152,ver,ves,67125252,537002016]) (K:=8) (target:=553656327) (ngoal:=235065384) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU471 : V 40349358437 4848615685 [37,2368,620756992,vii,1090523201,34896742432] 8 := va (Q:=4848615685) (M:=40349358437) (A:=[37,2368,620756992,vii,1090523201,34896742432]) (K:=8) (target:=4848615685) (ngoal:=35500742752) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU473 : V 903306560 566232320 [3392,ved,vf6,vd0,68174080,vep] 8 := va (Q:=566232320) (M:=903306560) (A:=[3392,ved,vf6,vd0,68174080,vep]) (K:=8) (target:=566232320) (ngoal:=337074240) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vka : V 14114112 12584192 [3392,ved,266304,1065216,8521728] 6 := va (Q:=12584192) (M:=14114112) (A:=[3392,ved,266304,1065216,8521728]) (K:=6) (target:=12584192) (ngoal:=1529920) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU478 : V 65535 271 [4152,8640,19968,585,1170,2340] 8 := va (Q:=271) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=8) (target:=271) (ngoal:=65264) (m60:=vg6) (guard:=2080) (binit:=2145) (lanes:=[(45567,7),(64365,7)]) (by decide +kernel) (bc (vb 0x20030ce10f14d19a1db2192542952dd1500dc1291444062475882174289919b1 vi2 rfl) (bc (vb 0xb04e0970c912715518c1f10d824701b25330f0523d13c606825d4da3c10820c84ca3c31293c4 vka rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU480 : V vgNa 35863 [65776,134912,323584,4369,8738,17476,34952] 10 := va (Q:=35863) (M:=vgNa) (A:=[65776,134912,323584,4369,8738,17476,34952]) (K:=10) (target:=35863) (ngoal:=1012712) (m60:=0x7ffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(724991,9),(982799,9),(1039837,9),(1013623,9)]) (by decide +kernel) (bc (vb 0x20030c610e0cf18d1d221a25b2992de1941150dd3d84101dc4a918410a5894312972911e818c1a71cb vgU469 rfl) (bc (vb 0x90610db10e1711911e900725f2812d930c1243863de2a744d4924cf50a58b5c449866848504849a594497053 vgU471 rfl) (bc (vb 0xb04e0970dd1091671951db10c27101811e3070683933d940f40d4d14ca0043c86693c500601a041054 vgU473 rfl) (bc (vb 0xdd1041451861d22072482892d830a34b38c3de40d40e48f4d051a59b4a85275a94f1514495593 vgU478 rfl) vc)))) (by decide +kernel)
lemma vkb : V 766955520 564133888 [184320,11796480,17043456,136347648,vfo] 6 := va (Q:=564133888) (M:=766955520) (A:=[184320,11796480,17043456,136347648,vfo]) (K:=6) (target:=564133888) (ngoal:=202821632) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg0 : vg := (0x10000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x74920000e4920000c36c000012480000492000061b60001f6d80003db680005c360000d68a000036d800018b6800031b6000001b60000036c00036c300005a2d0000430c000040b400000ff80000ff800001ff00001e4c80003cb0800031ff0000eb6c0001cdb400006c300000a2d0000030c000000b40003db400007db0000002da000006d8000051680000d860000fb600001eda0000001680000186,0x4920000049200000124000000400000080000000920000124800001248000041200000482000000c000000920000012400000030000000600000241000002090000010400000024000001c000000380000038000002480000049000000092000002480000049000000c000000028000001040000002400001240000049000000050000000c00000014000001800000124000002480000001200000104,0x2080000020100000024800000240000009000000124000040c00000814000008240000120800000600000083480001030000000920000024800006c300000a2d0000030c000000b4000003c80000248000004f0000040c0000083080000124000009240000092400002410000020900000300000000a0000049000000920000002480000049000004120000090400002060000049a0000001400000180,0x30900000609000004060000012000000410000041800000860000010a000001030000042800000249000010a000002192000001800000030000010c00000102800004300000040a00000092000005d0000009200000844800010a00000016d00002060000040a0000060000000a0000000000000000000000814000010300000028000000600000050000000c0000004b2000008500000000000000000,0x54100000c4800000c360000000000000000000061b000013490000259200005c300000d6800000300000018b6000031b40000000000000000000260000004a00000000000000000000000e000000920000012400001e4c00003cb0000010380000430000008500000000000000000000000000000000000010a00000218000000000000000000000000000000000000000000000000000000000000000,0xe90000000000000000000000000000000000021c00000eb680001cdb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x400000008000000140000001800000030000000a0000001400000028000000400000008000000140000002000000040000000800000010000000280000005000000080000001000000030000000400000008000000140000002800000070000000a00000014000000200000004000000060000000c0000001800000030000000800000010000000200000004000000060000000c000000180000003)
def vgKey494 : Nat → List W → Nat := vk (vv) vg0
def vgTree494 : vak := vj 31 41 6 vg0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK494 : vaa 65535 371 vgTree494 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU494 : V 65535 371 [4152,8640,19968,585,1170,2340] 9 := ve (Q:=371) (M:=65535) (A:=[4152,8640,19968,585,1170,2340]) (K:=9) (target:=371) (ngoal:=65164) (m60:=vdo) (guard:=8521760) (binit:=9054369) (lanes:=[(45567,8),(56895,7),(61383,7),(63195,7)]) (vn vgKey494 vgTreeOK494) (by decide +kernel) (bc (vb 0x1805e0860d31190811971dd2052682a92f131f3633aa3e418220730a34b3cc vgU1 rfl) (bc (vb 0x1905e09c0d31181561811dd20524d2922d02553692db2a32681571422032f120678a8cc vkb rfl) (bc (vb 0x1e05909c0dd1171451981d321625228d2d02a83552db25f1c43692011421831472f188b8cc vkb rfl) (bc (vb 0x1704b0860d51090991981cc11e2530471e430f3523d13f136924425f0020030237081019ea vka rfl) vc)))) (by decide +kernel)
lemma vgU496 : V 255 83 [76,48,21,42] 6 := va (Q:=83) (M:=255) (A:=[76,48,21,42]) (K:=6) (target:=83) (ngoal:=172) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU498 : V 14159232 12584320 [14155776,524416,1048832,4195328] 5 := va (Q:=12584320) (M:=14159232) (A:=[14155776,524416,1048832,4195328]) (K:=5) (target:=12584320) (ngoal:=1574912) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg1 : vg := (0x200000004000000080000001,0x3fe000005a0000016d8000016d,0x12400000120000004900000028,0x27800000500000006480000049,0x39200000000000010c00000140,0,0,0x80000000c000000200000004)
def vgKey500 : Nat → List W → Nat := vk (vv) vg1
def vgTree500 : vak := vj 31 4 3 vg1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK500 : vaa 2047 615 vgTree500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU500 : V 2047 615 [568,448,73,146,292] 8 := ve (Q:=615) (M:=2047) (A:=[568,448,73,146,292]) (K:=8) (target:=615) (ngoal:=1432) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1755,7),(1599,6)]) (vn vgKey500 vgTreeOK500) (by decide +kernel) (bc (vb 0x990c31041571851c621d24728849429a2682b1 vgU496 rfl) (bc (vb 0x804908b0d411515719901a05d25808c0b1484483113268 vgU498 rfl) vc)) (by decide +kernel)
def vhf : vak := (.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (10063881,3,[65545,561152,1052673,8421384])) (.leaf (10262784,3,[264448,561152,1052928,8423424]))) (.branch 93 (.leaf (3747843,3,[65539,536576,1052673,2105346])) (.branch 124 (.leaf (5853189,3,[65541,544768,1052673,4210692])) (.leaf (3342387,3,[65539,131120,1048593,2097186]))))) (.branch 248 (.branch 186 (.leaf (891145,4,[4353,34824,65545,264448,561152])) (.branch 217 (.leaf (13684749,4,[13,53248,1052673,4210692,8421384])) (.leaf (11579403,4,[11,45056,1052673,2105346,8421384])))) (.branch 279 (.leaf (6488166,3,[65542,131168,2097186,4194372])) (.branch 310 (.leaf (10063881,3,[561152,1052673,8486921])) (.leaf (7958535,4,[65543,552960,1052673,2105346,4210692])))))) (.branch 527 (.branch 434 (.branch 372 (.leaf (733235,4,[4113,8226,65539,131120,536576])) (.branch 403 (.leaf (7536759,4,[65543,131184,1048593,2097186,4194372])) (.leaf (3747843,3,[65539,1052673,2633730])))) (.branch 465 (.leaf (891145,4,[4353,100361,264448,561152])) (.branch 496 (.leaf (11579403,4,[11,1052673,2142210,8421384])) (.leaf (11579403,4,[45056,1052673,2105346,8421387]))))) (.branch 620 (.branch 558 (.leaf (13684749,4,[53248,1052673,4210692,8421389])) (.branch 589 (.leaf (7958535,4,[65543,1052673,2650114,4210692])) (.leaf (741461,3,[4113,16452,65541,544768])))) (.branch 651 (.leaf (956816,3,[4368,34944,264448,561152])) (.branch 682 (.leaf (47883,5,[11,2816,4353,34824,45570])) (.leaf (13758479,5,[61442,65551,1052673,4210692,8421384])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK507 : vaa vgNc 38951 vhf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU507 : V vgNc 38951 vgA2 8 := ve (Q:=38951) (M:=vgNc) (A:=vgA2) (K:=8) (target:=38951) (ngoal:=33515480) (m60:=0x3fffffffffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (vn (vf3 vhf) vgTreeOK507) (by decide +kernel) (vc) (by decide +kernel)
lemma vkc : V vgNa 791 vgA0 7 := va (Q:=791) (M:=vgNa) (A:=vgA0) (K:=7) (target:=791) (ngoal:=1047784) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfi : V vgNa 3111 vgA3 7 := va (Q:=3111) (M:=vgNa) (A:=vgA3) (K:=7) (target:=3111) (ngoal:=1045464) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vja : V vgNa 2835 vgA0 7 := va (Q:=2835) (M:=vgNa) (A:=vgA0) (K:=7) (target:=2835) (ngoal:=1045740) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vb5 : V 65535 314 vgA1 6 := va (Q:=314) (M:=65535) (A:=vgA1) (K:=6) (target:=314) (ngoal:=65221) (m60:=vg6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfj : V 65535 339 vgA1 6 := va (Q:=339) (M:=65535) (A:=vgA1) (K:=6) (target:=339) (ngoal:=65196) (m60:=vg6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkd : V vgNa 1299 vgA0 6 := va (Q:=1299) (M:=vgNa) (A:=vgA0) (K:=6) (target:=1299) (ngoal:=1047276) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh9 : V vgNa 1378 vgA0 6 := va (Q:=1378) (M:=vgNa) (A:=vgA0) (K:=6) (target:=1378) (ngoal:=1047197) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vke : V vgNa 2498 vgA3 6 := va (Q:=2498) (M:=vgNa) (A:=vgA3) (K:=6) (target:=2498) (ngoal:=1046077) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkf : V 65535 231 vgA1 5 := va (Q:=231) (M:=65535) (A:=vgA1) (K:=5) (target:=231) (ngoal:=65304) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vct : V 65535 225 vgA1 5 := va (Q:=225) (M:=65535) (A:=vgA1) (K:=5) (target:=225) (ngoal:=65310) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU549 : V 65535 151 vgA1 5 := va (Q:=151) (M:=65535) (A:=vgA1) (K:=5) (target:=151) (ngoal:=65384) (m60:=vg6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU563 : V vgNa 1122 vgA0 5 := va (Q:=1122) (M:=vgNa) (A:=vgA0) (K:=5) (target:=1122) (ngoal:=1047453) (m60:=vfm) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU565 : V vgNa 1827 vgA0 5 := va (Q:=1827) (M:=vgNa) (A:=vgA0) (K:=5) (target:=1827) (ngoal:=1046748) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjc : V 486658077 16777237 [29,486539264,ver,67125252,268501008] 4 := va (Q:=16777237) (M:=486658077) (A:=[29,486539264,ver,67125252,268501008]) (K:=4) (target:=16777237) (ngoal:=469880840) (m60:=vfh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU569 : V 4095 55 [67,140,304,533,1066] 4 := va (Q:=55) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=55) (ngoal:=4040) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkg : V 24866935 24615 [65543,131184,552960,1052689,2105378,4210756] 6 := vb 0x840ac10914a18c1ef1131542951973053463883e340344b32834744d54e54f5ed6107a57f181f62782061262b6214165d1 vfx rfl
set_option maxRecDepth 10000 in
lemma vkh : V vgNc 26663 vgA2 8 := va (Q:=26663) (M:=vgNc) (A:=vgA2) (K:=8) (target:=26663) (ngoal:=33527768) (m60:=0x3fffffffffffffffffffffffffffffff) (guard:=32) (binit:=33) (lanes:=[(24866935,7)]) (by decide +kernel) (bc (vq rfl vkg) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vki : V 28773307 2091 [65547,131248,264960,1048849,2097698,8390792] 6 := vb 0x40450a90060411b01c32072482952c931935a39b3d440b44a48c3e540d54e5ad5cf41055855c55373176841d96795296eaafae6591aebad756c vb5 rfl
set_option maxRecDepth 10000 in
lemma vkj : V 31919854 2094 [65550,131296,265728,2097698,4195396,8390792] 6 := vb 0x2604508408606e0821811c32132482872c931935a39b3d440b44a3e552b54e58d5cf59055855c55573176859d427412a3056fae9b11557 vb5 rfl
set_option maxRecDepth 10000 in
lemma vgU583 : V vgNc 6191 vgA2 9 := va (Q:=6191) (M:=vgNc) (A:=vgA2) (K:=9) (target:=6191) (ngoal:=33548240) (m60:=0x3fffffffffffffffffffffffffffffff) (guard:=vcf) (binit:=37086701730) (lanes:=[(24866935,7),(28773307,7),(29077691,7),(29211403,7),(31317261,7),(31919854,7)]) (by decide +kernel) (bc (vb 0x60450840970430021811d12132542952e83093483873da34b44a32544c34f54e54d5ec61061869c73175955d96795295ea30aaf969b2eaa6 vb5 rfl) (bc (vq rfl vki) (bc (vb 0x60450a90430021b01c12132542952e830934839b3c740b44a32544c40f54e5ad5cd61065841c41a73175941d96795295e551aafad7aeeaa6 vb5 rfl) (bc (vb 0x60440a904506e02f1b01d12032412952c230934739b3c83cb46748a4cc3cf54d5ad5ce61065861c61a73175991d9659de554a97ae8a9356caa656b vb5 rfl) (bc (vb 0x60680840850ae02f1b01d12032542812c230935a3873c83cb46748a48c50f56c58d5ce61069c73175991d96549ea15a97569b13aadaa656b vb5 rfl) (bc (vq rfl vkj) vc)))))) (by decide +kernel)
lemma vgU585 : V vgNa 1807 vgA0 7 := va (Q:=1807) (M:=vgNa) (A:=vgA0) (K:=7) (target:=1807) (ngoal:=1046768) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkk : V vgNc 26671 vgA2 9 := va (Q:=26671) (M:=vgNc) (A:=vgA2) (K:=9) (target:=26671) (ngoal:=33527760) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=vif) (binit:=2373548910753) (lanes:=[(32501486,8),(24866935,7),(28773307,7),(29211403,7),(31317261,7),(31919854,7),(32235758,7)]) (by decide +kernel) (bc (vb 0x280410820c31251441851c622f2472882c931f34a38b3cc40d44e48f4d052b5515925d36145677ec8318aa59556d5d78a05e1896618 vgU585 rfl) (bc (vq rfl vkg) (bc (vq rfl vki) (bc (vb 0x40460a900502e06f1b01d12012432952c23073493a13c83cb46748a4cc3cd54f5ad5ce6106df7237606d675873191d9659de4aaa97ae6a949eb62c vb5 rfl) (bc (vb 0x406808600502e0af1b01d12012542832c23073603893c83cb46748a48c50d56c58f5ce6106df7237616d675c73191d96549ea2aa13a97a26b15629 vb5 rfl) (bc (vq rfl vkj) (bc (vb 0x2c08408112f14a18c1c91d315429519731f3463883c540344b3a834746d54e54f5cd6105e57f18238275e081256b561416618 vfx rfl) vc))))))) (by decide +kernel)
lemma vgU598 : V vgNa 2503 vgA3 7 := va (Q:=2503) (M:=vgNa) (A:=vgA3) (K:=7) (target:=2503) (ngoal:=1046072) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU602 : V 65535 371 vgA1 6 := va (Q:=371) (M:=65535) (A:=vgA1) (K:=6) (target:=371) (ngoal:=65164) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjd : V vgNc 39975 vgA2 9 := va (Q:=39975) (M:=vgNc) (A:=vgA2) (K:=9) (target:=39975) (ngoal:=33514456) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=vjk) (binit:=9722055247665249) (lanes:=[(25130871,8),(29342651,8),(32501486,8),(32968703,8),(33288447,8),(33423119,8),(24999687,7),(29211403,7),(31317261,7)]) (by decide +kernel) (bc (vb 0xeb1041451861ec2072482892d830a34b38c3de40d44e48f4d05115525935b061466572862966f9b1717555 vkc rfl) (bc (vb 0xa70c31041451ab1c62072482972c930a34b39d3cc40d44e48f4d051155256f5d36146655e8769670531759755ad6adaade vja rfl) (bc (vb 0x270810c312b1451841c621d24b3173483873c940d44e4904cf52f5525d36146655e8769670631759555ad6adaade vja rfl) (bc (vb 0x31935a39d3de40d44e48f4e95105515925d35545a75e852b92c5af5f0571916 vfi rfl) (bc (vb 0x310721d25a2992de30b34a3893cc40d44e4a94cf5125515905d35545275685ab92c52f5705f1595916918 vfi rfl) (bc (vb 0x1251681ac1ef2052462872c830934a38b3cc40d46748e4cf5105515925d361467172976b55755855971a75575dbde vgU598 rfl) (bc (vb 0x60440850580ae02f1911d22032412822e63093473883d934b3a748a4cc50f54d58e5ab6566da73077191c4e551d9dea14595ae8a2c497 vb5 rfl) (bc (vb 0x70490ac0c81131580110d40442462972c530134339d3c230c46830b3ca50d54f52f3ce61066b57077191999a45ea25995a16 vfj rfl) (bc (vb 0x570820c312b16f1911d22042542852c630735a3883c930a3a748b30c50d56c3ce5cf6106137307719195dd9dea25a15a285e9 vgU602 rfl) vc))))))))) (by decide +kernel)
def vg2 : vg := (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x463118c050465509406036442a510040844f100072050901003420226200065408406006301840504645094000462118c00042013a8200344022510008c6401400301022225030102211607001231100700122a20032140801600086c114000102d0a800230150e0000a23d4c000231a50689002454540000846c500000822d48000022154c000030555a100231c400120010a502890110c58217010061829f0231a400880010c502130110e4809e032120808c00086d5960042052b10000086c5140002142a1060331448016040029a8600231c502130029e6010a0029e6014a0029c701230029c6010200a17c540a0000ad48090033a50689001e45033000806c500a0021fc500a0021bd48090000ad4809015c002110002852f1000500419a10040041b920051005ca00040844f10000214221060320118a000021e6014a0021bd4c090025e6054a0230555a100081bd4c0900257c540a0023954c01000068b14000a17c540a03210102050100298a800013954e010233a50609015a0022200156458210004e45a120071118408c00846c50000500082ae00700122a20070012311005000831d000086d196000a13d4c0903010222250301022116015a05a2200081984408015c002110015a00222000a1bc440800a1a40408015a002220015c002110015e002330015e0023300025d4540200966d0a9002b225068000ac660540015c002110000641a120015a0022200106418210010041a33001520582000018450330015205820002364506100146418210002e470520015e002330004641a120015a002220015c002110002c4605000038470330023047033002320506000016450210000e4501200029e6010a02a3a506090081984408,0x10000050001000006000002210000004011000000401010030000020000010000060001000005040010100004001008000020122020000002210000006400000001000005000100000600000221000300000200000100000600002800400000010a000000010a000020250000000001020100204400000000640000000025000000200500000000010a0002210000000000010201000001020100006180000221000000000001020101000080040020208000000040110000204080000000401100002040800000014000160000218000000040001200004001020000400102000040010200004001020000585002000028000800018000090000450000000040100200004010020021100000000028000801100000100000401100000041800000004180000000010a00000040110000000221000000010a0000002201480000194801000022014800004010100000010801000028000800218500010000002140000058500200000102010000010a0000001548000002010201000800202000004580000000458000000108008c00000850000100000280030000020000000221000000002140000009182000001948010001000005000100000600000580000000184000011000001001100002000001800008000180000801100002000008002100011000021001100002100021c40002000065000000202500000020640000011000001000000021200110000200000041800001000002100000058000000040011000000580000020450000000041800000204500000110000210000041800001100002000110000010002044000000000102200000010220002005000000004500000000450000000040010200018000090001800008,0x40010080004001010000004400110040044a0000320100010020002242000044000020021000400000440100000201004000000010820000400011000044001000300000200000000011200000011100200122020000040001200004011000000090a000000110a000020100400000181020900044010000004401000008028000000201004000000105800002044000000002500000100008004000040001f002024000000004500000000648000000100000c00000108200000401100000064000000214080060020448000000000206000000102010001c0010a000020004800000100210020440000000158500a00000108010002010201001000021000006400000021100000000028000800000108010004000110000802210001000002100000002120000005800000004480000000400102002011880000004001020000280008000180000a0000010a0000003d4800000458500200201548000000280040000100000a00210100050000280080000185000100202500000002000220011000021000080021200201100000000440100000000800c00200120000030000111001000011900000280040000100000903000002000300000112011000020000011004000008002100000800202000001840000021000400000a00222001140001100008002120000800212000205450000002010a0002300006800004400100000800210000004180000008002020000201020000004001100110000200000001022001100002000004400010010000021000044001000008002120000000212000080020200008002100000440010000004001100000400110023000060000100002100008000120000180000a00020102010000184000,0x21100400000440100203200204100008002100052040800000020002200021000400000201000100201004000002010800042001a000030002041000882001400000000221030102001003001200100000000a20012040800400004811000000250000002005000000802800000020250000000450500000044850000002010800000201080000004010100001c0001200008000090000458000000001020100018000080000c000130000c0001e022100000000006500000020122100000828014000004001020100008004000028004000204500000008220108002064000000204500000021c400020020640000000025000000102002880018000330000064000a00002800080000010801000025000001400020000020120000000040101000004011000110000200000800210000204020040120018000002064000000202500000004400102002045000000011004000020640000002110040000004011000020640000012001000400002988000002010a010021a50009014000200000044000100004400100031000008000802800000000002a600000022a20020012000000000800c00000401100002025000002010200000201020000000805a02000818800080004000110000200022000211004000080200008014000200001400020000002000220000400011000044010020004480810008020008000280205400140002000000041a0000140002000000440001000000102200002010200000045000000020102000230000610000440001000280205200004000110000440010000020002200004000110002802050000080201200020450000000201020000044000100004400100000822010800202500000001100400,0x20108010021100400016040a000040044f000040010100001400020000060408004006001800404604080000460018000040010080001400020000000000000010000200401000020040500002000050000200003210000100000640000000028008002100002000002010800021020028800201004000080280000000209480000021148000020450000021000001000102002880000c00017010000800402102000880010000210011020009801000080040008280160040000a00000006c5000000000a0040221000000040000a0000021c5000300206400000021e4000a0021c500030029020100002110040000000848000020250000000440011000006c500a002064000000202500000000a500090154000010002040a0000000010a000000010820050005c800040044f0000021020000022010000000210200000021100400002064000002301002100001a5000900211004000002010801000060a00000211004000221000000010000028000111006000210200208004a00202000020102000002010020040018400000840850000500002000050000200005000020000500002000000065000000211004000100002004010000200400020102200000000000001c000110001a00022000802800080081800408000000000000000000000006000330000600033000211004000010000290000201020000802000400158002000000201002001580020000100000210010041a0000140058000001000021001400080000002010200000201020000020100200002000220000201002001400020000140002000000000000000204500000210000210000000000000020102000002010020002064000002210004000080080008,0x4600180040460408004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201022020000002210004001010000400100800000000000000080001400010000280022010040000021948000221000400000000000000000000000000000000000000000000305012100000000000000000000001100002100100200298000000000000000000000000000000030020008800006d58000420509000000000000000210221000310000010040009082002310002100021020000002902014000290201200000000000008028000800000000000031200688000201022000802800080021e4000a0021a5000900000000000000000000002050d0000500419800040041b80000000000000000000000002140000603000002000021e4000a0021a50009002122054800205558000080280008002164000a000000000000006890000080280008030000020001002180000000000000022100040000000000000144408010004201a0200500000004000000000004000808000400100800040010100004000810000008000160008028000800000222210000022100014000a0000000000000000000000000000000000081984408000000000000000000000000000000014000200001400020000000000000008028008000000000000000000000000000000000044001000000000000010041800000000021200000000000000800012000000000000000000000014000800000000000000140002000004000a00000000000000000000000000000000000300202100220020120000000000000000000000000000000002102000002802002080000000000,0x4000000000400000000040000000003000000000300000000030000000003000000000300000000030000000003000000000300000000030000000003000000000400000000040000000004000000000400000000030000000004000000000400000000040000000004000000000500000000030000000003000000000300000000030000000006000000000300000000030000000004000000000400000000030000000003000000000300000000040000000004000000000400000000030000000004000000000500000000050000000004000000000500000000040000000004000000000300000000050000000003000000000600000000060000000005000000000500000000050000000004000000000400000000050000000004000000000400000000030000000003000000000500000000050000000005000000000600000000060000000004000000000500000000060000000004000000000500000000060000000005000000000500000000050000000005000000000400000000060000000006000000000500000000040000000005000000000500000000050000000005000000000600000000060000000005000000000500000000060000000003000000000400000000040000000005000000000400000000030000000003000000000600000000060000000004000000000600000000040000000004000000000400000000040000000004000000000400000000050000000003000000000400000000030000000004000000000400000000040000000004000000000400000000030000000003000000000300000000060000000006000000000300000000030000000003000000000600000000060000000003)
def ve4 : Nat → List W → Nat := vk (vck) vg2
def vd4 : vak := vj 40 127 7 vg2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK608 : vaa vgNd vg7 vd4 = true := by decide +kernel
abbrev vgP608 : List (Nat × Nat) := [(51466708717,9),(43995586352,8),(36235093287,8),(66409848336,8),(53390867744,8),(59495017184,8),(59432098448,8),(55002921312,8),(37277271370,7),(37144515594,7),(43994515248,7),(36883487376,7),(36749269344,7),(45963609737,7),(37106830345,7),(36201473286,7),(49329644816,7),(54969299264,7),(49182770693,7),(49291961888,7),(59360791168,7),(66401391638,7),(51433088204,7),(68075283660,7),(51370034334,7),(68117231056,7),(66002779952,7),(59559672816,7),(68083674848,7),(37253698880,6),(36735440202,6),(35028032515,6),(45940035200,6),(45425905289,6),(48813450518,6),(66376225808,6),(59398475920,6),(51298731148,6),(38279750732,6),(67940926604,6),(54921946188,6),(48779896357,6),(53319560224,6),(54931613792,6),(45602201584,6),(68589380800,6),(34994410498,5),(37073208328,5),(37252105536,5),(34956725249,5),(68551496862,9),(55494831213,9),(46169262075,10),(46036508315,10),(37312486763,10),(49388431159,10),(66544205616,10),(59566324720,10)]
abbrev vi0 := vfe vgNd vg7 12 [543522816,25165839,13153338000,134357344,17181464576,71307538,9144763392,2150105288,33622561,22548619268] vgP608
abbrev vcy := vfw vgNd 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12 vi0
abbrev vcz := vc7 (veh vd4 ve4) vgNd vg7 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck608_0 : ((vcy.drop 0).take 8).all vcz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck608_1 : ((vcy.drop 8).take 3).all vcz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck608_2 : ((vcy.drop 11).take 5).all vcz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck608_3 : ((vcy.drop 16).take 2).all vcz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck608_4 : ((vcy.drop 18).take 2).all vcz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck608_5 : (vcy.drop 20).all vcz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved608 : vi0.all (vc7 (veh vd4 ve4) vgNd vg7 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) = true := vis (veh vd4 ve4) vgNd vg7 63862922495 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 9 vi0 (by decide +kernel) (vbn (xs:=vcy) (p:=vcz) (d:=0) vgCheck608_0 (vbn (xs:=vcy) (p:=vcz) (d:=8) vgCheck608_1 (vbn (xs:=vcy) (p:=vcz) (d:=11) vgCheck608_2 (vbn (xs:=vcy) (p:=vcz) (d:=16) vgCheck608_3 (vbn (xs:=vcy) (p:=vcz) (d:=18) vgCheck608_4 vgCheck608_5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU608 : V vgNd vg7 [543522816,25165839,13153338000,134357344,17181464576,71307538,9144763392,2150105288,33622561,22548619268] 12 := ve (Q:=vg7) (M:=vgNd) (A:=[543522816,25165839,13153338000,134357344,17181464576,71307538,9144763392,2150105288,33622561,22548619268]) (K:=12) (target:=vg7) (ngoal:=63862922495) (m60:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820) (binit:=0x8a28a28a28e39e79e79a69a69a69a69a69a69a69a69a5965965965965965965965965965965924924924923) (lanes:=[(51466708717,9),(43995586352,8),(36235093287,8),(66409848336,8),(53390867744,8),(59495017184,8),(59432098448,8),(55002921312,8),(37277271370,7),(37144515594,7),(43994515248,7),(36883487376,7),(36749269344,7),(45963609737,7),(37106830345,7),(36201473286,7),(49329644816,7),(54969299264,7),(49182770693,7),(49291961888,7),(59360791168,7),(66401391638,7),(51433088204,7),(68075283660,7),(51370034334,7),(68117231056,7),(66002779952,7),(59559672816,7),(68083674848,7),(37253698880,6),(36735440202,6),(35028032515,6),(45940035200,6),(45425905289,6),(48813450518,6),(66376225808,6),(59398475920,6),(51298731148,6),(38279750732,6),(67940926604,6),(54921946188,6),(48779896357,6),(53319560224,6),(54931613792,6),(45602201584,6),(68589380800,6),(34994410498,5),(37073208328,5),(37252105536,5),(34956725249,5),(68551496862,9),(55494831213,9),(46169262075,10),(46036508315,10),(37312486763,10),(49388431159,10),(66544205616,10),(59566324720,10)]) (vn ve4 vgTreeOK608) (by decide +kernel) (bc (vb 0x50650880c701d1490cb08f16d24d0d62e325f34c0aa3c440144a4914e15203c35b15d26066556af6d36d47426576d084e8648597689a975c9ab77099a85b767 vgU507 rfl) (bc (vb 0x2305f0ac0e810610819b1152452912cb30c35e3903ab30244748d4e15675835ea6206526536cf70e70167062d4d884472471491755985ca1a86585686fa31 vkc rfl) (bc (vb 0x50470880e801d14905b09514b2591512e331f34c3aa3c414144a48d4e10a05655835ce4466500526cf0697425ad4de85a5e45d45709b185c5d7858aa7ad686cba2 vfi rfl) (bc (vb 0x2305f0a40e810915d19b1d511924b2512c730535e38e3c424345a48d4e11c65655815ea4a02d06e91cf1c21d31ed4cc84a5888545709b185c857aa7ad686cba2 vfi rfl) (bc (vb 0x1f0630a40e811d14919b1d514b2591512c530734c38e3c414144a48d4e11c65655835ea4606504926cf6e97421d31ed4de85a4c85945709b185c857aa7ad686cba2 vfi rfl) (bc (vb 0x2b05d09b0e81231441861c32272412ad2c731f3453cb40a4554904c946054c5ea62c6511ef6ce04d7610520537428646c885491885955ca1a91ea25856a30a31 vja rfl) (bc (vb 0x2305f0a40e810915d19b1ca1191cb1ed2c730535e38e3c440345a48d4c65205425815ea4a12d06e94cf4e555351154c8555888548709b155c557aa7ad6ba2 vfi rfl) (bc (vb 0x1f0630a40e811d14918a1d514b19916d2c530734c38e3c440145a48d4c61e05425835ea4a14506926cf6e97654131d11de85b5485945709b185c857aa7ad686cba2 vfi rfl) (bc (vb 0x110430520c111315a1d526828e2e331f2993aa3d80d704810b4e10605445463ca10256c68f6cc72574532b74d4e68546e46d071e8678706dba2f6ee716729b1c722 vb5 rfl) (bc (vb 0x2f0490920cc11315d19b1d505925728e0e330529e3873f142c09a3034c84c65442415cb04a32d38d6e94e85c27b07cf81885456455092b9aa85c8619919967df vfx rfl) (bc (vb 0x1106e0920f010314819b15524228d2e329f3593aa3d800500748b4e11605695863e736f64e00f6cc70a7444ab5ad4e68416e46d091e4e56d49da557853856ae885c72c722 vb5 rfl) (bc (vb 0x1106e0920f010116319b1c32192422ac2c830736138c3d839a48b4c95205465843e74ef38e6ea70a7687ad50f52985456455091e96555395f5176d5a96aa6a9c72b vb5 rfl) (bc (vb 0x1106e0920f01131411831d52022662ac2c730836138c3d814439a10b4c93205465853e762f38d68e6ca7257687ad6a98548a489071e6ea89f7236996dba9671c86b722 vb5 rfl) (bc (vb 0x306e0120c111315419b1c721924928e2e331f2a83aa3d84060da10b4215205445a63ca3c254f1eb6e570c74532c50d4178487247106de4274306d5a2f5518566e9b1c72d722 vb5 rfl) (bc (vb 0x906f0920cc11315d19b1d501925728e0c531f29e3873f140109a0c34c84c654426c5cb40a54d3ad6e94e85c25707cf8188548a489092b9aa85c8619919967e39a0 vfx rfl) (bc (vb 0x1104408607011309d19b1d520725728e2e331f2893aa3c302c44810a4e14605521015cb60566f5cd6cc3e87425cf56d4d88546e46d091e9a5a27869616662 vfj rfl) (bc (vb 0x110530940f010415d19b1d520125728f2e331f3422aa3c822c44334c4613e05522475e861866f24d6ca14b7496ce3ed5458466e46d091e9a561ca27869856662 vfj rfl) (bc (vb 0x1105f0a40f011315d1881952072572ad2e330434938b3c302c45b10a4c53605424c15ea62166f44d6cc16875254f6188546c691e9a5a27629856859662 vfj rfl) (bc (vb 0x405108603011309d19b1d521724728e2e331f2983aa3c304145410a4611e055222c60564d62f6e83cc74264f1ed5498483e491e9a5a27669859 vfj rfl) (bc (vb 0x1105d0940f011314419b1d522c24128f2e331f3452aa3c824744634c0a13e05525e861864d26f6cb04a74964e3ed08284366465091e9a561ca27629616659 vfj rfl) (bc (vb 0x110630a40f011315d19b2172472ad2c431f35838b3c345510a4c546054222c36a62164d4ef6e814c75264f74e60985454691e9a5a27616659 vfj rfl) (bc (vb 0x2b04408606810709d11b1d52192572922e330a35e39038342729a48d4e11cb56c4815ce2051ef2116e95c27937ed4c98488d49188df91c920a64a65a70a71 vkd rfl) (bc (vb 0x2b0550850a915d18a1c122c1972932e331b34b3a53c843144c34f4e10685475675ce60666f32d6d060d7497927d14c28437988d479e55f8dc860a64a70662a5a vh9 rfl) (bc (vb 0x2b0550850a915d18a1c12211972932e331b34b3d843144c3654c704956c4e73ce60666f32d6d060d7687927d18437888d46de8df860a64a70662a5a vh9 rfl) (bc (vb 0x2b04408704a10611d09b1cc21905728d1e32a835e3ad3c842745a4924e152c54b0455d12014af08e6e905308278f7d04c98437d58d491891f55c560a64a65a70a71 vkd rfl) (bc (vb 0x2b05509b0e910415d18c1ca2061d728d1a32853493923d84313834a54cb56c1e73ed62166f38e6d339176878f7d06078416088d46de61f8e0a64870a59662 vh9 rfl) (bc (vb 0x2305f0a40e914b19b1d52471512c330134c38d3f117044a4a54e11c256c5a75ea6206526506cf70e7681d362d4c88466c471471959a75c75d5deaaf5d7aa2a98 vke rfl) (bc (vb 0x2305f0a40e914b18a1c61ed2c330134c38d3f143045b4a54c252056c5a75ea6216526506cf70e7684d35116088556c471471959a75c75d5deaaf5d7aa2a98 vke rfl) (bc (vb 0x2b0550a30e911d14418a1cc21718628d1c529b3473923d84313814a54cb56c2273ed62164e4ef6d11d376878f7d06098438488d485e61f85c660a64630659a62 vh9 rfl) (bc (vb 0x1106c0920ef11315d1851db20625928d2df28935e38c3d701508418a4c80075423c35e702d66b4cf6cb6e93414f07ce81885a8a48909238259dc854822 vkf rfl) (bc (vb 0x2c0430520c211315d1851db20625928d2df28935e38c3d74151a54c84075513ed5ca5c166b4cf6cb6e936f4f07ce81885a8a48905639dc854816820822 vct rfl) (bc (vb 0x604409206f11301d19b1d521925728e2c930729e38c3d13c33da10a4e156c1015cb3853cf6e93e85c27b07ed4d88548a48909239a599c7df vgU549 rfl) (bc (vb 0x1106c0920ef11315d19b1c521924628d2c929f35e38c3d700301a1ca4c85075423d55e73ad00f3eb6e94cb3414f07ce8188448a48909238259dc814 vkf rfl) (bc (vb 0x306c0120c211315d19b1c521924628d2c929f35e38c3d741501a1e54c84075513ed5ca38156b6e95cb36f5f07ce8188448a48904e39dc554856860 vct rfl) (bc (vb 0x1204508409315d19b1ec20825828f2da31f3472a93d74150090a54d941e5513ed24b4c62f06cc4ca56f7eb8018438a48908639dc4e87d4816860822 vct rfl) (bc (vb 0x2406c0920df15d19b1d321925828d2d728235e38a3c941509a1cc4ed4015513a53ef0b018e6e914b0cf7eb8068448835508639dc7d4816822 vct rfl) (bc (vb 0x2406c0920df15d19b1c42192582ab2d730235e38a3c941509a48c4c15474883a53ed0b054e6e914b56f48f7cd8068538834d08639dc8147d6820822 vct rfl) (bc (vb 0x1206c0c211315d19b1c521925828d2d729f35e3a53c941501a1cc4d14ef54856d3c13f01ab6e914b34714f7ce8068448a48908239dc7d4856860 vct rfl) (bc (vb 0x1206c0c211315d1851db21925e28d2d729f3463a53c941500418c4d14ef5481ad5ca3c167056b6cb3695c76cf7ce81885a8a48906e39dc7e85547d6820822 vct rfl) (bc (vb 0x1206c0c211315d19b1c521925828d2e429f35e38c3d741501a1e54c84075513ed20123056b6e914b36f14f7ce8068448898104e39dc554856820822 vct rfl) (bc (vb 0x1206c0c211315d1851db21925e28d2e429f34638c3d74150041a54c84075513ed5ca2016704eb6cb3695ef6cf7ce81885a8896d05639dc7e8822 vct rfl) (bc (vb 0x506c08409d01314219b1da21924828f2d231f3412a93d74152c33654de4185513ed54b20624e1ab6ca4ef7f08078498a48906e39dc568814856860822 vct rfl) (bc (vb 0x2406c0920d711314519b1dd21925e28d2c229f34638a3c940808434c4d54c15510ad5e53ef64e1ab6cb5693876cf7f081885a8834d08239dc568554856820 vct rfl) (bc (vb 0x2406c0920d71131451841dd21925e2b02c231f34638a3c940809a34c4c151154756d5e53d508e6ab6cb3e93af30f7cd81885b8834d08239dc4e8854816820822 vct rfl) (bc (vb 0x1b0550ac0e910414918c1ca1c728d28535e3923d74313834a54cb56b3e75ed62164f00e6d37110287b07d06188418a48946dd7df85c8a0a6356f656662a5a vgU563 rfl) (bc (vb 0x2c0650ad0e913015d1881852192572912e331f34939038329544748d4cb4ca5424d84e736866f6ab6cf14e7417d28068448d455e8e081c861a646b185aa5b vgU565 rfl) (bc (vb 0x2a05b0920e711315f1a51d52022572842e331d35e3913c63a009a10d4e11c554e2595cf24326f21c2291e85413f05ed4d88542e42d018928a1eb18b54c1ec1d6847 vjc rfl) (bc (vb 0x1104d09211315d19b1d521925728a2e305f35e3893e102009a1074c61c55422a75c83833af5eb6e94e834157034b3d88542e490e96596c85c86da713cf9568663e23ea vgU569 rfl) (bc (vb 0x2d06b0920ec11315a19d1d521925728f2e331f35e2aa3c640209b1044e11e05452415e720e3ef08d1a82032301d14d88542e42d090984a1a918b18c1e5847 vjc rfl) (bc (vb 0x1b0650920e71131631aa1d52202572842dd31f35e3913c639909a10d4e11c554e2425cf5c35dc02b5e92e85411f022d4d88543e424928a2ef84b18c56c847 vjc rfl) (bc (vb 0x250450880c704915d0db08b07126d0962e335e3943c441f45a49150e5815d26065ef3d56e96133c26187d780c84a8108d97e89aa7dc7eb9b08618e2 vkh rfl) (bc (vb 0x50650880c701d1490cb09b17126d0d62cd2e334c3943c440144a49150e3c359f5d26066553ef6d36e97425987d781e85a8508d98289aa81c82b9b0820 vkh rfl) (bc (vb 0x80450a70c70491500cf00b04d24c01626305f35e0ea15a40444e4914e15200035815d26066186956d47136026306976ef84a8648599286a991c6ab72d6b171b922 vgU583 rfl) (bc (vb 0x80450a70c704915d0db00b07124c01625035e39426040445a49150e0035815d26064956e96136027b025782f84a8a489992886a91c92b86d91f861 vkk rfl) (bc (vb 0x50480a70c701d1490cb05b14c2710d614d15035e39416040144a49150e0c35845d26066550586d36e96427b061782f85a8a48999288aa91c92b8ad91f8a18a2 vkk rfl) (bc (vb 0x70450880dd04914f01b0ab04d24b2562e305f35016a34440344e4914e15202715815d26066576556d45d374275866d6cc84a6e46d99289a991c9af93075a7659a2767 vjd rfl) (bc (vb 0x2305f0a40dd10914f19b1eb10d24b2562c735015234440314e4914e15062715815ea6206572d56d42d374275862d6cc84a6486d99289a991c9af7709a2767 vjd rfl) (bc (vb 0x2305f0a40dd10914f18e1ca10d1cb1ed2c72d01522c440315b4914c65205425815ea6216574d56d42d37715586d660c86b6489289a991c9af93085a8659a2 vjd rfl) vc)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) vgSolved608
lemma vgU610 : V 64340623419 2701131795 [59,vd2,1090519041,2181038082,vf8,34896609312] 7 := va (Q:=2701131795) (M:=64340623419) (A:=[59,vd2,1090519041,2181038082,vf8,34896609312]) (K:=7) (target:=2701131795) (ngoal:=61639491624) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU612 : V 65535 978 vgA1 7 := va (Q:=978) (M:=65535) (A:=vgA1) (K:=7) (target:=978) (ngoal:=64557) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU614 : V vgNa 6610 vgA0 9 := va (Q:=6610) (M:=vgNa) (A:=vgA0) (K:=9) (target:=6610) (ngoal:=1041965) (m60:=0x7ffffffffffffffffffffff) (guard:=2080) (binit:=2145) (lanes:=[(982454,8),(1012223,8)]) (by decide +kernel) (bc (vb 0x2f09a0ca15d1961c12190f02862de32036339f3e442e44449c4e25885c908c4973a83254f13663e9492 vgU610 rfl) (bc (vb 0x25c29d2de30a34b38c3e940d44e48f4d04254664a842e46f4b04f1 vgU612 rfl) vc)) (by decide +kernel)
lemma vje : V 8191 1445 [519,1080,2496,73,146,4388] 8 := va (Q:=1445) (M:=8191) (A:=[519,1080,2496,73,146,4388]) (K:=8) (target:=1445) (ngoal:=6746) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma via : V 1023 241 [67,140,304,21,42] 7 := va (Q:=241) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=241) (ngoal:=782) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhh : V 4095 2255 [519,56,448,1097,146,2340] 8 := va (Q:=2255) (M:=4095) (A:=[519,56,448,1097,146,2340]) (K:=8) (target:=2255) (ngoal:=1840) (m60:=vgNb) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjf : V 1023 365 [67,140,304,533,42] 7 := va (Q:=365) (M:=1023) (A:=[67,140,304,533,42]) (K:=7) (target:=365) (ngoal:=658) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU625 : V 511 139 [67,12,176,21,298] 6 := va (Q:=139) (M:=511) (A:=[67,12,176,21,298]) (K:=6) (target:=139) (ngoal:=372) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU627 : V 255 137 [67,12,176,21,42] 5 := va (Q:=137) (M:=255) (A:=[67,12,176,21,42]) (K:=5) (target:=137) (ngoal:=118) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU629 : V 4095 1077 [519,56,1472,73,146,2340] 8 := va (Q:=1077) (M:=4095) (A:=[519,56,1472,73,146,2340]) (K:=8) (target:=1077) (ngoal:=3018) (m60:=vgNb) (guard:=2080) (binit:=2209) (lanes:=[(3949,7),(1755,6)]) (by decide +kernel) (bc (vb 0x570820c31161441851dc2062472882c94da2542dd2652a92ef vgU625 rfl) (bc (vb 0x9a0c31041571851c621d2472882ef4d629c2652a9 vgU627 rfl) vc)) (by decide +kernel)
lemma vgU631 : V 1023 225 [71,184,265,18,36] 6 := va (Q:=225) (M:=1023) (A:=[71,184,265,18,36]) (K:=6) (target:=225) (ngoal:=798) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU633 : V 2047 325 [67,140,304,533,42] 6 := va (Q:=325) (M:=2047) (A:=[67,140,304,533,42]) (K:=6) (target:=325) (ngoal:=1722) (m60:=268435455) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU635 : V 16383 2825 [519,1080,2496,4169,146,292] 8 := va (Q:=2825) (M:=16383) (A:=[519,1080,2496,4169,146,292]) (K:=8) (target:=2825) (ngoal:=13558) (m60:=35184372088831) (guard:=2080) (binit:=2145) (lanes:=[(15303,7),(16091,7)]) (by decide +kernel) (bc (vb 0xce1101521841c52062472a72c83092dc31e6652e932c671 vgU631 rfl) (bc (vb 0x9c0c31041521851c621e2472882c930a34b3da3e53272e93ec3313cd vgU633 rfl) vc)) (by decide +kernel)
lemma vgU640 : V 511 228 [3,12,48,85,170] 6 := va (Q:=228) (M:=511) (A:=[3,12,48,85,170]) (K:=6) (target:=228) (ngoal:=283) (m60:=vgNa) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU642 : V 1023 465 [7,56,73,146,292] 6 := va (Q:=465) (M:=1023) (A:=[7,56,73,146,292]) (K:=6) (target:=465) (ngoal:=558) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg3 : vg := (0x800000010000000200000004000000080000001,0x5b680000db6000016d0000036c0000051680000d86,0x28000000600000050000000c0000000280000006,0x14000000300000028000000600000001400000180,0xa0000001800000049000001240000010480000482,0x124800004920000000000000000000000000000000,0,0x200000004000000060000000c000000180000003)
def vgKey644 : Nat → List W → Nat := vk (vv) vg3
def vgTree644 : vak := vj 31 6 3 vg3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK644 : vaa 8191 3720 vgTree644 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkl : V 8191 3720 [7,56,448,585,1170,2340] 8 := ve (Q:=3720) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=8) (target:=3720) (ngoal:=4471) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5851,7),(8184,7)]) (vn vgKey644 vgTreeOK644) (by decide +kernel) (bc (vb 0x910c310415d1851c62232472882ef30925925b25f2a126b2ad331 vgU640 rfl) (bc (vb 0xd04f0910c11021431841c52062472882c929b2dd61f2a12e362b2ad2ef631 vgU642 rfl) vc)) (by decide +kernel)
lemma vib : V 127 56 [19,12,37,10] 6 := va (Q:=56) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=56) (ngoal:=71) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkm : V 1023 460 [71,184,9,274,548] 7 := va (Q:=460) (M:=1023) (A:=[71,184,9,274,548]) (K:=7) (target:=460) (ngoal:=563) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU657 : V 16383 9335 [519,1080,448,2121,4242,8484] 8 := va (Q:=9335) (M:=16383) (A:=[519,1080,448,2121,4242,8484]) (K:=8) (target:=9335) (ngoal:=7048) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU662 : V vgNa 262935 vgA3 9 := va (Q:=262935) (M:=vgNa) (A:=vgA3) (K:=9) (target:=262935) (ngoal:=785640) (m60:=0x7ffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkn : V 255 156 [19,44,69,138] 6 := va (Q:=156) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=156) (ngoal:=99) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjg : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vko : V 1023 569 [67,140,304,21,42] 7 := va (Q:=569) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=569) (ngoal:=454) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vd5 : V 1023 907 [67,12,176,277,42] 7 := va (Q:=907) (M:=1023) (A:=[67,12,176,277,42]) (K:=7) (target:=907) (ngoal:=116) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjh : V 65535 65282 vgA1 7 := va (Q:=65282) (M:=65535) (A:=vgA1) (K:=7) (target:=65282) (ngoal:=253) (m60:=vdn) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU689 : V 65535 65122 vgA1 7 := va (Q:=65122) (M:=65535) (A:=vgA1) (K:=7) (target:=65122) (ngoal:=413) (m60:=vdo) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU692 : V vgNa 1045250 vgA0 9 := va (Q:=1045250) (M:=vgNa) (A:=vgA0) (K:=9) (target:=1045250) (ngoal:=3325) (m60:=0x7ffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x25929b2dc30a34b38c3e940d44e48f4d04264674a842b46d4ae4f1 vjh rfl) (bc (vb 0x30c619c1db2192492882c730a34b3a93cc40f44e48d4d04a64674e84ab46d4ee4314914d3 vjh rfl) (bc (vb 0xeb12e1711841c52062472882c930a36738b3cc40d44e48f4d051b55c62652856961346d vgU689 rfl) (bc (vb 0x1b05909c0c11041471431c62422852c832934d3ce40a44b48c4d04264674a842b46d4ae4f1 vjh rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := va3 (Ms:=vek) (Ks:=10) (by decide +kernel) (vq rfl vky)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := va3 (Ms:=788724719) (Ks:=11) (by decide +kernel) (vq rfl vgU22)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := va3 (Ms:=937168375) (Ks:=11) (by decide +kernel) (vq rfl vgU32)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := va3 (Ms:=869216307) (Ks:=10) (by decide +kernel) (vb 54921361765476 vky rfl)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := va3 (Ms:=920350080) (Ks:=10) (by decide +kernel) (vq rfl vk4)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := va3 (Ms:=664694823) (Ks:=10) (by decide +kernel) (vb 0xb04808914c31149d4da51b5995de vk4 rfl)
abbrev vgExt2047 : List Nat := [63,4032,258048,vet,veu,vev,vfp,vg8,vij,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vaq 2047 6 vgExt2047 (fun w : Nat => if w = vew then vfp else if w = vex then vg8 else if w = vey then vij else if w = vez then 558482096648 else if w = ve0 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3505562320947,566231059,9),(2442771824640,70875348992,7),(2955670192128,138003087360,8),(2405778063360,206720466944,7),(2886933676032,687742124032,7),(3490499788800,1102195982336,7),(2611340271654,2199023263750,7),(2336471386339,2336470597763,8),(2473910864229,2473909551365,8)]) (by decide +kernel) (bc (vb 0x433253a642946a4d565b vk5 rfl) (bc (vb 0x31f36042459862566672a vav rfl) (bc (vb 0x5576dd7a57e68a88ea vgU9 rfl) (bc (vb 0x1e52a62ea49449a5995c849d74b vee rfl) (bc (vb 136843580446963421 vee rfl) (bc (vb 0x3233604244aa4e659e629654713 vav rfl) (bc (vb 0x318f1ce2d24a74e65ea vbo rfl) (bc (vb 0x8c0d31141431841c521826c2b194aa4b vjb rfl) (bc (vb 0x4c0820d31141431841d820526c2b121520898aa4b vjb rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := va3 (Ms:=25088061440) (Ks:=10) (by decide +kernel) (vb 67161870424163 vjl rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := va3 (Ms:=869219520) (Ks:=10) (by decide +kernel) (vq rfl vk7)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := va3 (Ms:=32220241950) (Ks:=10) (by decide +kernel) (vb 0x50c61a31e02212e23113d24da51b55e599 vgU84 rfl)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := va3 (Ms:=869219520) (Ks:=10) (by decide +kernel) (vq rfl vks)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := va3 (Ms:=vhn) (Ks:=10) (by decide +kernel) (vb 0x19a1d925c29e2dd494598 vgU107 rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := va3 (Ms:=vek) (Ks:=10) (by decide +kernel) (vq rfl vgU115)
abbrev vgExt3071 : List Nat := [63,4032,258048,vet,veu,vev,vfp,vg8,vij,558482096648,vfq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vaq 3071 6 vgExt3071 (fun w : Nat => if w = vew then vfp else if w = vex then vg8 else if w = vey then vij else if w = vez then 558482096648 else if w = vcf then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3368089291889,566232081,9),(2425587761152,70871154688,7),(2405505433600,137459924992,7),(226883272704,208326885376,8),(3435987148850,1099524218898,8),(3368089288753,2199589486609,8),(2405500531904,2267759518848,8),(3368076443697,3299088531473,7)]) (by decide +kernel) (bc (vb 0x5d09e0d31021431841d72182592852c632b3703b190da0ea4f vgU121 rfl) (bc (vb 0x31f36042362566672a vav rfl) (bc (vb 0x32536642a49460e64d711 vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac90a94b vdg rfl) (bc (vb 83085524992829597545 vio rfl) (bc (vb 26565069357197399721 vjq rfl) (bc (vb 0x19d1cb1d72e631a34841448d5ea487765 vi9 rfl) (bc (vb 28903563461561849322 vb2 rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := va3 (Ms:=16361779200) (Ks:=10) (by decide +kernel) (vq rfl vjl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := va3 (Ms:=255652800) (Ks:=10) (by decide +kernel) (vq rfl vgU141)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := va3 (Ms:=3994575) (Ks:=10) (by decide +kernel) (vb 13616325403992 vgU148 rfl)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := va3 (Ms:=255651855) (Ks:=10) (by decide +kernel) (vq rfl vgU160)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := va3 (Ms:=255652800) (Ks:=10) (by decide +kernel) (vb 28526638142050 vjl rfl)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := va3 (Ms:=255651855) (Ks:=10) (by decide +kernel) (vq rfl vgU169)
abbrev vgExt3583 : List Nat := [63,4032,258048,vet,veu,vev,vfp,vg8,vij,vg9,vfq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vaq 3583 6 vgExt3583 (fun w : Nat => if w = vew then vfp else if w = vex then vg8 else if w = vey then vij else if w = ve0 then vg9 else if w = vcf then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(2954944689883,6300819,10),(2416995729408,70869057536,7),(2405369118720,137457827840,7),(218157023232,208324788224,8),(2542842150912,274896781312,7),(3193316171776,556204564480,9),(2542838743053,2199040032773,7),(2611340173326,2199023263750,7),(2473904571213,2473903259909,8)]) (by decide +kernel) (bc (vb 0xb10c31041571851c622f2472882eb30934a3963cb40c46c48d4ce3949119529d3a4f vgU187 rfl) (bc (vb 0x31f36042255762566672a vav rfl) (bc (vb 0x32536641c49455760e64d72a vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac5436c684990a94b vdg rfl) (bc (vb 0x31b36741c49449555760e66572a vav rfl) (bc (vb 0x31035939341f4623aa4da51454e5a05e85276a67578188a4 vfy rfl) (bc (vb 0x20030c619b1d92dc4a74e55ea vbo rfl) (bc (vb 0x30c618f1ce2d04a74e65ea vbo rfl) (bc (vb 0x4c0820c31141531841d82052462b11ac24721520854998aa4b vjb rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := va3 (Ms:=66537652285) (Ks:=11) (by decide +kernel) (vb 4624965023713 vi6 rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := va3 (Ms:=788724719) (Ks:=11) (by decide +kernel) (vb 9148468631197 vgU233 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := va3 (Ms:=766958445) (Ks:=11) (by decide +kernel) (vq rfl vgU245)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := va3 (Ms:=67628687422) (Ks:=12) (by decide +kernel) (vb 0x1a05508409710e1411a31dd21e25b2a42e131c10a3863d24093c84a04cb5455d1622 vgU270 rfl)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := va3 (Ms:=66537656128) (Ks:=11) (by decide +kernel) (vb 31425560950753 vj0 rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := va3 (Ms:=57811402805) (Ks:=10) (by decide +kernel) (vq rfl vj1)
abbrev vgExt3839 : List Nat := [63,4032,258048,vet,veu,vev,vfp,vg8,vik,vg9,vfq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vaq 3839 6 vgExt3839 (fun w : Nat => if w = vew then vfp else if w = vex then vg8 else if w = vez then vik else if w = ve0 then vg9 else if w = vcf then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3974821576757,4861198357,10),(2542624047936,68721574144,7),(2542620640077,343597383941,7),(2840399446016,554067558400,7),(641381695488,622791229440,8),(3973932384309,1103819178005,9),(3574162522112,2199570612224,7),(3023664316444,2473907453972,7),(3367884816384,2199585292288,7),(3367875117093,3299088531461,7),(3848304328756,3298547466260,7)]) (by decide +kernel) (bc (vb 0x700820d51031441971d821925b29d2de31f3613a33e442b46f4854f19119d2a13a54 vj4 rfl) (bc (vb 0x19321725430735641562566772a vav rfl) (bc (vb 0x170980d419d1e721e25a2a52ea vee rfl) (bc (vb 0x32a36841b4a34df5a160e66570d vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac00505504608408801b0090470a190b9ca vdg rfl) (bc (vb 0x160430580d311715415566a6df7287617e986589d8da vj5 rfl) (bc (vb 0x1606a15519c1de2db4a74e95c2 vbo rfl) (bc (vb 0x2709e0dd1191554a85455815ea vb2 rfl) (bc (vb 0x1905e15b1a51ea2d54874e95c8 vbo rfl) (bc (vb 0x1909e10315d4a55a95ea686 vb2 rfl) (bc (vb 0x2909e11915d4a85065815c55ea vb2 rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := va3 (Ms:=64356089915) (Ks:=11) (by decide +kernel) (vq rfl vi6)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := va3 (Ms:=922975735) (Ks:=11) (by decide +kernel) (vq rfl vgU325)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := va3 (Ms:=vhn) (Ks:=10) (by decide +kernel) (vq rfl vgU330)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := va3 (Ms:=1005563963) (Ks:=11) (by decide +kernel) (vb 224957896700605540 vi6 rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := va3 (Ms:=64356093632) (Ks:=11) (by decide +kernel) (vq rfl vj0)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := va3 (Ms:=vek) (Ks:=10) (by decide +kernel) (vb 4624965023713 vj1 rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,vet,veu,vev,vfp,141802094852,vik,vg9,vfq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vaq 3967 6 vgExt3967 (fun w : Nat => if w = vew then vfp else if w = vey then 141802094852 else if w = vez then vik else if w = ve0 then vg9 else if w = vcf then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3972640014387,vel,10),(2542623523520,68721574016,7),(2542620639947,343597383811,7),(2817817391104,549772599296,7),(639200133120,620643745792,8),(3917023752243,1099524218899,9),(3574128443392,2199570612224,7),(3023663792154,2473907453970,7),(3367850737664,2199585292288,7),(3367841562659,3299088531459,7),(3848303804466,3298547466258,7)]) (by decide +kernel) (bc (vb 0xb00d51031441971d821925b29d2de31f3613a33e442b46f4854c64f164a7ce9119d2a13a54 vj4 rfl) (bc (vb 0x1931d725430735640a62566772a vav rfl) (bc (vb 0x170580d419d1de25a2a52ea1e7 vee rfl) (bc (vb 0x31435741342532a36860e65170d vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac00504608408800904790b9ca vdg rfl) (bc (vb 0x160580d311715431c35e41d45a7e98658a88ea vj5 rfl) (bc (vb 0x1606a16919c1de2da4a74c65c2 vbo rfl) (bc (vb 0x2705e0dd1191544a85455815ea vb2 rfl) (bc (vb 0x1905e15a1a51ea2e94874cc5c8 vbo rfl) (bc (vb 0x1905e10215d4a55a95ea646 vb2 rfl) (bc (vb 0x2905e11915d4a84c65815c55ea vb2 rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := va3 (Ms:=16361779200) (Ks:=10) (by decide +kernel) (vb 0x31049c4da51b5597a2 vjl rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := va3 (Ms:=vhq) (Ks:=10) (by decide +kernel) (vq rfl vgU350)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := va3 (Ms:=800852975) (Ks:=11) (by decide +kernel) (vq rfl vgU352)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := va3 (Ms:=801042479) (Ks:=11) (by decide +kernel) (vb 0xb0480890c714c3113cd49d4da51b5595965de6d3 vgU353 rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := va3 (Ms:=800852975) (Ks:=11) (by decide +kernel) (vb 116845109829837540 vgU356 rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := va3 (Ms:=vhq) (Ks:=10) (by decide +kernel) (vb 0x180560d411715361e65c vgU362 rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vet,veu,vev,70901047426,141802094852,vik,vg9,vfq]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vaq 4031 6 vgExt4031 (fun w : Nat => if w = vex then 70901047426 else if w = vey then 141802094852 else if w = vez then vik else if w = ve0 then vg9 else if w = vcf then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(4124139847737,568328209,9),(2542808072192,68738351104,7),(2554616348672,277042167808,7),(2542805188619,343614160899,7),(2838218407936,551920074752,7),(618799116288,618496270336,8),(3367841564899,1100065276035,8),(3848303545408,2199035839488,7),(3849125625856,2749345300480,7),(3848303542321,3298547466257,7),(3367263537379,3298543272067,8)]) (by decide +kernel) (bc (vb 0x1e0960db11915d3283a742946a48651c5815c5 vk5 rfl) (bc (vb 0x31c3564274914cd5a561765372a vav rfl) (bc (vb 0x32236041f49c4e55a761765472a vav rfl) (bc (vb 0x180570d41e72a52ea61e65d6da vee rfl) (bc (vb 0x32336041f4aa4e55a8617654713 vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac30634440500904708834340130290a9cb vdg rfl) (bc (vb 0xb04814c19104e1524e55995e965472a758 vio rfl) (bc (vb 0x2a05716918c1cb4864e85c1 vbo rfl) (bc (vb 0x2a1281694865855c161e vb2 rfl) (bc (vb 0x1e11915d4865815c55ea4a85a9 vb2 rfl) (bc (vb 0x1704b15d1942da5d95ea2e5769 vi9 rfl) vc))))))))))))
abbrev vgExt4063 : List Nat := [ve1,vfr,vha,vil,1100568592384,vew,vex,vey,vez,ve0,vcf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vaq 4063 6 vgExt4063 (fun w : Nat => if w = 63 then ve1 else if w = 4032 then vfr else if w = 258048 then vha else if w = vet then vil else if w = veu then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(4216976142359,6463430679,11),(3962822983722,71414317058,9),(3612671623168,279709745152,7),(3851563040768,551920074752,7),(3859198509056,1101661208576,7),(1661266034688,1651433799680,8),(3343256911872,2199587389440,8),(2793501097984,2199587389440,8)]) (by decide +kernel) (bc (vb 0xf110415a19b1df2212632a52e83053463873dd4084604894ca50b56758c5e960da59 vgU383 rfl) (bc (vb 0x600df1643223423aa44649c4da5295595de6a8825 vfy rfl) (bc (vb 0x31235e3934244db5a162766972a vav rfl) (bc (vb 0x32936841f48d4d35a060e65472a vav rfl) (bc (vb 0x31c3564224a85a062965372a vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac0055480966c715c8499cba0a vdg rfl) (bc (vb 0x130560980d911c15e19f1e22242692b1a4b vh8 rfl) (bc (vb 0x130560980d911c15e19f1e22242692b10050440861889caa4b vh8 rfl) vc)))))))))
abbrev vgExt4079 : List Nat := [ve1,vfr,vha,vil,vfs,vew,vex,vey,vez,ve0,vcf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vaq 4079 6 vgExt4079 (fun w : Nat => if w = 63 then ve1 else if w = 4032 then vfr else if w = 258048 then vha else if w = vet then vil else if w = vev then vfs else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(4077355533653,4315940117,10),(2818197159977,69283610625,8),(2886371377728,137457827840,7),(2611424022848,274894684416,7),(3023708106752,549772599296,7),(687382201024,687213641856,8),(3454512661568,1099528406016,7),(2611440804224,2199023264128,7),(2818316435504,2268292186128,7),(2405232017603,2336478986371,7),(2542670983171,2473917947907,7),(3455603180672,2201170740352,7),(1661266034688,1651433799680,8)]) (by decide +kernel) (bc (vb 0x570820ea10315b1841d52052592862dd31f3613a33e54264684874f1a13a14 vgU401 rfl) (bc (vb 0x180d214c1c12a535641c49459966872a74b vio rfl) (bc (vb 0x19324d35641c1945a661766872a vav rfl) (bc (vb 0x19420e31338d41b5a761766672a vav rfl) (bc (vb 0x3144275a861765172a vav rfl) (bc (vb 0x130540970d911a15d1811c42232472ac2422455480a05432466c925f26b94a9cb vdg rfl) (bc (vb 0x19428e32342a49f5a9617666711 vav rfl) (bc (vb 0xe04915a18f1c22db4a74e65ea vbo rfl) (bc (vb 42756412374586856938 vb2 rfl) (bc (vb 0x1904110815a19d4a55a65ea05e vb2 rfl) (bc (vb 0x1904110e15a31d4a55a75ea05e vb2 rfl) (bc (vb 0x2004b15a1a31c22dd4a94e65ea vbo rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac0020055480960c30066c90221819cba0a vdg rfl) vc))))))))))))))
abbrev vgExt4087 : List Nat := [ve1,vfr,vha,vhb,vfs,vew,vex,vey,vez,ve0,vcf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vaq 4087 6 vgExt4087 (fun w : Nat => if w = 63 then ve1 else if w = 4032 then vfr else if w = 258048 then vha else if w = veu then vhb else if w = vev then vfs else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3768848182656,6455043456,10),(2886371377728,137457827840,7),(2611343311616,274880004352,7),(3023827410944,549757919232,7),(687382201024,687213641856,8),(3858107727872,1099530502144,7),(2542621437955,2199023263747,7),(2818060845089,2268304769025,7),(2542625431570,2473905365010,7),(2611341713792,2199023264128,7),(2611344909440,2473905366144,7)]) (by decide +kernel) (bc (vb 0x270710970d81211631a61c12022552832c43203453863e44074484aa4c9a13a14 vgU422 rfl) (bc (vb 0x18d25336640a4dc55760e66872a vav rfl) (bc (vb 0x20e25430f3d341555762766672a vav rfl) (bc (vb 0x3273d441049c55762864d72a vav rfl) (bc (vb 0x130540970d911a15d1852232422ac0062495436c126b94b9ca vdg rfl) (bc (vb 0x31f3694224914dc55760e66872a vav rfl) (bc (vb 0x816518d00e2e748c4c65ea vbo rfl) (bc (vb 0x502a15d4865a55de6014a85d9 vb2 rfl) (bc (vb 0x211915434541d4a559e5ea5a7 vb2 rfl) (bc (vb 0xe04916618f1c22d54a74c65ea vbo rfl) (bc (vb 0x810e15429941d4a659e5ea5a7 vb2 rfl) vc))))))))))))
abbrev vgExt4091 : List Nat := [ve1,vfr,vim,vhb,vfs,vew,vex,vey,vez,ve0,vcf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vaq 4091 6 vgExt4091 (fun w : Nat => if w = 63 then ve1 else if w = 4032 then vfr else if w = vet then vim else if w = veu then vhb else if w = vev then vfs else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3230207407575,20981143,11),(3093092278314,69266841602,9),(3161811757696,137986318464,9),(3023708106752,274894692352,7),(3023827410944,549757919232,7),(824821198848,824652603392,8),(2473907818521,2199029547025,8),(2749399978021,2199576903685,8)]) (by decide +kernel) (bc (vb 0x505508e0db00a16518818121719d2932f10843913e838345a4c90525664cf5e96100584cc196147982614a59 vgU460 rfl) (bc (vb 0x600df1643103aa49c4da5285595de6a7825 vfy rfl) (bc (vb 0x1e025f2e43103aa49c4da5285595de6a7826 vfy rfl) (bc (vb 0x31135732848d4d336760e65472a vav rfl) (bc (vb 0x31c3573d14a754e62865372a vav rfl) (bc (vb 0x130540970d911a15d19f1e022326b2ac3063433c90055486c798b9ca vdg rfl) (bc (vb 0x20160980c110315e19f1e22242692b13083c740948558649c61398aa4b vh8 rfl) (bc (vb 0x30560020d911c14119f1e22242692b130938844749e1581530c66859caa4b vh8 rfl) vc)))))))))
abbrev vgExt4093 : List Nat := [ve1,137439211520,vim,vhb,vfs,vew,vex,vey,vez,ve0,vcf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vaq 4093 6 vgExt4093 (fun w : Nat => if w = 63 then ve1 else if w = 258048 then 137439211520 else if w = vet then vim else if w = veu then vhb else if w = vev then vfs else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(3162016279936,549463424,10),(2886822152448,137975824640,7),(3023708094656,274894684288,7),(3023827370624,549757911168,7),(3023963686016,824637916288,7),(3024338553344,2199570612224,7),(2474616818304,2474448519296,8),(3024474868736,2749328524288,7)]) (by decide +kernel) (bc (vb 0x280710970d811b15d1a71c12022552832c431a3453863de4074484a94c9951952953a54 vgU480 rfl) (bc (vb 0x2172d131235e3934db62666872a vav rfl) (bc (vb 0x1911d732836748d4d360e65472a vav rfl) (bc (vb 0x1d725131c3564a762865372a vav rfl) (bc (vb 12521994088 vee rfl) (bc (vb 0x1e06a14a19c1d614c4a84e75c2 vbo rfl) (bc (vb 0x1e05608c0d311416c19c1c91d82462b10da1080450c798aa4b vjb rfl) (bc (vb 0x2a10b14c11e4a75995c15a8 vb2 rfl) vc)))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vim,vhb,vfs,vew,vex,vey,vez,ve0,vcf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vaq 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = vet then vim else if w = veu then vhb else if w = vev then vfs else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(4176616882225,vfl,9),(2474224910355,274898878483,8),(3023827369994,549757911042,7),(3900635611184,1100048498704,7),(3024338550824,2199570612224,7),(2474616815658,2474448519170,8),(3024474865712,2749328523280,7)]) (by decide +kernel) (bc (vb 0x570980d31021431991dd21e25f2a32e43283693aa3f198d98e98f990 vgU494 rfl) (bc (vb 0x940d31031571991da21d2682b198aa4b vgU500 rfl) (bc (vb 0x570d131c3564a762865372a vav rfl) (bc (vb 0x11715132435e4a34ea629668714 vav rfl) (bc (vb 0x1e06a0cc19c1d64a84e75c2 vbo rfl) (bc (vb 0x1e04908c0c61140c319c1d605826c2b10d30da1080c798aa4b vjb rfl) (bc (vb 48503286905771398568 vb2 rfl) vc))))))))
abbrev vgExt4095 : List Nat := [ve1,vfr,vha,vil,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vaq 4095 13 vgExt4095 (fun w : Nat => if w = 63 then ve1 else if w = 4032 then vfr else if w = 258048 then vha else if w = vet then vil else if w = veu then 1100568592384 else if w = vev then 2266668990464 else if w = vew then 4399137296449 else if w = vex then 8798274592898 else if w = vey then 17596549185796 else if w = vez then 35193098371592 else if w = ve0 then 70386196743184 else if w = vcf then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vab (L:=[(527619416092727,7008690199,12),(529621961412152,69271028752,9),(71124664976985,137445245969,8),(282781200418913,206712078337,7),(9232032294272,281320367488,8),(70987224450259,549760009363,8),(6116595728417,619037327361,7),(71537418305562,1099517919250,8),(291714883559466,1168767983618,8),(72087548985392,1168780558352,7),(284505077735424,831076179968,7),(11084236850387,2201170740371,8),(284903300137016,3367791230992,8),(22081500611925,4402341479701,8),(286426001047552,4949949808640,6),(83631926935571,8796113993747,8),(291370751754240,9895606747136,6),(365037865403584,13194143728768,7),(96894468056448,17592190248320,8),(54426047086592,19241472360448,7),(316728739364904,35253628436480,6),(79325898564992,70375186638208,8),(83769360909523,70506199909523,8),(352119404298240,70644158955520,6),(501378154233856,79165386653696,7),(373856854429696,92363288477696,8),(521638810709376,140743930815872,9),(176540346220584,140806218317824,6),(160704791316736,140879222276352,6),(154000934567971,149534135025667,7),(299226076546304,281479271679232,6),(292476535463936,281481419169792,6),(423312538992640,281475538747392,6),(461795582279680,281475540844544,7),(296888540595392,288074193962112,7),(432108785369088,291371128717312,7),(317278505664552,316728615632896,7),(322157091487755,317758877204483,7),(442059508940852,424415783288852,7),(289207553884160,288072608514048,7),(283193525927969,281475538747393,7),(301822385872896,299623361028096,7),(291439607545874,291370585554962,7),(14018824384512,13743912132608,7),(291508327023744,291370585556096,7),(340711387222848,340711184531712,9)]) (by decide +kernel) (bc (vb 0x1705e0960eb1111501ad1f02252672a92ea3023593841711014434854e250846c48a5e13496526876e870630e78d7d55d45ef88c8e37937986dd29c8cf8db64b8e079a8df vgU608 rfl) (bc (vb 0x1c05d09e0c11021431961d72182442852c63253663a83e942e46f4b04f1 vgU614 rfl) (bc (vb 0x530a50c21031661841d62172452862e832f vje rfl) (bc (vb 0x5e0a50cc1191421831e6229271 via rfl) (bc (vb 0x210630ac0ce10f1511a01c12072662842ef28310910224b98c vhh rfl) (bc (vb 0x40470ac00e1011510452172662822ef2a13a01534c94c33a328f29490b26824c vhh rfl) (bc (vb 0x5e0970d811d1421a51e822926f4850990c61c9a8a vjf rfl) (bc (vb 0x140410960c210315719a1dc21d2652a92ef vgU629 rfl) (bc (vb 0x310410920c211014319a1dc21e2652a72e932c344 vgU635 rfl) (bc (vb 0x1d05e0970d81011421a51e822926f vjf rfl) (bc (vb 0xe05e0a50cc11914f1941e62292710d51421831201611a71e822a via rfl) (bc (vb 0x40410ac04e1071511c22232662882ef2a13a015f38328f90b265a4c vhh rfl) (bc (vb 0x3104f0910c110414715f1e122326b2ad2ef31905c0a231b32470574815d20630990aa0ba4c vkl rfl) (bc (vb 0x30630ce1021511891ec2662882ef0e13a015f90aa8c2ad vhh rfl) (bc (vb 0x1e06e09c0d31251541b10c114209f0e0128a86 vib rfl) (bc (vb 0x30460250dd10906619a1d61172542932e832f2822451d924824118424d2ac2eb2ca vje rfl) (bc (vb 0x1e06e09c0da1251541b114254454112ca06 vib rfl) (bc (vb 0x2605e0a50cc1191541831c12292712850d31425861ac1eb22f via rfl) (bc (vb 0xe0530a50d411616618f1c32062552892e832f18440705124525724826c28d2ed2cb vje rfl) (bc (vb 0x130550960d911b15c1a81e922d26e vkm rfl) (bc (vb 0x1e06e09c0c11251421b1 vib rfl) (bc (vb 0x210630ac0ce10f1511a01c12022662832ef vhh rfl) (bc (vb 0x9a0d91031661841c521d2652862eb32c36f vgU657 rfl) (bc (vb 0x1e06e09c0d11251521b10c114209d12716f vib rfl) (bc (vb 0x1705e0a50cc11915d1941e62292710da1835c51421af1ec230 via rfl) (bc (vb 0x3104f0910d911b15d19f1e122326b2ad2ef301 vkl rfl) (bc (vb 0x2f0600a30e412716a1ad1c12022612832c43263453863ec4074484b04f1 vgU662 rfl) (bc (vb 0x180680960c11251421ae1f0 vkn rfl) (bc (vb 0x180680960e412514c1ae1f02041420a100912610816da47 vkn rfl) (bc (vb 0x30410570d811e1451a51e822926f05d0d964218a1eb230ac7 vjf rfl) (bc (vb 0x904b0a10e312616d1b1 vjg rfl) (bc (vb 0x904b0a10e312616d1b102004e04338412aac6 vjg rfl) (bc (vb 0x904b0a10e312616d1b101e0594845c3129170 vjg rfl) (bc (vb 0x1605e0930d811915c1a51e82292710820040061011031ab1ee230 vko rfl) (bc (vb 0x1a0600940d712915d1861c222c2712840a301f1a50051c11aa1eb189 vd5 rfl) (bc (vb 0x1a05e0940d711815d1a51e922c2710865441020056c31b01c9 vd5 rfl) (bc (vb 0x1a0560940c50d81a51e922c27109c04159e0c20d71889c722e vd5 rfl) (bc (vb 0x200409400611a01d1a51e922c27109c5995811031ab1c91ee vd5 rfl) (bc (vb 0x1a0610820d71041a51e922c2714e31140240811031ad1f0a49 vd5 rfl) (bc (vb 0x1a0590940d711e15d1a51e922c2714830d804105f1641021aa1c7a89 vd5 rfl) (bc (vb 0x5e0930d81191421a51e8229271 vko rfl) (bc (vb 0x1a0610940d712015d1a51e922c2713443833865050150021aa9c822d vd5 rfl) (bc (vb 0x1a0410940d710215d1a51e922c271 vd5 rfl) (bc (vb 0x130550960d911b15c1a81e922d26e3063430054c264198a1891ebac7 vkm rfl) (bc (vb 0x1a0690940d710b15d1a51c122c2711021c51a6 vd5 rfl) (bc (vb 0x2e0560990e61281691811d520224329b2dc3043673853c642b46d4874f1 vgU692 rfl) vc)))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vcu vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vhi : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and,[2,7]⟩,⟨.or,[7,8]⟩,⟨.or,[0,11]⟩,⟨.or,[3,6]⟩,⟨.or,[1,14]⟩,⟨.or,[4,10]⟩,⟨.or,[14,17]⟩,⟨.or,[9,18]⟩,⟨.or,[5,16]⟩,⟨.and,[16,17]⟩,⟨.or,[15,21]⟩,⟨.and,[19,22]⟩,⟨.and,[13,20]⟩,⟨.or,[12,23]⟩,⟨.or,[24,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125341__k15_aux
theorem PEqualNP.Outside.V_meta_125341__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7010788759 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7010788759 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125341__k15_aux.vhi, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125341__k15_aux.vhi], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125341__k15_aux.lower PEqualNP.Outside.V_meta_125341__k15_aux.vgAll C hf rb hr
