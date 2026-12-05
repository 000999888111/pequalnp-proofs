import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125272__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbi : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbi k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbi k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbi k (insert z av))
def vag : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vag u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vag u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vag u (insert z av0) av)
def vfm (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbc (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vfm bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vl : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbc bop uop s z s' ∧ vl zs s'
variable {bop uop goal}
theorem vb9 {k n : ℕ} {av : Finset α} (h : vbi bop uop goal k av) (hle : k ≤ n) :
    vbi bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vb2 {k : ℕ} {av1 av2 : Finset α} (h : vbi bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbi bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va4 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vag bop uop u av0 av1) (hsub : av2 ⊆ av1) : vag bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vdh {u m : ℕ} {av0 av : Finset α}
    (hr : vag bop uop u av0 av) (hb : vbi bop uop goal m av) :
    vbi bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vb2 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcb {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av) :
    vag bop uop (u + 1) av0 av := Or.inl h
theorem vcm {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av)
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
theorem vcn {u : ℕ} {av0 av : Finset α} (h : vag bop uop u av0 av)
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
    (hr : vag bop uop u av0 s) (hs : vbc bop uop s z s') :
    vag bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va4 (vcm hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va4 (vcn hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vc2 {k : ℕ} {av : Finset α} (h : vbi bop uop goal k av) :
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
    vbi bop uop goal zs.length s := by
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
theorem v6 {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) :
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
theorem vbz (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vl bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v6 htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vc8 (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vfm bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbd : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vc8 bop uop ls s z s' ∧ vbd z zs s'
variable {bop uop goal}
theorem vn {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbd bop uop goal ls zs s) :
    vl bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbc bop uop s0 z1 s1) (h2 : vbc bop uop s1 z2 s2)
    (hnot : ¬ vc8 bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, vbc bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, vbc bop uop s0 z2 sm ∧ vbc bop uop sm z1 s2) := by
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
def v0 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbc bop uop s0 z sm ∧ v0 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v0 bop uop p s0 s1) (h2 : v0 bop uop q s1 s2) :
    v0 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v0 bop uop p s0 s1) (h2 : vbc bop uop s1 z s2) :
    v0 bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : v0 bop uop p s0 s1) (h2 : vl bop uop goal q s1) :
    vl bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : v0 bop uop p s0 s) :
    vag bop uop p.length av0 s := by
  have h0 : vag bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vag bop uop u av0 s1 → v0 bop uop p s1 s2 → vag bop uop (u + p.length) av0 s2 := by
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
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vl bop uop goal ys s') → ¬ vdp ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v0 bop uop pfx s0 s →
      vl bop uop goal sfx s →
      vbd bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vc8 bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v0 bop uop prev_rev.reverse s0 s_prev ∧ vbc bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v0 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v0 bop uop L s_cur s_prev ∧ vbc bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold v0 at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold v0 at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, vbc bop uop s_cur u sm ∧ v0 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vag bop uop prev_rev.reverse.length av0 s' :=
            va4 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vl bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbi bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbi bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vdh hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vc2 hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vl bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdp ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v0 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vc4 {k : ℕ} {av0 : Finset ℕ} (h : vbi bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbd bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vc2 h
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
lemma vfk {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vaa (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vdw (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vcx (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vv (x : ℕ) : ve x 0 = x % 64 := by rw [vcx]; simp
lemma vu (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vcx, vcx, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma var (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vby (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb3 : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
lemma vad : ∀ (L x : ℕ), x < 64 ^ L →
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
lemma vbl (K : ℕ) (lanes : List (ℕ × ℕ))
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
lemma ve5 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma ved {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma vau {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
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
lemma vfg (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vp (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v2 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbf {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vas {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vcc {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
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
        · rw [ha1, Nat.or_comm, vas (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vas (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcd {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vo M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vo M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbf hsub]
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
        vbi (bopM M') (uopM M') (target &&& M') m av := by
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
              · rw [v2, h1, Nat.or_comm, vas (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vr M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h0]; left; simp
              · rw [v2, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vp, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v2, h1, vas (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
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
        rcases vcc av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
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
        rw [hzeq, Bool.eq_iff_iff, vr, vr, vbf hsub]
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
      · rcases vcd hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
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
theorem vda (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vde {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v4 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vda, vde]
lemma v3 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vda, vde]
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
def vav (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcj (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vav M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vav, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem vb1 (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vfj (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vef (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vfj ls a b s = true := by
  unfold vfj; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vef ls a s = true := by
  unfold vef; simp only [brec]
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
theorem vbn (d : Bool) : vx d [] = 0 := rfl
theorem van (d : Bool) (w : W) (ws : List W) : vx d (w :: ws) = (wsep d w) ||| vx d ws := rfl
theorem vdu (d : Bool) (l1 l2 : List W) : vx d (l1 ++ l2) = vx d l1 ||| vx d l2 := by
  induction l1 with
  | nil => simp [vbn]
  | cons x xs ih => simp [van, ih, Nat.or_assoc]
theorem vci (d : Bool) (ws : List W) (r : ℕ) :
    (vx d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbn]
  | cons w ws ih => simp [van, ih]
def vbu (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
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
def vcv (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbu m60 ws 0 0) true (Nat.beq (vx false ws) m60)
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
theorem vdf {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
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
theorem vg0 (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vcf (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vcw (target : ℕ) (ws : List W) : vcf target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vcf]; rfl
    | cons _ _ => simp [vcf]
def vbr (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vct (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vgy (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcr (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vcv m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vx false c) m60))
    chkT
def vig (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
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
            (vcr m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcr m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcr m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vcr m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vih (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vig m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va1 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vih cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vfj ls a.tt b.tt tt)
def vf6 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vf7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vf6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vii (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vx d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcr m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vcr m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vij (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vii m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va1 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vij cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vef ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vfl (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vcf target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vf7 cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vf7 cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vx false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def ver (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcf target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbr target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vct cell target ngoal ws)
            (fun k2 _ => vfl cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb8 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vx false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vcv m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vey (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcr m60 chkT chkS next ls pz c = (vb8 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcr vb8; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vx false c) m60 <;> cases vcv m60 c <;> simp
def vbb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vfj ls a.tt b.tt tt then [] else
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
  let baseZ := Nat.lor (Nat.lor pmCut (vx d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb8 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb8 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb8 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb8 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbe (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vam (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vam cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcg (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vef ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va1 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vx d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb8 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb8 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def ve8 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    ve8 cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def ve7 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vx false st0.ws) m60 then vam cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vam cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    ve8 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vc7 {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vgv (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vih vig vbb rOfW
  simp only [vei, brec, vg0, vb1, vey]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vfj ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va1 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vc7, hd, Bool.and_assoc]
  · cases vfj ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va1 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vc7, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vf6 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbe cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vf6 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vei, brec, brec, ih, vgv, vgv]
    simp only [vbe, List.any_append]
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vf7 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vam cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vf7 cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vf6 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vei, brec, ih, bInner_eq]
    simp only [vam, List.any_append]
    cases (vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vij vii vcg
  simp only [vei, brec, vg0, vb1, vey]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vef ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va1 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vc7, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (ve8 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [ve8, List.any_append]
    cases (vcg cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem ve9 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vfl cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vcf target st0.ws || (ve7 cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vfl ve7
  simp only [vei, vb1, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vx false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va7 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vx (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vcv m60 l else true)
end FastEval
section Soundness
def vc6 (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vc6 w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vc6 w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vc6 w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vc6 w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vab {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vc6 w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vau hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vby]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := ve5 ha1 hb1
  refine ⟨h1, fun he => (vr _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vay {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v4, v3]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbm {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v4, v3]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va6 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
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
  · refine ⟨vau ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vby]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vp]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vaf ha.hb.1, fun l hl => ?_⟩
    rw [var]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ved u1 v1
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
    rw [var]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ved u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v2, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vau ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vby]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := ve5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v2]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vas (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vas (by rw [Nat.and_assoc, Nat.and_self])]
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
    dsimp only; rw [vbf (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbf (hL_sub _ hmem), hP he, Nat.xor_zero]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, var, vby]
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
lemma vdd (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma v7 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vx true ws = 2 ^ pairs.length - 1 := by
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
    rw [va6 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va6 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vaj {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vx false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v6 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vci, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbz (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdd M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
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
    have htcard := v6 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vbz (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdd M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdd M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vdd M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vbz (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdd M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vcz {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vx true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vaa, vaa]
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
      change w.s1.testBit r = true; rw [va6 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va6 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va6 (hwf w hw)] at hwr; simp [hr] at hwr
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
    rw [Nat.beq_eq, vaa]; apply Nat.eq_of_testBit_eq; intro r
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
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbu (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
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
        rw [vaa, Nat.testBit_lor, vay hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vaa, Nat.testBit_lor, vw, vbm hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vaa, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vaa, Nat.testBit_lor, vay hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [vaa, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [vaa, Nat.testBit_lor, vw, vbm hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [vaa, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, vaa, Nat.testBit_lor, vay hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vaa, Nat.testBit_lor, vw, vbm hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vcz rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [vaa, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [vaa, Nat.testBit_lor, vay hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vaa, Nat.testBit_lor, vw, vbm hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vcz rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vb1, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vcz rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vcz rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vba {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vcv (2 ^ pairs.length - 1) ws = true := by
  unfold vcv; rw [brec]
  by_cases h0 : Nat.beq (vx false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v6 h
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
lemma vbs {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbr target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vai hnd h
    simp [vbr, vb1, ha]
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
        · rcases hz.1 with he | he <;> simp [vbr, vb1, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbr, vb1, Bool.or_eq_true, Nat.beq_eq, vw]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbr, vb1, Bool.or_eq_true, Nat.beq_eq, vaa]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vai hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbr, vb1, hx, hae]
lemma vcl {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vct M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbs hnd h h1
    cases ws with
    | nil => simp [vbr] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vct, vbr] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbr, vb1, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vct, vei, vb1, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbr] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v6 h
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
            simp [vct, vb1, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vct, vei, vb1, Bool.or_eq_true, Nat.beq_eq, vw, vaa, vdw]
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
            simp only [vct, vei, vb1, Bool.or_eq_true, Nat.beq_eq, vw, vaa]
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
    have ⟨hc1, hcP⟩ := (vab hwf_w).2 l hl
    simp only [vk, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vk at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbg (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vag (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vo M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vk ws l = 32 + u + k
lemma va2 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes k pz ws)
    (htr : vl (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vj lanes.length = vj lanes.length := by
  rw [vad lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vo (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vah hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vdh hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb9 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vx d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vx d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbe, List.mem_append, List.reverse_nil, vbn, vaa, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbe, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, van, vaa, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vx d l0)) (vx d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vx d l0)) (vx d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vam cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vam, List.mem_append, List.reverse_nil, vbn, vaa, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vam, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, van, vaa, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcg cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vx d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ ve8 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, ve8, List.mem_append, List.reverse_nil, vbn, vaa, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, ve8, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, van, vaa, Nat.or_assoc] using hc
lemma vdi {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vk l1 l = vk l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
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
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := vab hwf_a
  have hbc_bl := vab hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vaf hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vau (vau hwf_a.ha.1 hwf_b.ha.1) (vaf hwf_a.hb.1)
    · exact vau (vaf hwf_a.ha.1) (vau hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, var, vby]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [var]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ved h1 h2).1
  have hadd := vb3 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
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
      rw [vdi hperm l]; simp only [vk, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vk (nw :: r) l = ve nw.c l + vk r l := by
      simp only [vk, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vcc av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcb hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [var, hboth0.1, hboth0.2]; rfl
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [var, hboth0.1, hboth0.2]; rfl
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
            · rw [v2, h1, Nat.or_comm, vas (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vr _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h0]; left; simp
            · rw [v2, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vp, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v2, h1, vas (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [var] at hpz0_eq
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
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vab hwf_a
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
      rw [vdi hperm l]; simp only [vk, List.map_cons, List.sum_cons]
    have hsum_nwr : vk (nw :: r) l = ve a.c l + vk r l := by
      simp only [vk, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vcd (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcb hr_av, ?_, by omega⟩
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
    · have hca1' : ve a.c l = 1 := by omega
      have hz_in : vo (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbf (hL_sub _ hmem)]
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
lemma ve0 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes (k + 3) pz ws)
    (hpor : vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ ve7 M (2 ^ pairs.length - 1) (vj lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbg avM_fn lanes (k + 2) c.pz c.ws ∧
        vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
    have htr_card := v6 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vad lanes.length pz hinv.1).mp (va2 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vj lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb8 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb8; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vba hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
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
              vbg avM_fn lanes (k + 2) c.pz c.ws ∧
              vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
          vdf hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vfj ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hstep_inv' : vbg avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := va2 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vad lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vad lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := vab hwf_a; have hbc_bl := vab hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (vab hwf_nw).2 j hj |>.1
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
          simp [r, vdu, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbb M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) r post isOr := by
          unfold vbb
          have hpor' : vfj ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vw, vaa, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vw, vaa, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va1 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vw, vaa, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vx d l0)) (vx d l1)) (vx d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vx d r := by
            rw [hbase_cut, vaa, Nat.or_comm]; cases d <;> rfl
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
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vw, vaa, vdw] using hbase_eq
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
              rw [Nat.beq_eq, vaa, ← hcut, van, van]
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
              rw [Nat.beq_eq, vaa, ← hcut, van, van]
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
      unfold ve7; simp only [vgy]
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
        obtain ⟨l0, l1, post, hws | hws⟩ := vfk hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vfg M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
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
        obtain ⟨l0, l1, post, hws | hws⟩ := vfk hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v7 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vfg M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v7 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va1 M z ws = true :=
        vdf hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vef ls a.tt z = true := porOk1_of ls a.tt z (by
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
        rw [vad lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vad lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := vab hwf_a
          have hsa := vi lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : vx true cws = m60 := v7 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vx true l0)) (vx true post) = vx true r := by
        simp [r, vdu]
      have hun : ⟨z, cpz, cws⟩ ∈ vcg M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vx true l0)) r post := by
        unfold vcg
        have hpor' : vef ls a.tt (Nat.xor M a.tt) = true := by simpa [vdw, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va1 M (Nat.xor M a.tt) ws = true := by simpa [vdw, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vx true l0)) (vx true post)) a.s1 = wsep true nw ||| vx true r := by
          rw [hbase_cut, vaa, Nat.or_comm]; rfl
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ ve8 M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ ve8 M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold ve7; simp only [vgy]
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
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbg avM_fn lanes k pz ws →
      vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      ver M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [ver, vcw, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbs hnd (vn hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcl hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vn hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vfl M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (ver M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws = true
        have hst := ve9 M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (ver M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vcw, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := ve0 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vao (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vao tt rest
def vap (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vap tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vc6 (vao tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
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
    vc6 (vap tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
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
lemma vdq {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vk ws l ∧ vk ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vk, vcx], by simp [vk]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vab hwf_w
    have hadd := vb3 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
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
def vg : ℕ := 2307936689
lemma vfh : vd = 2 ^ NM - 1 := by decide +kernel
lemma vac (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vfh, Nat.testBit_two_pow_sub_one]
def vf5 : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdc : List (List Bool) := vf5.map oneRow
def vbw : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbw.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vcq (M k : ℕ) : Prop := ¬ vbi (bopM M) (uopM M) (vg &&& M) k (avM M)
def vdt (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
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
def va9 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va9 xs acc else va9 xs (x :: acc)
lemma vdo {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vdt M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vdt at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vw, vaa, vdw] at h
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
  rw [beh, vda, getD_map_row]
theorem veh {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem veg {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem vee (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vf1 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vae, vae, vee]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (veh h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [veg (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vae, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (veh h)]; exact hi)
  · rw [veg (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vae, veg (by omega)]; rfl
lemma vfi {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vac]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vf9 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vac]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vf2 (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vce {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vae, vee]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (veh h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vo vd av (beh W i))
    (g : Gate) (hg : vf2 g) :
    ∃ z, (vo vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [vac]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [vac]; simp; omega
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
      intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vce hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vce hl hN _ _ ?_⟩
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
    · refine ⟨beh W i &&& beh W j, ?_, vce hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vfi (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vfi (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vce hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vf9 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vf9 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vae, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vce hl hN _ _ ?_⟩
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
def vej (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vej gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vej]
  | cons g gs ih => intro W; show vej gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vf2 g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vo vd av (beh W i)) → ∀ o, beh (vej gs W) o = vg →
      vbi (bopM vd) (uopM vd) vg gs.length av := by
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
        · rw [vf1 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vo vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vf1 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vo vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vf1 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdc.length = NM := by decide +kernel
lemma vgx : ∀ w ∈ vdc, w.length = 12 := by decide +kernel
lemma vb7 : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdc i
    Nat.beq x 0 || Nat.beq x vd || (vbw.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vf5.map (fun p => (2307936689 : ℕ).testBit (6 * p.1.val + p.2.val))) = vg := by decide +kernel
def vat (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vat i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vat]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vat, if_pos h] using h
    · simp only [vat, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vat, if_pos h] using h.symm
    · simp only [vat, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vat
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vm : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vat i j (vm xs w)
def vch : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vch xs)
theorem vaw (xs : List (Nat × Nat)) (w k : Nat) :
    (vm xs w).testBit k = w.testBit (vch xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vm xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vch xs).surjective k
  simpa only [vaw] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a &&& b) = vm xs a &&& vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vaw, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a ||| b) = vm xs a ||| vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vaw, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vm xs (a ^^^ b) = vm xs a ^^^ vm xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vaw, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vm xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vaw]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbi (bopM m) (uopM m) g k s →
    vbi (bopM (vm xs m)) (uopM (vm xs m))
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
def vbh (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def vdg : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vdg xs (am / 2) else vdg xs (am / 2)
def inpA (am : ℕ) : List ℕ := vdg vbw am
theorem subRefute_of_all {M k : ℕ} (h : vbh M vbw k) : vcq M k := h
def vdb (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdb M A K []) :
    vbh M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vc4 hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vc9 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbk (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vav M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va9 raw []).map (mkW pairs lanes)
def vcu (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vav M target (List.range NM)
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
  inpw.all (vdt M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vdn (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vav M target (List.range NM)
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
    vcu M target ngoal m60 guard binit K lanes inpw A =
      (vdn M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdt M (vav M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcs : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va9 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va9]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va9, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va9, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vc3 : ∀ (xs acc : List ℕ), acc.Nodup → (va9 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va9]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va9, if_pos hc]; exact ih acc h
    · rw [va9, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vcy (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbk M target lanes A).map W.tt =
      va9 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vez {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vdt M pairs lanes (mkW pairs lanes y) = true := by
  have e : vdt M pairs lanes (mkW pairs lanes y) =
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
theorem vb0 {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbk M target lanes A) :
    ∃ x ∈ A, w = mkW (vav M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbk, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vcs _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vdn M target ngoal m60 guard binit K lanes = true) :
    vcu M target ngoal m60 guard binit K lanes (vbk M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcy]; exact vc3 _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vb0 hw
    exact vez (by rw [vw, vw, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbk M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcy]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcs _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vb0 hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vfn : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vfn n (Nat.div h 4096)
abbrev vgb (h : ℕ) : List (ℕ × ℕ) := vfn 96 h

theorem vbq : ∀ (L : List ℕ) (am : ℕ), (vdg L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vdg]
    split_ifs
    · exact (vbq xs (am / 2)).cons₂ x
    · exact (vbq xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbw.map (· &&& vd)).Nodup := by decide +kernel
def vgw (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vaz {Ms Ks K m : ℕ} (h : vgw Ms Ks K (inpA m) = true) (hL : vbh Ms (inpA m) Ks) :
    vdb vd (inpA m) K (inpA m) := by
  unfold vgw at h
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
        (· &&& vd)).Sublist (vbw.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbq vbw m)).map _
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
  have hb2 := vb9 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vcu M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbh p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vc9 M req l && va7 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbd (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    vdb M A K req := by
  unfold vcu at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdw,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vav M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vdo (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v6 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbl K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdq hwf_l (by omega)
  have hsub_bi := vi lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
      have h1 := v7 hpairs hwf_l htr'
      rw [hl, vbn] at h1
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
              rw [Nat.testBit_land, vac] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vac] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vav, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va7 m60 guard binit K l = true := by
    unfold va7
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v7 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc9 M req l = true := by
    simp only [vc9, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc9 M req l && va7 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vav vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vdn vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbk vd vg [] vbw).sublists.filter (va7 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vdb vd (inpA m) K (inpA m)) : vbh vd vbw K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbw) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va7 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbk vd vg [] vbw).sublists.filter (va7 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vb0 (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vw, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vw, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdb vd (inpA a) 14 (inpA a)
def vf8 : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vf8,root a):vcq vd 14 :=
 subRefute_of_all (coverTop (masks:=vf8) (by decide +kernel) ha)
theorem refute_core (main_refute:vcq vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vf2 g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2307936689 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vo vd (avM vd) (beh vdc i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdc i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdc i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vgx (Nat.le_of_not_lt h))
  have hfin : beh (vej C.gates vdc) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdc; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb9 (to_buildM C.gates hF vb7.1 vb7.2.1 12 vdc (avM vd) vgx hX_len hinv C.output hfin) hs
  rw [← vb7.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vcq vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (2307936689 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125272__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125272__k15_aux
namespace PEqualNP.Outside.V_meta_125272__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vfm (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vfm (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vfm (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vp,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v2,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbf sub,hx,Finset.mem_singleton.mp hm]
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
def Y (j:Nat):Nat:=2307936689+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vfh,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=2307936689 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=2307936689+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vq (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vec (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va3 {M K : ℕ} {A : List ℕ} (h : vec Q M A K []) :
    vq Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vc4 hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va0 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vav M target (List.range NM)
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
  inpw.all (vdt M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc9 M req l && va7 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !ver M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vec Q M A K req := by
  unfold va0 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdw,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vav M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vdo (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v6 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbl K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdq hwf_l (by omega)
  have hsub_bi := vi lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
      have h1 := v7 hpairs hwf_l htr'
      rw [hl, vbn] at h1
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
              rw [Nat.testBit_land, vac] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vac] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vav, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va7 m60 guard binit K l = true := by
    unfold va7
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v7 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc9 M req l = true := by
    simp only [vc9, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc9 M req l && va7 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !ver M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vca (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vc9 M [] l && p l) = L.filter p := by
  have h : (fun l => vc9 M [] l && p l) = p := by
    funext l; simp [vc9]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va7 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !ver M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K := by
  refine va3 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vca]; exact hRoots
def vbx (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vav M target (List.range NM)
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
    va0 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbx Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdt M (vav M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc1 {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbx Q M target ngoal m60 guard binit K lanes = true) :
    va0 Q M target ngoal m60 guard binit K lanes (vbk M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcy]; exact vc3 _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vb0 hw
    exact vez (by rw [vw, vw, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbk M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcy]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vcs _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vb0 hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbx Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : (((vbk M target lanes A).sublists.filter (va7 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !ver M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K :=
  prove_submatAV (vc1 hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125272__k15_aux
namespace PEqualNP.Outside.V_meta_125272__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbi (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vm (vgb code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vgb code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vl (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vif (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vif d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vif,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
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
 exact l (vb9 hb (by omega))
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
end PEqualNP.Outside.V_meta_125272__k15_aux
namespace PEqualNP.Outside.V_meta_125272__k15_aux
abbrev vdx:=Nat × Nat × List Nat
def vg1 (M T:Nat) (b:vdx):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vq T b.1 b.2.2 b.2.1
def vf3 (M T:Nat) (b:vdx):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vav m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbx T m t (m ^^^ t) q 0 0 k [] &&
 (((vbk m t [] b.2.2).sublists.filter (va7 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !ver m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vdx} (h:vf3 M T b=true):vg1 M T b:=by
 simp only [vf3,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vdx) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vl (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vdx} (h:vg1 M T b):Safe M T (evB b):=by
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
  exact hb (vb9 hv (by omega))
inductive va5 where
| leaf : vdx → va5
| branch : Nat → va5 → va5 → va5
def vax (M T:Nat):va5 → Bool
| .leaf b => vf3 M T b
| .branch _ l r => vax M T l && vax M T r
def vgl (x:Nat):va5 → vdx
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vgl x l else vgl x r
lemma goodPick {M T} (t:va5) (x:Nat) (h:vax M T t=true):vg1 M T (vgl x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vax,Bool.and_eq_true] at h
  simp only [vgl];split
  · exact il h.1
  · exact ir h.2
def vhe : va5 → List vdx
 | .leaf x => [x]
 | .branch _ a b => vhe a ++ vhe b
def vhf (f: vdx → Nat) (l:List vdx):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vdj (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcf target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbr target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vct cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vfl cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbg avM_fn lanes k pz ws →
      vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdj f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vai hnd hpor
    simp [vdj, vcw, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbs hnd (vn hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcl hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vn hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vfl M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdj f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vn hpor) hle]
        dsimp only
        have hst := ve9 M target (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)
          (vdj f M target (M ^^^ target) (2 ^ pairs.length - 1) (vj lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vcw, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := ve0 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc9 M req l && va7 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdj f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vec Q M A K req := by
  unfold va0 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vw, vdw,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vav M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcj M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    vdo (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vn hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v6 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbl K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdq hwf_l (by omega)
  have hsub_bi := vi lanes.length (vy K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbg (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
      have h1 := v7 hpairs hwf_l htr'
      rw [hl, vbn] at h1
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
              rw [Nat.testBit_land, vac] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, vac] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vav, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va7 m60 guard binit K l = true := by
    unfold va7
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vw]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v7 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vaj hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc9 M req l = true := by
    simp only [vc9, List.all_eq_true, vw, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc9 M req l && va7 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdj f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va0 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va7 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdj f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K := by
  refine va3 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vca]; exact hRoots
theorem vh {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbx Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vq Q p.1 A (p.2 - 1))
    (hRoots : (((vbk M target lanes A).sublists.filter (va7 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdj f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vq Q M A K :=
  prove_submatAVX safe (vc1 hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125272__k15_aux
namespace PEqualNP.Outside.V_meta_125272__k15_aux
section
variable {Q:Nat}
end
def vd9 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vd9 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vd9 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vd9 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vd9 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vei,vw] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vf m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vb1,vf]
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
def vco (t:va5) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vgl x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vz {M T} {t:va5} (key:Nat → List W → Nat) (h:vax M T t=true):
 Safe M T (vco t key):=by
 intro k ws zs nd tr hl
 unfold vco
 rw [vei]
 cases Nat.beq (key k ws) 0
 · let b:=vgl (key k ws) t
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
def vga (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vgz (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vga (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:va5):Nat → List W → Nat:=
 let a:=vhe t
 let col:=fun (i:Nat)=>vhf (fun b=>b.2.2.getD i 0) a
 stT (vhf (fun _=>1) a) fun rep=>
 stT (vhf Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vhf (fun b=>b.2.1) a) fun k=>vgz rep m p q r s t k
end PEqualNP.Outside.V_meta_125272__k15_aux

namespace PEqualNP.Outside.V_meta_125272__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgA2 : List Nat := [65551,131312,265984,585728,1052945,2105890,4211780,8423560]
abbrev vgA3 : List Nat := [15,240,3840,4369,8738,17476]
abbrev vgA4 : List Nat := [15,240,3840,61440,69905,139810,279620]
abbrev vgA5 : List Nat := [15,240,3840,4369,9284,18568]
abbrev vgA6 : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev vgA7 : List Nat := [4111,8432,20224,33041,66082,132164,264328]
abbrev vgN8 : Nat := 1048575
abbrev vgN9 : Nat := 68719476735
abbrev vgNa : Nat := 620756992
abbrev vgNb : Nat := 34905131040
abbrev vgNc : Nat := 33554431
abbrev vgNd : Nat := 4295102592
abbrev vgNe : Nat := 1074791425
abbrev vgNf : Nat := 8521760
abbrev vdl : Nat := 16777215
abbrev vds : Nat := 10223616
abbrev vdy : Nat := 34359738367
abbrev vdz : Nat := 10097873
abbrev vd0 : Nat := 16515072
abbrev vd1 : Nat := 1056964608
abbrev vd2 : Nat := 67645734912
abbrev vd3 : Nat := 1090785345
abbrev vd4 : Nat := 2181570690
abbrev vd5 : Nat := 4363141380
abbrev vd6 : Nat := 8726282760
abbrev vd7 : Nat := 17452565520
abbrev vd8 : Nat := 68719476799
abbrev vel : Nat := 4294967295
abbrev vem : Nat := 134222848
abbrev ves : Nat := 4294983684
abbrev vet : Nat := 69810262081
abbrev veu : Nat := 1134416758816
abbrev vev : Nat := 137438957504
abbrev vew : Nat := 1167157362688
abbrev vfe : Nat := 1152921504606846975
abbrev vfo : Nat := 4294971520
abbrev vfp : Nat := 139620524162
abbrev vfq : Nat := 567208379408
abbrev vfr : Nat := 274878164992
abbrev vfs : Nat := 550812778496
abbrev vf4 : Nat := 9223372036854775807
abbrev vgm : Nat := 36028797018963967
abbrev vgn : Nat := 2233928386592
abbrev vgo : Nat := 17179934736
abbrev vgp : Nat := 279241048324
abbrev vgq : Nat := 283604189704
abbrev vgr : Nat := 549772328960
abbrev vgs : Nat := 274894422016
abbrev vhg : Nat := 18446744073709551615
abbrev vhh : Nat := 18014398509481983
abbrev vgFullK : Nat := 14
abbrev vdr := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vdr) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vcp (d K : Nat) (A : List Nat) (L : List vdr) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v5 {d : Nat} {A : List Nat} {L : List vdr}
    (checked : vcp d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcp,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vif
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma v9 {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vek (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vav M T (List.range NM)).length-1
  let guard := vj L.length
  let init := vy K L
  (((vbk M T L A).sublists.filter (va7 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vc0 (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (ve7 M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !ver M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem ve6 (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vcf target s.ws) = true)
    (h2 : (L.flatMap (ve7 cell m60 guard (k + 2))).all
      (fun (s : St) => !vdj f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdj f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vfl cell target m60 guard (k + 2) (vdj f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vfl cell target m60 guard (k+2) (vdj f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [ve9]
  have hng : vcf target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (ve7 cell m60 guard (k + 2) s).any (fun c => vdj f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (ve7 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vbv (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdj f M T (M^^^T) bits guard K s.ls s.pz s.ws
def veb (f : vdx → Nat) (entries : List vdx) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def v8 (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vga (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vdk (tree : va5) : Nat → List W → Nat :=
  let a := vhe tree
  let col := fun i => veb (fun b => b.2.2.getD i 0) a
  stT (veb (fun _ => 1) a) fun rep =>
  stT (veb Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (veb (fun e => e.2.1) a) (v8 rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vb2 trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vaq {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 37590282275 2155876385 [35,143360,9175040,1074008065,2148016130] 8 := va (Q:=2155876385) (M:=37590282275) (A:=[35,143360,9175040,1074008065,2148016130]) (K:=8) (target:=2155876385) (ngoal:=35434405890) (m60:=vdy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU2 : V 37590282240 2155876352 [143360,9175040,1074008064,2148016128] 7 := va (Q:=2155876352) (M:=37590282240) (A:=[143360,9175040,1074008064,2148016128]) (K:=7) (target:=2155876352) (ngoal:=35434405888) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU4 : V 45812809770 2290090016 [42,11010048,704643072,2181562370,8726249480] 8 := va (Q:=2290090016) (M:=45812809770) (A:=[42,11010048,704643072,2181562370,8726249480]) (K:=8) (target:=2290090016) (ngoal:=43522719754) (m60:=vel) (guard:=32) (binit:=32) (lanes:=[(45801799722,8)]) (by decide +kernel) (bc (vb 0x540d315831c35a45e7a2 vgU2 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU6 : V 41876090919 2147504161 [39,159744,1073745921,2147491842,ves] 8 := va (Q:=2147504161) (M:=41876090919) (A:=[39,159744,1073745921,2147491842,ves]) (K:=8) (target:=2147504161) (ngoal:=39728586758) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(40802344998,8)]) (by decide +kernel) (bc (vb 23654005581346721 vgU2 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU9 : V 46903590912 2306867200 [11272192,721420288,1090781184,2181562368,8726249472] 8 := va (Q:=2306867200) (M:=46903590912) (A:=[11272192,721420288,1090781184,2181562368,8726249472]) (K:=8) (target:=2306867200) (ngoal:=44596723712) (m60:=vel) (guard:=32) (binit:=32) (lanes:=[(38177341440,8)]) (by decide +kernel) (bc (vb 13307847774 vgU2 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vff : V 46903590955 2306867233 [43,11272192,721420288,1090781185,2181562370,8726249480] 10 := va (Q:=2306867233) (M:=46903590955) (A:=[43,11272192,721420288,1090781185,2181562370,8726249480]) (K:=10) (target:=2306867233) (ngoal:=44596723722) (m60:=vfe) (guard:=vgNf) (binit:=8788065) (lanes:=[(38177341475,9),(45812809770,9),(46892318763,9),(46903590912,9)]) (by decide +kernel) (bc (vb 13307847774 vgU0 rfl) (bc (vaq rfl vgU4) (bc (vb 0x8431935a39c45e822 vgU6 rfl) (bc (vaq rfl vgU9) vc)))) (by decide +kernel)
lemma vex : V 9963942 9437600 [38,9961472,524418,1048836] 7 := va (Q:=9437600) (M:=9963942) (A:=[38,9961472,524418,1048836]) (K:=7) (target:=9437600) (ngoal:=526342) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU13 : V 12061614 9437600 [46,12058624,524418,1048836,2097672] 8 := va (Q:=9437600) (M:=12061614) (A:=[46,12058624,524418,1048836,2097672]) (K:=8) (target:=9437600) (ngoal:=2624014) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(9963942,8)]) (by decide +kernel) (bc (vaq rfl vex) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vik : V 749734700 143655200 [44,11534336,738197504,68157700,136315400] 8 := va (Q:=143655200) (M:=749734700) (A:=[44,11534336,738197504,68157700,136315400]) (K:=8) (target:=143655200) (ngoal:=606079500) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(738200364,8)]) (by decide +kernel) (bc (vb 0x940d315822025f2e431c35b45e vgU2 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vg7 : V 783813550 143655328 [46,12058624,771751936,34078850,68157700,136315400] 10 := va (Q:=143655328) (M:=783813550) (A:=[46,12058624,771751936,34078850,68157700,136315400]) (K:=10) (target:=143655328) (ngoal:=640158222) (m60:=vfe) (guard:=vgNb) (binit:=35995916450) (lanes:=[(9963942,8),(704645802,8),(12061614,9),(749734700,9),(715655850,9),(783813504,9)]) (by decide +kernel) (bc (vaq rfl vex) (bc (vb 0x540d31581e025f2e431c35a45e vgU2 rfl) (bc (vaq rfl vgU13) (bc (vaq rfl vik) (bc (vb 8055562980 vgU4 rfl) (bc (vb 0x940da14821825e55b vik rfl) vc)))))) (by decide +kernel)
lemma vgU20 : V 630607909 26234913 [37,151552,vgNa,17043457,68173828] 8 := va (Q:=26234913) (M:=630607909) (A:=[37,151552,vgNa,17043457,68173828]) (K:=8) (target:=26234913) (ngoal:=604372996) (m60:=vdy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey21 : Nat → List W → Nat := v8 0x10000000200000004000000080000001 0x51450000a0002809450000028a000005140000 0x50000800020010400000208000001040000 0x41040000a00000014500000280000005000000 0x50000000000000094000000000000000000000 0 0 0x40000000600000010000000180000003
def vgTree21 : va5 := (.branch 62 (.branch 31 (.leaf (85196800,3,[17039360,83886080])) (.leaf (85196800,3,[68157440,83886080]))) (.branch 93 (.leaf (622067712,4,[68157440,85196800,vgNa])) (.branch 124 (.leaf (83886400,3,[67109120,83886080])) (.leaf (85217280,4,[20480,68173824,83886080])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK21 : vax 630610240 26235136 vgTree21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgt : V 630610240 26235136 [2368,151552,vgNa,17043520,68174080] 8 := vh (Q:=26235136) (M:=630610240) (A:=[2368,151552,vgNa,17043520,68174080]) (K:=8) (target:=26235136) (ngoal:=604375104) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (vz vgKey21 vgTreeOK21) (by decide +kernel) (vc) (by decide +kernel)
lemma vck : V 9850917 9457697 [37,151552,266241,1064964] 7 := va (Q:=9457697) (M:=9850917) (A:=[37,151552,266241,1064964]) (K:=7) (target:=9457697) (ngoal:=393220) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU23 : V 9853285 9457953 [37,2368,151552,266305,1065220] 8 := va (Q:=9457953) (M:=9853285) (A:=[37,2368,151552,266305,1065220]) (K:=8) (target:=9457953) (ngoal:=395332) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(9850917,8)]) (by decide +kernel) (bc (vaq rfl vck) vc) (by decide +kernel)
lemma vgU24 : V 9701733 9437473 [37,2368,262209,1048836] 6 := va (Q:=9437473) (M:=9701733) (A:=[37,2368,262209,1048836]) (K:=6) (target:=9437473) (ngoal:=264260) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh9 : V 630456357 26214433 [37,vgNa,17039361,68157444] 6 := va (Q:=26214433) (M:=630456357) (A:=[37,vgNa,17039361,68157444]) (K:=6) (target:=26214433) (ngoal:=604241924) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vfy : V 630458725 26214689 [37,2368,vgNa,17039425,68157700] 8 := va (Q:=26214689) (M:=630458725) (A:=[37,2368,vgNa,17039425,68157700]) (K:=8) (target:=26214689) (ngoal:=604244036) (m60:=vgN9) (guard:=2080) (binit:=2145) (lanes:=[(9701733,7),(630456357,7)]) (by decide +kernel) (bc (vaq rfl vgU24) (bc (vaq rfl vh9) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vil : V 630610277 26235169 [37,2368,151552,vgNa,17043521,68174084] 10 := va (Q:=26235169) (M:=630610277) (A:=[37,2368,151552,vgNa,17043521,68174084]) (K:=10) (target:=26235169) (ngoal:=604375108) (m60:=72057594037927935) (guard:=vgNf) (binit:=8788065) (lanes:=[(630607909,9),(630610240,9),(9853285,9),(630458725,9)]) (by decide +kernel) (bc (vaq rfl vgU20) (bc (vaq rfl vgt) (bc (vaq rfl vgU23) (bc (vaq rfl vfy) vc)))) (by decide +kernel)
lemma via : V 44722028585 159383585 [41,10747904,687865856,1090781185,8726249480] 7 := va (Q:=159383585) (M:=44722028585) (A:=[41,10747904,687865856,1090781185,8726249480]) (K:=7) (target:=159383585) (ngoal:=44562645000) (m60:=vdy) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey32 : Nat → List W → Nat := v8 0x80000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1998000070770001dc1c0002c0c0000001d80000e0e000154540003c1fc00005150000ee6e0000e0ee000198180005500000066000001baba00003574000181980000a0a0001c0dc0000c0c000000198000303300006060000000cc000303300006060 0x180000000070000001c00004040000000580000202000014000000003c000011100000e000000000e000000180000500000022000000001a000000340000001800002020000001c00004040000000180000003000040400000000c000000300002020 0x111000003033000044040000c0c00000008800004040000141400004044000050000000e0e00002022000088080001100000060000000222200000444000080880000a00000040440000c0000000008800020220000600000000088000101100006000 0x1800000060660000dc0c0002c000000001980000e00000044440000c0cc000050500002222000040440001800000000000000000000009a88000035100001800000000000000c0cc000000000000000000030000000000000000000000300000000000 0x70000001c00000000000000000000000000000140000001011000000000000444400008088000000000000000000000000001a000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000 0x3c00000000000000e0000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2000000060000000a000000100000002000000040000000a0000001c0000002000000070000000c000000100000001800000030000000a000000100000002000000030000000a0000000c000000180000004000000060000000c000000200000003
def vgTree32 : va5 := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (24672,3,[8224,24576])) (.branch 62 (.leaf (24678,4,[6,8226,24576])) (.leaf (51,3,[3,34])))) (.branch 124 (.leaf (12336,3,[8224,12288])) (.branch 155 (.leaf (12339,4,[3,8226,12288])) (.leaf (51,3,[3,17]))))) (.branch 279 (.branch 217 (.leaf (12336,3,[4112,12288])) (.branch 248 (.leaf (57454,5,[14,8226,24678,57344])) (.leaf (2570,3,[514,2560])))) (.branch 341 (.branch 310 (.leaf (12339,4,[3,4113,12288])) (.leaf (3421,4,[13,273,3396]))) (.branch 372 (.leaf (56669,5,[13,4369,19780,53248])) (.leaf (26112,3,[8704,24576])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (43520,3,[2560,8704])) (.branch 465 (.leaf (26118,4,[6,8706,24576])) (.leaf (28791,6,[7,4113,8226,16452,28672])))) (.branch 527 (.leaf (61038,7,[3584,3598,8738,17476,57344])) (.branch 558 (.leaf (2602,4,[546,2560,2570])) (.leaf (61567,7,[15,4113,12339,16452,61440]))))) (.branch 682 (.branch 620 (.leaf (43562,5,[2560,2570,8738,40960])) (.branch 651 (.leaf (3598,4,[514,1028,3584])) (.leaf (59,4,[11,17,51])))) (.branch 744 (.branch 713 (.leaf (45104,4,[4112,12336,45056])) (.leaf (60942,5,[14,8706,28166,57344]))) (.branch 775 (.leaf (28791,6,[7,12339,24678,28672])) (.leaf (13104,4,[768,8736,12288])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK32 : vax 65535 11350 vgTree32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU32 : V 65535 11350 [15,3840,61440,4369,8738,17476] 10 := vh (Q:=11350) (M:=65535) (A:=[15,3840,61440,4369,8738,17476]) (K:=10) (target:=11350) (ngoal:=54185) (m60:=vf4) (guard:=133152) (binit:=141474) (lanes:=[(3003,8),(48048,8),(61695,8)]) (vz vgKey32 vgTreeOK32) (by decide +kernel) (bc (vb 0xe04d0890d212015f18f1e40942532952d80470080613cc0c22433c41453c1 vgU2 rfl) (bc (vb 0x70480890cc12015f00f0640942532950d830e0213d23c2243145 vgU2 rfl) (bc (vb 0x130590810df11815e1861e42072542952cd2d635c3843e244212144836020e38520f3d2 via rfl) vc))) (by decide +kernel)
lemma vim : V 39738298405 9457697 [37,151552,9699328,1074008065,4296032260] 7 := va (Q:=9457697) (M:=39738298405) (A:=[37,151552,9699328,1074008065,4296032260]) (K:=7) (target:=9457697) (ngoal:=39728840708) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vin : V 31625170944 151015424 [486539264,31138512896,1090523136,4362092544,8724185088] 6 := va (Q:=151015424) (M:=31625170944) (A:=[486539264,31138512896,1090523136,4362092544,8724185088]) (K:=6) (target:=151015424) (ngoal:=31474155520) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU41 : V 4095 169 [15,240,273,546,1092] 6 := va (Q:=169) (M:=4095) (A:=[15,240,273,546,1092]) (K:=6) (target:=169) (ngoal:=3926) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey43 : Nat → List W → Nat := v8 0x10000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x50550000fe000001c03c000000780003b0b00001e000000ec2c0003ff8000070ff0000ddc0000143740001dd800000b0b00001616000183b80002ee8000020aa0000332000002eec0001d5c8000077700000eee0001bdc0000383d80003bbb000001dc0001c3fc0003ff800000dd000000154000026400003bb8000070770000017600002ec0000007700000dd00000e0ee0001ddc0000005500000990 0x500001e000000003c00000010000000b000002000000002c00007800000000f000001c000000034000005800000101000000160000003800006800000000a00001200000002c00000058000000700000000e000001c00000038000000b00000001c0000003c000007800000110000000140000044000000380000000700000022000002c00000011000000d0000000e0000001c0000001100000090 0x10150000220000008008000000180000b000000060000002c0000008880000101100001c00000003400000d880000020200000202000003b800006e8000000aa0000132000000444000080880000111000000e000003c400000808800000bb00000044000003c0000078000000440000000440000240000003800000007000000044000004400000022000001100000202200005c40000005000000110 0x4054000066000000c00c00000028000220200000c00000044040001110000020220000444000004044000111000000b00000004040000808800008880000202200002220000008880000d08800002270000044400008880000101580000b000000008800004044000088800000d00000000000000000000008880000101100000160000008800000070000004400000404e00008880000000000000000 0xcc0000014014000000000003303000000000000cc0c0002278000040f40000ccc00001415400019d800000000000000000001011000022200000000000000000000008ac00011100000070000000e2200019dc00003839800011110000000000008088000111000000000000000000000000000011100000202200000000000000000000000000000000000000000000000000000000000000 0x2c440001114800000000000000000000000000000000002222000000000001c3dc0003bf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x40000000800000010000000180000005000000060000001400000028000000500000008000000100000002000000040000000800000014000000280000004000000080000001800000030000000400000008000000140000002800000070000000800000014000000280000004000000060000000c0000001800000030000000800000010000000200000004000000060000000c000000180000003
def vgTree43 : va5 := (.branch 620 (.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (2448,3,[144,272])) (.leaf (170,3,[34,160]))) (.branch 93 (.leaf (30576,3,[112,5904,8736])) (.branch 124 (.leaf (28791,3,[112,4113,8231])) (.leaf (3536,4,[208,272,1088]))))) (.branch 217 (.branch 186 (.leaf (238,4,[34,68,224])) (.leaf (2992,4,[176,272,544]))) (.branch 248 (.leaf (187,4,[17,34,176])) (.branch 279 (.leaf (28791,3,[7,112,4113,8226])) (.leaf (30576,3,[112,1792,4368,8736])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (2448,3,[272,2304])) (.leaf (170,3,[10,34]))) (.branch 403 (.leaf (3536,4,[272,1088,3328])) (.branch 434 (.leaf (32752,5,[240,3840,4368,8736,30704])) (.leaf (28927,5,[15,240,4113,8226,28919]))))) (.branch 527 (.branch 496 (.leaf (238,4,[14,34,68])) (.leaf (15291,7,[176,187,2816,4369,8738]))) (.branch 558 (.leaf (28795,5,[112,4113,8235,28787])) (.branch 589 (.leaf (28528,5,[112,3856,8736,26480])) (.leaf (1911,4,[7,112,546,1809]))))))) (.branch 930 (.branch 775 (.branch 682 (.branch 651 (.leaf (1911,4,[112,273,551,1792])) (.leaf (15033,6,[176,4113,6673,8736,8745]))) (.branch 713 (.leaf (3003,6,[176,273,546,555,2833])) (.branch 744 (.leaf (6544,4,[2304,2448,4368])) (.leaf (8362,4,[10,170,8226]))))) (.branch 837 (.branch 806 (.leaf (24016,5,[3328,3536,4368,17472])) (.leaf (24814,5,[14,238,8226,16452]))) (.branch 868 (.leaf (2827,4,[11,257,514])) (.branch 899 (.leaf (2827,4,[257,514,2816])) (.leaf (15280,4,[176,6928,8736,13232])))))) (.branch 1085 (.branch 992 (.branch 961 (.leaf (20701,4,[13,208,4113,20565])) (.leaf (28384,4,[224,3584,8736,26208]))) (.branch 1023 (.leaf (28927,5,[15,4113,8226,16628])) (.branch 1054 (.leaf (32752,5,[3840,4368,8736,17648])) (.leaf (15115,5,[11,2816,4353,13059]))))) (.branch 1178 (.branch 1116 (.leaf (3840,3,[256,768,1536])) (.branch 1147 (.leaf (15115,5,[11,2816,8706,13059])) (.leaf (15,3,[2,3,5])))) (.branch 1209 (.leaf (28687,4,[15,8194,12291,20485])) (.branch 1240 (.leaf (32512,4,[3840,4352,13056,26112])) (.leaf (20565,4,[5,4117,16468]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK43 : vax 65535 2617 vgTree43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vib : V 65535 2617 vgA3 9 := vh (Q:=2617) (M:=65535) (A:=vgA3) (K:=9) (target:=2617) (ngoal:=62918) (m60:=vfe) (guard:=vgNf) (binit:=9054369) (lanes:=[(48059,8),(56797,7),(61166,7),(65295,7)]) (vz vgKey43 vgTreeOK43) (by decide +kernel) (bc (vb 0x4304404610d04f1901d22132552962d811f36106e1a412b36d1b1 vim rfl) (bc (vb 0x1904305f0cd11c1581a21d021b2552a12cf0dd36d2e31d11f144848954b14c1060eb04419212e045 vin rfl) (bc (vb 0x5b0a10cf11815c1a21d021325929f2cd2eb35d0e31d11f144850a54b10c04336d04419206e vin rfl) (bc (vb 0x10d14f1901d22052462872c834a34b34c3584ab52d56e37150e555 vgU41 rfl) vc)))) (by decide +kernel)
lemma vbt : V 91542 16784 [1408,90112,8322,16644] 7 := va (Q:=16784) (M:=91542) (A:=[1408,90112,8322,16644]) (K:=7) (target:=16784) (ngoal:=74758) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU52 : V 255 225 [7,56,73,18] 5 := va (Q:=225) (M:=255) (A:=[7,56,73,18]) (K:=5) (target:=225) (ngoal:=30) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU54 : V 9586980 9453856 [36,2304,147456,1065220] 5 := va (Q:=9453856) (M:=9586980) (A:=[36,2304,147456,1065220]) (K:=5) (target:=9453856) (ngoal:=133124) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey56 : Nat → List W → Nat := v8 0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x6d8000003f0000036000000fe0000001f800001f80000036c00000fe000000db0000022d000006d0000007e000000b40000002d0000005a000006c000000b4000001b0 0x18000000900000020000000200000003800000380000000c0000024000000030000000500000280000001200000004000000090000000a00000040000001400000030 0xc000000120000012000000240000000480000048000000200000070000000180000002d000002d00000024000000240000000d0000001000000240000002400000090 0x2480000038000003200000070000000090000009000000124000007e0000004900000209000004900000070000000a000000028000000120000060000000a400000190 0x9200000000000001d8000003000000092000000c90000000000000000000000000000000000000000000000000000000000000000000000 0 0x180000004000000060000001400000020000000400000008000000140000002000000040000000800000010000000180000003000000060000000c000000180000003
def vgTree56 : va5 := (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (432,3,[48,144,400])) (.leaf (360,3,[40,72,328]))) (.branch 93 (.leaf (432,3,[16,144,384])) (.leaf (45,3,[5,8,9])))) (.branch 186 (.branch 155 (.leaf (45,3,[9,13,40])) (.leaf (360,3,[8,72,320]))) (.branch 217 (.leaf (504,4,[72,144,448])) (.branch 248 (.leaf (872,4,[320,360,584])) (.leaf (557,4,[5,45,521])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (438,4,[6,48,146,402])) (.leaf (1016,5,[144,448,504,584]))) (.branch 372 (.leaf (438,4,[6,16,146,384])) (.leaf (504,4,[56,72,144,472])))) (.branch 465 (.branch 434 (.leaf (63,4,[7,9,18])) (.leaf (1016,5,[8,144,448,584]))) (.branch 496 (.leaf (432,3,[16,144,400])) (.branch 527 (.leaf (63,4,[9,18,56])) (.leaf (219,3,[3,24,73])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK56 : vax 2047 1761 vgTree56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vic : V 2047 1761 [7,56,448,585,146] 8 := vh (Q:=1761) (M:=2047) (A:=[7,56,448,585,146]) (K:=8) (target:=1761) (ngoal:=286) (m60:=1073741823) (guard:=2080) (binit:=2210) (lanes:=[(1599,6),(1901,6)]) (vz vgKey56 vgTreeOK56) (by decide +kernel) (bc (vb 0x1991dc21e24728826b2b1 vgU52 rfl) (bc (vb 0x905008c0c311618f1dc0122552980de30119931330426b2b1 vgU54 rfl) vc)) (by decide +kernel)
lemma vgU62 : V 124830 16784 [30,1920,8322,16644,33288] 7 := va (Q:=16784) (M:=124830) (A:=[30,1920,8322,16644,33288]) (K:=7) (target:=16784) (ngoal:=108046) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU64 : V 7516221447 2147504129 [7,28672,1073745921,2147491842,ves] 6 := va (Q:=2147504129) (M:=7516221447) (A:=[7,28672,1073745921,2147491842,ves]) (K:=6) (target:=2147504129) (ngoal:=5368717318) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey66 : Nat → List W → Nat := v8 0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x57070000bff000006ee000001998000003b8000bb3000004ccc0002774000013330000307000013a000000dc0000011110000a0aa00017fe0000266400004c800000333000001c1c00009998000198000003030000066600000c0c0000130300003300000040cc000002a8000030300000066 0x7000000f0000000e000000198000000380000b000000000c0000034000000030000007000001a0000001c0000000110000000a000001e0000002400000480000000300000001c0000019800001800000003000000060000000c00000003000003000000000c00000028000000300000006 0x70700000f0000000e0000000888000000880001110000000cc00003400000003000001010000022000000440000001010000202200001e000000240000008800000030000000404000018180000880000010100000060000008080000030300002200000000cc00000088000010100000022 0x110100001110000022200000181800000110000222000000c0000004440000030300003030000132000000cc000000000000080aa0000222000004440000000000001110000010100000888800000000000000000004440000000000001101000000000000404400000000000000000000000 0x4404000022200000666000000000000000000008830000044440002664000011110000000000000000000000000000000000000000000666000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x88800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2800000060000000a000000100000002000000060000000a0000001400000028000000400000008000000100000001800000040000000e000000100000001800000040000000800000018000000180000003000000080000000c000000200000003000000080000000c000000180000003
def vgTree66 : va5 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (102,3,[6,34])) (.branch 62 (.leaf (1542,3,[6,514])) (.leaf (170,3,[10,34])))) (.branch 155 (.branch 124 (.leaf (8294,4,[6,102,8226])) (.leaf (13056,3,[768,8704]))) (.branch 186 (.leaf (9734,4,[6,1542,8706])) (.leaf (12336,3,[48,8224]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (13104,4,[48,768,8736])) (.leaf (12336,3,[48,4112]))) (.branch 310 (.leaf (13056,3,[768,4352])) (.leaf (9830,6,[102,1542,8738])))) (.branch 403 (.branch 372 (.leaf (3598,4,[14,514,2056])) (.leaf (13104,4,[48,768,4368]))) (.branch 434 (.leaf (39168,3,[2304,4352])) (.leaf (39312,4,[144,2304,4368])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (49136,7,[240,3840,4368,13104,34944])) (.branch 527 (.leaf (41130,4,[10,8226,32938])) (.leaf (8738,3,[34,514])))) (.branch 620 (.branch 589 (.leaf (14080,4,[1792,4352,13056])) (.leaf (40192,4,[3328,4352,39168]))) (.branch 651 (.leaf (12400,4,[112,4112,12336])) (.leaf (9830,5,[6,96,1542,8738]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (40400,5,[208,3328,4368,39312])) (.leaf (9830,5,[6,102,1536,8738]))) (.branch 775 (.leaf (47920,6,[2816,4368,8736,34864])) (.leaf (119,4,[7,17,34])))) (.branch 868 (.branch 837 (.leaf (1638,4,[102,546,1542])) (.leaf (14192,5,[112,1792,4368,13104]))) (.branch 899 (.leaf (49136,6,[240,3840,4368,8736,34944])) (.leaf (44558,5,[14,3598,8706,34824])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK66 : vax 65535 6700 vgTree66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vio : V 65535 6700 [15,240,3840,4369,8738,34952] 10 := vh (Q:=6700) (M:=65535) (A:=[15,240,3840,4369,8738,34952]) (K:=10) (target:=6700) (ngoal:=58835) (m60:=vfe) (guard:=vgNf) (binit:=9316514) (lanes:=[(28791,8),(30471,8),(56797,8),(48048,7)]) (vz vgKey66 vgTreeOK66) (by decide +kernel) (bc (vb 0x140530980c610e0cd1921d12022552972c50e02df3a43e31c720300900c0210cf3c4 vgU2 rfl) (bc (vb 0x140530980c61020cf1911d720e24d2922c526021f0e43e32882c300950a0213c4 vgU2 rfl) (bc (vb 0x305400f0c91041601901ca1021d528e2c83052a101118b0074583062d25a4897 vgU62 rfl) (bc (vb 0x140520850c60820c11911c320e24d2972cf26021f2e33e10c950a5cc0e43d83c4 vgU64 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vip : V 45812981760 2290089984 [172032,11010048,704643072,2181570560,8726282240] 8 := va (Q:=2290089984) (M:=45812981760) (A:=[172032,11010048,704643072,2181570560,8726282240]) (K:=8) (target:=2290089984) (ngoal:=43522891776) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(45812809728,8)]) (by decide +kernel) (bc (vb 224113061534459810 vgU2 rfl) vc) (by decide +kernel)
def vge : va5 := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (698650624,6,[10747904,17043456,136351744,687865856])) (.branch 80 (.leaf (11995721728,6,[184549376,1090523136,2181046272,8724164608])) (.leaf (3271557120,3,[50331648,2181038080])))) (.branch 200 (.branch 160 (.leaf (562298880,3,[8650752,17039360])) (.leaf (3221237760,3,[12288,2147491840]))) (.branch 240 (.leaf (681574400,3,[10485760,136314880])) (.leaf (3271569408,4,[12288,50331648,2181046272]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (3808428032,4,[587202560,2181038080,3271557120])) (.leaf (698613760,4,[10747904,17039360,136314880]))) (.branch 400 (.leaf (1636040704,4,[8650752,562298880,1090781184])) (.leaf (3221368832,4,[143360,2147491840,3221237760])))) (.branch 520 (.branch 480 (.leaf (12532580352,5,[721420288,2181038080,3271557120,8724152320])) (.leaf (3817603072,5,[9175040,587202560,1090781184,2181562368]))) (.branch 560 (.leaf (10905190400,3,[167772160,2181038080])) (.leaf (8785920,3,[266240,8650752])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (9271508992,4,[10485760,681574400,8726249472])) (.branch 680 (.leaf (12532756480,7,[176128,721420288,2181046272,3271569408,8724185088])) (.leaf (3808571392,5,[143360,587202560,2181046272,3271569408])))) (.branch 800 (.branch 760 (.leaf (1636175872,5,[135168,8650752,562298880,1090785280])) (.leaf (10362290176,5,[10747904,698613760,1090781184,8726249472]))) (.branch 840 (.leaf (698781696,6,[167936,10747904,17043456,136347648,687865856])) (.leaf (11995754496,6,[45056,184549376,1090523136,2181046272,8724185088]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (10905231360,4,[40960,167772160,2181046272])) (.leaf (8785920,3,[135168,266240]))) (.branch 1000 (.leaf (11442061312,4,[704643072,2181038080,10905190400])) (.leaf (10905190400,3,[167772160,8724152320])))) (.branch 1120 (.branch 1080 (.leaf (10915840,4,[266240,2129920,10747904])) (.leaf (1082527744,4,[8650752,8785920,1074008064]))) (.branch 1160 (.leaf (3272343552,4,[786432,50331648,2181562368])) (.leaf (10362458112,7,[167936,10747904,698613760,1090785280,8726282240])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK72 : vax 46903767040 2306871296 vge = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma viq : V 46903767040 2306871296 [176128,11272192,721420288,1090785280,2181570560,8726282240] 10 := vh (Q:=2306871296) (M:=46903767040) (A:=[176128,11272192,721420288,1090785280,2181570560,8726282240]) (K:=10) (target:=2306871296) (ngoal:=44596895744) (m60:=vgm) (guard:=vgNf) (binit:=8788065) (lanes:=[(45812981760,9),(46903590912,9),(38177484800,9),(46182346752,9)]) (vz (marker5 vge) vgTreeOK72) (by decide +kernel) (bc (vaq rfl vip) (bc (vaq rfl vgU9) (bc (vb 0x31935345f35a54e5e031c76245e vgU9 rfl) (bc (vb 0x31c35646249a5e075f vip rfl) vc)))) (by decide +kernel)
lemma vgU74 : V 630458725 26214689 [37,9699328,vgNa,17039425,68157700] 8 := va (Q:=26214689) (M:=630458725) (A:=[37,9699328,vgNa,17039425,68157700]) (K:=8) (target:=26214689) (ngoal:=604244036) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey79 : Nat → List W → Nat := v8 0x10000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xf7000000600600039b800003bb8000002aa000001dc0000444400033030000555500000aaa000000cc000002a8000a2aa0001cc00000357740003330000005dd000060660001998000000198000300300000154000280280000066000066000000cc000000ccc0000019800003300 0x1100000000060000038000000380000000a0000001c000000440000003000000050000000a0000000c0000002800000aa00008800000003400000030000000d00000006000000180000001100002002000000140000002800000060000220000008800000000c0000001800002200 0x440000004004000088800000888000000aa0000004400004004000220200000050000000a0000000880000022000022220000cc000000447400022200000011d000040440000888000000180000300000000044000080080000022000060000000c00000008880000011000003000 0x660000000000000199800001110000002220000008800000000000300000004444000008880000000000000000000a00a0001c0000001111000030000000044400006000000180000000000000000000000000000000000000000000000000000000000000c000000000000000000 0xf0000000000000038000000222000000000000000000000000000000000000500000000000000000000000000000000000000000000034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x50000000600000014000000300000004000000080000000c000000200000005000000080000000c00000018000000600000008000000140000002000000040000000800000010000000180000003000000060000000c0000001800000030000000600000010000000180000003
def vgTree79 : va5 := (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (13056,3,[8704,12288])) (.branch 62 (.leaf (816,3,[48,544])) (.leaf (13104,4,[48,8736,12288])))) (.branch 155 (.branch 124 (.leaf (26112,3,[17408,24576])) (.leaf (26112,3,[8704,24576]))) (.branch 186 (.leaf (204,3,[12,68])) (.leaf (40970,3,[10,8194]))))) (.branch 310 (.branch 248 (.leaf (170,3,[10,34])) (.branch 279 (.leaf (12291,3,[8194,12288])) (.leaf (51,3,[34,48])))) (.branch 372 (.branch 341 (.leaf (26208,4,[96,8736,24576])) (.leaf (12339,4,[48,8226,12288]))) (.branch 403 (.leaf (1501,4,[208,285,1092])) (.leaf (26208,4,[96,17472,24576])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (54749,5,[208,4381,17476,53248])) (.branch 496 (.leaf (58880,4,[17408,26112,57344])) (.leaf (41642,6,[170,8738,40970])))) (.branch 589 (.branch 558 (.leaf (85,3,[5,68])) (.leaf (51,3,[3,34]))) (.branch 620 (.leaf (1365,4,[5,80,1092])) (.leaf (21845,5,[5,80,17476,20480]))))) (.branch 775 (.branch 713 (.branch 682 (.leaf (26118,4,[6,17412,24576])) (.leaf (4369,3,[17,4097]))) (.branch 744 (.leaf (238,4,[14,34,68])) (.leaf (682,4,[10,170,546])))) (.branch 837 (.branch 806 (.leaf (30576,6,[112,4368,8736,17472,28672])) (.leaf (59104,5,[224,8736,26208,57344]))) (.branch 868 (.leaf (12291,3,[3,8194])) (.leaf (63232,5,[4352,17408,26112,61440])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK79 : vax 65535 9577 vgTree79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vir : V 65535 9577 [15,240,61440,4369,8738,17476] 10 := vh (Q:=9577) (M:=65535) (A:=[15,240,61440,4369,8738,17476]) (K:=10) (target:=9577) (ngoal:=55958) (m60:=vf4) (guard:=vgNf) (binit:=8792225) (lanes:=[(4095,9),(60942,8),(65520,8),(61166,9)]) (vz vgKey79 vgTreeOK79) (by decide +kernel) (bc (vb 0x1505b0c91131591811c70d825e28631f3603a13e310b1c50cd24e vgU74 rfl) (bc (vb 0x530940d810714810914b10f25f1602e432134d10e3d240c3e30c524414a vgU2 rfl) (bc (vb 0x90c50d31591811df19825e2862e431635c3843e240c38730b38d38836024e3a13e3 via rfl) (bc (vb 0x904e0820e010714d1011df1082522862e408f3e140c26310410a3c5 vgU6 rfl) vc)))) (by decide +kernel)
lemma vgU82 : V 783810606 143654944 [46,771751936,34078722,68157444,545259552] 7 := va (Q:=143654944) (M:=783810606) (A:=[46,771751936,34078722,68157444,545259552]) (K:=7) (target:=143654944) (ngoal:=640155662) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU86 : V 46182170667 2155872289 [43,11272192,1074003969,2148007938,8592031752] 7 := va (Q:=2155872289) (M:=46182170667) (A:=[43,11272192,1074003969,2148007938,8592031752]) (K:=7) (target:=2155872289) (ngoal:=44026298378) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU88 : V 37590138915 2155872289 [35,9175040,1074003969,2148007938] 6 := va (Q:=2155872289) (M:=37590138915) (A:=[35,9175040,1074003969,2148007938]) (K:=6) (target:=2155872289) (ngoal:=35434266626) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey90 : Nat → List W → Nat := v8 0x80000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7057000077300001fe000003764000007878000dd890000aa000003743400058580000eeae000198180000ccc000006ce8000770000001c1c000038380006e8000003033000018180002424000006868000550000001d5c000038b8000181800000c0c 0x7000007000000220000003400000008080000d0000000a000000340000008080000000e0000180000000c00000008e800011000000001c0000080800008800000000300000018000040400000080800011000000001c00000888000080800000808 0x70110000111000004400000044400000101000011090000220000004404000581000000e000001101000004440000044400002200000004040000202000044000000101100001010000240000000404000050000000044400002020000180000000c00 0x70440000700000011000000340000000404000088880000000000022020000584000002222000180000000c000000068000007000000010100000380000068000000300000000000000000000000680000000000000111000003800000000000000000 0x72200001e0000003620000007800000d000000000000003400000000000000888800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000003838000000000000000 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2000000050000000a00000014000000280000006000000060000001800000020000000600000008000000100000002000000040000000800000010000000200000004000000060000000c0000002000000030000000a00000018000000180000003
def vgTree90 : va5 := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (3084,3,[2056,3072])) (.branch 62 (.leaf (12336,3,[4112,12288])) (.leaf (3630,6,[546,2056,3584,3598])))) (.branch 124 (.leaf (3758,5,[14,546,2184,3584])) (.branch 155 (.leaf (21760,3,[4352,20480])) (.leaf (3341,4,[257,2056,3328]))))) (.branch 279 (.branch 217 (.leaf (37008,3,[4112,36864])) (.branch 248 (.leaf (3084,3,[12,2056])) (.leaf (12339,4,[3,4113,12288])))) (.branch 341 (.branch 310 (.leaf (56576,4,[4352,34816,53248])) (.leaf (3598,4,[514,2056,3584]))) (.branch 372 (.leaf (3598,4,[14,514,2056])) (.leaf (30464,4,[4352,8704,28672])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (3485,4,[285,2184,3328])) (.branch 465 (.leaf (13104,4,[768,4368,12288])) (.leaf (52236,4,[3072,34824,49152])))) (.branch 527 (.leaf (61102,6,[14,3584,8738,34952,57344])) (.branch 558 (.leaf (45232,4,[4112,45088,45184])) (.leaf (56589,6,[3328,4353,34824,53248]))))) (.branch 682 (.branch 620 (.leaf (21760,3,[1280,4352])) (.branch 651 (.leaf (56713,6,[3328,4361,34952,53248])) (.leaf (3855,5,[257,514,2056,3840])))) (.branch 744 (.branch 713 (.leaf (56720,5,[3328,4368,53248,55424])) (.leaf (65280,5,[4352,8704,34816,61440]))) (.branch 775 (.leaf (30512,5,[1792,4368,28672,29216])) (.leaf (57518,4,[14,57378,57480])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK90 : vax 65535 5288 vgTree90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU90 : V 65535 5288 [15,3840,61440,4369,8738,34952] 10 := vh (Q:=5288) (M:=65535) (A:=[15,3840,61440,4369,8738,34952]) (K:=10) (target:=5288) (ngoal:=60247) (m60:=vgm) (guard:=545392672) (binit:=596256930) (lanes:=[(4095,8),(30576,8),(56784,8),(61166,8),(3822,7)]) (vz vgKey90 vgTreeOK90) (by decide +kernel) (bc (vb 0x20030040061140151961d821a25b29c2de3203613a23e4 vgU82 rfl) (bc (vb 0x200300400611f0201a41dc2132542982de3923d63a221a2455013c728868a vgU2 rfl) (bc (vb 0x200300400611f0151a41e021325b2982d43613923ce3a221a2c55472886cb74c3d6 vgU2 rfl) (bc (vb 0x1e05309f0c111b1581a41c621a2542a02c231c3563a23c42c324534730b3cc3e13ce vgU86 rfl) (bc (vb 0x1e05309f0c111b1581a41c621a2542a02c231c3613a23d62c32453c730b0cc vgU88 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vid : V 95703 20881 [1472,94208,4161,8322,16644] 8 := va (Q:=20881) (M:=95703) (A:=[1472,94208,4161,8322,16644]) (K:=8) (target:=20881) (ngoal:=74822) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(91542,8)]) (by decide +kernel) (bc (vaq rfl vbt) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vie : V 5858710 1065360 [1408,90112,5767168,532610,1065220] 8 := va (Q:=1065360) (M:=5858710) (A:=[1408,90112,5767168,532610,1065220]) (K:=8) (target:=1065360) (ngoal:=4793350) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(91542,8)]) (by decide +kernel) (bc (vaq rfl vbt) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgu : V 369190294 16784 [1408,90112,369098752,33562754,67125508] 8 := va (Q:=16784) (M:=369190294) (A:=[1408,90112,369098752,33562754,67125508]) (K:=8) (target:=16784) (ngoal:=369173510) (m60:=vel) (guard:=32) (binit:=32) (lanes:=[(91542,8)]) (by decide +kernel) (bc (vaq rfl vbt) vc) (by decide +kernel)
def vgKey98 : Nat → List W → Nat := v8 0x4000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x71c00e00e3800c00c3000001860170171c28a00a0050001400028028a0000051400a0002805555450a2800000155401400e00e3800155450002eb8e0001d71402aaaa2805550050002aa8a0070071c00a28a2801450050000a28a0050051400a000280000145 0x41000000e0000000c0000000820000170000000a0000001400000028000000104002000080000540002800000005400000000e00000054000000b800000170000002a00001500000000a800000070000000a0000050000000028000000500008000200000104 0x514002002080040041000001800010010400a000004000100000800820000050000a00000001500008200000004100100040041000041040000208200004104000a800000410010000208200100104000280000104004000082080040041000a000000000140 0x7000040041000c0000000000000040041020800800000000000280000000000000000000001041040000000000514014008008200005145000041040001041000208208045100100022882002002080082082001400000000a00000500000000000000000000 0x600618000000000000000015015140000000000000000000000000000000000000000145145000000000150000000a00a280015000000082080001c2000228a20805400000002a0000040041000a0000000000000000000000000000000000000000000 0xe00000000000000000000017000000000000000000000000000000000000000000000540000000000000000000000e0000000000000002e0000000000002a00000000000000000000007000000000000000000000000000000000000000000000000000 0x140000003000000040000000600000018000000200000003000000080000000c00000018000000600000006000000140000003000000050000000c000000180000003000000050000000a000000180000002800000040000000800000010000000180000003
def vgTree98 : va5 := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (325,3,[260,320])) (.branch 62 (.leaf (1310725,3,[1048580,1310720])) (.leaf (1311045,4,[320,1048836,1310720])))) (.branch 124 (.leaf (20805,4,[320,16644,20480])) (.branch 155 (.leaf (1331205,4,[20480,1064964,1310720])) (.leaf (1331525,5,[320,20480,1065220,1310720]))))) (.branch 279 (.branch 217 (.leaf (1835463,6,[448,262209,524418,1048836,1835008])) (.branch 248 (.leaf (87365,5,[1344,4161,70721,86016])) (.leaf (5591045,5,[86016,266241,4526081,5505024])))) (.branch 341 (.branch 310 (.leaf (5592389,6,[1344,86016,266305,4527169,5505024])) (.leaf (30149,6,[1472,4161,16644,28800]))) (.branch 372 (.leaf (95687,6,[1472,4161,8322,16644,94208])) (.leaf (87365,5,[1344,16644,20805,86016])))))) (.branch 620 (.branch 496 (.branch 434 (.leaf (1835463,6,[448,524418,1048836,1311045,1835008])) (.branch 465 (.leaf (5591045,5,[86016,1064964,1331205,5505024])) (.leaf (85196800,3,[1310720,68157440])))) (.branch 558 (.branch 527 (.leaf (5592389,6,[1344,86016,1065220,1331525,5505024])) (.leaf (1310725,3,[262145,1310720]))) (.branch 589 (.leaf (325,3,[65,320])) (.leaf (1311045,4,[320,262209,1310720]))))) (.branch 713 (.branch 651 (.leaf (83886400,3,[320,67109120])) (.branch 682 (.leaf (85197120,4,[320,1310720,68157696])) (.leaf (6030791,6,[1472,262209,1048836,5506373,6029312])))) (.branch 775 (.branch 744 (.leaf (195,3,[65,192])) (.leaf (786627,4,[192,262209,786432]))) (.branch 806 (.leaf (1835463,6,[448,262209,524418,786627,1835008])) (.leaf (455,5,[260,325,448])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK98 : vax 392000983 17846673 vgTree98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vis : V 392000983 17846673 [1472,94208,6029312,385875968,17043521,34087042,68174084] 11 := vh (Q:=17846673) (M:=392000983) (A:=[1472,94208,6029312,385875968,17043521,34087042,68174084]) (K:=11) (target:=17846673) (ngoal:=374154310) (m60:=0xffffffffffffffffffffffff) (guard:=545392672) (binit:=579479714) (lanes:=[(352408917,9),(357912597,9),(95703,9),(5858710,9),(374867350,9)]) (vz vgKey98 vgTreeOK98) (by decide +kernel) (bc (vb 0x1509311819b21929e2dd30f412 vgt rfl) (bc (vb 0x150931181832012dd30f41219b21959e vgt rfl) (bc (vaq rfl vid) (bc (vaq rfl vie) (bc (vb 14297945111 vgu rfl) vc))))) (by decide +kernel)
lemma vit : V vgN8 16952 vgA4 9 := va (Q:=16952) (M:=vgN8) (A:=vgA4) (K:=9) (target:=16952) (ngoal:=1031623) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma ven : V 32767 2137 [271,752,1041,2082,4164,8328] 8 := va (Q:=2137) (M:=32767) (A:=[271,752,1041,2082,4164,8328]) (K:=8) (target:=2137) (ngoal:=30630) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhi : V 32767 1100 [7,56,448,3584,4681,9362] 7 := va (Q:=1100) (M:=32767) (A:=[7,56,448,3584,4681,9362]) (K:=7) (target:=1100) (ngoal:=31667) (m60:=17592186044415) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU108 : V vgN8 4664 vgA4 9 := va (Q:=4664) (M:=vgN8) (A:=vgA4) (K:=9) (target:=4664) (ngoal:=1043911) (m60:=0x7ffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(768955,9)]) (by decide +kernel) (bc (vb 0x20060b10cc1011a01cb2032471d00cd3483a240944a4ae4cf46c4ed8914634d2 ven rfl) vc) (by decide +kernel)
lemma vg6 : V 65535 1064 vgA3 7 := va (Q:=1064) (M:=65535) (A:=vgA3) (K:=7) (target:=1064) (ngoal:=64471) (m60:=549755813887) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgf : V 28353601562 2281701392 [26,436207616,27917287424,2181046274,8724185096] 6 := va (Q:=2281701392) (M:=28353601562) (A:=[26,436207616,27917287424,2181046274,8724185096]) (K:=6) (target:=2281701392) (ngoal:=26071900170) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU116 : V vgN8 5160 vgA4 9 := va (Q:=5160) (M:=vgN8) (A:=vgA4) (K:=9) (target:=5160) (ngoal:=1043415) (m60:=vhg) (guard:=vgNf) (binit:=9050209) (lanes:=[(987135,8),(1044735,8),(1048335,8),(766139,7)]) (by decide +kernel) (bc (vb 0x3203613a23e340d44e48f4d042c46d4ae4f1 vg6 rfl) (bc (vb 0x31072222612a02e330b34a3893cc40f44e48d4d04ac46d42e4f1491 vg6 rfl) (bc (vb 0x30411221601a11e32072452862c830b34938a3cc40f44d48e4d046c4ad42e4f1451492 vg6 rfl) (bc (vb 0x200400501a15c1ad1dd22c25b28f2f13203622a13e340e4504ae4d100914b1cc1414c64474c8 vgf rfl) vc)))) (by decide +kernel)
def vea : Nat → List W → Nat := v8 0x400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1bb83b80006eee800ee00e0001ba1a001c1dc000383b80000c5dd009d81dc01c01dc003b8038001001990044015400ec02c001805d80007077000ee00e001c01dc000760770000cddd00001bba003803b8000005d803b0b09007616140003b838006e806801b03bb004617760003403400070070060ee0c00bba018000383b801d805c00300bb80001a1ba006c0024010058500300aba00720172018383b0028686e0040e00c0081a018000002a8000004c80000a0a001200120003003000c804c80200aaa0060177600ec02ec0000077000000dd00001616002c002c000005500000099004014140000383800c8004800d000d0001a01a0003803801d805d80300bbb000014140183b83801d85858050d0dd00c1c1dc002400240206006005dd00d00a1a1ba018383b801805dd805dd00d0001801800ec02ec01d85858060ee0e 0x3800000068000000e0000001a000001c000000380000000d0000001c000001c000000380000000900000014000002c0000005800000700000e000000001c0000000070000000d0000001a0000003800000088000000900000014000000380000006800000b0000001600000400400010010000000c00000018000000380000058000000b00000001a000000240000005000000b0000001600000003000000060000000c0000001800000088000000880000202000200020001001000000048000000a000000160000002c00000070000000d000000160000002c000000500000009000000140000003800000048000000d0000001a0000003800000058000000b000000140000003800000058000000d0000001c0000002400000060000000d0000001a0000003800000058000000d000000180000002c00000058000000e 0x38000000680002e0020000880800001c000008088000000d0000001c00040044000880080000010000040000002c000000005800001011000220020004004400000070000000d00000022200080088000001100000b0000001600000038000006800000003000000160000010010000200200000e000001a00000000380005800000000b00000001a00008000000000800010001a00220022000003800000068000020000000200000000280000004800000a0000120000000300000000048000000a000000160000002c00000011000000110000020200040004000001100000011000014140000080800480048001000100002002000080080000058000000b000000404000038000000580000000d0000001c00004000400060060000d000000001ba000003b8000005d8000d00d00008008000002ec000058580000e0e 0x8b80880002222000440040001a20200040440001011000000511000180000080088001100100000019000040140004400400080088000202200044004000800880000600000000111000009a8001003900000058000b0000001600000000880800088008002022b000202360003400000070000000e000001a00000000808801100140010011800002022002c0000000058000100a10004000520003800000068000000e0000001a000000000000000000000000000000000000000000004800480000a0a00001600002c0000000002200000044000004040008000800000000000000000400404000010100088000800400040000800800010010005800580000b0b000000000003803800580058000d00d0001c01c000000000202002000d000d0001a000000380000000580000d000000000000002c000000580000000e000 0x1110110000688880000000000000000008088000203a000004444001c004401001d000238020001001110044004400880080010011000040470008800e0010011c000100110000444400000000000000000000000002202000022020000019818002a802800b0000000600000000000000000000020220000222000000181980198018003003300000a0aa004c000401001810020022200520040008080800080808004060040080a00800000000000000000000000000000000000000000880088020022200200222004400440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088008801001110000000000808808008808080101011004040440000000000000000011100100202022008080880080088801110010000000000440044008808080202202 0x1c110000380000000c00000888088000000000000000000000000000000000000000000000000070000000000000000000000220220000c00000000000000000000000000003303010066060400038000006800000130333004606660000000000000000060660400aaa008000380000000000000000000001a000000000000000000000000000000000001818190028282a000000000000000000000000000000000000000000000000000000000000000000000000400444008800880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110011002002220000000001011010011010100404044008080880000000000000000044400400808088010101100100111004440040000000000880088011010100404404 0x1400000028000000400000008000000100000002000000060000000c0000000c0000001800000050000000a0000000c000000180000004000000060000000c00000030000000600000008000000100000002000000060000000c000000180000003000000070000000e000000100000002000000060000000c000000180000003000000060000000c000000140000002800000060000000c000000180000003000000050000000a0000000c000000180000003000000060000000c0000002800000050000000c00000018000000200000004000000080000001000000018000000300000008000000100000002000000040000000800000010000000380000007000000060000001c0000003800000070000000e0000000c0000002000000070000000e0000001c000000380000007000000060000001c000000380000007
def vdm : va5 := (.branch 1271 (.branch 620 (.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (6352398,7,[14,3598,57344,2105858,4211716])) (.leaf (3869451,7,[11,2827,720896,1114369,2228738]))) (.branch 93 (.leaf (3866811,7,[11,187,720896,1114129,2228258])) (.branch 124 (.leaf (49164,3,[12,16388])) (.leaf (6148109,7,[13,53261,851968,1118209,4472836]))))) (.branch 217 (.branch 186 (.leaf (3148731,7,[11,187,2816,1048849,2097698])) (.leaf (6349038,7,[14,238,57344,2105378,4210756]))) (.branch 248 (.leaf (5296349,7,[13,221,53248,1052689,4210756])) (.branch 279 (.leaf (6148109,7,[13,53248,851981,1118209,4472836])) (.leaf (4243468,4,[12,49164,4210692])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (589833,3,[9,65537])) (.leaf (6349038,7,[14,224,57358,2105378,4210756]))) (.branch 403 (.leaf (5296349,7,[13,208,53261,1052689,4210756])) (.branch 434 (.leaf (3869451,7,[11,2816,720907,1114369,2228738])) (.leaf (6352398,7,[14,3584,57358,2105858,4211716]))))) (.branch 527 (.branch 496 (.leaf (2570,3,[10,514])) (.leaf (3148731,7,[11,176,2827,1048849,2097698]))) (.branch 558 (.leaf (3866811,7,[11,176,720907,1114129,2228258])) (.branch 589 (.leaf (57358,4,[14,8194,16388])) (.leaf (53261,4,[13,4097,16388]))))))) (.branch 930 (.branch 775 (.branch 682 (.branch 651 (.leaf (851981,4,[13,65537,262148])) (.leaf (1638409,4,[9,589833,1114113]))) (.branch 713 (.leaf (3598,4,[14,514,1028])) (.branch 744 (.leaf (2099722,4,[10,2570,2097666])) (.leaf (153,3,[9,17]))))) (.branch 837 (.branch 806 (.leaf (170,3,[10,34])) (.leaf (720907,4,[11,65537,131074]))) (.branch 868 (.leaf (2827,4,[11,257,514])) (.branch 899 (.leaf (221,4,[13,17,68])) (.leaf (238,4,[14,34,68])))))) (.branch 1085 (.branch 992 (.branch 961 (.leaf (3866811,6,[11,176,720896,1114129,2228258])) (.leaf (3148731,6,[11,176,2816,1048849,2097698]))) (.branch 1023 (.leaf (2099882,5,[10,160,2570,2097698])) (.branch 1054 (.leaf (1638553,5,[9,144,589833,1114129])) (.leaf (49164,3,[16388,49152]))))) (.branch 1178 (.branch 1116 (.leaf (589833,3,[65537,589824])) (.branch 1147 (.leaf (2570,3,[514,2560])) (.leaf (153,3,[17,144])))) (.branch 1209 (.leaf (170,3,[34,160])) (.branch 1240 (.leaf (4247564,5,[12,4096,53248,4214788])) (.leaf (4251660,5,[12,8192,57344,4218884])))))))) (.branch 1922 (.branch 1581 (.branch 1426 (.branch 1333 (.branch 1302 (.leaf (5296348,6,[12,208,53248,1052688,5263444])) (.leaf (6349036,6,[12,224,57344,2105376,6316132]))) (.branch 1364 (.leaf (3735737,6,[176,1114129,2097193,2687008])) (.branch 1395 (.leaf (3148474,6,[176,1048602,1051152,2097698])) (.leaf (2099978,5,[10,256,2816,2097922]))))) (.branch 1488 (.branch 1457 (.leaf (1769481,5,[9,131072,720896,1245185])) (.leaf (53469,6,[13,208,4113,20565,53248]))) (.branch 1519 (.leaf (3148728,6,[176,2816,1048856,3146544])) (.branch 1550 (.leaf (3866808,6,[176,720896,2228264,3342384])) (.leaf (57582,6,[14,224,8226,24678,57344])))))) (.branch 1736 (.branch 1643 (.branch 1612 (.leaf (6148108,6,[12,53248,851968,1118208,5591044])) (.leaf (6352396,6,[12,3584,57344,2105856,6317572]))) (.branch 1674 (.leaf (57358,4,[8194,16388,57344])) (.branch 1705 (.leaf (53261,4,[4097,16388,53248])) (.leaf (2296763,7,[176,2816,65819,196608,2294579]))))) (.branch 1829 (.branch 1767 (.leaf (1770427,7,[176,768,131627,720896,1246003])) (.branch 1798 (.leaf (905229,6,[13,53248,69633,348165,851968])) (.leaf (60942,6,[14,3584,8706,26118,57344])))) (.branch 1860 (.leaf (3869450,6,[10,2816,720896,1114368,3343106])) (.branch 1891 (.leaf (3869449,6,[9,2816,720896,2228736,3343105])) (.leaf (187,4,[17,34,176]))))))) (.branch 2232 (.branch 2077 (.branch 1984 (.branch 1953 (.leaf (917742,4,[14,131106,262372])) (.leaf (3549,4,[13,273,1236]))) (.branch 2015 (.leaf (52701,6,[13,208,273,17476,49152])) (.branch 2046 (.leaf (966894,6,[14,224,49152,131106,278596])) (.leaf (7341936,3,[1792,1048848,2097696,4195440]))))) (.branch 2139 (.branch 2108 (.leaf (7798896,3,[458752,1114128,2228256,4456560])) (.leaf (460656,4,[1792,65808,131616,263280,458752]))) (.branch 2170 (.leaf (3148720,3,[176,2816,1048848,2097696])) (.branch 2201 (.leaf (3866800,3,[176,720896,1114128,2228256])) (.leaf (2228394,5,[10,131072,131232,2228258])))))) (.branch 2387 (.branch 2294 (.branch 2263 (.leaf (1048985,5,[9,256,400,1048849])) (.leaf (7798896,3,[112,1114128,2228256,4653120]))) (.branch 2325 (.leaf (7341936,3,[112,1048848,2097696,4196160])) (.branch 2356 (.leaf (5161198,6,[14,224,49152,917538,4472900])) (.leaf (50653,6,[13,208,1297,17476,49152]))))) (.branch 2480 (.branch 2418 (.leaf (460656,4,[112,65808,131616,264000,458752])) (.branch 2449 (.leaf (460656,4,[112,1792,65808,131616,459840])) (.leaf (56589,4,[13,17412,53505])))) (.branch 2511 (.leaf (974862,4,[14,188418,278532])) (.branch 2542 (.leaf (56797,5,[13,208,17476,53521])) (.leaf (7266542,5,[14,224,2285602,4472900])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK118 : vax vdl 82488 vdm = true := by decide +kernel
abbrev vgP118 : List (Nat × Nat) := [(15794175,10),(16773375,10),(12258235,9),(14536925,8),(14741230,8),(16715775,10),(16776975,10)]
abbrev vg4 := vek vdl 82488 11 [15,240,3840,61440,983040,1118481,2236962,4473924] vgP118
abbrev vg2 := vc0 vdl 0xfffffffffffffffffffffffffff vgn 11 vg4
abbrev vg3 := vbv (vco vdm vea) vdl 82488 0xfffffffffffffffffffffffffff vgn 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck118_0 : ((vg2.drop 0).take 14).all vg3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck118_1 : (vg2.drop 14).all vg3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved118 : vg4.all (vbv (vco vdm vea) vdl 82488 0xfffffffffffffffffffffffffff vgn 11) = true := ve6 (vco vdm vea) vdl 82488 16694727 0xfffffffffffffffffffffffffff vgn 8 vg4 (by decide +kernel) (v9 (xs:=vg2) (p:=vg3) (d:=0) vgCheck118_0 vgCheck118_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU118 : V vdl 82488 [15,240,3840,61440,983040,1118481,2236962,4473924] 11 := vh (Q:=82488) (M:=vdl) (A:=[15,240,3840,61440,983040,1118481,2236962,4473924]) (K:=11) (target:=82488) (ngoal:=16694727) (m60:=0xfffffffffffffffffffffffffff) (guard:=vgn) (binit:=2303772731489) (lanes:=[(15794175,10),(16773375,10),(12258235,9),(14536925,8),(14741230,8),(16715775,10),(16776975,10)]) (vz vea vgTreeOK118) (by decide +kernel) (bc (vb 0x4204614a24e35115525935d452c56d5ae5f1 vit rfl) (bc (vb 0x21062212602a22e330e40a44948b4cc5125515935d456c52d5ae5f1555 vit rfl) (bc (vb 0x20060b10cc1011a01cb2032471d00cd0da35b39c1dd4044484a24ce50954a5ae5cf42c4e15ed4515634d25545555d6 ven rfl) (bc (vb 0x510820c31041501851c622e2602a22e330a35a38b1cc4614884c950d56c58e5cf5ad69c6b171b51d5d35d45555965d7 vhi rfl) (bc (vb 0x110410820c31101441851c622e2472882c931a34a38b34c3a04614a24e352c54d58e5cf56d69c6b171b5dd vhi rfl) (bc (vb 0x31a35b39c3dd40d44e48f4d05115525935d45205615a25e352c56d5ae5f1 vgU108 rfl) (bc (vb 0x12c15a19b1dc2052462872c830934a38b3cc40d44e48f4d05115525935d45605a25e372155d56d5ae5f1 vgU116 rfl) vc))))))) vgSolved118
def vft : va5 := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (1599,5,[7,56,521,1042])) (.branch 62 (.leaf (1991,5,[7,448,577,1154])) (.leaf (365,4,[5,73,320])))) (.branch 124 (.leaf (438,4,[6,48,146])) (.branch 155 (.leaf (837,4,[5,64,577])) (.leaf (1078,4,[6,16,1042]))))) (.branch 279 (.branch 217 (.leaf (1991,5,[7,64,577,1154])) (.branch 248 (.leaf (45,3,[1,9,40])) (.leaf (1599,5,[7,16,521,1042])))) (.branch 310 (.leaf (390,3,[2,130,384])) (.branch 341 (.leaf (557,4,[40,45,521])) (.leaf (1414,4,[384,390,1154])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (63,4,[9,18,56])) (.branch 434 (.leaf (455,4,[65,130,448])) (.leaf (1087,6,[7,9,63,1042])))) (.branch 496 (.leaf (2040,4,[56,448,584,1168])) (.branch 527 (.leaf (967,6,[7,130,455,577])) (.leaf (63,4,[7,9,18]))))) (.branch 651 (.branch 589 (.leaf (438,4,[2,48,146,384])) (.branch 620 (.leaf (365,4,[1,40,73,320])) (.leaf (455,4,[7,65,130])))) (.branch 713 (.branch 682 (.leaf (45,3,[5,9,41])) (.leaf (390,3,[6,130,386]))) (.branch 744 (.leaf (1752,4,[24,192,584])) (.leaf (1752,4,[24,192,1168])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK123 : vax 2047 1676 vft = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb5 : V 2047 1676 [7,56,448,585,1170] 8 := vh (Q:=1676) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1676) (ngoal:=371) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (vz (vdk vft) vgTreeOK123) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU125 : V 255 139 [7,56,73,18] 6 := va (Q:=139) (M:=255) (A:=[7,56,73,18]) (K:=6) (target:=139) (ngoal:=116) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU127 : V 255 147 [7,56,73,18] 5 := va (Q:=147) (M:=255) (A:=[7,56,73,18]) (K:=5) (target:=147) (ngoal:=108) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey129 : Nat → List W → Nat := v8 1 216 144 192 0 0 0 3
def vgTree129 : va5 := (.leaf (216,3,[144,192]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK129 : vax 2047 1107 vgTree129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU129 : V 2047 1107 [7,56,448,585,146] 8 := vh (Q:=1107) (M:=2047) (A:=[7,56,448,585,146]) (K:=8) (target:=1107) (ngoal:=940) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1991,7),(1599,6)]) (vz vgKey129 vgTreeOK129) (by decide +kernel) (bc (vb 0xce10f1511841c52062472882602a122326c2b1 vgU125 rfl) (bc (vb 0x1a01e122324728826c2b1 vgU127 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU136 : V 664697280 26235264 [159744,vds,654311424,17043520,68174080,545392640] 9 := va (Q:=26235264) (M:=664697280) (A:=[159744,vds,654311424,17043520,68174080,545392640]) (K:=9) (target:=26235264) (ngoal:=638462016) (m60:=vf4) (guard:=32) (binit:=32) (lanes:=[(119304640,9)]) (by decide +kernel) (bc (vb 0x1931d82152d435265e vgt rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU140 : V 24696156183 2147504145 [23,94208,1073745921,ves,vgo] 8 := va (Q:=2147504145) (M:=24696156183) (A:=[23,94208,1073745921,ves,vgo]) (K:=8) (target:=2147504145) (ngoal:=22548652038) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(7516221447,8)]) (by decide +kernel) (bc (vb 0xf05108e1201c120d29f08b061 vbt rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU142 : V 664697319 26235297 [39,159744,vds,654311424,17043521,68174084,545392672] 11 := va (Q:=26235297) (M:=664697319) (A:=[39,159744,vds,654311424,17043521,68174084,545392672]) (K:=11) (target:=26235297) (ngoal:=638462022) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgNb) (binit:=37086697634) (lanes:=[(1864135,9),(10119590,9),(664697280,10),(162279,9),(10226151,9),(9320675,9)]) (by decide +kernel) (bc (vb 0x1905e09b1931d82152d4352 vgt rfl) (bc (vb 0x5e09b1591941d82152d330834c389447 vgt rfl) (bc (vaq rfl vgU136) (bc (vb 0x904b08710610804c30f351352 vid rfl) (bc (vb 0x804b08710610908200508c315353398414 vid rfl) (bc (vb 0x5f09310610d1821e02ce2e33984124e1 vgU140 rfl) vc)))))) (by decide +kernel)
lemma ve1 : V 65535 1187 [15,240,3840,4369,8738,18568] 8 := va (Q:=1187) (M:=65535) (A:=[15,240,3840,4369,8738,18568]) (K:=8) (target:=1187) (ngoal:=64348) (m60:=vgm) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU151 : V 65535 568 vgA3 7 := va (Q:=568) (M:=65535) (A:=vgA3) (K:=7) (target:=568) (ngoal:=64967) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhj : V 4095 156 [7,56,448,585,1170] 6 := va (Q:=156) (M:=4095) (A:=[7,56,448,585,1170]) (K:=6) (target:=156) (ngoal:=3939) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU159 : V 8191 115 [7,56,448,585,1170,2340] 6 := va (Q:=115) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=6) (target:=115) (ngoal:=8076) (m60:=1099511627775) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey161 : Nat → List W → Nat := v8 0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1bb838001370700040e6e00003b98000ba8000000ee00000ee0e00001cdc001803b80035707000e0176000dd9c000107770007b00b00001bba00003bb8002ee680000ddd000081990000819c000206680003750700020a2a000d541c000aa8800030777000bbba0000dddc00007f8000060eee00000a0a00003b800003b800005dd000008198000001980001bb83800155000001ba00000033000002a800000550000001fe000001dc0000078780000d0d00001ba00000383800003838000050500000c0c00003b80000033000000cc0 0x3800000070000000e000000180000280000000e00000000e0000001c00000038000000700000016000001c000000070000000b000001a0000000380000068000000d00000001000000040000000800000007000000200000001c00000080000007000001a0000001c000000780000000e00000020200000880000038000000d00000018000000088000003800000050000001a0000002200000088000000500000001e0000001c000000078000000d000001a0000000380000003800000050000000c000003800000030000000c0 0x3800000070000000e000000038000010000000088000002202000004c40008038800007000002016200001800000007700011001000001ba00000380000060000000d0000000190000001c00000068000070000000002a0004440400002800000070000001ba000001dc0000088000000e0000000a000000220000008800000dd0000001980000018000000383800055000000220000003000000280000001100000002200000044000000808000010100000220000008080000080800001010000040400000880000011000000880 0x3803800032020004044400000888000380000000cc000004e0400000888001001100011101000400440001c0000000444000220020000022200000888000680000001110000018000000180000006000001110100000a00000814080002808000007070001a0000001c000000110000000e0e000000000000380000011000001110000081100000000000003800000111000001100000000000000000000000000000004400000088000001010000080800001100000020200000101000000000000000000002200000000000000000 0x88808001110100040c0c00002218000988000000e000000e40400001c00000000000020202000c01540004404000007000006b00a000011100000222000088080000888000081110000808c000204480002200200020222000940080008888000101110002222000044440000440000020222000000000000000000000000004880000000000000000000008880800000000000000000000000000000000000000000011000000000000004040000000000000000000000000000000000000000000000000000000000000000000000 0x11101000000000000000000003800000000000000000000000000000000000000000002520200000000000cc8c000101110000000000001a0000003800002cc480000d0d0000000000000000000000000002250200000000000000000000000000202220009110000088880000000000040888000000000000000000000000000000000000000000000000011101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3000000060000000c000000180000002800000050000000a0000001800000018000000600000006000000180000003000000030000000c000000180000003000000060000000a000000140000002800000060000000a000000180000002800000070000000e0000001c0000002800000070000000600000010000000200000005000000080000000c000000380000004000000080000000c0000001800000030000000a0000001000000028000000400000008000000100000002000000030000000600000010000000180000003
def vgTree161 : va5 := (.branch 837 (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (3264,3,[192,2176])) (.branch 62 (.leaf (1632,3,[96,544])) (.leaf (3808,4,[224,544,2176])))) (.branch 124 (.leaf (1542,3,[6,514])) (.branch 155 (.leaf (1285,3,[5,257])) (.leaf (1799,4,[7,257,514]))))) (.branch 279 (.branch 217 (.leaf (3598,4,[14,514,2056])) (.branch 248 (.leaf (3536,4,[208,272,2176])) (.leaf (3341,4,[13,257,2056])))) (.branch 341 (.branch 310 (.leaf (3855,5,[15,257,514,2056])) (.leaf (1904,4,[112,272,544]))) (.branch 372 (.leaf (4080,5,[240,272,544,2176])) (.leaf (21760,3,[1280,4352])))))) (.branch 620 (.branch 496 (.branch 434 (.leaf (21760,3,[4352,20480])) (.branch 465 (.leaf (3264,3,[2176,3072])) (.leaf (56576,4,[3328,4352,34816])))) (.branch 558 (.branch 527 (.leaf (87296,4,[1280,21760,69888])) (.leaf (227079,7,[1792,1799,28672,69889,139778]))) (.branch 589 (.leaf (1632,3,[544,1536])) (.leaf (265408,4,[3072,3264,264320]))))) (.branch 713 (.branch 651 (.leaf (384256,5,[3328,56576,69888,296960])) (.branch 682 (.leaf (30464,4,[1792,4352,8704])) (.leaf (3808,4,[544,2176,3584])))) (.branch 775 (.branch 744 (.leaf (1285,3,[257,1280])) (.leaf (397038,7,[224,3584,3598,131618,264328]))) (.branch 806 (.leaf (65280,5,[3840,4352,8704,34816])) (.leaf (227184,7,[1792,1904,28672,69904,139808]))))))) (.branch 1240 (.branch 1023 (.branch 930 (.branch 868 (.leaf (384464,7,[3328,3536,53248,69904,297088])) (.branch 899 (.leaf (198519,7,[112,1792,1799,65809,131618])) (.leaf (87312,5,[16,1280,20496,69904])))) (.branch 961 (.leaf (218375,6,[7,69889,132354,151554])) (.branch 992 (.leaf (66837,5,[16,21,1280,65809])) (.leaf (226567,6,[7,28672,69889,139266,140546]))))) (.branch 1116 (.branch 1054 (.leaf (265424,5,[16,208,3072,264336])) (.branch 1085 (.leaf (132720,5,[16,112,1536,131632])) (.leaf (265416,5,[8,200,3072,264328])))) (.branch 1178 (.branch 1147 (.leaf (56784,6,[208,3328,4368,34944,53456])) (.leaf (384208,6,[208,3072,53248,69648,366736]))) (.branch 1209 (.leaf (3822,6,[14,224,546,2184,3584])) (.leaf (3549,6,[208,221,273,2184,3328])))))) (.branch 1457 (.branch 1333 (.branch 1271 (.leaf (503819,3,[11,69633,139266,438282])) (.branch 1302 (.leaf (134894,6,[14,238,2184,3584,131618])) (.leaf (226928,6,[112,1536,28672,69648,209456])))) (.branch 1395 (.branch 1364 (.leaf (458939,3,[11,65713,131106,393386])) (.leaf (218887,6,[7,1792,69889,131586,152066]))) (.branch 1426 (.leaf (196727,3,[7,65649,131106])) (.leaf (1847,6,[7,305,546,1792]))))) (.branch 1550 (.branch 1488 (.leaf (30471,5,[7,4353,9986,29186])) (.branch 1519 (.leaf (3808,5,[224,2176,3264,3584])) (.leaf (95488,5,[1280,8192,28672,78080])))) (.branch 1612 (.branch 1581 (.leaf (3814,6,[6,224,546,2182,3584])) (.leaf (132919,6,[7,1792,131618,132614]))) (.branch 1643 (.leaf (79623,6,[7,1792,12802,69889])) (.leaf (227079,6,[7,1792,28679,69889,139778]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK161 : vax vgN8 5283 vgTree161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU161 : V vgN8 5283 [15,240,3840,61440,69905,139810,297096] 10 := vh (Q:=5283) (M:=vgN8) (A:=[15,240,3840,61440,69905,139810,297096]) (K:=10) (target:=5283) (ngoal:=1043292) (m60:=0xfffffffffffffffffffff) (guard:=9150170671482912) (binit:=10007999171930209) (lanes:=[(751479,9),(987135,9),(1048335,8),(722807,7),(751472,7),(855517,7),(908752,7),(921326,7),(1028283,7)]) (vz vgKey161 vgTreeOK161) (by decide +kernel) (bc (vb 0x4508b0e304314714d1d820224620c21e24434838e3e440944a4b04cf52156d4d16e04f16ec5148554626d66d2 ven rfl) (bc (vb 0x3203613a23e440d44e48f4d042c46d4b04f1 ve1 rfl) (bc (vb 0x60450880c70540150d60982022412842c330a34938c3cb40e44d48f41046d42e4b165b6d17ec8606f06d3 vgU151 rfl) (bc (vb 0x40450860310470880490980412422832de3203613a23e440a44b4b04cc52d54e4516ec4cf5545556d66d2 vhj rfl) (bc (vb 0x804908a0cc11a15c19d01808428509e3203623a33e440e4504b04d150654729468350b82c50f52146d531 vgf rfl) (bc (vb 0x1c04909d0da1221551a31e004425b2852c23183613943e441046d48e3915473012de24330b1cd4b01cf1ec1f1 vgf rfl) (bc (vb 0x804908a0cc11a15519d01c09b2853203613a33e240e46d4904d15475c12945cb5ec48f4a44b05f1 vgf rfl) (bc (vb 0x180480890c71141450c604409a2422832c13203613a23e443044b48a48c52d54e49145e6d644f6f1455 vhj rfl) (bc (vb 0xac0c31041451961c621a25b29c2de3073483a23c940a44b48c4cd5184e05213e443046d4944b150e511513 vgU159 rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU177 : V 391906775 17826193 [1472,6029312,385875968,17039425,34078850,68157700] 9 := va (Q:=17826193) (M:=391906775) (A:=[1472,6029312,385875968,17039425,34078850,68157700]) (K:=9) (target:=17826193) (ngoal:=374080582) (m60:=vfe) (guard:=32) (binit:=33) (lanes:=[(5768598,8)]) (by decide +kernel) (bc (vb 14297945111 vbt rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU180 : V 255652800 152064384 [960,61440,3932160,34087040,68174080,136348160] 9 := va (Q:=152064384) (M:=255652800) (A:=[960,61440,3932160,34087040,68174080,136348160]) (K:=9) (target:=152064384) (ngoal:=103588416) (m60:=vf4) (guard:=32) (binit:=33) (lanes:=[(119275968,8)]) (by decide +kernel) (bc (vb 0x5a09b11918b354395413 vbt rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU183 : V 937164855 26214449 [55,922746880,17039361,34078722,272629776,545259552] 9 := va (Q:=26214449) (M:=937164855) (A:=[55,922746880,17039361,34078722,272629776,545259552]) (K:=9) (target:=26214449) (ngoal:=910950406) (m60:=vhh) (guard:=32) (binit:=32) (lanes:=[(391905303,9)]) (by decide +kernel) (bc (vb 0x905b10f1d929335411541735d vgu rfl) vc) (by decide +kernel)
def vfu : va5 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (8653157,6,[37,2368,262209,8390688])) (.branch 62 (.leaf (12586292,6,[52,3328,4195344,8390688])) (.leaf (12848501,7,[53,3392,262209,4195344,8390688])))) (.branch 155 (.branch 124 (.leaf (629410112,5,[2368,17039424,545261568,vgNa])) (.leaf (562825664,6,[2496,17039424,545261568,554172544]))) (.branch 186 (.leaf (902040896,6,[3392,17039424,272630784,545261568,889192448])) (.leaf (868486592,7,[3520,17039424,272630784,545261568,855638144]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (325,3,[5,65])) (.leaf (629410149,7,[37,2368,17039425,545261600,vgNa]))) (.branch 310 (.leaf (1300,3,[20,1040])) (.leaf (1365,4,[21,65,1040])))) (.branch 403 (.branch 372 (.leaf (2340,3,[36,2080])) (.leaf (2405,4,[37,65,2080]))) (.branch 434 (.leaf (3380,4,[52,1040,2080])) (.leaf (3445,5,[53,65,1040,2080])))))) (.branch 713 (.branch 589 (.branch 527 (.branch 496 (.leaf (646449536,4,[2432,545261568,638058624])) (.leaf (919080320,5,[3456,272630784,545261568,906494080]))) (.branch 558 (.leaf (8915072,3,[2176,524416])) (.leaf (629934528,6,[2496,524416,17039424,545261568,vgNa])))) (.branch 651 (.branch 620 (.leaf (8390948,4,[36,2340,8390688])) (.leaf (8653157,6,[2368,262209,8390688,8653120]))) (.branch 682 (.leaf (12586292,6,[3328,4195344,8390688,12586240])) (.leaf (8653157,5,[37,2405,262209,8390688]))))) (.branch 837 (.branch 775 (.branch 744 (.leaf (902037557,6,[53,17039361,272629776,545259552,889192448])) (.leaf (8915328,4,[2432,524416,8915072]))) (.branch 806 (.leaf (2210,3,[34,2080])) (.leaf (12586292,5,[52,3380,4195344,8390688])))) (.branch 899 (.branch 868 (.leaf (1170,3,[18,1040])) (.leaf (629410112,5,[2368,8653120,17039424,545261568]))) (.branch 930 (.leaf (12848501,6,[53,3445,262209,4195344,8390688])) (.leaf (195,3,[3,65])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK184 : vax 937168375 26214833 vfu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhk : V 937168375 26214833 [55,3520,922746880,17039425,34078850,272630800,545261600] 11 := vh (Q:=26214833) (M:=937168375) (A:=[55,3520,922746880,17039425,34078850,272630800,545261600]) (K:=11) (target:=26214833) (ngoal:=910953542) (m60:=0xffffffffffffffffffffffff) (guard:=545392672) (binit:=562436258) (lanes:=[(10226151,9),(14159286,9),(391906775,10),(903089525,10),(937164855,10)]) (vz (vdk vfu) vgTreeOK184) (by decide +kernel) (bc (vb 0x1904709314105b1c91d52c32de4cc1d81c6 vfy rfl) (bc (vb 0x804709311914114915529b2c32d415859e vfy rfl) (bc (vb 10401926807575672029 vgU177 rfl) (bc (vb 0x909b11514f18a1c501c1972962d031835e4874dd1d9643 vgU180 rfl) (bc (vaq rfl vgU183) vc))))) (by decide +kernel)
lemma vhl : V 10385856 9458048 [2496,vds,266304,532608,8521728] 8 := va (Q:=9458048) (M:=10385856) (A:=[2496,vds,266304,532608,8521728]) (K:=8) (target:=9458048) (ngoal:=927808) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhm : V 9850917 9457697 [37,266241,8519712,9699328] 7 := vb 17334940805009342611 vck rfl
set_option maxRecDepth 10000 in
lemma vgU188 : V 9853285 9457953 [37,2368,9699328,266305,vgNf] 8 := va (Q:=9457953) (M:=9853285) (A:=[37,2368,9699328,266305,vgNf]) (K:=8) (target:=9457953) (ngoal:=395332) (m60:=vdy) (guard:=32) (binit:=32) (lanes:=[(9850917,8)]) (by decide +kernel) (bc (vaq rfl vhm) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU189 : V 10383399 9457697 [39,vds,266241,532482,8519712] 8 := va (Q:=9457697) (M:=10383399) (A:=[39,vds,266241,532482,8519712]) (K:=8) (target:=9457697) (ngoal:=925702) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(9850917,8)]) (by decide +kernel) (bc (vaq rfl vhm) vc) (by decide +kernel)
def vgKey190 : Nat → List W → Nat := v8 0x4000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x30c3000471c60009e1023010c20420000c30004d14d2009e3000000432ca025840000430c2000861021010c32800258650004c04d1001c00c30038600e0030030c0430c20000000c3010c20000070470c0430800001c31c0013c73800030c3000001860001c30c0 0x30000004600004100100000042000003000000012000820000000004a02080000000042000000021000012800000250000004c0000000c0000820020000030000004200000004100082000000007000410000000001c000001380000003000000060000000c0 0x208200002082000080023000820020000820000004c000820000000012800218400004104000082002000082080001041000040051000400410010400e001001040020820000000c001080000001041040420000000410400008208000104100000082000041040 0x3000000061860008200200108000000000000004104000861000000020820250000004200000084000001080000020820000400410000c00c30038000000300000042000000000000000000000020020c00000000008208000104100003000000000000000c30c0 0x410400009c000000000000000000000410410009c00000004104000000000000000000000000010c30800250000004c0000001c0000000000000000000000000000000000000000000007000000000000001c000001041000000000000000000001c0000 0x46000000000000000000000000000004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138000000000000000000000000000 0x10000000300000006000000080000000c0000003000000050000000c000000100000002000000040000000c00000014000000280000006000000080000001000000020000000300000006000000180000001800000050000000e00000010000000180000006
def vgTree190 : va5 := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (1847488,6,[192,266304,798912,1835008])) (.branch 62 (.leaf (12480,3,[192,4160])) (.leaf (798912,4,[192,266304,786432])))) (.branch 124 (.leaf (10369472,7,[2496,266304,532608,8521728,vds])) (.branch 155 (.leaf (1847744,5,[448,266304,532608,1835008])) (.leaf (8785920,3,[8519680,8650752]))))) (.branch 279 (.branch 217 (.leaf (1839555,6,[448,266305,524419,1835008])) (.branch 248 (.leaf (8785920,3,[266240,8650752])) (.leaf (195,3,[65,192])))) (.branch 341 (.branch 310 (.leaf (8788032,4,[2112,266304,8650752])) (.leaf (786627,4,[192,262209,786432]))) (.branch 372 (.leaf (1847303,4,[266241,532487,1835008])) (.leaf (1835203,6,[192,262209,786627,1835008])))))) (.branch 620 (.branch 496 (.branch 434 (.leaf (9963938,5,[2432,524450,8390688,9961472])) (.branch 465 (.leaf (9836864,5,[2368,266304,8521728,9699328])) (.leaf (8788288,6,[2368,266304,8650752,8788032])))) (.branch 558 (.branch 527 (.leaf (8785953,4,[33,8519712,8650752])) (.leaf (8788032,4,[2112,8521728,8650752]))) (.branch 589 (.leaf (9834496,4,[8519680,8785920,9699328])) (.leaf (137573,6,[37,2368,4161,133152]))))) (.branch 713 (.branch 651 (.leaf (10366976,5,[532480,8519680,8785920,vds])) (.branch 682 (.leaf (10103204,6,[36,2432,532608,vgNf,9961472])) (.leaf (12480,3,[192,8320])))) (.branch 775 (.branch 744 (.leaf (8785953,4,[33,266241,8650752])) (.leaf (10358819,6,[266241,524323,8519712,vds]))) (.branch 806 (.leaf (9320640,6,[2240,266304,798912,8521728,9175040])) (.leaf (798912,4,[192,532608,786432])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK190 : vax 10385895 9458081 vgTree190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg8 : V 10385895 9458081 [39,2496,vds,266305,532610,vgNf] 10 := vh (Q:=9458081) (M:=10385895) (A:=[39,2496,vds,266305,532610,vgNf]) (K:=10) (target:=9458081) (ngoal:=927814) (m60:=vhg) (guard:=vgNf) (binit:=8788065) (lanes:=[(10385856,9),(162279,9),(9853285,9),(10383399,9)]) (vz vgKey190 vgTreeOK190) (by decide +kernel) (bc (vaq rfl vhl) (bc (vb 0x470931590431c91d52db30634c39845e vfy rfl) (bc (vaq rfl vgU188) (bc (vaq rfl vgU189) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vg9 : V 65535 2621 vgA5 9 := va (Q:=2621) (M:=65535) (A:=vgA5) (K:=9) (target:=2621) (ngoal:=62914) (m60:=vf4) (guard:=2080) (binit:=2145) (lanes:=[(46967,8),(56251,8)]) (by decide +kernel) (bc (vb 0x1905e09c0cf1011841d22132582962d531f3621b03e44072ca29710d08504306b36f3f1 via rfl) (bc (vb 0xd0520850cf0811911c32132582972d51df36f0e13e40482ca06b0f03f1 vim rfl) vc)) (by decide +kernel)
lemma vhn : V 23622410262 2147500048 [22,90112,ves,vgo] 5 := va (Q:=2147500048) (M:=23622410262) (A:=[22,90112,ves,vgo]) (K:=5) (target:=2147500048) (ngoal:=21474910214) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU213 : V 32212377630 2147500048 [30,122880,ves,8589967368,vgo] 6 := va (Q:=2147500048) (M:=32212377630) (A:=[30,122880,ves,8589967368,vgo]) (K:=6) (target:=2147500048) (ngoal:=30064877582) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma ve2 : V 4793490 144 [1152,73728,4718592,532610] 5 := va (Q:=144) (M:=4793490) (A:=[1152,73728,4718592,532610]) (K:=5) (target:=144) (ngoal:=4793346) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vho : V 369188886 16400 [90112,369098752,33562626,67125252] 5 := va (Q:=16400) (M:=369188886) (A:=[90112,369098752,33562626,67125252]) (K:=5) (target:=16400) (ngoal:=369172486) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU226 : V 32715694110 2281717776 [30,122880,503316480,4362092548,8724185096,17448370192] 9 := va (Q:=2281717776) (M:=32715694110) (A:=[30,122880,503316480,4362092548,8724185096,17448370192]) (K:=9) (target:=2281717776) (ngoal:=30433976334) (m60:=281474976710655) (guard:=37479099070394009632) (binit:=40992764608243447971) (lanes:=[(23622410262,6),(28353601562,7),(6543138822,6),(10905231370,6),(19629416466,6),(32212254750,6),(32212377600,6),(32715571200,6),(15032442894,6),(15267266574,6),(15267323904,6)]) (by decide +kernel) (bc (vaq rfl vhn) (bc (vb 0x6109d0c310f36211c3c441066305a342 vgU213 rfl) (bc (vb 0x5108e1201cf2830614db59a ve2 rfl) (bc (vb 0x510ce1201dc29a0d73d4062 ve2 rfl) (bc (vb 0x4b1081200633514dd59a ve2 rfl) (bc (vb 0x8e0d41081202a34215a2 ve2 rfl) (bc (vb 0x501201cf2a13424144225a3 ve2 rfl) (bc (vb 0x5a1201dc2a235b4214dd5a3 ve2 rfl) (bc (vb 0x5d09b0da1203513ce0a1062 vho rfl) (bc (vb 0x5d09a0db12034439c422091061 vho rfl) (bc (vb 0x5a09011c34238541b823861 vhn rfl) vc))))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU227 : V 33806217247 2298499089 [31,126976,520093696,1090523137,4362092548,8724185096,17448370192] 11 := va (Q:=2298499089) (M:=33806217247) (A:=[31,126976,520093696,1090523137,4362092548,8724185096,17448370192]) (K:=11) (target:=2298499089) (ngoal:=31507718158) (m60:=0x7ffffffffffffffffffffff) (guard:=vgn) (binit:=2304829434018) (lanes:=[(7633661959,9),(11995754507,9),(16106188815,9),(16357785615,9),(25081937943,9),(25082032128,9),(32715694110,10)]) (by decide +kernel) (bc (vb 0xf05108e1201c120d29f08b0614db51959a vie rfl) (bc (vb 0xf05109f0ce1201dc21929a3150d73d4062 vie rfl) (bc (vb 0x808e0da12020d29f3db421722 vgu rfl) (bc (vb 0x809a0ce12021929f39c422721 vgu rfl) (bc (vb 0x904305b10f1d929f36112042364270e vgu rfl) (bc (vb 0x630a11201d920d29f34341b64240e71a vgu rfl) (bc (vaq rfl vgU226) vc))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhp : V 218157888 151015680 [832,53248,16781376,134251008] 7 := vb 0x4a0871591dc2062db3153983d4 vex rfl
set_option maxRecDepth 10000 in
lemma vgU234 : V 218157901 151015681 [13,832,53248,16781377,134251016] 8 := va (Q:=151015681) (M:=218157901) (A:=[13,832,53248,16781377,134251016]) (K:=8) (target:=151015681) (ngoal:=67142220) (m60:=vgN9) (guard:=32) (binit:=32) (lanes:=[(218157888,8)]) (by decide +kernel) (bc (vaq rfl vhp) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhq : V 486659933 151015697 [29,1856,118784,16781377,134251016,268502032] 10 := va (Q:=151015697) (M:=486659933) (A:=[29,1856,118784,16781377,134251016,268502032]) (K:=10) (target:=151015697) (ngoal:=335644236) (m60:=vf4) (guard:=545392672) (binit:=562702497) (lanes:=[(486541149,9),(218157888,8),(469763868,8),(469876764,8),(218157901,9)]) (by decide +kernel) (bc (vb 0x4709f0d310d15922025428e45d5dc6a4 vgU0 rfl) (bc (vaq rfl vhp) (bc (vb 0x920ce10d2182542936a46e071f vgU2 rfl) (bc (vb 0x920ce10d3983d44136a46e071f vgU2 rfl) (bc (vaq rfl vgU234) vc))))) (by decide +kernel)
lemma vhr : V 32767 1326 [7,56,448,3584,4681,10532] 8 := va (Q:=1326) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=1326) (ngoal:=31441) (m60:=vhh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU242 : V 65535 3158 vgA5 8 := va (Q:=3158) (M:=65535) (A:=vgA5) (K:=8) (target:=3158) (ngoal:=62377) (m60:=vfe) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhs : V 65535 598 vgA5 8 := va (Q:=598) (M:=65535) (A:=vgA5) (K:=8) (target:=598) (ngoal:=64937) (m60:=vgm) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU248 : V vgN8 11350 [15,240,3840,61440,69905,148548,297096] 10 := va (Q:=11350) (M:=vgN8) (A:=[15,240,3840,61440,69905,148548,297096]) (K:=10) (target:=11350) (ngoal:=1037225) (m60:=0x7ffffffffffffffffffffff) (guard:=vgNb) (binit:=35995916385) (lanes:=[(751479,9),(978670,9),(987135,9),(1044735,9),(1048335,9),(1048560,9)]) (by decide +kernel) (bc (vb 0xe11041451861d22072482892d830a34b38c3e440d40e4b04cf5204eb7ad5314134d1794795 vhr rfl) (bc (vb 0x210c11181481891471522452862c432434b38c3ca43048d4cf5203eb7ad5314d34d04d1794795 vhr rfl) (bc (vb 0x31f3603a13e440d44e48f4d042b46d4b04f1 vgU242 rfl) (bc (vb 0x2132542952d830934a38b3cc40d44e40f4504214647ab7ed4304717917d2 vhs rfl) (bc (vb 0x41181541951d32082462872c530c34a38b3c940f44e3cd4504214647ab7ed4304717917d2 vhs rfl) (bc (vb 0x1606c0b00d21011431821c42052472862c830934b38a3cc40d3ce48f4d051c4135de65f6a15205e46546986b1a91b1ab1b ve1 rfl) vc)))))) (by decide +kernel)
lemma vht : V 221564941 152064001 [13,53248,3407872,68173828,136347656] 7 := va (Q:=152064001) (M:=221564941) (A:=[13,53248,3407872,68173828,136347656]) (K:=7) (target:=152064001) (ngoal:=69500940) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgg : V 630607872 26234880 [151552,vgNa,17043456,68173824] 6 := va (Q:=26234880) (M:=630607872) (A:=[151552,vgNa,17043456,68173824]) (K:=6) (target:=26234880) (ngoal:=604372992) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU271 : V 14110773 9457713 [217088,13893632,266241,1064964,8519712] 8 := va (Q:=9457713) (M:=14110773) (A:=[217088,13893632,266241,1064964,8519712]) (K:=8) (target:=9457713) (ngoal:=4653060) (m60:=vdy) (guard:=2080) (binit:=2145) (lanes:=[(5591061,7),(13844532,7)]) (by decide +kernel) (bc (vb 0x1509311830f41209b01959e vgg rfl) (bc (vb 0x9311815530639941e45b59210f vgg rfl) vc)) (by decide +kernel)
def vfv : va5 := (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (681574400,3,[10485760,545259520])) (.branch 62 (.leaf (204472320,3,[3145728,68157440])) (.leaf (671088680,3,[40,536870944])))) (.branch 155 (.branch 124 (.leaf (681574440,4,[40,10485760,545259552])) (.leaf (201375744,3,[49152,67125248]))) (.branch 186 (.leaf (204521472,4,[49152,3145728,68173824])) (.leaf (681738240,4,[163840,10485760,545390592]))))) (.branch 310 (.branch 248 (.leaf (671252520,4,[40,163840,537002016])) (.branch 279 (.leaf (681738280,5,[40,163840,10485760,545390624])) (.leaf (204472332,4,[12,3145728,68157444])))) (.branch 372 (.branch 341 (.leaf (749731840,4,[11534336,68157440,545259520])) (.leaf (201375756,4,[12,49152,67125252]))) (.branch 403 (.leaf (204521484,5,[12,49152,3145728,68173828])) (.leaf (204472320,3,[3145728,136314880])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (681836585,6,[41,262145,10747904,545259552])) (.branch 496 (.leaf (1310725,3,[1048580,1310720])) (.leaf (671088681,4,[1,41,536870944])))) (.branch 589 (.branch 558 (.leaf (681574400,3,[10485760,136314880])) (.leaf (1310725,3,[5,1048580]))) (.branch 620 (.leaf (682004480,5,[167936,10747904,136347648,545390592])) (.leaf (8785920,3,[135168,8519680]))))) (.branch 744 (.branch 682 (.leaf (201375744,3,[49152,134250496])) (.branch 713 (.leaf (204734477,5,[13,3407872,68157444,136314888])) (.leaf (3407885,4,[13,1048580,2097160])))) (.branch 806 (.branch 775 (.leaf (10915840,4,[167936,2129920,8519680])) (.leaf (204521472,4,[49152,3145728,136347648]))) (.branch 837 (.leaf (671219752,5,[131072,131112,537002016])) (.leaf (204734477,6,[13,3407885,68157444,136314888])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK273 : vax 766955565 160452641 vfv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU273 : V 766955565 160452641 [45,184320,11796480,68173828,136347656,545390624] 10 := vh (Q:=160452641) (M:=766955565) (A:=[45,184320,11796480,68173828,136347656,545390624]) (K:=10) (target:=160452641) (ngoal:=606502924) (m60:=vhg) (guard:=142971416741920) (binit:=147578894035042) (lanes:=[(221564941,8),(755159085,9),(698781737,8),(221564928,7),(630456357,7),(630607872,7),(698613801,7),(630607909,9)]) (vz (vdk vfv) vgTreeOK273) (by decide +kernel) (bc (vaq rfl vht) (bc (vb 0x908c0c714831535e3983d345445b31c399 vhl rfl) (bc (vb 15029089205765637790 vht rfl) (bc (vb 0xf09014d49e51955b5dc518553 vh9 rfl) (bc (vb 0x1509b14f3014433195cd45e vgg rfl) (bc (vb 13241791961 vgg rfl) (bc (vb 6954764972938606041 vh9 rfl) (bc (vb 0x609211901830138d41b09350f59e vgU271 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU293 : V vgN8 11353 vgA6 10 := va (Q:=11353) (M:=vgN8) (A:=vgA6) (K:=10) (target:=11353) (ngoal:=1037222) (m60:=0x7ffffffffffffffffffffff) (guard:=vgNb) (binit:=35995916385) (lanes:=[(782591,9),(917263,9),(983024,9),(1013623,9),(1031099,9),(1044206,9)]) (by decide +kernel) (bc (vb 0x2132542952d830b34c38d3ce40944a42844f45f3e34617f146d3e49129919ac9a5 ven rfl) (bc (vb 0x70460880c50ec0530110922032422842c134c38e3cb38a2273894cf5245e37957f182d5d479091f9e1928 ven rfl) (bc (vb 0x110540930e11072032422812c434c38b3ce3a544a44f5125e37987f13ed7a479051f9959ec ven rfl) (bc (vb 0x490850d508214a1861d208418c2881b030334b3873e440d48f4d041c5615d36ad42075b79441e7b19119989ec9e59e7 ve1 rfl) (bc (vb 0x200a09b0c61010c91b01c51cc29530334b3a13c740e44d48f4d041c5645d366d45a42075279441e5d65f19119ac9d87a8 ve1 rfl) (bc (vb 0x180490850c10ac14c18818405328628231f34b3873c340d44f4d051c56152076d41451e8f19119959f09a8 ve1 rfl) vc)))))) (by decide +kernel)
lemma vhu : V 32767 1449 [4111,8432,273,546,1092,2184] 8 := va (Q:=1449) (M:=32767) (A:=[4111,8432,273,546,1092,2184]) (K:=8) (target:=1449) (ngoal:=31318) (m60:=vhh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhv : V 65535 2713 [4103,8248,16832,585,1170,2340] 8 := va (Q:=2713) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=8) (target:=2713) (ngoal:=62822) (m60:=vfe) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU312 : V 32767 1337 [4111,8432,273,546,1092,2184] 7 := va (Q:=1337) (M:=32767) (A:=[4111,8432,273,546,1092,2184]) (K:=7) (target:=1337) (ngoal:=31430) (m60:=vhh) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhw : V vgN8 23097 vgA6 10 := va (Q:=23097) (M:=vgN8) (A:=vgA6) (K:=10) (target:=23097) (ngoal:=1025478) (m60:=0xffffffffffffffffffffffff) (guard:=vgNb) (binit:=37069658209) (lanes:=[(917263,9),(983024,9),(1013623,9),(1039837,9),(1044206,9),(782591,8)]) (by decide +kernel) (bc (vb 0x1251711901d22052462872c830934a38b38c40d3a748e4cf51b55c5de6135285555d64d84d9 vhu rfl) (bc (vb 0x250520900f11011441831c22052482872c630934c38b38a42738d48e4cf51b55c5de6135285555d64d14d84d9 vhu rfl) (bc (vb 0xf11041451861d22072482892d830a34b38c3de40d40e48f4d051955b49c5285674a54d34d1555 vhv rfl) (bc (vb 0x40520860050b11831c22072582892c830a35e38c3cb40e38d48f4d051955b49c5285674a5413555 vhv rfl) (bc (vb 0x180450890c106c14818c14409324628a18231934738b3c340d44f3ce4d053155c41465e6ad55a9119959f06a86a7 ve1 rfl) (bc (vb 0x2132552962d830934a38b3cc40d44e4284cf45b4dc3de6254674f1611 vgU312 rfl) vc)))))) (by decide +kernel)
lemma vdv : V vgN8 2417 vgA1 7 := va (Q:=2417) (M:=vgN8) (A:=vgA1) (K:=7) (target:=2417) (ngoal:=1046158) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfz : V vgN8 1385 vgA7 7 := va (Q:=1385) (M:=vgN8) (A:=vgA7) (K:=7) (target:=1385) (ngoal:=1047190) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU375 : V vdl 6229 [32775,65592,131520,265728,552960,1053257,2106514,4213028] 7 := va (Q:=6229) (M:=vdl) (A:=[32775,65592,131520,265728,552960,1053257,2106514,4213028]) (K:=7) (target:=6229) (ngoal:=16770986) (m60:=0xfffffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU377 : V vgNc 16952 vgA2 7 := va (Q:=16952) (M:=vgNc) (A:=vgA2) (K:=7) (target:=16952) (ngoal:=33537479) (m60:=0xfffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vbp : V 65535 369 vgA0 6 := va (Q:=369) (M:=65535) (A:=vgA0) (K:=6) (target:=369) (ngoal:=65166) (m60:=vgm) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhx : V 65535 413 vgA0 6 := va (Q:=413) (M:=65535) (A:=vgA0) (K:=6) (target:=413) (ngoal:=65122) (m60:=vfe) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma veo : V 65535 302 vgA0 6 := va (Q:=302) (M:=65535) (A:=vgA0) (K:=6) (target:=302) (ngoal:=65233) (m60:=vgm) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhy : V vgN8 817 vgA1 6 := va (Q:=817) (M:=vgN8) (A:=vgA1) (K:=6) (target:=817) (ngoal:=1047758) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhz : V vgN8 597 vgA1 6 := va (Q:=597) (M:=vgN8) (A:=vgA1) (K:=6) (target:=597) (ngoal:=1047978) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh0 : V vgN8 2133 vgA1 6 := va (Q:=2133) (M:=vgN8) (A:=vgA1) (K:=6) (target:=2133) (ngoal:=1046442) (m60:=0x7ffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vb6 : V 65535 305 vgA0 5 := va (Q:=305) (M:=65535) (A:=vgA0) (K:=5) (target:=305) (ngoal:=65230) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU416 : V vgN8 778 vgA1 5 := va (Q:=778) (M:=vgN8) (A:=vgA1) (K:=5) (target:=778) (ngoal:=1047797) (m60:=vhg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgh : V 4095 29 [71,184,265,530,1060] 4 := va (Q:=29) (M:=4095) (A:=[71,184,265,530,1060]) (K:=4) (target:=29) (ngoal:=4066) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU421 : V 4095 46 [67,140,304,533,1066] 4 := va (Q:=46) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=46) (ngoal:=4049) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma ve3 : V 65535 266 vgA0 4 := va (Q:=266) (M:=65535) (A:=vgA0) (K:=4) (target:=266) (ngoal:=65269) (m60:=549755813887) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vc5 : V 511 13 [19,44,69,138] 3 := va (Q:=13) (M:=511) (A:=[19,44,69,138]) (K:=3) (target:=13) (ngoal:=498) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vha : V 4095 25 [67,140,304,533,1066] 3 := va (Q:=25) (M:=4095) (A:=[67,140,304,533,1066]) (K:=3) (target:=25) (ngoal:=4070) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU448 : V vgNc 20777 vgA2 8 := va (Q:=20777) (M:=vgNc) (A:=vgA2) (K:=8) (target:=20777) (ngoal:=33533654) (m60:=0x3ffffffffffffffffffffffffffff) (guard:=32) (binit:=33) (lanes:=[(31317261,7)]) (by decide +kernel) (bc (vb 0x30540c212b16d1a61e825e2872c830635a3843c540a46548c38b50f57058d5ce6105ec6d94274514714a94925d65ae veo rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhb : V vgNc 22569 vgA2 8 := va (Q:=22569) (M:=vgNc) (A:=vgA2) (K:=8) (target:=22569) (ngoal:=33531862) (m60:=0x3ffffffffffffffffffffffffffff) (guard:=32) (binit:=33) (lanes:=[(31317261,7)]) (by decide +kernel) (bc (vb 0x90560880c711e15c0e50a70032542822c130635a3853c440c46948a48b50f4ae58e5cd6105ab53161195262896c595b30497b13 vbp rfl) vc) (by decide +kernel)
lemma vh1 : V vgN8 3158 vgA7 7 := va (Q:=3158) (M:=vgN8) (A:=vgA7) (K:=7) (target:=3158) (ngoal:=1045417) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh2 : V vgNc 50537 vgA2 9 := va (Q:=50537) (M:=vgNc) (A:=vgA2) (K:=9) (target:=50537) (ngoal:=33503894) (m60:=0xffffffffffffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9722056321407073) (lanes:=[(25130871,8),(32501486,8),(32968703,8),(33288447,8),(33488880,8),(30871005,7),(31183069,7),(31317261,7),(31382992,7)]) (by decide +kernel) (bc (vb 0xe71041451861d52072482892ec30a34b38c3d840d44e48f4d05525934f061492b9655669ed5715969d7628 vdv rfl) (bc (vb 0x270c11151451861c421824b24c32c3483893c740d44e4904cf4b05525934d161492b9655669ed5716169d7 vdv rfl) (bc (vb 0x3303713953d840d44e48f4e849055159261492c96d9a5626aa7a96617 vfz rfl) (bc (vb 0x60480850c70820042152702982f130a34c3893cb40e44d4a84cf4d155359059261492c96d9a5566aa7a96a97 vfz rfl) (bc (vb 0x2806d0b00e71011421831c42052462872c830934a38b3cc42544d48e4cf5105515925d361456c9585265b1a95a9762b vh1 rfl) (bc (vb 0x606708408502d1811c22522872c83133543953d840b30c36857058d3ce61091196b5ac625596617631 vbp rfl) (bc (vb 0x50670840860020ad1811c32152532982d23083543873c940b2ca2e834c3ce57058d40f61091196b92c625616631 vbp rfl) (bc (vb 0x520820c31131551981e820426d2852c63073543883c940a3e634c34d56c58e58f61091162b9b05a5627631 vhx rfl) (bc (vb 0x130540950ed1071581091042522862c53013683833c242524c30b3ca38d57058f58e61096b9ac5a65a7596617631 veo rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vh3 : V vgNc 7254 vgA2 9 := va (Q:=7254) (M:=vgNc) (A:=vgA2) (K:=9) (target:=7254) (ngoal:=33547177) (m60:=0x3fffffffffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=640507479147030625) (lanes:=[(25130871,8),(32968703,8),(24577911,7),(24866935,7),(30871005,7),(31382992,7),(31919854,7),(33423119,7),(24999687,6),(31317261,6)]) (by decide +kernel) (bc (vb 0x40450860150470880490ac04a04b04c0583013423833de40e44f4904cd4d15525934f06146676995a892996b59b92d971917 vdv rfl) (bc (vb 0x31935a39b3de40d44e48f4e95105515925d35545a75e852b96c5ad5f0571956 vh1 rfl) (bc (vb 0xe81041451861d22072482892d831935a39b3de40a40b48c4e950d54e58f4b051056d5935319519949559a6aa7ad6ad7aeb veo rfl) (bc (vb 0x40450860270470880490920532542952d83013423833de40b38c36840d54e58f5b061066d6996b192995195a55baa6ad6a97 vbp rfl) (bc (vb 0x70580890c81041520060812682832c231935a39b3de40c48a4e950d57058f40e51042d5935319519945959a6aa7ad6a97aeb veo rfl) (bc (vb 0x130580950e71071521091042542862c530135a3833c242828c30b38d57058f3ce61062d69977192995159e95baa6ad6a97aeb vbp rfl) (bc (vb 0x120440860450580870890a82412832c231935a39b3de40b24c48a4e953054d58f48e5504ad5935719519949559a6aa7ad6 veo rfl) (bc (vb 0x404708108a11915a0671de2060892833053483823cb4694d250e54f58d5d05945d56ac5e892d96b55b5b0971917 vh0 rfl) (bc (vb 0x404508602806b0ac1ad1d22072482892d83013423833de40b26748c4ca50d54e58f4b06106556996b19299514da4db566596 vb6 rfl) (bc (vb 0x70580890c812b16c02d0d20842682862c530135a3833c240c3a748b4ca50d57058f3ce61061569977192995159e4db4964d7 vb6 rfl) vc)))))))))) (by decide +kernel)
lemma vh4 : V vdl 9425 [32799,66528,162816,263201,526402,1052804,2105608,4211216] 7 := va (Q:=9425) (M:=vdl) (A:=[32799,66528,162816,263201,526402,1052804,2105608,4211216]) (K:=7) (target:=9425) (ngoal:=16767790) (m60:=0xfffffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU484 : V vgNc 37985 vgA2 7 := va (Q:=37985) (M:=vgNc) (A:=vgA2) (K:=7) (target:=37985) (ngoal:=33516446) (m60:=0x3ffffffffffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey490 : Nat → List W → Nat := v8 0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1b4a02802d204a40718c601309801301d4a50001c118c4a802b5000b882312a00a82a542a0054038294a190c80192c00b58003631044a28280a1150441128c0a500466200444ca4004866018c0 0x1080200010042000084200009800000108400000108400002a00000802100000002a000000540000842000000190000058000021004008000a0010001100400500004000440080004802000c0 0x2000280040002401000600100800100400500004000440800350001000110000a800040200040002108000c80000000b000002100400202800004044000080a00002220000042400000401800 0x80a000008204840200c00020100130080a0000080188420008400020822102000802102a0010008000a0100800104001080004000442000802010004010800210004020004080400082000840 0x1142008021200000418840100800100114210001011000800210000888000080020084020004001001400804000808002100010110008002008100040102000840040200040402000404001080 0x200080200000000002028001008001020008400022200000000000000000000000000000000000000000000000000 0x60000000c000000180000003000000060000000c000000180000003000000080000000c0000002000000040000000800000010000000180000003000000060000000c000000180000003
def vgTree490 : va5 := (.branch 310 (.branch 155 (.branch 62 (.branch 31 (.leaf (106961088,3,[2097344,4200448,33556544,67113088])) (.leaf (160727049,3,[1048585,8683520,16809985,134479880]))) (.branch 93 (.leaf (295206929,3,[1048593,8945664,16809985,268959760])) (.branch 124 (.leaf (341856896,3,[2097792,4214784,67113088,268452352])) (.leaf (290472977,3,[1048593,4211712,16778241,268451856]))))) (.branch 217 (.branch 186 (.leaf (340807700,3,[1048596,4214784,67112964,268451856])) (.leaf (14205969,4,[33793,540688,1048593,4211712,8945664]))) (.branch 248 (.leaf (369121984,4,[704,22528,33556544,67113088,268452352])) (.branch 279 (.leaf (420249625,4,[25,819200,16809985,134479880,268959760])) (.leaf (7361172,4,[4228,16912,1048596,2097792,4214784])))))) (.branch 465 (.branch 372 (.branch 341 (.leaf (353009685,3,[21,16809985,67796996,268959760])) (.leaf (352343061,4,[21,21504,16778241,67112964,268451856]))) (.branch 403 (.leaf (12091953,3,[524816,1048593,2130465,8945664])) (.branch 434 (.leaf (352343712,3,[21504,16778912,67113088,268452352])) (.leaf (7358001,3,[16912,1048593,2098721,4211712]))))) (.branch 527 (.branch 496 (.leaf (15356544,3,[541184,2097792,4214784,9048192])) (.leaf (319389715,3,[622592,16809985,33619987,268959760]))) (.branch 558 (.leaf (14883008,3,[67648,2097344,4200448,8589440])) (.branch 589 (.leaf (11829545,3,[262408,1048585,2130209,8683520])) (.leaf (14307348,3,[540688,1048596,4214784,9048068])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK490 : vax 1073741823 315601 vgTree490 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU490 : V 1073741823 315601 [1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656] 10 := vh (Q:=315601) (M:=1073741823) (A:=[1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656]) (K:=10) (target:=315601) (ngoal:=1073426222) (m60:=0xffffffffffffffffffffffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9436253108447394) (lanes:=[(930111223,8),(1038021661,8),(1069515775,8),(1072693216,8),(804765167,8),(896554677,7),(903533589,7),(1006497659,9),(1056930782,9)]) (vz vgKey490 vgTreeOK490) (by decide +kernel) (bc (vb 0x60480850ed08700208422624328a30935638b3d941a45b49c4de50e50d58f5e93d13d345046e7129159309a89979b172791d vfz rfl) (bc (vb 0x905b08a0cc10b1701951d80260960f13063483873c141a4424844c34e858e58d61042e4516d371275491991e9a991799c72791d vfz rfl) (bc (vb 0x2ab2ec32d36e3b13cb40c44d48e4cf5105515a85d26136546956d671775891b95c730a1e vh4 rfl) (bc (vb 0x2d06b0ae0ec13114c18e1cb20d24f1c21442011832453c74094464884ca5285525905d16146566936d571775891b95c970a1e66671965d vh4 rfl) (bc (vb 0x1291451861c720826c2892ca30b34c3ae3cd40e44f4904de5115525935d46156566976d87306d993195a9eda9caa59e69eb vgU484 rfl) (bc (vb 0x50670840ab0060021ad1c12252432882d43073563893d941a45b49c2de50b34a58c5e93ce43044d4ae70f590715953728717731ad1add vbp rfl) (bc (vb 0x705b0880eb1091530150981252672842d43053563863c141a44239c2c33cc36858b3ca60d43044e3ae70f75095e96945796d471ad1952726add vbp rfl) (bc (vb 0xb00c31041451861e82072482892ca32b34b38c3cd40e45b48f4d05115525935d461565666d6d771875993195a6eea1c71eae5a2c vhb rfl) (bc (vb 0x2b04b0890ca10c15b18f1cd08e0d00701031c11021841a84074454864c85135545915d262d6576d671875993195a96ea1ca1eae5a26a2c vhb rfl) vc))))))))) (by decide +kernel)
def vb4 : Nat → List W → Nat := vgz 0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x340d0000d034006b5a000007380e003400035ad03400035a00140001ce705140a02800140d6b400046310001101c00380e70000d6800d0000039c07034006b5a000000035ad00000681ad03400035a00240d0340d01940300c0026290000901c0001ce00340d0000d000006b40d034006b4000180039ce004400b8017000e0014a500385294000340d0340d016a501405001a08c411001a0a501401c0039ce0015c0294a0044a00441101c0001ce001c0001ce005180a5000016850140005415a82a0054150001505400a82a0014c0014a000015002b5034006b5a001c0701c0700000035ad03400035a00000739c0001c0701c0000015056a0054150540005400056a001940300c00340d034050001ce001c0000e701c000c0b0016b0024b0016b01cc029ce0026a902409019c0318c0026290000901940300c0001a0a5014001a08c4110452088011000198801900000b02d20180039ce0011c039ce00340d034090168d0340d034006b5a00000301ce005400ad40001c0701c070000d034a0024090340d026a902409019c0318c0006e1014a5011e0214a505800b1ac00541105415007a12940505400a80150641902419026890240005400ad6800641904419026390641905400ad400054000541505800b52c0051c0b52c0015c0294a0016a501405 0xd00000000000340000000000e0000000000d000000340000000000e000100a00000000003400000200001100000000e0000000000d0000001c000000003400000000000d000000000d0000003400000000000d00040000c0000200000900000000e0000000000d000000000d000000340000000000e0000003001700000004210000108400000000000d0002000005000000840100000210040000001c00000800140000020000110000001c000000001c0000100a0000000800140000000002a0000150000000000002a0000800140000000002a000000034000000000007000000000d00000034000000001c000000001c0000000002a0000150000000000002a000040000c0000000340000000e000000000001c00000000160000010002100040000e0000800240000040000c0002090000000040000c0000002100400000084010002000011000000001900000002c000000000e0000001084000000034000000802008000000340000000000e000000054000000001c000000003400000000100d000200000900040000c00002001085000200000500000002c0000000001500020210050000000015000000001900209000000000005400000000001900010040100000005400000000001500000002c000040002c000080014000008001400 0x40100001000006800000001380200000003400004000042000000008470100020080000086a000004010000100000380000000108001000000840100400085a000000005a100000081a100400005a00000003400001003000000209000000000001c000040100001000000340000400084000000001c0000000b800000000010840000421000000000340000080014000000084010000008401000000380000010028000004000040100400004e000400004e0010002100000401004000001500000004010000100400a80200040000420000010002100000680000000001c00000000042100400004200000038000004010040000001004200040100400004000042000100300000000d00000000042001c0000270040000080010b00002000420008001c000020900000000800180000401000010090030040000008401000000840100040008001000018800100000200920000001c0000040000e00000d00000000800340000400085a00000001c0000400a8400004010040100001004a000000034000020900000001003000000040000a000040004a100000b00000000005400000800140000000a80000001900000004010040000000a80000001900000000200001900000a8000000000540000000b0000000801504000440084a00040100401 0x10040000d00400084200000210040004000042101000010800000001c0004040802800000d00000042110001000400080210000420004000001080701000210800000001084000002008401000010800000d010040080010040004010000100400004200100d00004000000840101000210000000038420004000800100020000050008001400004010040100401004010002000011000200001400400084e000400084200400004010010000108000800008400400084000010040100000401a80200100400015010002008000440004a0000040009500400084200040100401000000108401000010800000108400010040100000004010800100401000010000108000800100400040100401000084000800004200800000b00000000080010b00400084200040100401009003084002028000090100020080000202101400020000110050088001000090800900000300c200000384200008001c0000401004010020d00000010002108000001004200100021000010070100400004010800000901004004010040100880118400008001400000800140000800108400040100401001002800000400080010040100401020880240000400086800040100401002190000000400084000040000401008001504000100b000000500284200102401005 0x20080000801000210800000420080010000108402000021a00040000421000000000000401084000000000000008001004700008680080000021004020006a100000000210800000681080200002100004010040101000200800200800008008000084002008000080000021004020006a0000100021080004002800500040004a100100280000100d01004010040100400080844100008085010010002108000440084a0040800441001800018c0010000108004080850000120501000010042008004010000100400080200010000108000010002100100021080010040100400000025a902400025a00000421000018070180000010056000401005400040000560000940100400100401004000108001000008401000040100021000400016000800288400202802009010002108000000000000000000000000800500000080044000400080010000108001000000802100080010840001003842001004010090040100401024006a52000002018c004000840000180601807000090242000401004010208802408010002108000201010840010020421010002108001011010040020121004010002000402008020080000000000010002108002008044080040100401010002100001000010040100021080010002108001000210800120501004 0x2000421a0000070000002000021a80000000000010000108400000000000100421000000000000001000200840000d000000000038000000000000000000034000000000000000000000002008020080000000000000000000001000010800000000000000006a008000000000001800318c004000800100008001400002052100002409024090120501004001008800000100a000001800318c001000210800000000000000000000000000000000000000000000000000004010802000000000000000000000000000000000001500000024004a5a001807018060000003400000000000000007318000000000000000150000000000000000000000000000000000002008020050001c000000000e0000000802000420020b000000100021080000000000000000000000000000000000000000000100a000000100884010000000000000190000000000b0000010002108001000210800200802008010040100d00000000000000301080000000000000000000000000d00000020080200800000000000000000000004010042101000210840400081a0004010040100040108401040008001004010024100000000000040008420004010040100200806408040008400004000040100400084200040008420000000000000000000000 0x3000000000400000000040000000004000000000300000000050000000003000000000500000000030000000004000000000400000000040000000004000000000400000000030000000003000000000500000000030000000003000000000400000000030000000004000000000300000000050000000005000000000400000000040000000004000000000400000000040000000004000000000400000000040000000003000000000300000000040000000003000000000300000000040000000003000000000300000000030000000004000000000400000000040000000004000000000300000000040000000003000000000400000000030000000003000000000400000000060000000005000000000500000000050000000005000000000600000000040000000004000000000300000000030000000004000000000400000000030000000005000000000500000000060000000006000000000600000000060000000004000000000500000000040000000004000000000500000000050000000004000000000400000000050000000005000000000600000000060000000005000000000400000000060000000003000000000600000000060000000006000000000400000000040000000006000000000600000000040000000004
def vbo : va5 := (.branch 1920 (.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (6078600197,4,[vem,vgNe,4332720133,4837085188])) (.branch 80 (.leaf (5838640288,4,[vem,1140884640,1342342176,vgNd])) (.leaf (21945340608,6,[67109568,134303808,269156352,vgNd,17180410368])))) (.branch 160 (.leaf (23623062208,6,[704,720896,2147569728,vgNd,17180410368])) (.branch 200 (.leaf (22548599829,4,[21,21504,1073742849,4294971396,17179885584])) (.leaf (22549287936,4,[21504,688128,1073775616,4295102464,17180409856]))))) (.branch 360 (.branch 280 (.leaf (10260341785,6,[16793616,33554457,563085312,vgNe,8598348808])) (.branch 320 (.leaf (26869777433,6,[25,26214400,vgNe,8598340616,17196662800])) (.leaf (22549288576,6,[21504,688128,1073776256,vgNd,17180410368])))) (.branch 400 (.leaf (10344211456,3,[546308096,1074791424,8732550144])) (.branch 440 (.leaf (26869769241,6,[25,26214400,vgNe,8598331400,17196655632])) (.leaf (22549266453,4,[21,688128,1073774593,4295098372,17180393488])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (2048037893,5,[33689605,vem,268599296,538054660,1074824193])) (.branch 560 (.leaf (22566425621,6,[21,21504,vgNe,4312797188,17196662800])) (.leaf (23623047872,6,[704,720896,2147551296,vgNd,17180400128])))) (.branch 640 (.leaf (4798420133,5,[33554437,67110049,vem,268567585,4295102596])) (.branch 680 (.leaf (1846547621,5,[33558661,67109024,vem,537923716,1074791457])) (.leaf (6912415936,4,[67109056,268632064,2281773120,vgNd]))))) (.branch 840 (.branch 760 (.leaf (10377765897,4,[33554441,546308096,vgNe,8732550152])) (.branch 800 (.leaf (9673126925,5,[4109,13312,9441284,vgNe,8598331400])) (.leaf (13644960,5,[13312,1049760,4198528,9446432,13631488])))) (.branch 880 (.leaf (7523539975,4,[7168,vgNe,4302311428,6448748551])) (.branch 920 (.leaf (22549287936,4,[21504,1074430976,4295102464,17180409856])) (.leaf (3153120,5,[224,7168,1049632,2103488,3149952]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (13959083424,4,[13312,1073776032,vgNd,9664111904])) (.branch 1040 (.leaf (6053442573,6,[8396808,134231040,550502400,vgNe,4299165709])) (.leaf (13972288521,6,[13312,13631488,vgNe,4299165705,8598331400])))) (.branch 1120 (.leaf (4764966112,6,[67648,67109088,134224896,268665888,vgNd])) (.branch 1160 (.leaf (6442687712,6,[224,7168,230432,2147551296,vgNd])) (.leaf (721618,5,[704,131218,196802,524816,720896]))))) (.branch 1320 (.branch 1240 (.leaf (26771481,5,[25,1605633,9469961,17301520,26214400])) (.branch 1280 (.leaf (18556157969,3,[33554449,1073774593,1342734337,17180393488])) (.leaf (436782097,4,[33793,540688,33554449,134235136,268993537])))) (.branch 1360 (.leaf (436883476,4,[135172,540688,33689620,134238208,269090816])) (.branch 1400 (.leaf (6778192064,3,[67109056,2416115776,4295098496])) (.leaf (10243538953,3,[546308096,1074790401,8631877641])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (6912415936,4,[67109056,134223872,2416117824,vgNd])) (.branch 1520 (.leaf (10377765897,4,[134226944,546308096,vgNe,8631885833])) (.leaf (7717690592,6,[67109088,134224896,1073775648,2147649600,vgNd])))) (.branch 1600 (.leaf (615514475,5,[1048609,2097218,8388875,67109216,548405248])) (.branch 1640 (.leaf (3232760171,5,[352,8388875,11534336,1074790433,2149580866])) (.leaf (15139264,5,[448,2555968,4325504,8651008,14680064]))))) (.branch 1800 (.branch 1720 (.leaf (30277660,5,[917504,4325404,8650760,17301520,29360128])) (.branch 1760 (.leaf (13972288517,6,[13312,13631488,vgNe,4299165700,8598331397])) (.leaf (6778192064,4,[67109056,268632064,2147549248,2483093568])))) (.branch 1840 (.leaf (22548600480,3,[672,1073742880,vfo,17179891200])) (.branch 1880 (.leaf (22570619904,3,[22020096,1074791424,4299165696,17196667904])) (.leaf (22042272,4,[672,1049632,4198528,16799232,22020096])))))))) (.branch 2880 (.branch 2400 (.branch 2160 (.branch 2040 (.branch 1960 (.leaf (7523539968,3,[7168,1074791424,4299165696,6449797120])) (.branch 2000 (.leaf (7576576,4,[7168,229376,1082368,4329472,7542784])) (.leaf (13958657440,3,[13312,1073742880,vfo,9663686048])))) (.branch 2080 (.leaf (13741,4,[13,1057,4228,9641,13312])) (.branch 2120 (.leaf (7523539975,4,[7,7168,vgNe,4299165700,6449797126])) (.leaf (13959083424,4,[13312,425984,1073775648,vgNd,9663980960]))))) (.branch 2280 (.branch 2200 (.leaf (22020789,4,[672,1048609,4194453,16777744,22020096])) (.branch 2240 (.leaf (5570040992,3,[vem,1073742880,1140851872,vfo])) (.leaf (22549267104,3,[672,1074429984,4295098496,17180393984])))) (.branch 2320 (.leaf (22570598421,3,[22020096,1074790401,4299161621,17196646416])) (.branch 2360 (.leaf (22571287200,4,[672,22020096,1075478560,4299292800,17197171200])) (.leaf (6045045760,3,[vem,1074791424,4299165696,4837085184])))))) (.branch 2640 (.branch 2520 (.branch 2440 (.leaf (21878165504,3,[269090816,4295102464,17180409856,17314631680])) (.branch 2480 (.leaf (7516200160,4,[7168,1073743072,2147485760,vfo])) (.leaf (7516200160,3,[7168,1073743072,vfo,6442457280])))) (.branch 2560 (.leaf (18421400593,3,[33554449,1073742849,17179885584,17314104336])) (.branch 2600 (.leaf (5838640288,4,[vem,268599296,1073775648,1140884640,vgNd])) (.leaf (7516429536,4,[7168,229376,1073775840,vgNd,6442653888]))))) (.branch 2760 (.branch 2680 (.leaf (436883476,4,[135172,540688,33554452,134762512,269090816])) (.branch 2720 (.leaf (436782097,4,[33793,540688,33554449,134759440,268992512])) (.leaf (6078600197,4,[33554437,vem,vgNe,4299165700,4837085188])))) (.branch 2800 (.leaf (13972288525,4,[13,13312,vgNe,4308602884,9673122825])) (.branch 2840 (.leaf (944935936,4,[1082368,4329472,vem,268599296,542248960])) (.leaf (234886309,4,[1057,4228,33554437,67110049,vem]))))))) (.branch 3360 (.branch 3120 (.branch 3000 (.branch 2920 (.leaf (18254364695,5,[196631,753664,1073774593,1073905669,17180393488])) (.branch 2960 (.leaf (6442687712,5,[224,7168,230432,vgNd,6442653888])) (.leaf (13959083008,3,[13312,1073775616,4295102464,8590368768])))) (.branch 3040 (.leaf (439309,4,[13,13312,33793,135172,434184])) (.branch 3080 (.leaf (13972275213,3,[13,1074790401,4308598788,8598323208])) (.leaf (7516200160,4,[224,7168,1073742880,2147485760,vfo]))))) (.branch 3240 (.branch 3160 (.leaf (10243538953,3,[33554441,546308096,1074790401,8598323208])) (.branch 3200 (.leaf (6778192064,3,[67109056,268632064,2147549248,4295098496])) (.leaf (9677321229,5,[13,13312,13635588,vgNe,8598331400])))) (.branch 3280 (.leaf (13958657440,3,[13312,1073743264,vfo,8589943040])) (.branch 3320 (.leaf (426413,3,[13,33185,131204,426248])) (.leaf (13741,4,[13,1441,4228,8456,13312])))))) (.branch 3600 (.branch 3480 (.branch 3400 (.leaf (13959083424,4,[13312,1073776032,vgNd,8590369024])) (.branch 3440 (.leaf (236551,4,[7168,33793,67591,135172,229376])) (.leaf (14057485,4,[13,1081345,4325380,8814600,13631488])))) (.branch 3520 (.leaf (7516422375,4,[224,229376,1073774625,2147549255,4295098500])) (.branch 3560 (.leaf (18841862161,3,[33554449,1074790401,17734565904])) (.leaf (5382779904,5,[13312,8822784,13631488,1074824192,4299296768]))))) (.branch 3720 (.branch 3640 (.leaf (21811036800,3,[269090816,4295098496,17247502976])) (.branch 3680 (.leaf (5368716519,5,[224,2119,7168,1073742881,4294971524])) (.leaf (13958657440,3,[13312,1073742880,vfo,8589943200])))) (.branch 3800 (.branch 3760 (.leaf (13958657453,4,[13,13312,1073742881,4294971524,8589943208])) (.leaf (7569632,4,[224,1277984,2162752,4325504,7340032]))) (.branch 3840 (.leaf (13959083424,4,[13312,425984,1073775648,vgNd,8590205344])) (.leaf (13972275213,3,[13631488,1074790401,4299161613,8598323208])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK492 : vax vgN9 vdz vbo = true := by decide +kernel
abbrev vgP492 : List (Nat × Nat) := [(42379484391,8),(49305531405,8),(57702110901,8),(57836995253,8),(58486119126,8),(62203421721,8),(55821586035,8),(67375234014,8),(42110819559,7),(42621476064,7),(49070224800,7),(49271976960,7),(57143219893,7),(57278104245,7),(57345233941,7),(57378789024,7),(57635001365,7),(57769885717,7),(57870570496,7),(58351878870,7),(62069178393,7),(42789470439,7),(46954196331,7),(49238409645,7),(50413910464,7),(55264792179,7),(46819967339,6),(46920641888,6),(50279678400,6),(54995734131,6),(55130554995,6),(55418290803,6),(57567871669,6),(58216962774,6),(62169867264,6),(65293647900,6),(65327203200,6),(65394339840,6),(63211111258,6),(40164824069,5),(40471893152,5),(44737504265,5),(53050131473,5),(56271458324,5),(55231237728,5),(55653794400,5),(62941823834,5),(63177556800,5),(65091404700,5),(65158541340,5),(41003522240,4),(41137930432,4),(44603277321,4),(44703949824,4),(52781138961,4),(52915896337,4),(53201600529,4),(56137220116,4),(56170775168,4),(56237903872,4),(37815848035,4),(38322310240,4),(40097710245,4),(64150859643,9),(67510404062,9),(59559894775,10),(66502718493,10),(60087328480,10),(66300442557,10),(68585227263,11)]
abbrev vg5 := vek vgN9 vdz 12 [33554463,67109856,134249472,269451264,569376768,1074824225,2149648450,4299296900,8598593800,17197187600] vgP492
abbrev va8 := vc0 vgN9 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12 vg5
abbrev vbj := vbv (vco vbo vb4) vgN9 vdz 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_0 : ((va8.drop 0).take 1).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_1 : ((va8.drop 1).take 3).all vbj = true := by decide +kernel
abbrev vgc := ((va8.drop 4).take 1)
abbrev vfa := vc0 vgN9 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11 vgc
abbrev vfc := vbv (vco vbo vb4) vgN9 vdz 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested492_2_0 : ((vfa.drop 0).take 14).all vfc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested492_2_1 : (vfa.drop 14).all vfc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_2 : ((va8.drop 4).take 1).all vbj = true := ve6 (vco vbo vb4) vgN9 vdz 68709378862 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 8 vgc (by decide +kernel) (v9 (xs:=vfa) (p:=vfc) (d:=0) vgNested492_2_0 vgNested492_2_1)
abbrev vgd := ((va8.drop 5).take 1)
abbrev vfb := vc0 vgN9 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11 vgd
abbrev vfd := vbv (vco vbo vb4) vgN9 vdz 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested492_3_0 : ((vfb.drop 0).take 24).all vfd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested492_3_1 : (vfb.drop 24).all vfd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_3 : ((va8.drop 5).take 1).all vbj = true := ve6 (vco vbo vb4) vgN9 vdz 68709378862 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 8 vgd (by decide +kernel) (v9 (xs:=vfb) (p:=vfd) (d:=0) vgNested492_3_0 vgNested492_3_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_4 : ((va8.drop 6).take 7).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_5 : ((va8.drop 13).take 1).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_6 : ((va8.drop 14).take 1).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_7 : ((va8.drop 15).take 3).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_8 : ((va8.drop 18).take 7).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck492_9 : (va8.drop 25).all vbj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved492 : vg5.all (vbv (vco vbo vb4) vgN9 vdz 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 12) = true := ve6 (vco vbo vb4) vgN9 vdz 68709378862 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 9 vg5 (by decide +kernel) (v9 (xs:=va8) (p:=vbj) (d:=0) vgCheck492_0 (v9 (xs:=va8) (p:=vbj) (d:=1) vgCheck492_1 (v9 (xs:=va8) (p:=vbj) (d:=4) vgCheck492_2 (v9 (xs:=va8) (p:=vbj) (d:=5) vgCheck492_3 (v9 (xs:=va8) (p:=vbj) (d:=6) vgCheck492_4 (v9 (xs:=va8) (p:=vbj) (d:=13) vgCheck492_5 (v9 (xs:=va8) (p:=vbj) (d:=14) vgCheck492_6 (v9 (xs:=va8) (p:=vbj) (d:=15) vgCheck492_7 (v9 (xs:=va8) (p:=vbj) (d:=18) vgCheck492_8 vgCheck492_9)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU492 : V vgN9 vdz [33554463,67109856,134249472,269451264,569376768,1074824225,2149648450,4299296900,8598593800,17197187600] 12 := vh (Q:=vdz) (M:=vgN9) (A:=[33554463,67109856,134249472,269451264,569376768,1074824225,2149648450,4299296900,8598593800,17197187600]) (K:=12) (target:=vdz) (ngoal:=68709378862) (m60:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820) (binit:=0x8628a28a38e8a28a28a28a28a28a289e79e79e79e79e79e69a69a69a69a69a69a6965965965965965965965965965924924924924) (lanes:=[(42379484391,8),(49305531405,8),(57702110901,8),(57836995253,8),(58486119126,8),(62203421721,8),(55821586035,8),(67375234014,8),(42110819559,7),(42621476064,7),(49070224800,7),(49271976960,7),(57143219893,7),(57278104245,7),(57345233941,7),(57378789024,7),(57635001365,7),(57769885717,7),(57870570496,7),(58351878870,7),(62069178393,7),(42789470439,7),(46954196331,7),(49238409645,7),(50413910464,7),(55264792179,7),(46819967339,6),(46920641888,6),(50279678400,6),(54995734131,6),(55130554995,6),(55418290803,6),(57567871669,6),(58216962774,6),(62169867264,6),(65293647900,6),(65327203200,6),(65394339840,6),(63211111258,6),(40164824069,5),(40471893152,5),(44737504265,5),(53050131473,5),(56271458324,5),(55231237728,5),(55653794400,5),(62941823834,5),(63177556800,5),(65091404700,5),(65158541340,5),(41003522240,4),(41137930432,4),(44603277321,4),(44703949824,4),(52781138961,4),(52915896337,4),(53201600529,4),(56137220116,4),(56170775168,4),(56237903872,4),(37815848035,4),(38322310240,4),(40097710245,4),(64150859643,9),(67510404062,9),(59559894775,10),(66502718493,10),(60087328480,10),(66300442557,10),(68585227263,11)]) (vz vb4 vgTreeOK492) (by decide +kernel) (bc (vb 0xe51271441851c622d2552872c83093683ac3ca40b44c4964d83d949a59b4dc3de48d58e4cf7107297917d281386e8b08d47e67d77ab7dd7f18e0 vdv rfl) (bc (vb 0xc05608a0cb12715b19c1d922d0950c90283073483ac3c34254414824d83c649a5844c535e4904a930f70d7937ee8118528b08d48268178eb85d7b18df860 vdv rfl) (bc (vb 0x60550840a50031a71c122d2422892ec3073683883db41e4594964d824c49a58a4dc44b48e3cd4cf7294107937f081186e8928d48e68d782b79d7b181f8e08a18e3 vdv rfl) (bc (vb 0x700850ed0891421951c60a62992db31836b39e3c34314474964cb44449a58831c4cc4904d132971239378d7e880e86e88f8d48979ac7dd7a781f820 vfz rfl) (bc (vb 0x270e51011551851c622d2442982cb30c36838a3ec4084494964c741949a59b31c41e48d58e49070f4297b07d281386e8918d47267178eb8b18df8208e3 vdv rfl) (bc (vb 0x90560ac0c810715e11c0d902d25528c2a531834b38a3c34284674824c138649a59b30548f5a931070d48e7937ee8308528918d47a679786b89d7b185f8a08e18a28e3 vdv rfl) (bc (vb 0xb10d91031441851e72282462872c831e3653893ca40b46b4ac4cc50d54e59b5dc3cf6505915d27135147957d682d86e8978d87da9707a67dd8df8e3 vgU375 rfl) (bc (vb 0x1b0410820c310415c1851c620724829a2c930a34b38c3e742946c4ad4f053154d58e5cf6105915d25537287547ab7d58168578988d992692e8e585e8a08e28e3 vgU377 rfl) (bc (vb 0xeb12d1441851c62252672872c83093713923d34143953d64183993da59b41c39e3ca58b40c7283a978d7ce80f86e8b08d07ac9578d18268df8e0 vbp rfl) (bc (vb 0x1905a09b0eb12d1441851c62252672872c83093713923d34143953d64183813c258341c39e3e958b40c72838a78d7ce80f86e8b08d07ac9578118e681f8208e1 vbp rfl) (bc (vb 0x1906509b0eb12d14319c1c12022672892f13073483923d34143953d64183863da58440535e3e938a30c72834b78f7ee80d84e8b08d086c9577918e68df8608e1 vbp rfl) (bc (vb 0x150560930eb12d15b19c1d92252672892f13073483923c34143813c24183863da58440535e3e83a930c70a34b78f7ee80d84e8b08d086c9577118dd7a68608e1 vbp rfl) (bc (vb 0x60670840ab0031ad1c12252422892d23073713883d34142d53d64182d93da59b41c2de3cb58a40c72842978f7f080d86e88e8d08ec9579518e08e3 vbp rfl) (bc (vb 0x50670840ab0060021ad1c12252432952d33183713923c84143872d64092992da59b31c29e2cb58a32870c72978e7f080d86e88f8d042c9578d181d82681f8e08a18e3 vbp rfl) (bc (vb 0x520820eb1031531951d82252682842ed3053713863c74143083964093d939a59b31c3de38a5a630b70c3e978d7ec80e86e88f8d043099189d8e78a18e3 vhx rfl) (bc (vb 0x130540950eb12d1471581c91e62482842d23063713853c14282c33d62d93da59b31c2de3e558c30b70a5a978d7f080f86e88e8d08ec71799199d8e08e3 veo rfl) (bc (vb 0x30540eb1021551ad1d32262682862d23043713853db41e2d91d63982891da58739c2c82ca3e538b72940c78f7f080d86e88e8d08ec79799199d81f8e08e3 veo rfl) (bc (vb 0x705b0880eb1091530150981252672992de32d3713923c441438515640641a58209c28340c5a82a970b40a78d7f080e86e88f8d08ac95795d8df8a08e1 vbp rfl) (bc (vb 0x1905e09b0eb12d1531981d52252672872d23093713883c44142c62d64053812da58329c3822e95a828c70b38a78d7f080f86e88e8d07ac95781195d8df8e08e3 vbp rfl) (bc (vb 0x2d0eb1011671851c62252442982d43153713923d34083893d62c73193da59b29c31e3ca58b5a870c3297b07ce80f86e88d8d082c95795d8a68df8208a18e3 vbp rfl) (bc (vb 0x90560930c810715e11c0d90252672ad2eb3183713923c34143953c24013863da59b3053cc5a932870a38b78f7ee83084e88d8d042c95771189d8df8a08e18a28e3 vbp rfl) (bc (vb 0xed1151441851c621925b2a52e63283693ac3c74084494964d83ca48b58c4dc45e64d3ce4e770f4507917d281386e8b08d48318eb65d7da8df8e1 vhy rfl) (bc (vb 0x704809e0c911c14400506c25928a2cb32734c3a53f04314554964d844148259b4c336964f58e4507284cd7917d282d8538ae8d46666578eb8df8608a2 vhz rfl) (bc (vb 0x90590870c811514315c0c10c225b2a52e63283693ac3cc42d44a48b4d81065844c559e64f44d4e771058e7937ee8118528b08d47b17178eb85d85a8df860 vhy rfl) (bc (vb 0x2c05909e0e511c15b1831c12022562a72c93073483a93f040c44a48b4d84465844c543166844d4cf71044e7ad7d38118528ae8d45a67eb65d8da7df8608618a28e3 vhz rfl) (bc (vb 0x980e51031441851ec2302462872c83273683893ca40b4554964cc45949a59b41c45e48d58e40f7104697917d282d86e8938d47267178ab7f189f8e0 vh0 rfl) (bc (vb 0x904709a0c81151430410d92682ab2ec32d3713923e541339c4164d810640459b4c541e4cc58a3a772940b78f7cd82e84e8b08d08d495779195d8e08e18e2 vb6 rfl) (bc (vb 0x1c06509a0d31151431811d92022682892c732d3483923ec4313ab0d64d810659b4c535e4e958a72734b78f7cd82e84e8b08d085495771195d8668e08e18e2 vb6 rfl) (bc (vb 0x1c05a09b0d31151651851c62042682ab2ec32d3713923d64083893874d83993c25834c139e3e958b4e770c38a7ae7ce80f84d8b08d041495781d8e68df8208618e2 vb6 rfl) (bc (vb 0x60440a80530031811d52252422892c732d3713883ec41242b2564d839925a59b4dc39e24b58a4cc7273a978f7cd83086e88e8d059495771195d7a68e08e18e3 vb6 rfl) (bc (vb 0x50440a80530060021811d52252432ab2ec32d3713923c84073984164c93d941a59b39c3de40b58a3a770c3e978e7cd83086e88f8d095789195d8e689f8e08e18e3 vb6 rfl) (bc (vb 0x60440a80530031811d52252422ab2ec32d3713923da41e3992564d81c924759b4dc3883cb58a4e772940c78f7cd83086e88e8d079495779195d8df8e08e18e3 vb6 rfl) (bc (vb 0x60680840930031951c12252422ab2ec32d3713923db41e3991d64d81891da5874dc38838b3ca4e772940c78f7f080d86e88e8d05949579518dd8e68e08e3 vb6 rfl) (bc (vb 0x150d31011681851c62252442ab2c83093713873d242c3ed2564d839925a59b4dc39e58b4cc7273a97b07ce80f86e88d8d089495771189d82681f8a08e18e3 vb6 rfl) (bc (vb 0x180560920d311515e19c1d92252682892ec32d3483873c34313eb0c24c11060da59b4c53443675a938c70a4cb78f7ee83084e88d8d09578518df8e08a18e2 vb6 rfl) (bc (vb 0x1c05b0880c71091560d50981252682ab2ec32d3713923d341e3853c44c63d94da5820813c34cc5a93e770b40a7ae7f080e84d88f8d08949578d18dd8df8a08618e2 vb6 rfl) (bc (vb 0x1c05e09b0d31151561981c91c72482ab2ec32d3713923e54283864c54d939a5832414c23a958c26770b4ca7ae7f080f84d88e8d08d49578d18dd8268df8208618e28e3 vb6 rfl) (bc (vb 0x1c05e09b0d31151561981ed2252682ab2ec3093473883f14124064c54d941a5833414c24295a734c70b4ca7ae7f080f84d88e8d085495795185d85f8a0 vb6 rfl) (bc (vb 0x3004509e0c60440591821d82032412ac2f13283693a63d640b45548c4ca45c3c859b3c964e58d46571070f7ae7d282d8538918d47e77177eb7df8a08a28e3 vgU416 rfl) (bc (vb 0x50590820dc01d1651a91eb22e2712842ce3012d03922c641438349641850d49a59b40f41e48a5a628950b4277887ec80786d8b08cc8d59d382f8618e28e8 vgh rfl) (bc (vb 0xd05909c0e511d1421a91c522e2712812ce2842d03922d34143952d64183832da58642b59e2e768a3891e858b7877ec8088668b08cc58f8578d181b7af8dfb218ed vgh rfl) (bc (vb 0x202808d0c111514f1a71e622b2712862ce0992c529241429c4964182c449a59b40341e4875a528972940878b7ec82e84a8b08cc5934178dd8ed8e18e2 vgU421 rfl) (bc (vb 0x405909c0121011651a91eb22e2712852ce30f2d03022c641429549640329d49a59b5cd5de4895a640a5f07887ec82d8678878cc8d88519d38af9e28a88e3 vgh rfl) (bc (vb 0x150590820dc1651a91eb22e27128d2ce2832d03862d34144412d64044582da59b45d29e2ca5a640b4494307a87ec80786d8888cc99179282f89f8618a28a7 vgh rfl) (bc (vb 0x130540a80eb1121411821d82262432842c53303713863c74082d53963c92d939a59b41c2de3a558a40b70c72978d7ce82d86e88f8d08ac8d79918dd8e78df8a08e3 ve3 rfl) (bc (vb 0x130540a80eb1121411821d82262432992da33037139e3c74081151563c910414559b41c2862e558a42970c38b78d7ce82d86e88f8d072c8d79918dd89f8e0 ve3 rfl) (bc (vb 0x130410a80c31021541841d82062452922eb3303713a63da41e29525621c29924759b1c92883ca58b5a572940c7ae7cd82d84f88e8d05ac8579918dd8e78df8608e28e3 ve3 rfl) (bc (vb 0x130540a80eb1121661821d820124329c2da33037139e3d64081152071193c559b4043c62e558a2a970c38b7ae7ce82d84d88f8d072c8d79918dd8a789f8e08a2 ve3 rfl) (bc (vb 0x130540810c31021681921c42062452982eb3303713a63db41e1951d625c1991da58728958858a3cb5a572940c7ad7ee80d84f88e8d05ac8579918dd8e78df8608e18e3 ve3 rfl) (bc (vb 0x130540810c31021681921d822626b2b02f13043463853db41e19531639c19931a5871c958830a3e538b72940c7ad7ee80d84f88e8d08ec99189d8a781f8e08e28e3 ve3 rfl) (bc (vb 0xf05c0990ce12916b1841c320a20c28d2022811902921934142951964182b119a59b42e1de1a75862057281e67ad7c880786c8b08c97d78118cb7df860861 vc5 rfl) (bc (vb 0x1505c0990d412916b1841c320a20c28d20e28f2102922134022812161982b121a59b1ae1de2285864277051e67ad7c880786c8b08c97d78dd8cb7df860861 vc5 rfl) (bc (vb 0x5c0990c212916b1ae1f120a20c28d20e28f21029221341429521641828321a59b40429e2055a64277282867877ec82d8488b08c98cb8df8e2 vc5 rfl) (bc (vb 0xd05c0990d012916b1ae1f120a20c28120e28f2022920d34142950d64182830da59b40429e4275a62057282867877ec82d8488b08c98cb8df8e2 vc5 rfl) (bc (vb 0x305c0190d210416b1ae1f120a20c28120e30f21030221341411521641810d21a59b42929e2065a67282a77877ec82d8708888c92918df8e28e3 vc5 rfl) (bc (vb 0x405c09901310316b1ae1f120a20c28d20e28f2102922024142950164012a941a59b11e4065a62277057287887ec82d8708878c98d18df8a2 vc5 rfl) (bc (vb 0x305c0190de10416b1ae1f120a20c28d20e28f21029221341429521641828121a59b4292822065a62a77287877ec82d8708888c92918df8e28e3 vc5 rfl) (bc (vb 0x2905c0820d910116b1ae1f120a20c28d20e28f21029221341428421640351821a59b29e2055a64277062a87b07ec80886d8878c929d8cb8df8618a28e3 vc5 rfl) (bc (vb 0x3105c0990cc12916b1ae1c120a20228d0ce28f0d02920d34142830d640441a59b29e4265852277062a87ad7ec8078708888c94178d129d8cb8df8e18e28e3 vc5 rfl) (bc (vb 0xf05c0990d212916b1ae1f120a20c28d20e2812102822134140c321640421a59b41e2275a62857064287ad7ec8078708888c98d18dd8df8e18e28e3 vc5 rfl) (bc (vb 0xa50e610e1431841e722b2712852c630f29031229341431529641831929a59b41c31e28758840972832978a7cb82d86e8b08cc8cd7d77d18ec7df8e0 vha rfl) (bc (vb 0x1905a0a50e610e1431841e722b2712812c230f11031211341431511641830530659b41c29e2e958840772828978a7cb82d86e8b08cc4178ec7df8e0 vha rfl) (bc (vb 0x406502610e1421a71c122b2712952d330f1103121064143052d64182992da59b41c29e2c85874287092a978b7ed80a86e8b08cc8d78d18dd7ac8df8e08e1 vha rfl) (bc (vb 0xa60c31041451861f12072482892ca31c34b38c3e742946b4ac4f050d54e59b5cf6106515925137287547957d682d8578988d991a7ee8e58de85f8608e3 vgU448 rfl) (bc (vb 0x2b04b0890ca10c15b18f1cd08e0d007111a1dc09e1a60f04034414824c45285475855c66085935d46277117127ad7d78158568988d992986e8e581d8ec81f8e0 vhb rfl) (bc (vb 0xe61041451861c72282482892ca30b37038c3cd40e44f4ac4d053155a59b5dc61e5515925d37146297957d681786e8988d992782d8eb8df8a0 vh2 rfl) (bc (vb 0xb06c08c0ca10915e19c1f11280db00f0a631000d0034304444824c150755a5885c66055534695147115d27977ee8188568958d99278ad8dd82b81f8608a18e3 vh2 rfl) (bc (vb 0x1b0670a80f011a1411821c32292442852c630735e3883c940a44b4ac4cc50d54e58f5dc6104654d15d27135547957d681786e8988d98b196d7a681d8eb8df8208e18e3 vh3 rfl) (bc (vb 0xb0670890ca10c14f19c1cd08e0d000711e1c50860880e843045b4ac4da5035695815c26044d34545927255117977ee8158568988d973196d8a68dd86b85f8608a1 vh3 rfl) (bc (vb 0x2a52e632936b3ad3cb40c44d48e4cf5105515925d36146556966e77177587997da81b85c89d8de7f182886c8308ae8df8608e18a28e3 vgU490 rfl) vc)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) vgSolved492
lemma ve4 : V 8191 1427 [519,1080,2496,73,4242,292] 8 := va (Q:=1427) (M:=8191) (A:=[519,1080,2496,73,4242,292]) (K:=8) (target:=1427) (ngoal:=6764) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vep : V 1023 397 [7,56,73,146,292] 7 := va (Q:=397) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=397) (ngoal:=626) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhc : V 1023 437 [71,56,137,274,548] 7 := va (Q:=437) (M:=1023) (A:=[71,56,137,274,548]) (K:=7) (target:=437) (ngoal:=586) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU508 : V 511 212 [71,184,9,18,36] 6 := va (Q:=212) (M:=511) (A:=[71,184,9,18,36]) (K:=6) (target:=212) (ngoal:=299) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU510 : V 1023 454 [67,140,304,21,42] 6 := va (Q:=454) (M:=1023) (A:=[67,140,304,21,42]) (K:=6) (target:=454) (ngoal:=569) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vfw : va5 := (.branch 93 (.branch 31 (.leaf (2885,3,[65,260,517])) (.branch 62 (.leaf (3288,3,[72,144,1048])) (.leaf (2950,3,[130,260,518])))) (.branch 124 (.leaf (3504,3,[144,288,1072])) (.branch 155 (.leaf (3015,4,[65,130,260,519])) (.leaf (3576,4,[72,144,288,1080])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK512 : vax 8191 3604 vfw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh5 : V 8191 3604 [519,1080,2496,73,146,292] 8 := vh (Q:=3604) (M:=8191) (A:=[519,1080,2496,73,146,292]) (K:=8) (target:=3604) (ngoal:=4587) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5695,7),(8118,7)]) (vz (vdk vfw) vgTreeOK512) (by decide +kernel) (bc (vb 0x19a1db21d2472882e93092652a7331 vgU508 rfl) (bc (vb 0x1b0410820ce10314419a1c52062472882c930a2d12dd3252a72e9331 vgU510 rfl) vc)) (by decide +kernel)
lemma vgU515 : V 511 165 [71,56,9,146,292] 6 := va (Q:=165) (M:=511) (A:=[71,56,9,146,292]) (K:=6) (target:=165) (ngoal:=346) (m60:=vgN8) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU517 : V 255 76 [7,56,9,82,164] 5 := va (Q:=76) (M:=255) (A:=[7,56,9,82,164]) (K:=5) (target:=76) (ngoal:=179) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vfx : va5 := (.branch 248 (.branch 124 (.branch 62 (.branch 31 (.leaf (3078,3,[6,2052])) (.leaf (3120,3,[48,2080]))) (.branch 93 (.leaf (3079,4,[1,7,2052])) (.leaf (3462,4,[6,384,2308])))) (.branch 186 (.branch 155 (.leaf (3126,4,[6,48,2084])) (.leaf (3504,4,[48,384,2336]))) (.branch 217 (.leaf (3527,5,[7,65,448,2308])) (.leaf (3510,5,[6,48,384,2340]))))) (.branch 372 (.branch 310 (.branch 279 (.leaf (3128,5,[8,56,2088])) (.leaf (3135,6,[9,56,63,2084]))) (.branch 341 (.leaf (1051,3,[3,25])) (.leaf (1240,3,[88,192])))) (.branch 434 (.branch 403 (.leaf (3119,6,[7,41,2084])) (.leaf (3135,6,[9,15,56,2084]))) (.branch 465 (.leaf (1243,4,[3,89,192])) (.leaf (360,3,[40,72]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK519 : vax 4095 1125 vfx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgi : V 4095 1125 [519,56,448,73,1170,2340] 8 := vh (Q:=1125) (M:=4095) (A:=[519,56,448,73,1170,2340]) (K:=8) (target:=1125) (ngoal:=2970) (m60:=vdy) (guard:=2080) (binit:=2209) (lanes:=[(3647,7),(3576,6)]) (vz (vdk vfx) vgTreeOK519) (by decide +kernel) (bc (vb 0x1991da21e2472882c92652ac2f0 vgU515 rfl) (bc (vb 0x1305409e0c11021431841c52062652872c82992da2ac2f0 vgU517 rfl) vc)) (by decide +kernel)
lemma vgj : V 255 99 [19,44,69,138] 6 := va (Q:=99) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=99) (ngoal:=156) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgk : V 127 56 [19,12,37,10] 6 := va (Q:=56) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=56) (ngoal:=71) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU530 : V 16383 3394 [7,56,960,1097,2194,4388] 8 := va (Q:=3394) (M:=16383) (A:=[7,56,960,1097,2194,4388]) (K:=8) (target:=3394) (ngoal:=12989) (m60:=35184372088831) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh6 : V 1023 850 [3,76,176,277,554] 7 := va (Q:=850) (M:=1023) (A:=[3,76,176,277,554]) (K:=7) (target:=850) (ngoal:=173) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh7 : V 127 77 [3,28,37,10] 6 := va (Q:=77) (M:=127) (A:=[3,28,37,10]) (K:=6) (target:=77) (ngoal:=50) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh8 : V 1023 566 [67,140,304,21,42] 7 := va (Q:=566) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=566) (ngoal:=457) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma veq : V 1023 756 [71,56,137,18,292] 7 := va (Q:=756) (M:=1023) (A:=[71,56,137,18,292]) (K:=7) (target:=756) (ngoal:=267) (m60:=vdl) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU552 : V 1023 724 [7,120,137,274,36] 7 := va (Q:=724) (M:=1023) (A:=[7,120,137,274,36]) (K:=7) (target:=724) (ngoal:=299) (m60:=vgNc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU558 : V 65535 65164 vgA0 7 := va (Q:=65164) (M:=65535) (A:=vgA0) (K:=7) (target:=65164) (ngoal:=371) (m60:=vfe) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhd : V 65535 65036 vgA0 7 := va (Q:=65036) (M:=65535) (A:=vgA0) (K:=7) (target:=65036) (ngoal:=499) (m60:=vf4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU564 : V vgN8 1044620 vgA1 9 := va (Q:=1044620) (M:=vgN8) (A:=vgA1) (K:=9) (target:=1044620) (ngoal:=3955) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgNf) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x2612a22e330a34b38c3ea40d44e48f4d04254664a942d46e4af4f1 vgU558 rfl) (bc (vb 0x19b1dc21d2472882c930a34b3a93cc40d44e48f4d04214624e34254664ea42d46e4af4f1 vhd rfl) (bc (vb 0x20dc11b15d1851c42062482872c930a36938b3cc40e44d48f4d04a14624e34a54664ea4ad46e42f4f1491 vhd rfl) (bc (vb 0x1d05b09c0c31011421861c42052492872c832934a38b3cc40f44d48e4d04214e24a34254e64aa42d4ee46f4b14d24d3 vhd rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := vaz (Ms:=46903590955) (Ks:=10) (by decide +kernel) (vaq rfl vff)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := vaz (Ms:=732695275) (Ks:=10) (by decide +kernel) (vb 0x150560930d415819b1dc21925a2de vg7 rfl)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := vaz (Ms:=630610277) (Ks:=10) (by decide +kernel) (vaq rfl vil)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := vaz (Ms:=41886316992) (Ks:=10) (by decide +kernel) (vb 0x210520930d811f1601811c22032542952c43053463873e4 vgU32 rfl)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := vaz (Ms:=732695275) (Ks:=10) (by decide +kernel) (vb 28526638408420 vff rfl)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := vaz (Ms:=630610277) (Ks:=10) (by decide +kernel) (vb 0x1509315819b2192de30f vil rfl)
abbrev vgExt2047 : List Nat := [63,4032,258048,vd0,vd1,vd2,vet,vfp,vgp,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vak 2047 6 vgExt2047 (fun w : Nat => if w = vd3 then vet else if w = vd4 then vfp else if w = vd5 then vgp else if w = vd6 then 558482096648 else if w = vd7 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3092388433965,9457697,9),(2442771824640,70875348992,7),(2405778063360,137464119296,7),(2405190860835,206166818849,7),(2652142305318,277025390624,7),(2886218025642,549755814048,7),(2652142307712,2201170739584,7),(2268441513984,2267902119936,8),(2611350079872,2336471646592,7),(2542620790821,2473901183009,7)]) (by decide +kernel) (bc (vb 0x6e0820c312b1441b11d22132552962d830536d3863c790d98e9cfa50 vib rfl) (bc (vb 0x32536646a49478e7cd8d2 vgU2 rfl) (bc (vb 0x31935a45e7a57e68ea vgU2 rfl) (bc (vb 0x150430531491e51662ea0545c8 vex rfl) (bc (vb 0x5309415832736146a7a67cd8d2 vgU2 rfl) (bc (vb 0x530d41581cd24e2d27a67e88ea vgU2 rfl) (bc (vb 0x6408c12a1c91cf2a63611e0427 vbt rfl) (bc (vb 0xd0500920d31161581991dc21e26b2b190aa4b vic rfl) (bc (vb 0x2609416a1cf20d2d24a75015c6 vck rfl) (bc (vb 19953513962 vck rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := vaz (Ms:=57996435510) (Ks:=10) (by decide +kernel) (vb 0x210410820e31031441911d22142552972d83203453863e4 vio rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := vaz (Ms:=503441310) (Ks:=10) (by decide +kernel) (vb 0x560930d41181dc21925a29e30f35041226269f1e0724 viq rfl)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := vaz (Ms:=57996217782) (Ks:=10) (by decide +kernel) (vb 0x210df1041411911c62072602882c53183543953e321734a38b20c309324 vir rfl)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := vaz (Ms:=24696157655) (Ks:=10) (by decide +kernel) (vb 0xdf1041611851c62072602882d130934a38b3e3 vir rfl)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := vaz (Ms:=32715573150) (Ks:=10) (by decide +kernel) (vb 0x1504c08a0c910b1541960c608508705e3203613a23e40db01a09c0100ce08d70f05d084082081883 vgU90 rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := vaz (Ms:=392000983) (Ks:=11) (by decide +kernel) (vaq rfl vis)
abbrev vgExt3071 : List Nat := [63,4032,258048,vd0,vd1,vd2,vet,vfp,vgp,558482096648,veu]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vak 3071 6 vgExt3071 (fun w : Nat => if w = vd3 then vet else if w = vd4 then vfp else if w = vd5 then vgp else if w = vd6 then 558482096648 else if w = vgNb then veu else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3193811625886,2281718160,11),(2611340206102,137438969872,7),(3024126738460,275012124688,7),(2886218024602,549755814032,7),(687630976666,687328985232,8),(2360084620672,2201170755968,8),(2360084530582,2338609693072,8)]) (by decide +kernel) (bc (vb 0x1d0410820c310415b19c1c52062472882e031a34938a3cb40c4614a24e352c56d5ae5f19559969d7a58 vgU118 rfl) (bc (vb 0x5409311830f4127a77e68ea vgU2 rfl) (bc (vb 0x940d311831c35b45d7a87e78ea vgU2 rfl) (bc (vb 0x530d41181cd24e2927a67e88ea vgU2 rfl) (bc (vb 0x1c0410ac0c210316e19a1c421d24528694a9cb vb5 rfl) (bc (vb 0x210630b10ce10f1511a01c120226c28394aa4b vgU129 rfl) (bc (vb 0xd0440850530860981991c720826b2890203e146305055209629c29e2b194aa4b vic rfl) vc))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := vaz (Ms:=50175934510) (Ks:=10) (by decide +kernel) (vb 0x4e0900d214d49b4da51c55e5d95d54967a17a27a4 viq rfl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := vaz (Ms:=766958445) (Ks:=11) (by decide +kernel) (vb 0x150560930d415819b1dc21925a2de30f350 vgU142 rfl)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := vaz (Ms:=50175937408) (Ks:=10) (by decide +kernel) (vb 0x905b0e11551d925f2d34de5646e0 vff rfl)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := vaz (Ms:=1022607420) (Ks:=10) (by decide +kernel) (vb 0x2105b0820ce10610a1911d22141152972d83200dd3833cf1cb21e1045505416cd563564 vio rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := vaz (Ms:=783813550) (Ks:=10) (by decide +kernel) (vb 0x150560840a215c1d82062642de48c4d305f1d9654682220 vff rfl)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := vaz (Ms:=1022365500) (Ks:=10) (by decide +kernel) (vb 0x504305e0e401821c2622962c44974dd51929f65b220 vff rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,vd0,vd1,vd2,vet,vfp,vgp,vfq,veu]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vak 3583 6 vgExt3583 (fun w : Nat => if w = vd3 then vet else if w = vd4 then vfp else if w = vd5 then vgp else if w = vd7 then vfq else if w = vgNb then veu else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3761027681152,2291138944,10),(3436678479914,137573171232,7),(2626607382528,277159608320,7),(825103484700,824767938832,8),(3481775636480,1101793329152,7),(1237666237056,1237093187712,8),(2626372502400,2201170739584,7),(3848305377336,2199031644208,7),(3573424327424,2199032692992,7),(1375127735084,1374523752736,8)]) (by decide +kernel) (bc (vb 0x1805a09b0de1311551961c120224329c2c43203613a23e442c46d4b04c5951992a13a54 vgU161 rfl) (bc (vb 0x4e0d214d49e4da5dc7a97e68ea vgU2 rfl) (bc (vb 0x32736146249a4db5dc7a67cd8ea vgU2 rfl) (bc (vb 0x1c06c0850c60840ae19a1dd20824928729b28200324198b9ca9a8 vb5 rfl) (bc (vb 0x32936a46249a4de5dc7a67cd8ce vgU2 rfl) (bc (vb 0x1c0540ac0de11816e19a1c421d24628c28504754928804104328294aa0ba26 vb5 rfl) (bc (vb 0x6208a12a1c91cf2a63611e0427 vbt rfl) (bc (vb 0x5608410f1491d82a935712a428 vbt rfl) (bc (vb 0x4a09612a1d52082a72ce398429 vbt rfl) (bc (vb 0x1c05e0850c609d19a1ee20824929b2c728200302c28198ba0a9a9 vb5 rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := vaz (Ms:=57996435510) (Ks:=10) (by decide +kernel) (vb 0xf05a09e0d711c1593540184164533425067a17a4863 vff rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := vaz (Ms:=16361779200) (Ks:=10) (by decide +kernel) (vb 0x4e0930d014d1e02192622df1550563980d464a68c6c8761 vg7 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := vaz (Ms:=937168375) (Ks:=11) (by decide +kernel) (vaq rfl vhk)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := vaz (Ms:=10385895) (Ks:=10) (by decide +kernel) (vaq rfl vg8)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := vaz (Ms:=16357848015) (Ks:=11) (by decide +kernel) (vb 0x504b0970dd01c14d1831c91d525b05f2ce3983de48a4e11e01a2601647 vhk rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := vaz (Ms:=1022365500) (Ks:=10) (by decide +kernel) (vb 0x4b08c0ca1081494d751865d69e vg7 rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,vd0,vd1,vd2,vet,vfp,vgq,vfq,veu]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vak 3839 6 vgExt3839 (fun w : Nat => if w = vd3 then vet else if w = vd4 then vfp else if w = vd6 then vgq else if w = vd7 then vfq else if w = vgNb then veu else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3917024284725,9457713,9),(2412699713536,70868008960,7),(2405183521216,206159479168,7),(2817850869056,549772591360,7),(3367875119424,1099528405248,7),(1277752926246,1239098081312,8),(2817850867733,2199040032785,7),(3367264059429,2267752169505,7),(2817498632213,2748779089937,7),(2412815319488,2269906993536,8)]) (by decide +kernel) (bc (vb 0x6b0820f01031441911d22132552972d830536f3863f190d9cea0fa50 vg9 rfl) (bc (vb 0x32536646149451878e7cd8ea vgU2 rfl) (bc (vb 95730508544949003750 vex rfl) (bc (vb 0x19321829431935d45b7a57e88ea vgU2 rfl) (bc (vb 0x1932182d431935e45b7a57e98ea vgU2 rfl) (bc (vb 0x1c0450860ce04f08419a1ee21d2522ac0822411a426022124894ba0a969 vb5 rfl) (bc (vb 0x905b10f1d92a535d12a428 vbt rfl) (bc (vb 0xf09214d16502a0a94835065c1 vck rfl) (bc (vb 0xd09210f1454034a55285ea vck rfl) (bc (vb 0x809a1601832062df4a65255ea60968c761 vfy rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := vaz (Ms:=33806217247) (Ks:=11) (by decide +kernel) (vaq rfl vgU227)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := vaz (Ms:=732695275) (Ks:=10) (by decide +kernel) (vb 0x5f0d31591821e02542da2625dc2e4 vff rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := vaz (Ms:=42540468672) (Ks:=10) (by decide +kernel) (vb 0x640a10df1601961d82152532d461c65e vg7 rfl)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := vaz (Ms:=41886316992) (Ks:=10) (by decide +kernel) (vb 0x150940d31181901cf20d25f2a42d121c35b1d91a145d220 vhq rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := vaz (Ms:=255652815) (Ks:=11) (by decide +kernel) (vb 0x150570930d411c1831c520124229630f3513ce19b0dd21929a vis rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := vaz (Ms:=57996435510) (Ks:=10) (by decide +kernel) (vb 0x506409e0d201836239c4164974df5196614e3 vff rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,vd0,vd1,vd2,vet,141802094852,vgq,vfq,veu]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vak 3967 6 vgExt3967 (fun w : Nat => if w = vd3 then vet else if w = vd5 then 141802094852 else if w = vd6 then vgq else if w = vd7 then vfq else if w = vgNb then veu else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3546579630528,2156941696,10),(3367263537344,68727865472,7),(2412697878535,139586437121,7),(213676457991,208306962433,8),(2626372558848,277025406976,7),(3574117436032,1099645845632,7),(3367254503459,2199023259681,7),(2405181714880,2267742753152,7),(3435983800704,3298544320896,7),(2542805188619,2199174250497,7),(427584184320,414598578176,8)]) (by decide +kernel) (bc (vb 0x2106d0b00d811f1601811c22032712952c43053463873e442b4484894ca911952a13a54 vgU248 rfl) (bc (vb 0x1941d82d330834c4477a97e58ea vgU2 rfl) (bc (vb 0xd05208e4a54e15e67937d88ea vgU2 rfl) (bc (vb 0x40460850210a006e19a1dc21d26c29f4874c950828128290a94b vb5 rfl) (bc (vb 0x30f3523ce4a14e25e77a67d88ea vgU2 rfl) (bc (vb 0x1d82532d431c35e45a7a77e98ea vgU2 rfl) (bc (vb 0x904305212a14f1cd2a5342429 vbt rfl) (bc (vb 0x908714830f3524a65255ea vck rfl) (bc (vb 0x908c1483293aa4544a650d5cf vck rfl) (bc (vb 0x809a0ce12a2192a539c427 vbt rfl) (bc (vb 0x1c0610ac0e212016e19a1cf21d25028e2861c424518968700824304194a98b vb5 rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := vaz (Ms:=42540466215) (Ks:=10) (by decide +kernel) (vb 0x608449e4da51c55b5d97a4822 vff rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := vaz (Ms:=766955565) (Ks:=10) (by decide +kernel) (vaq rfl vgU273)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := vaz (Ms:=42540466215) (Ks:=10) (by decide +kernel) (vb 0x180560940e11551d920125f2d308a1480646446826e0743 vg7 rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := vaz (Ms:=766955565) (Ks:=10) (by decide +kernel) (vb 0x150560930d415819b1dc2192de30f350 vg8 rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := vaz (Ms:=664697280) (Ks:=10) (by decide +kernel) (vb 0x150930d411819b1dc21925a29e2dd30f350412 vhq rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := vaz (Ms:=766955565) (Ks:=10) (by decide +kernel) (vb 0xf0560920ce14d19e1dc2192db1550183d4093 vg8 rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vd0,vd1,vd2,70901047426,141802094852,vgq,vfq,veu]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vak 4031 6 vgExt4031 (fun w : Nat => if w = vd4 then 70901047426 else if w = vd5 then 141802094852 else if w = vd6 then vgq else if w = vd7 then vfq else if w = vgNb then veu else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3710863724589,9457697,9),(2405183520775,68720525313,7),(2412697878535,139586437121,7),(2405181714439,206158450689,7),(2542620639947,274877907073,7),(3404835467264,1101659115520,7),(2412697878976,2201170739584,7),(2405181714880,2267742753152,7),(2336581484992,2336480035200,8)]) (by decide +kernel) (bc (vb 0xc06e0890cb12b14a1b11d20931550d601830436d3813c31c23c814530738694d98fa0ea509a6a67 vib rfl) (bc (vb 0x180540933153424437a67e58ea vgU2 rfl) (bc (vb 0x180530943263614657927cd8ea vgU2 rfl) (bc (vb 0x61e52262ea318354395 vex rfl) (bc (vb 0x180530d41921cd24e7a57e78ea vgU2 rfl) (bc (vb 0x31835345436a4653297927cd8ce vgU2 rfl) (bc (vb 0x5f08712a1c91cf2a53611e0426 vbt rfl) (bc (vb 0x808e14919200f14d4a65255ea vck rfl) (bc (vb 0xd0500920d311615818926b2b101505409b0c311a15e60694aa4b vic rfl) vc))))))))))
abbrev vgExt4063 : List Nat := [vd8,vev,vfr,vgr,1100568592384,vd3,vd4,vd5,vd6,vd7,vgNb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vak 4063 6 vgExt4063 (fun w : Nat => if w = 63 then vd8 else if w = 4032 then vev else if w = 258048 then vfr else if w = vd0 then vgr else if w = vd1 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3134262767655,2156941345,10),(3378159550474,71001178112,7),(2561948065810,277025390608,7),(367219793942,345744883728,8),(2836830617618,551903297552,7),(3854835384320,1101660160000,7),(1664538378240,1651550191616,8),(3029027016704,2199024324608,7),(3385793183761,2199040032785,7),(3578865405952,2199040053248,7),(2852940677153,2199031644193,7)]) (by decide +kernel) (bc (vb 0xe011f1441a11e72282712952d83053463873e44254484894caa54 vgU293 rfl) (bc (vb 0x540ce31c46249a5e57a97d88ea vgU2 rfl) (bc (vb 0x5310d35440e4635e77a57d88ea vgU2 rfl) (bc (vb 0x1c0850ce08816e19a08f21d26c2a10c10844070a022328690b98a vb5 rfl) (bc (vb 0x5310d3574635e87a57d88ea vgU2 rfl) (bc (vb 0x31535b46149a4d35e97a87d88ea vgU2 rfl) (bc (vb 0x1c0540ac0d612016e19a1d521d25b2a10411c41c71c22452222432869caa0b vb5 rfl) (bc (vb 0x5f0a112a1cd2152a7353389428 vbt rfl) (bc (vb 0x906309f10812a2a535d399429 vbt rfl) (bc (vb 0x6109f12a1d920d2a735b388429 vbt rfl) (bc (vb 0x805f0a412a1492a5353398428 vbt rfl) vc))))))))))))
abbrev vgExt4079 : List Nat := [vd8,vev,vfr,vgr,vew,vd3,vd4,vd5,vd6,vd7,vgNb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vak 4079 6 vgExt4079 (fun w : Nat => if w = 63 then vd8 else if w = 4032 then vev else if w = 258048 then vfr else if w = vd0 then vgr else if w = vd2 then vew else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3093143408685,160452641,10),(2817703018508,68854743040,7),(2405584340504,137573171216,7),(2543023390744,275012124688,7),(344067260444,343731617808,8),(2886269141184,549772591232,7),(2405332681289,206309425153,7),(2611440804224,2199023272320,7),(2611424022848,2336479006976,7),(2818316435504,2199031644208,7),(2818060845089,2748804235297,7)]) (by decide +kernel) (bc (vb 0x5c0820c311914419e1e72282552962d830535b3863c74254484894f1a54 vhw rfl) (bc (vb 0x8e0d431545b4965dc7a87e58ea vgU2 rfl) (bc (vb 0xd310d25428e45d5dc7a57e68ea vgU2 rfl) (bc (vb 0xd310d3513d445d5dc7a57e78ea vgU2 rfl) (bc (vb 0x1c0500850c208816e19a08f21d26c29b08408140728690b98a vb5 rfl) (bc (vb 0x1931cd34745a3545d97a67e88ea vgU2 rfl) (bc (vb 0x1504a08415c1941e62252ea5d9 vex rfl) (bc (vb 25343404425241639 vbt rfl) (bc (vb 0x908715900f30145b4a75265ea vck rfl) (bc (vb 0x5d09e10814912a2a5357398428 vbt rfl) (bc (vb 0xa514d1593aa45e4835285cf vck rfl) vc))))))))))))
abbrev vgExt4087 : List Nat := [vd8,vev,vfr,vfs,vew,vd3,vd4,vd5,vd6,vd7,vgNb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vak 4087 6 vgExt4087 (fun w : Nat => if w = 63 then vd8 else if w = 4032 then vev else if w = 258048 then vfr else if w = vd1 then vfs else if w = vd2 then vew else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3093007061029,26234913,9),(2817703018508,68854743040,7),(2611349170304,274886295680,7),(412326181056,412325253248,8),(2817839333396,549756862480,7),(2818111963172,618484727840,7),(2542625165329,2199023259665,7),(2542621970437,2267743801345,7),(2542629425185,2473909555233,7),(2405187454358,2267743781264,8)]) (by decide +kernel) (bc (vb 0x6b0890f01191451911d20932552972d830436f38c3f119e08229b38638390d98f9cea509a5 vg9 rfl) (bc (vb 0x940ce31c45649b5187a87e58ea vgU2 rfl) (bc (vb 0x1cd2d34547a67e78ea vgU2 rfl) (bc (vb 0x1c0520ac0cc11816e18521d25a2930c23043473012864c934324e94b98a vb5 rfl) (bc (vb 0x9310d35d4574db5187a57e88ea vgU2 rfl) (bc (vb 0x5b1551e82252ea4de vex rfl) (bc (vb 0x905709310812a2a530f36740e vbt rfl) (bc (vb 17394386602273301994 vck rfl) (bc (vb 0xd0a514114f16a4434925275c6 vck rfl) (bc (vb 0x505b00916518b1d92d74a64de5065ea vfy rfl) vc)))))))))))
abbrev vgExt4091 : List Nat := [vd8,vev,vgs,vfs,vew,vd3,vd4,vd5,vd6,vd7,vgNb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vak 4091 6 vgExt4091 (fun w : Nat => if w = 63 then vd8 else if w = 4032 then vev else if w = vd0 then vgs else if w = vd1 then vfs else if w = vd2 then vew else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(3681870565413,9457697,9),(3373696835590,70866976768,7),(3576634814464,277025394688,7),(618945167388,618609524752,8),(3388729278484,1099511644176,7),(3372623089669,1168231124993,7),(2542633418800,2199031644208,7),(2542630223908,2267752185888,7),(2542629425185,2473909555233,7),(3024355758080,2474060550144,8)]) (by decide +kernel) (bc (vb 0x6e0890df12b1451b11d20932552962d830436d38c3e40822a13863033c790d98ea0fa50a25 vib rfl) (bc (vb 0x4e0943250523984a17a97cd8ea vgU2 rfl) (bc (vb 0x31835236949448e3277937cd8ea vgU2 rfl) (bc (vb 0x1c05b0820c50c816e19a0cf21d26c2900c32864091910c190b9ca vb5 rfl) (bc (vb 0x9310d3633984124e17a57e98ea vgU2 rfl) (bc (vb 0x1506114f1e92252ea3184df vex rfl) (bc (vb 0x6709210814912a2a5357398402 vbt rfl) (bc (vb 42752445470414476749 vck rfl) (bc (vb 0xa514d3aa4835275cf vck rfl) (bc (vb 0x1c0a814d19022a2d219e48352755b5c9601 vfy rfl) vc)))))))))))
abbrev vgExt4093 : List Nat := [vd8,137439211520,vgs,vfs,vew,vd3,vd4,vd5,vd6,vd7,vgNb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vak 4093 6 vgExt4093 (fun w : Nat => if w = 63 then vd8 else if w = 258048 then 137439211520 else if w = vd0 then vgs else if w = vd1 then vfs else if w = vd2 then vew else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(2680069978599,9458081,10),(2817666318986,68853694592,7),(2405181760658,137438953616,7),(2611340914880,274877911168,7),(412326181056,412325253248,8),(3024236316800,549764202624,7),(2405181756497,2199023259665,7),(2405181706565,2267742753025,7),(2542629292129,2199031644193,7),(2542630078756,2267752169760,7)]) (by decide +kernel) (bc (vb 0xa04b0890f111914c18e1cf08d0150561500861c509b4254484824c349c5c44684de4a74d8413952a54 vhw rfl) (bc (vb 0x540ce1d825231c49a7a87e58ea vgU2 rfl) (bc (vb 0x5310d1d829235440e7a57e68ea vgU2 rfl) (bc (vb 0x1921d83537a67e78ea vgU2 rfl) (bc (vb 0x1c04e0ac0d410d16e1861c321d25329a2c91040414472452425c829225894a98b vb5 rfl) (bc (vb 0x1d82d230835e49a4d37a77e88ea vgU2 rfl) (bc (vb 0x906508710812a28230f36640e vbt rfl) (bc (vb 17386455481640441322 vck rfl) (bc (vb 0x804708c12a1492a5353398427 vbt rfl) (bc (vb 0x2514f2062d232a4a75015cd vck rfl) vc)))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vgs,vfs,vew,vd3,vd4,vd5,vd6,vd7,vgNb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vak 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = vd0 then vgs else if w = vd1 then vfs else if w = vd2 then vew else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(2680069445989,9457953,9),(2817901200920,68853694480,7),(2405181760658,137438953616,7),(2542621425859,274877907073,7),(3023997763604,549756862480,7),(687664644124,687329001488,8),(2542629292129,343605772321,7),(2542622212486,2199024304512,7),(2542630078756,2267752169760,7),(2611341447173,2473902231553,7),(3023878488077,2474053206017,8)]) (by decide +kernel) (bc (vb 0x606b0820f011300a1d22030152972cb30536f3813f11c93083842d890e94d98fa50 vg9 rfl) (bc (vb 0xd211824e29431c49d7a87e58ea vgU2 rfl) (bc (vb 0x521181cd2934147a57e68ea vgU2 rfl) (bc (vb 0x180521931cd3473547a57e78ea vgU2 rfl) (bc (vb 0x9211831535b4974dd7a77e88ea vgU2 rfl) (bc (vb 0x1c0510860c910312e19a1cf0dd25b2ac1c43c704124504894a9cb9e6 vb5 rfl) (bc (vb 0x80470aa1491652c34945275d5 vex rfl) (bc (vb 83926080443470887 vbt rfl) (bc (vb 0x2a09220f2c33254a750d5c1 vck rfl) (bc (vb 0x609202730138d0a648350f5ea vck rfl) (bc (vb 0x608c0de01c1962270a848350919b5ea601 vfy rfl) vc))))))))))))
abbrev vgExt4095 : List Nat := [vd8,vev,vfr,vgr,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vak 4095 13 vgExt4095 (fun w : Nat => if w = 63 then vd8 else if w = 4032 then vev else if w = 258048 then vfr else if w = vd0 then vgr else if w = vd1 then 1100568592384 else if w = vd2 then 2266668990464 else if w = vd3 then 4399137296449 else if w = vd4 then 8798274592898 else if w = vd5 then 17596549185796 else if w = vd6 then 35193098371592 else if w = vd7 then 70386196743184 else if w = vgNb then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v5 (L:=[(490314267556847,160453025,12),(5841373679629,68870492161,8),(18554268571968,137448411392,8),(18554268838272,274887360896,8),(281956013072774,343597400448,7),(282986956231232,412467859456,7),(18554260582848,549756883328,8),(282230899607649,687203156001,7),(5291408494625,824642113569,7),(5841507930133,1099528425489,8),(283193577046052,1168240541728,7),(281956013118545,412316864529,7),(282918454910998,1443109027856,8),(6322277076992,1649285287936,7),(22135189537216,4400195043712,8),(40819520176704,4535636459520,6),(286426001047552,4949949808640,6),(149602897231907,8796118188065,8),(410187043176477,17592337039377,8),(26594437497222,17660905521536,6),(300167009927188,18691697672208,6),(162796450086949,21990241992737,7),(330953187394240,13194290528384,8),(39857299968013,35184373157889,8),(316934237356032,35459258384384,6),(46327664738944,35323958526080,6),(105759274698394,35390530519184,7),(343062660309006,61574798655488,8),(215573011566641,70368752570417,8),(354094296334336,72567775821824,6),(158507915700608,140739635855744,8),(152869193908258,150635240488992,7),(448641546324352,158331821883776,7),(365037860499475,79164837203985,7),(299616928008448,281474986148096,6),(286972685844489,281475127705601,6),(444202707320869,281474986147873,7),(304014966915520,286422780084608,7),(431077287526438,290339798646816,7),(335351516233756,300166808600592,7),(282230900394276,281474986148128,7),(75385270435857,4947802325009,6),(301854605967396,301266195447840,7),(352462200705041,352393476706321,7),(408155506870044,408125106553104,9),(317896450376265,316796938747905,7),(426886077517824,422487493971968,7),(290477228188038,290339789226368,7)]) (by decide +kernel) (bc (vb 0x1251451861c72082492a92ca30b34c38d3ce42744f4904d15125535a65d46156566976d87287597ab7ec82d86e8b08f1 vgU492 rfl) (bc (vb 0x505808408600f0921941d522d2662a72d03023682c32ce19b1d931c30990b2652e9a8d ve4 rfl) (bc (vb 0x150580a80ce10f1521841ed2052662a72c63011942022c348730824b ve4 rfl) (bc (vb 0x150580a80ce10f1521941c12022662a72c332d ve4 rfl) (bc (vb 0x2f0450820cd08f1511ab1c42012711ec346908947989 vep rfl) (bc (vb 0x1906b08e0cd11c1511821ec22f2450c30f13c6244948989a07 vep rfl) (bc (vb 0x150580a80ce10f1521831c12022662a72d43090c71081532c432d28c ve4 rfl) (bc (vb 0x404c08e00d1181411851ec22f2711510ab1531839079489c9 vep rfl) (bc (vb 0x30580120d31151a51eb22d27030130430210d18a9889c9987 vhc rfl) (bc (vb 0x20180ce1011521941cf2152662a72e83080dd30940715b32d11990a28c2a9a8d ve4 rfl) (bc (vb 0x1805e0860cd1111ab1ec22f2710d535b10e9099c7a08 vep rfl) (bc (vb 0x6b08e0cd1041511821ec22f271285283907948989 vep rfl) (bc (vb 0xf0410820ce10315119a1db21d2652a72e9331 vh5 rfl) (bc (vb 0x1905809b0d311514d1a51eb22d2701433860c20cf1a998a9c9188 vhc rfl) (bc (vb 0x1a0590980d311415e1821c12032652ac2f00c55062151a01df221266a8bb0c vgi rfl) (bc (vb 0x190650930d711c1681831ef2441ab102129946b48 vgj rfl) (bc (vb 0x100520960d812716e1b101305409f0e0128a86 vgk rfl) (bc (vb 0x980d31141431991da21e2652ac2f0 vgi rfl) (bc (vb 0x590820c310415b19c1dd2252692ab2ed32e36f3b1 ven rfl) (bc (vb 0x904405712f1681ab1c21e51c69451e61adac8 vgj rfl) (bc (vb 0x100520820d810416e1b101b09609d12712da06 vgk rfl) (bc (vb 0x580820d31151431a51eb22d270 vhc rfl) (bc (vb 0x1905a0a90d31141561811c221c2432ab2ec32e371 vgU530 rfl) (bc (vb 0x605008408509400d1991da21e2652ac2f00033814893935075485cf267a8c2ae vgi rfl) (bc (vb 0x100520960d812716e1b1 vgk rfl) (bc (vb 0x2f0650930d71201681ab1c12430e210212c94716ea48 vgj rfl) (bc (vb 0x2404109a0c316a1a91c222c24428625e2701cb90994a1ae1ef vh6 rfl) (bc (vb 0xf04108408712015109a1db21d2652a72e93313423453c816108e22226c2ad2ee vh5 rfl) (bc (vb 0x20180a80ce14819416d2152662a72d33010d14472c345721220630990d26b2af2f0 ve4 rfl) (bc (vb 0x100520960d812716e1b10230570a412fa46 vgk rfl) (bc (vb 0x1a0700980d311415e1991c12032652ac2c234438644520f1a01e42212662ad28c vgi rfl) (bc (vb 0x2404109a0de1201421a91ea22c270 vh6 rfl) (bc (vb 0x2c04c08e0cd12f1511ab1c12032710e02241612051b01c7b09 vep rfl) (bc (vb 0x8e0cd1031511ab1ec22f271 vep rfl) (bc (vb 0x904c0950d812816d1b1 vh7 rfl) (bc (vb 0x4c0950c212816d1b10d80990dc129a86 vh7 rfl) (bc (vb 0x201808408c1151a51e62282710930811031ab1ed230 vh8 rfl) (bc (vb 0x180530a50d411516c1841c52062710411821c31b01e81c7a8822bb09 veq rfl) (bc (vb 0x180410820d41151431a51ec230271 veq rfl) (bc (vb 0x1c05b0810c210315d1a91ed22e271 vgU552 rfl) (bc (vb 0x280580810cc1151421a51e6203271 vh8 rfl) (bc (vb 0x650930d71021681ab1ef vgj rfl) (bc (vb 0x180610820d41151451a51ec2302710e41430061ad9c9a48 veq rfl) (bc (vb 0x60570910d41030151a51ec23027130530248400d1899c8b87 veq rfl) (bc (vb 0x2105d0810c210316219b1dc2042452862e33253663a93ea42d46e4af4f1 vgU564 rfl) (bc (vb 0x50710940c201515c1841ec2302410a525825924624326e948a09247 veq rfl) (bc (vb 0x180520900d411514d1a51ec2302711431421410de11c1591a7a891eb veq rfl) (bc (vb 0x1804108409411516c1a51c32062713423851ce1f0188949947 veq rfl) vc)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vcq vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vf0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[0,8]⟩,⟨.or,[3,6]⟩,⟨.or,[2,11]⟩,⟨.or,[4,7]⟩,⟨.or,[5,9]⟩,⟨.or,[4,14]⟩,⟨.and,[13,17]⟩,⟨.or,[13,14]⟩,⟨.or,[10,19]⟩,⟨.or,[12,18]⟩,⟨.or,[1,20]⟩,⟨.or,[1,16]⟩,⟨.and,[21,22]⟩,⟨.and,[15,23]⟩,⟨.or,[24,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125272__k15_aux
theorem PEqualNP.Outside.V_meta_125272__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2307936689 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2307936689 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125272__k15_aux.vf0, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125272__k15_aux.vf0], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125272__k15_aux.lower PEqualNP.Outside.V_meta_125272__k15_aux.vgAll C hf rb hr
